---
id: dev.grp.cosets.fermat-euler.what-powers-do
title: When does a power return to 1?
status: draft
commission: the reading "what-powers-do" of the inquiry "division" in docs/proposals/levels (lane numbers of docs/commissions/first-readings)
checks: dev.grp.cosets.fermat-euler.what-powers-do/checks/
mathematics: dev.grp.cosets.fermat-euler.what-powers-do/mathematics.yaml
raised: 2026-12-27
assumes: []
---

Take a pack of $52$ cards and cut it exactly in the middle. Let the two halves fall into each other, one card from the upper half, one from the lower half, and so on, so that the first card stays the first. If you can do this without a mistake eight times in a row, [every card is back in its place][^shuffle].

[^shuffle]: ![shuffle]
  Try it with eight cards. The lines show where each card goes, and the dark one follows card $1$. After three shuffles the pack is as it was.

Add the two jokers. Now the pack has $54$ cards, and it does not come back after eight shuffles, nor after fifty. It takes $52$.

What happens to one card? Count the places from the top, beginning with $0$. A card at the place $x$ in the upper half gets $x$ cards of the lower half before it, so it goes to $2x$. A card in the lower half stands at $x = 26 + y$ and goes to $2y + 1 = 2x - 51$. So in both halves it goes to $2x$ *modulo $51$*. After $k$ shuffles it is at $2^k x$ modulo $51$.

The first and the last card never move. The card at the place $1$ is back if and only if $2^k \equiv 1 \pmod{51}$, and then [all the others are back too](/read/dev.grp.permutations.cycle-decomposition.eight-shuffles). And indeed $2^8 = 256 = 5 \cdot 51 + 1$. With $54$ cards the modulus is $53$.

::live grp-cosets/shuffle

:::write guess line
Multiply by a number $a$ again and again, modulo $m$. Do you always come back to $1$? If so, what could the number of steps depend on? Guess in one line.
:::

## Who comes back

There are only $m$ classes modulo $m$. So among the powers $1, a, a^2, a^3, \dots$ some class must occur twice. But that is not yet a return to $1$.

:::pause
Calculate the powers of $2$ modulo $12$. What do you see?
+++
They are $1, 2, 4, 8, 4, 8, \dots$ From then on $4$ and $8$ alternate, and $1$ does not come again.
:::

Suppose that $a^k \equiv 1$ with $k \ge 1$. Then $a \cdot a^{k-1} \equiv 1$. So $a^{k-1}$ is [an inverse of $a$][^inverse], and $a$ and $m$ are coprime. Now let $a$ and $m$ be coprime, and let $a^i \equiv a^j$ with $i > j \ge 0$. Then we may cancel $a$, as often as we like, until $a^{i - j} \equiv 1$ is left. So *the powers of $a$ return to $1$ if and only if $a$ is coprime to $m$*.

[^inverse]: [The page on remainders](/read/dev.nt.division.linear-congruence.what-remainders-keep) showed: there is an $x$ with $ax \equiv 1 \pmod m$ if and only if $a$ and $m$ are coprime. In this case $a$ may be cancelled in every congruence modulo $m$.

The least $k \ge 1$ with $a^k \equiv 1 \pmod m$ is called the *order* of $a$ modulo $m$. The order of $2$ modulo $51$ is $8$. That it is $52$ modulo $53$ we shall see soon.

:::aloud
$a \equiv b \pmod m$ | a is congruent to b modulo m
:::

::live grp-cosets/rounds

::drills returns

## At the latest after how many steps?

From now on let $a$ be coprime to $m$. Then its powers are coprime to $m$ too, so they visit only classes that have an inverse. How many are there?

:::atom grp.foundations.totient | Euler's function
For an integer $m \ge 1$ let $\varphi(m)$ be the number of integers from $1$ to $m$ that are coprime to $m$.
:::

:::atom grp.foundations.units-mod-n-form-a-group | The classes with an inverse
Let $m \ge 1$. The class of $a$ modulo $m$ has an inverse if and only if $a$ and $m$ are coprime. So there are $\varphi(m)$ classes with an inverse. Products and inverses of such classes are again such classes.
:::

:::aloud
$\varphi(m)$ | phi of m
$(p - 1)!$ | p minus one, factorial
:::

The last sentence holds because $a a'$ has the inverse $b b'$, if $a$ has the inverse $b$ and $a'$ the inverse $b'$. And the inverse of $b$ is $a$.

Now draw these classes, and an arrow from each $x$ to $ax$. Modulo $7$ there are six of them. [For $a = 3$][^seven] the arrows make one round through all six. For $a = 6$ they make three rounds of two steps each.

[^seven]: ![seven]
  The classes $1, \dots, 6$ modulo $7$. On the left $x$ goes to $3x$, on the right to $6x$.

One sees that $3^6 \equiv 1$ and $6^2 \equiv 1$. So one is back after $6$ steps in both cases. Why is $a^6 \equiv 1 \pmod 7$ for each of the six classes? One can see it without knowing the rounds.

:::pause
Multiply each of the classes $1, 2, 3, 4, 5, 6$ by $3$, modulo $7$. Then compare the product of the six results with $1 \cdot 2 \cdot 3 \cdot 4 \cdot 5 \cdot 6$, again modulo $7$.
+++
The results are $3, 6, 2, 5, 1, 4$. These are the same six classes in another order, so the two products are equal. But modulo $7$ the product of the results is also $3^6$ times the old product. The old product has an inverse, so it can be cancelled. What remains is $3^6 \equiv 1$.
:::

:::atom grp.cosets.fermat-euler | The theorems of Euler and Fermat
Let $m \ge 1$, and let $a$ be an integer that is coprime to $m$. Then

$$a^{\varphi(m)} \equiv 1 \pmod m .$$

In particular $a^{p-1} \equiv 1 \pmod p$ if $p$ is a prime that does not divide $a$. And for every integer $a$ and every prime $p$ we have $a^p \equiv a \pmod p$.
:::

:::atom grp.cosets.fermat-euler.proof-multiply-all-units | Only rearranged
Let $u_1, \dots, u_n$ be the classes with an inverse, so $n = \varphi(m)$. The classes $a u_1, \dots, a u_n$ have inverses too, and they are different, because $a$ can be cancelled. So they are all the classes with an inverse, in some order. Therefore

$$u_1 u_2 \cdots u_n \equiv (a u_1)(a u_2) \cdots (a u_n) = a^n\, u_1 u_2 \cdots u_n .$$

Cancel the product $u_1 \cdots u_n$. This gives $a^n \equiv 1$.

If $m = p$ is prime, all of $1, \dots, p - 1$ are coprime to $p$, so $\varphi(p) = p - 1$. For the last statement multiply by $a$. If $p$ divides $a$, both sides are $0$ modulo $p$.
:::

This is the thought from the page on remainders once more: [nobody twice, so everybody once][^same].

[^same]: *For readers who know groups.* The classes with an inverse form a group. In every finite group the rounds are equally long, and so [the order of an element divides the number of all elements](/read/dev.grp.foundations.order-divides-group-order.circles). This proof does not need that the order of the factors can be changed. Ours does.

### The clock of the exponents

Euler's theorem gives *a* number of steps after which the powers are back. The first return may be earlier, as for the cards: there are $32$ classes with an inverse modulo $51$, but eight shuffles are enough. How are the two numbers related?

Let $k$ be the order of $a$ modulo $m$, and let $a^n \equiv 1$ with $n \ge 0$. Divide: $n = qk + r$ with $0 \le r < k$. Then $1 \equiv a^n = (a^k)^q a^r \equiv a^r$. But $k$ was the least positive exponent, so $r = 0$. So *the order divides every exponent $n$ with $a^n \equiv 1$*. In particular it divides $\varphi(m)$.

This settles the pack with the jokers. The order of $2$ modulo the prime $53$ divides $52$. If it were smaller than $52$, it would divide $4$ or $26$. But $2^4 = 16$, and $2^{26} \equiv -1 \pmod{53}$. So it is $52$.

::live grp-cosets/rounds show=all

So for a base $a$ that is coprime to $m$, exponents may be replaced by others that are congruent modulo $\varphi(m)$. There are [two clocks][^two]: the bases live modulo $m$, and the exponents modulo $\varphi(m)$.

[^two]: *Not the same clock.* From $1 \equiv 4 \pmod 3$ does not follow $2^1 \equiv 2^4 \pmod 3$. The exponents of $2$ go round modulo $\varphi(3) = 2$.

:::recall guess
Did you guess the number of steps, or a bound for it?
:::

## How to calculate $\varphi$

For a large $m$ nobody wants to go through all numbers up to $m$. The factorisation of $m$ helps.

:::pause
How many of the numbers from $1$ to $25$ are coprime to $25$? And how many of the numbers from $1$ to $p^k$ are coprime to $p^k$, for a prime $p$ and $k \ge 1$?
+++
Only the multiples of $5$ are not coprime to $25$, and there are five of them. So $\varphi(25) = 20$. In general the multiples of $p$ from $1$ to $p^k$ are $p, 2p, \dots, p^{k-1} \cdot p$. So $\varphi(p^k) = p^k - p^{k-1}$.
:::

For two coprime factors use the remainders modulo both. A class modulo $15$ is the same as a class modulo $3$ together with a class modulo $5$, and every pair occurs. A number is coprime to $15$ if and only if it is coprime to $3$ and to $5$. So [the classes with an inverse fill a rectangle][^units], with $2$ rows and $4$ columns, and $\varphi(15) = 2 \cdot 4$. For any two coprime numbers $m$ and $n$ the argument is the same: a prime divides $mn$ if and only if it divides $m$ or $n$.

[^units]: ![units]
  The numbers from $0$ to $14$ by their remainders. If one takes away the row of $0$ and the column of $0$, the numbers coprime to $15$ remain.

:::atom grp.foundations.totient-multiplicative | Calculating $\varphi$
If $m$ and $n$ are coprime, then $\varphi(mn) = \varphi(m)\,\varphi(n)$. If $p$ is a prime and $k \ge 1$, then $\varphi(p^k) = p^{k-1}(p - 1)$.
:::

Now one can answer questions that look hopeless. What are the last two digits of $7^{2027}$? The number has $1714$ digits. But $\varphi(100) = \varphi(4)\,\varphi(25) = 2 \cdot 20 = 40$, and $2027 = 50 \cdot 40 + 27$. So $7^{2027} \equiv 7^{27} \pmod{100}$. And $7^2 = 49$, $7^4 = 2401 \equiv 1$, so $7^{27} = (7^4)^6 \cdot 7^3 \equiv 343$. The last two digits are $43$. (Whoever notices $7^4 \equiv 1$ at once does not need $\varphi$. But $\varphi$ tells us before we begin that $40$ steps are enough.)

:::pause
And $2^{2027}$? Here Euler's theorem does not help directly, because $2$ and $100$ are not coprime. Split the modulus into $4$ and $25$.
+++
Modulo $4$ the number is $0$. Modulo $25$ the base is coprime, and $\varphi(25) = 20$. As $2027 = 101 \cdot 20 + 7$, we get $2^{2027} \equiv 2^7 = 128 \equiv 3 \pmod{25}$. Of the numbers $3, 28, 53, 78$ only $28$ is divisible by $4$. So the last two digits are $28$.
:::

::drills phi

## Instead of rearranging: pairing

In the proof of Euler's theorem the product of all classes with an inverse was cancelled. Nobody asked what it is. For a prime modulus there is a beautiful answer.

:::pause
Calculate $1 \cdot 2 \cdot 3 \cdot 4 \cdot 5 \cdot 6$ modulo $7$, but multiply first the numbers that are inverse to each other.
+++
We have $2 \cdot 4 = 8 \equiv 1$ and $3 \cdot 5 = 15 \equiv 1$. What is left is $1 \cdot 6 \equiv -1$.
:::

:::atom grp.foundations.wilson-theorem | Wilson's theorem
If $p$ is a prime, then $(p - 1)! \equiv -1 \pmod p$.
:::

:::atom grp.foundations.wilson-theorem.proof-pair-residues-with-inverses | Who is alone?
Each of the classes $1, \dots, p - 1$ has exactly one inverse among them. [Put each class together with its inverse][^pairs]. The product of a pair is $1$. A class $x$ is alone if and only if it is its own inverse, that is, if $p$ divides $x^2 - 1 = (x - 1)(x + 1)$. As $p$ is prime, it divides one of the factors, so $x \equiv 1$ or $x \equiv -1$. So the whole product is $1 \cdot (-1)$. For $p = 2$ the two are the same class, and $1! = 1 \equiv -1$.
:::

[^pairs]: ![pairs]
  The classes $1, \dots, 10$ modulo $11$. A line joins two classes whose product is $1$. Only $1$ and $10$ are alone.

If $n \ge 4$ is not prime, it has a divisor $d$ with $1 < d < n$. This $d$ is one of the factors of $(n - 1)!$, so it does not divide $(n - 1)! + 1$. Then $n$ does not divide it either. So Wilson's congruence holds for prime numbers and for no other number $n \ge 2$. It is a perfect test for primes, and a useless one, because nobody knows a fast way to calculate $(n - 1)!$ modulo $n$ for a large $n$.

## A test that needs no factor

With powers it is different. One can calculate $a^{n-1}$ modulo $n$ [very fast][^fast], even if $n$ has hundreds of digits. By Fermat's theorem the result is $1$ if $n$ is prime and does not divide $a$.

[^fast]: *Square again and again.* For $2^{90}$ calculate $2^2, 2^4, 2^8, \dots, 2^{64}$ by squaring, always modulo $n$. As $90 = 64 + 16 + 8 + 2$, a few more multiplications are enough. An exponent with $k$ binary digits takes fewer than $2k$ multiplications.

Take $n = 91$. We have $2^{12} = 4096 = 45 \cdot 91 + 1$. So $2^{90} = (2^{12})^7 \cdot 2^6 \equiv 64 \pmod{91}$, and this is not $1$. So $91$ is not a prime number. We know this for certain, and we have not seen a single factor.

:::pause no
Now $341$. We have $2^{10} = 1024 = 3 \cdot 341 + 1$, so $2^{340} = (2^{10})^{34} \equiv 1 \pmod{341}$. Is $341$ a prime number?
+++
No, $341 = 11 \cdot 31$. If $n$ does not divide the base and fails the test, it is certainly not prime. If it passes, it need not be prime. With the base $3$ one gets $3^{340} \equiv 56 \pmod{341}$, so this base exposes the number. But $561 = 3 \cdot 11 \cdot 17$ passes the test [for every base that is coprime to it](/atom/grp.cosets.false-converse-of-fermat.witness).
:::

::live grp-cosets/fermat

::drills tests

:::write whole-proof proof | Euler's theorem, with nothing in front of you
Let $m \ge 1$, and let $a$ be an integer that is coprime to $m$. Show that $a^{\varphi(m)} \equiv 1 \pmod m$. You may use that an integer has an inverse modulo $m$ if and only if it is coprime to $m$.
+++ hint
What does multiplying by $a$ do to the classes that have an inverse?
+++ hint
Multiply all of them together.
+++
Let $u_1, \dots, u_n$ be the classes modulo $m$ that have an inverse. There are $n = \varphi(m)$, one for each number from $1$ to $m$ that is coprime to $m$. If $a$ has the inverse $b$ and $u_i$ the inverse $v_i$, then $a u_i$ has the inverse $b v_i$. So multiplying by $a$ sends these classes to classes of the same kind.

If $a u_i \equiv a u_j$, multiply by $b$. This gives $u_i \equiv u_j$, so $i = j$. So $n$ different classes go to $n$ different classes, and all $n$ classes with an inverse are reached. So the products $a u_1, \dots, a u_n$ are $u_1, \dots, u_n$ in some order.

So $u_1 \cdots u_n \equiv (a u_1) \cdots (a u_n) = a^n u_1 \cdots u_n$. The product $u_1 \cdots u_n$ has the inverse $v_1 \cdots v_n$. Multiply by it. What remains is $1 \equiv a^n$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To prove something about one element, look at what multiplying by it does to all of them.
- If numbers are only rearranged, their product stays the same. If each can be paired with its inverse, only those are left that are their own inverse.
- The base and the exponent live on two different clocks.
- The first return divides every later one.
- A test can prove that a number is not prime without showing a factor. But to pass Fermat's test is not a proof.
:::

## Problems

:::write two-keys proof | A lock with two keys
Let $p$ and $q$ be two different primes and $n = pq$. Let $e$ and $d$ be positive integers with $ed \equiv 1 \pmod{(p - 1)(q - 1)}$. A message is a number $a$ with $0 \le a < n$. To lock it, calculate $a^e$ modulo $n$. To open it, raise the result to the power $d$. Show that $(a^e)^d \equiv a \pmod n$ for *every* $a$, also if $a$ is not coprime to $n$. Try it first with $n = 33$, $e = 3$, $d = 7$ and $a = 6$.
+++ hint
It is enough to show it modulo $p$ and modulo $q$. Why?
+++ hint
What is $a^{ed}$ modulo $p$ if $p$ divides $a$, and what if it does not?
+++
For the example: $6^3 = 216 \equiv 18 \pmod{33}$. And $18^2 = 324 \equiv 27 \equiv -6$, so $18^6 \equiv -216 \equiv -18$ and $18^7 \equiv -324 \equiv 6$.

If $p$ divides $a$, then $a^{ed}$ and $a$ are both $0$ modulo $p$. If not, then $a^{p-1} \equiv 1 \pmod p$. And $ed = 1 + s(p - 1)(q - 1)$ with an integer $s \ge 0$. So $a^{ed} = a \cdot (a^{p-1})^{s(q-1)} \equiv a \pmod p$. In the same way $a^{ed} \equiv a \pmod q$.

So the difference $a^{ed} - a$ is divisible by $p$ and by $q$. As these are different primes, it is divisible by $pq = n$.

The numbers $n$ and $e$ may be known to everybody, so everybody can lock. Whoever knows $p$ and $q$ finds $d$ easily. If $p$ and $q$ are large, and the primes and the exponents are well chosen, nobody knows how to find $d$ from $n$ and $e$ in a reasonable time on the computers of today. That there is no way has not been proved.
:::

:::write shuffles proof | When all shuffles are needed
A pack has $2r$ cards, with $r \ge 2$. For a shuffle it is cut in the middle, and the halves fall into each other, one card from the upper half, one from the lower half, and so on. Show that it is back in its first order after at most $2r - 2$ shuffles. Show also: if this number is really needed, then $2r - 1$ is a prime number. Is every pack for which $2r - 1$ is prime as slow as that?
+++ hint
The modulus is $m = 2r - 1$. How large is $\varphi(m)$ at most?
+++
As before, a card at the place $x$ goes to $2x$ modulo $m = 2r - 1$. The number $m$ is odd, so $2$ is coprime to it, and after $\varphi(m)$ shuffles all cards are back. As $m \ge 3$, the number $m$ is not coprime to itself. So $\varphi(m) \le m - 1 = 2r - 2$.

If $2r - 2$ shuffles are needed, then $\varphi(m) = m - 1$. So all numbers from $1$ to $m - 1$ are coprime to $m$, and $m$ is prime.

The converse is false. For $r = 4$ the modulus $7$ is prime, but the eight cards are back after three shuffles and not only after six. Are there infinitely many packs that need $2r - 2$ shuffles? This is [a famous question][^artin].
:::

[^artin]: Emil Artin conjectured in 1927 that the order of $2$ modulo $p$ is $p - 1$ for infinitely many primes $p$. When this page was written, in December 2026, no confirmed proof was known.
