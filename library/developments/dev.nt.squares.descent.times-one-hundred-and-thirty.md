---
id: dev.nt.squares.descent.times-one-hundred-and-thirty
title: How does one get from a multiple of a prime to the prime itself?
status: draft
commission: the reading "when-prime-sum-two-squares" of the inquiry "sums-squares" in docs/proposals/levels/designs/sums-squares.yaml
mathematics: dev.nt.squares.descent.times-one-hundred-and-thirty/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Is the prime $773$ a sum of two squares? One can try the $27$ positive squares below it. (The square $0$ does not help, because $773$ is not a square itself.) With a prime of a hundred digits nobody can try.

But $773$ leaves the remainder $1$ when it is divided by $4$, and for such a prime something else can be found, and usually quickly, even if it has a hundred digits: a number whose square is one less than a multiple of the prime. Here it is $317$:

$$317^2 + 1^2 = 100490 = 130 \cdot 773 .$$

So $130$ times $773$ is a sum of two squares.

:::write guess line
Can one get rid of the $130$? What would you try? Say also if you think that it cannot work.
:::

## A rule for products

We first need something that lets us multiply sums of two squares. For all numbers $a, b, c, d$

$$\begin{aligned}(a^2 + b^2)(c^2 + d^2) &= (ac + bd)^2\\ &\quad + (ad - bc)^2 .\end{aligned}$$

:::pause
Check this. Then change the sign of $d$. Which two sums does one get for $65 = (2^2 + 1^2)(3^2 + 2^2)$?
+++
On the right $2acbd$ and $-2adbc$ cancel, and $a^2c^2 + b^2d^2 + a^2d^2 + b^2c^2$ is left. This is the left side.

With $-d$ for $d$ one gets $(ac - bd)^2 + (ad + bc)^2$. So $65 = 8^2 + 1^2$ from the first form and $65 = 4^2 + 7^2$ from the second.
:::

:::atom nt.squares.brahmagupta | A product of two such sums
For integers $a, b, c, d, n$, and in any commutative ring,
$$\begin{aligned}(a^2 + nb^2)(c^2 + nd^2) &= (ac + nbd)^2\\ &\quad + n(ad - bc)^2 .\end{aligned}$$
In particular a product of two sums of two squares of integers is a sum of two squares.
:::

Brahmagupta knew this in the seventh century, and Leonardo of Pisa, called Fibonacci, used it in $1225$. It is named after both, the *Brahmagupta–Fibonacci identity*. [One sees where it comes from](/atom/nt.squares.brahmagupta.proof-determinants), if one writes $a^2 + nb^2$ as the determinant of a matrix with the rows $a, -nb$ and $b, a$: determinants multiply.

## Dividing by multiplying

How can a rule for *products* remove a factor? The number $130$ is itself a sum of two squares, even in two ways: $130 = 9^2 + 7^2 = 11^2 + 3^2$. Let us multiply by it. Then we have $130^2 \cdot 773$, and perhaps $130^2$ can be cancelled.

:::pause
Multiply $317^2 + 1^2$ by $9^2 + 7^2$ and then by $11^2 + 3^2$, each time with the rule above. When can one divide by $130$?
+++
With $9$ and $7$ one gets
$$\begin{aligned}317 \cdot 9 + 1 \cdot 7 &= 2860 = 130 \cdot 22,\\
317 \cdot 7 - 1 \cdot 9 &= 2210 = 130 \cdot 17 .\end{aligned}$$
So $130^2 \cdot 773 = (130 \cdot 22)^2 + (130 \cdot 17)^2$. Cancel $130^2$: $773 = 22^2 + 17^2$.

With $11$ and $3$ one gets $317 \cdot 11 + 1 \cdot 3 = 3490$ and $317 \cdot 3 - 1 \cdot 11 = 940$. So $3490^2 + 940^2 = 130^2 \cdot 773$, too. But neither number is divisible by $130$.
:::

So $773 = 22^2 + 17^2$, and the prime *is* a sum of two squares. But we were lucky. If the multiple $m$ is large, it can take too long to try all sums of two squares for $m$. And we have seen that not every sum of two squares for $m$ is of use. What do $9$ and $7$ have that $11$ and $3$ have not?

Look at the remainders modulo $130$. We write $r \equiv s$ if $r$ and $s$ leave the same remainder. We have $317 \equiv 57$, and $7 \cdot 57 = 399 \equiv 9$. So the pair $(9, 7)$ is $7$ times the pair $(317, 1)$, modulo $130$. In general let $x^2 + y^2 = mp$ and $u \equiv tx$, $v \equiv ty$ modulo $m$. Then

$$\begin{aligned}xu + yv &\equiv t(x^2 + y^2) \equiv 0,\\ xv - yu &\equiv t(xy - yx) = 0 .\end{aligned}$$

*So both numbers can be divided by $m$.* And nobody has to search for such a pair. One may take $t = 1$: the remainders of $x$ and $y$ themselves.

## The smallest remainders

For $317$ and $1$ take the remainders modulo $130$ that are smallest in size: $57$ and $1$. Their sum of squares is not $130$, but a multiple, $57^2 + 1^2 = 3250 = 25 \cdot 130$. The rule for products gives

$$\begin{aligned}\frac{317 \cdot 57 + 1 \cdot 1}{130} &= 139,\\
\frac{317 \cdot 1 - 1 \cdot 57}{130} &= 2,\\
139^2 + 2^2 &= 25 \cdot 773 .\end{aligned}$$

The factor $130$ has become $25$. So one is not finished, but one is further down, and one can do it again.

::live nt-squares/descent

:::pause
Go on from $139^2 + 2^2 = 25 \cdot 773$ by hand. Remainders may be negative.
+++
Modulo $25$ the smallest remainders of $139$ and $2$ are $-11$ and $2$. Their squares add up to $125 = 5 \cdot 25$. One gets $\frac{139 \cdot (-11) + 2 \cdot 2}{25} = -61$ and $\frac{139 \cdot 2 + 2 \cdot 11}{25} = 12$, and $61^2 + 12^2 = 5 \cdot 773$.

Modulo $5$ the remainders of $61$ and $12$ are $1$ and $2$, with the sum of squares $5 = 1 \cdot 5$. One gets $\frac{61 + 24}5 = 17$ and $\frac{122 - 12}5 = 22$. So $773 = 17^2 + 22^2$.
:::

The multiples were [$130, 25, 5, 1$][^stairs]. Why does the new one always become smaller? The remainders are at most $\frac m2$ in size. So

$$u^2 + v^2 \le \frac{m^2}4 + \frac{m^2}4 = m \cdot \frac m2 .$$

This sum is $m'$ times $m$, so *$m' \le \frac m2$*. In each step the multiple becomes at most half as large. We shall see that it never becomes $0$, if one begins with $1 \le m < p$ and stops at $1$. So for a prime with a hundred digits a few hundred steps are enough.

[^stairs]: ![stairs]
  The way down for $773$. Each multiple is at most half of the one before. The lengths are drawn on a logarithmic scale: a halving always takes away the same piece.

:::recall guess
This was your idea:
:::

If you wanted to divide by a sum of two squares for $130$, you were right, and you had only to find the right one. It is easier not to insist on $130$ itself.

::drills step

## Why it cannot stop too early

One thing could go wrong. If both remainders were $0$, then $m' = 0$, and everything would be lost.

:::pause
Let $x^2 + y^2 = mp$ with $1 < m < p$. Show that $m$ does not divide both $x$ and $y$. Where do you use $m < p$?
+++
If it did, $m^2$ would divide $x^2 + y^2 = mp$, and so $m$ would divide $p$. A prime $p$ has only the positive divisors $1$ and $p$. As $1 < m < p$, this cannot be. For $m = p$ it could: $p^2 + 0^2 = p \cdot p$.
:::

So $m$ never divides both numbers, as long as $1 < m < p$. For $m = 1$ we have arrived. *So if the first multiple of $p$ is $mp$ with $1 \le m < p$, the descent cannot fail.* (With a larger $m$ it may fail or not: $18^2 + 1^2 = 25 \cdot 13$ leads to $5^2 + 1^2 = 2 \cdot 13$ and then to $3^2 + 2^2 = 13$.) This is easily arranged. Let $p$ be odd and $x^2 \equiv -1$ modulo $p$. One may choose $x$ with $|x| < \frac p2$. Then $0 < x^2 + 1 < \frac{p^2}4 + 1 < p^2$, so $x^2 + 1 = mp$ with $1 \le m < p$.

:::atom ring.gauss.fermat | Fermat's theorem on two squares
An odd prime $p$ is a sum of two squares of integers exactly if $p \equiv 1 \pmod 4$.
:::

One direction [is seen modulo $4$](/read/dev.nt.division.linear-congruence.what-remainders-keep): squares are $0$ or $1$ there, so a sum of two is never $3$. For the other direction one needs a beginning, a number whose square is $-1$ modulo $p$. [For each prime that is $1$ modulo $4$ there is one](/read/dev.nt.whole.gaussian-table.when-i-is-admitted). Then the steps lead down to the multiple $1$. For $773$ one finds the beginning by a power: [$2$ is not a square modulo $773$][^found], and $2^{193} \equiv 317$, where $193 = \frac{773 - 1}4$.

[^found]: If $c$ is not a square modulo $p$, then $c^{(p-1)/2} \equiv -1$ modulo $p$. This is [Euler's criterion](/atom/nt.reciprocity.euler-criterion). So for $p \equiv 1$ modulo $4$ the square of $c^{(p-1)/4}$ is $-1$ modulo $p$. How does one find such a $c$? Exactly half of the numbers $1, \dots, p - 1$ are not squares modulo $p$. For $a$ and $-a$ are different there and have the same square, and no other number has this square: if $b^2 \equiv a^2$, then $p$ divides $(b - a)(b + a)$, so $b \equiv a$ or $b \equiv -a$. So choose $c$ at random among $1, \dots, p - 1$, each number with the same chance, and again and again independently of the attempts before. The chance is $\frac12$ each time, so on average one needs two attempts. A high power is calculated by squaring and multiplying again and again, always modulo $p$, so this is quick for large primes too.

Pierre de Fermat stated the theorem in $1640$, and wrote later that he had proved it by a descent. Leonhard Euler published the first complete proof about a hundred years later, also with a descent.

### A shortcut

Euclid's algorithm knows a still shorter way. Divide $773$ by $317$, then $317$ by the remainder, and so on. The remainders are

$$139,\ 39,\ 22,\ 17,\ 5,\ 2,\ 1 .$$

Look at $317$ and then at these remainders. Stop at the first number whose square is less than $773$. This is $22$, and the next one is $17$. *Their squares add up to $773$.* (For $p = 5$ and $x = 2$ one stops at once, at $2$. The next number is the remainder $1$, and $2^2 + 1^2 = 5$.) [Why does this always work?](/treatise/squares) If one cuts a rectangle with the sides $773$ and $317$ into squares, one can see it. There one stops in the middle of the list of digits. For a beginning $n$ with $0 < n < \frac p2$, like $317$, this is the same place: if $x > y$ are the two numbers there, the number before them is at least $x + y$, and $(x + y)^2 > x^2 + y^2 = p$. If one begins with a number $n$ between $\frac p2$ and $p$, the first remainder is $p - n$. This is below $\frac p2$, its square is $-1$ modulo $p$ too, and from there on the remainders are the same as if one had begun with $p - n$.

::drills start

## Where the same steps lead up

The rule for products also holds for $x^2 + 5y^2$. Does the descent work there too?

:::pause
We have $1^2 + 5 \cdot 1^2 = 6 = 2 \cdot 3$. Try to get from the double of $3$ to $3$. What happens to the multiple?
+++
Modulo $2$ the remainders of $1$ and $1$ are $u = 1$ and $v = 1$ again. And $u^2 + 5v^2 = 1 + 5 = 6 = 3 \cdot 2$. So the new multiple is $3$ and not smaller than $2$. The step leads *up*.

It has to fail, because $3$ is not of the form $x^2 + 5y^2$: for $y = 0$ one gets squares, and for $y \ne 0$ at least $5$.
:::

With $5y^2$ the estimate becomes $\frac{m^2}4 + 5 \cdot \frac{m^2}4$, and this is more than $m^2$. So the rule for products is not the whole secret. *The estimate worked, because $\left(\frac12\right)^2 + \left(\frac12\right)^2$ is less than $1$.* For $x^2 + 5y^2$ one has $\left(\frac12\right)^2 + 5\left(\frac12\right)^2 = \frac32$, and this is more.

:::atom nt.squares.false-root-gives-form | Is a square root always enough?
If $-n$ is a square modulo an odd prime $p$ that does not divide $n$, then $p = x^2 + ny^2$ with integers $x, y$.
:::

This is false, and $n = 5$ with $p = 3$ shows it: $1^2 \equiv -5$ modulo $3$.

There are [at least six proofs](/atom/ring.gauss.fermat.comparison) of Fermat's theorem. [One finds a small pair by pigeonholes and then explains the primes by the numbers $x + yi$](/read/dev.nt.whole.gaussian-table.when-i-is-admitted). The descent has two advantages: it shows how one finds the two squares, and it can be carried over to four squares. Its old name is *infinite descent*, because it shows that otherwise one could go down for ever.

:::write descent proof | The whole descent
Let $p$ be an odd prime, and let some multiple $mp$ with $1 \le m < p$ be a sum of two squares. Prove that $p$ is a sum of two squares.
+++ hint
Take the smallest such $m$ and suppose that it is larger than $1$.
+++
Let $m$ be the smallest number with $1 \le m < p$ for which $mp = x^2 + y^2$, and suppose $m > 1$. Choose $u \equiv x$ and $v \equiv y$ modulo $m$ with $|u|, |v| \le \frac m2$. Then $u^2 + v^2 \equiv x^2 + y^2 \equiv 0$, so $u^2 + v^2 = mm'$ with $0 \le m' \le \frac m2$.

If $m' = 0$, then $u = v = 0$, so $m$ divides $x$ and $y$, and $m^2$ divides $mp$. So $m$ divides $p$, against $1 < m < p$. Hence $1 \le m' < m$.

By the rule for products $(xu + yv)^2 + (xv - yu)^2 = mp \cdot mm' = m^2 \cdot m'p$. Modulo $m$ we have $xu + yv \equiv x^2 + y^2 \equiv 0$ and $xv - yu \equiv xy - yx = 0$. So both numbers are divisible by $m$, and dividing by $m^2$ writes $m'p$ as a sum of two squares. This contradicts the choice of $m$. So $m = 1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Sums of two squares can be multiplied, and the product is one again.
- To remove a factor $m$, multiply by a pair with the same remainders modulo $m$. Then $m^2$ can be cancelled.
- The smallest remainders make the multiple at most half as large.
- If the first multiple is $mp$ with $1 \le m < p$, the descent reaches $m = 1$ and never comes to $0$ before. Without this condition it can fail.
- For $x^2 + 5y^2$ the same step can lead up.
- Euclid's algorithm for $p$ and the square root $n$ of $-1$ modulo $p$ with $0 < n < \frac p2$, stopped in the middle, finds the two squares at once.
:::

*What comes next?* The rule for products carries the theorem from primes to other numbers. [Which numbers does one reach, and which prime spoils everything?](/read/dev.nt.squares.which.three-comes-twice)

## Problems

:::write one-thousand-and-nine proof | The prime 1009
We have $469^2 + 1 = 218 \cdot 1009$. Write $1009$ as a sum of two squares by the descent. Write down each step.
+++
Modulo $218$ the smallest remainders of $469$ and $1$ are $33$ and $1$, and $33^2 + 1 = 1090 = 5 \cdot 218$. The new pair is $\frac{469 \cdot 33 + 1}{218} = 71$ and $\frac{469 - 33}{218} = 2$, and $71^2 + 2^2 = 5045 = 5 \cdot 1009$.

Modulo $5$ the remainders of $71$ and $2$ are $1$ and $2$, with the sum of squares $5$. The new pair is $\frac{71 + 4}5 = 15$ and $\frac{142 - 2}5 = 28$. So $1009 = 15^2 + 28^2$.
:::

:::write twenty-seven proof | Twenty-seven
$9^2 + 0^2 = 81 = 3 \cdot 27$, and $3 < 27$. Do the descent, to get a sum of two squares for $27$. What happens, and at which place does the proof need something that is missing here?
+++ hint
Which remainders do $9$ and $0$ have?
+++
Modulo $3$ both remainders are $0$. So the new multiple is $0$, and the step says only $0 = 0^2 + 0^2$.

In the proof $m^2$ would divide $mp$, so $m$ would divide $p$, and for a prime $p$ with $1 < m < p$ this cannot be. Here $3$ does divide $27$. *The proof needs that $p$ is a prime, and it needs it only here.* (And $27$ is in truth not a sum of two squares: $27$, $26$, $23$, $18$, $11$ and $2$, which are $27$ minus the squares up to $25$, are no squares.)
:::

:::write way-back proof | The way back
The descent led from $469^2 \equiv -1$ modulo $1009$ to $1009 = 15^2 + 28^2$. Now somebody knows only $1009 = 15^2 + 28^2$. How do they find a number whose square is $-1$ modulo $1009$, without trying?
+++ hint
What does the sum say modulo $1009$?
+++
$28^2 \equiv -15^2$. If one could divide by $15$, then $\frac{28}{15}$ would be a square root of $-1$. Modulo a prime one can: one needs a $z$ with $15z \equiv 1$, and Euclid's algorithm finds it. $1009 = 67 \cdot 15 + 4$ and $15 = 4 \cdot 4 - 1$. So $1 = 4 \cdot 4 - 15 = 4 \cdot (1009 - 67 \cdot 15) - 15 = 4 \cdot 1009 - 269 \cdot 15$, and $z = -269$.

Then $28z = -7532 \equiv 540$ modulo $1009$, since $8 \cdot 1009 = 8072$. And $540 = 1009 - 469$. So this is the number from before, up to the sign. In general from $p = a^2 + b^2$ one gets $\frac ab$ as a square root of $-1$ modulo $p$.
:::

:::write two-y proof | The form $x^2 + 2y^2$
Let $p$ be an odd prime, and let $mp = x^2 + 2y^2$ with $1 < m < p$. Show that the descent works here too. So if $-2$ is a square modulo $p$, then $p = x^2 + 2y^2$ with integers $x, y$.
+++ hint
How large can $u^2 + 2v^2$ be, if $u$ and $v$ are at most $\frac m2$ in size?
+++
Choose $u \equiv x$ and $v \equiv y$ modulo $m$ with $|u|, |v| \le \frac m2$. Then $u^2 + 2v^2 \equiv 0$ modulo $m$, and $u^2 + 2v^2 \le \frac34m^2$. So $u^2 + 2v^2 = mm'$ with $m' \le \frac34m < m$. If $m' = 0$, then $m$ divides $x$ and $y$, and $m$ divides $p$, which cannot be.

The rule for products with $n = 2$ gives $(xu + 2yv)^2 + 2(xv - yu)^2 = m^2m'p$. Modulo $m$ the first number is $x^2 + 2y^2 \equiv 0$ and the second $xy - yx = 0$. So one can divide by $m^2$, and $m'p$ is of this form.

If $-2 \equiv x^2$ modulo $p$ with $|x| < \frac p2$, then $x^2 + 2 \cdot 1^2 = mp$ with $mp < \frac{p^2}4 + 2 < p^2$, so $1 \le m < p$. After finitely many steps the multiple is $1$.
:::

:::write exactly-half proof | Exactly half
In each step the new multiple $m'$ is at most $\frac m2$. Let $p$ be an odd prime, $mp = x^2 + y^2$ and $1 < m < p$. For which $m$ can it happen that $m'$ is exactly $\frac m2$?
+++
Look at when an estimate is sharp. The estimate was $u^2 + v^2 \le \frac{m^2}4 + \frac{m^2}4$. So $m' = \frac m2$ holds exactly if $u$ and $v$ are both $\pm\frac m2$. What does this say about $x$ and $y$?

*The answer:* only for $m = 2$, and there always.

If $u, v = \pm\frac m2$, then $m$ is even, and $x$ and $y$ are $\frac m2$ plus multiples of $m$. So $x = \frac m2a$ and $y = \frac m2b$ with odd $a, b$. Then $mp = \frac{m^2}4(a^2 + b^2)$, so $p = \frac m2 \cdot \frac{a^2 + b^2}2$, and the second factor is an integer. So $\frac m2$ divides the prime $p$. As $\frac m2 < p$, it is $1$, and $m = 2$.

Conversely let $2p = x^2 + y^2$. Then $x$ and $y$ are both odd: they have the same parity, and if they were even, $4$ would divide $2p$. So the remainders modulo $2$ are $1$ and $1$, and $m' = 1$.
:::
