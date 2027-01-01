---
id: dev.nt.whole.gaussian-table.when-i-is-admitted
title: What becomes of a prime number when i is admitted?
status: draft
commission: the reading "what-becomes-of-a-prime" of the inquiry "whole-numbers" in docs/proposals/levels (lane numbers of docs/commissions/first-readings)
checks: dev.nt.whole.gaussian-table.when-i-is-admitted/checks/
mathematics: dev.nt.whole.gaussian-table.when-i-is-admitted/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: nt.division.coprime-divisor, capability: apply}
  - {atom: grp.foundations.wilson-theorem, capability: apply}
---

Write two prime numbers as sums of two squares: $5 = 2^2 + 1^2$ and $13 = 3^2 + 2^2$. Now try their product.

$$65 = 8^2 + 1^2 = 7^2 + 4^2 .$$

It works, and in two ways. Take $17 = 4^2 + 1^2$ in the place of $13$. Then $85 = 9^2 + 2^2 = 7^2 + 6^2$, again two ways. And the product of all three, $1105 = 5 \cdot 13 \cdot 17$, is a sum of two squares in exactly four ways. (Signs and the order of the squares do not count here.)

One can find these squares by trying. But why should a product of such primes be a sum of two squares at all? And why are there two, two and then four ways?

:::write guess line
What happens when a third prime is added, so that two ways become four? What could one be choosing?
:::

## Choosing sides

[Admit $i$][^gauss], with $i^2 = -1$. Then a sum of two squares is a product: $x^2 + y^2 = (x + yi)(x - yi)$. So

$$5 = (2 + i)(2 - i), \qquad 13 = (3 + 2i)(3 - 2i) .$$

[^gauss]: The numbers $a + bi$ with integers $a$ and $b$ are called *Gaussian integers*. They are the whole numbers of the field $\mathbb Q(i)$. [Which numbers deserve to be called whole?](/read/dev.nt.whole.powers.which-numbers-are-whole)

:::pause
Now $65$ is a product of four factors. Put them into two groups, so that the second group is the mirror image of the first: it has $-i$ wherever the first has $i$. In how many ways can this be done, if it does not matter which group is called the first? And what are the products?
+++
From each pair one factor goes to the first group. Beginning with $2 + i$, there are two choices:

$$\begin{aligned} (2 + i)(3 + 2i) &= 4 + 7i,\\ (2 + i)(3 - 2i) &= 8 - i . \end{aligned}$$

The second group has the product $4 - 7i$ or $8 + i$. So $65 = 4^2 + 7^2$ and $65 = 8^2 + 1^2$. If one begins with $2 - i$, the two groups only change places.
:::

This explains why there *are* two ways. We calculate with the size of a Gaussian integer:

:::atom ring.residues.gaussian-norm | The norm multiplies
For integers $a, b$ let $N(a + bi) = a^2 + b^2$. Then $N(zw) = N(z)N(w)$ for all Gaussian integers $z$ and $w$.
:::

This is [the norm that we know][^norm]. So a product of two sums of two squares is a sum of two squares.

[^norm]: *From an earlier page.* The norm of $z = a + bi$ is the product of $z$ and its mirror image $\bar z = a - bi$. So it is $|z|^2$, the square of the distance from $0$. A Gaussian integer has a Gaussian integer as its inverse exactly if its norm is $1$. So the *units* are $1, -1, i, -i$. [What do ordinary integers know about a larger number?](/read/dev.nt.whole.norm.what-ordinary-integers-know)

But why are there *no more* than two ways? Perhaps $65$, or already $5$, splits in yet another manner.

:::pause
We also have $5 = (1 + 2i)(1 - 2i)$. Is this really another splitting than $5 = (2 + i)(2 - i)$? Compare $1 + 2i$ with $2 - i$.
+++
It is the same splitting in disguise. For $1 + 2i = i\,(2 - i)$ and $1 - 2i = -i\,(2 + i)$. The factors have only been multiplied by $i$ and $-i$, and $i \cdot (-i) = 1$.
:::

Two Gaussian integers are *associated* if one is a unit times the other. For the integers we have the same with signs: nobody calls $(-2)(-3)$ a new way to split $6$.

::drills sides

::live nt-whole/sides

## The nearest point

So we ask whether every Gaussian integer has only one factorisation, up to units. [This is not a matter of course][^worlds]. For the integers the reason was division with a remainder that is smaller than the divisor. Can one divide here?

[^worlds]: Among the numbers $a + b\sqrt{-5}$ it is false: $21 = 3 \cdot 7 = (1 + 2\sqrt{-5})(1 - 2\sqrt{-5})$. [Why can a number not be factored in two ways?](/read/dev.nt.division.exponents.one-factorisation)

Let $\alpha$ and $\beta \ne 0$ be Gaussian integers. The quotient $\frac\alpha\beta$ is some point of the complex plane. The Gaussian integers are the points of a grid of unit squares. [Take a nearest one][^nearest], and call it $\kappa$. The remainder is $\rho = \alpha - \kappa\beta$.

[^nearest]: ![nearest]
  The hollow point, the middle of the square, is the farthest from all corners. So every point has a corner at a distance of at most $\frac{\sqrt2}2$, and this is less than $1$.

The distance from $\frac\alpha\beta$ to $\kappa$ is at most $\frac{\sqrt2}2$. Multiply this by $|\beta|$: we get $|\rho| \le \frac{\sqrt2}2|\beta|$, and so $N(\rho) \le \frac12N(\beta)$. *One can divide with a remainder whose norm is smaller than that of the divisor.*

:::pause
Do the same with the numbers $a + b\sqrt{-5}$. Where does it go wrong?
+++
These numbers form a grid of rectangles with the sides $1$ and $\sqrt5$. The middle of a rectangle has the distance $\frac{\sqrt{1 + 5}}2 = 1.22\dots$ from its corners. It is a quotient of two of our numbers, $1 + \sqrt{-5}$ and $2$. So for these two every remainder is larger than the divisor.
:::

Now the old proof runs again. We first need the word *prime*.

:::atom ring.gauss.language | Gaussian primes
A *Gaussian prime* is a Gaussian integer that is not $0$ and not a unit, and that divides a product of two Gaussian integers only if it divides at least one of the factors.
:::

This is the strong property, the one that makes factorisations unique. What we can see is a weaker one: that a number, neither $0$ nor a unit, *cannot be split*, which means that in every product $\pi = \alpha\beta$ one factor is a unit.

*What cannot be split is prime.* Let $\pi$, neither $0$ nor a unit, be a number that cannot be split. Let it divide $\alpha\gamma$ but not $\alpha$. Look at all numbers $\alpha x + \pi y$ with Gaussian integers $x$ and $y$. Among those that are not $0$ let $\delta$ have the least norm. Divide $\alpha$ by $\delta$. The remainder is again one of our numbers, and its norm is smaller, so it is $0$. Hence $\delta$ divides $\alpha$, and in the same way $\pi$. As $\pi$ cannot be split, $\delta$ is a unit or associated to $\pi$. In the second case $\pi$ would divide $\alpha$. So $\delta$ is a unit. Multiply $\delta = \alpha x + \pi y$ by the inverse of $\delta$ and by $\gamma$. Then $\gamma$ is a sum of a multiple of $\alpha\gamma$ and a multiple of $\pi$, and so $\pi$ divides $\gamma$.

The converse is short. If a Gaussian prime $\pi$ is a product $\alpha\beta$, it divides one factor, say $\alpha = \pi\kappa$. Then $1 = \kappa\beta$, and $\beta$ is a unit.

:::atom ring.quadratic.gaussian-unique | One factorisation only
Every Gaussian integer that is not $0$ and not a unit is a product of numbers that cannot be split. Two such factorisations of the same number agree up to the order of the factors and up to units.
:::

There is a factorisation, because the factors have smaller norms as long as something can be split. There is only one, for the same reason as for integers: a prime on one side divides one of the primes on the other, and so it is associated to it. Cancel both and go on.

::drills divide

## Who can be split?

Now take a prime number $p$, and suppose that it can be split: $p = \alpha\beta$, and neither factor is a unit. Then $N(\alpha)N(\beta) = N(p) = p^2$, and both norms are greater than $1$. There is only one possibility: $N(\alpha) = N(\beta) = p$. But the norm of $\alpha = x + yi$ is $x^2 + y^2$.

:::atom ring.gauss.split | When a prime number stays prime
A prime number $p$ is a Gaussian prime if and only if there are no integers $x, y$ with $p = x^2 + y^2$.
:::

If $p = x^2 + y^2$, then $p = (x + yi)(x - yi)$, and both factors have the norm $p$, so they are not units.

So the question is which prime numbers are sums of two squares. For the primes with the remainder $3$ modulo $4$ [this is easy][^four]: a number with this remainder is never such a sum. The primes with the remainder $1$ are harder. That the remainder does not forbid the two squares proves nothing yet. For example $21$ has the remainder $1$, and it is not a sum of two squares.

[^four]: A square is $0$ or $1$ modulo $4$. So a sum of two squares is $0$, $1$ or $2$. [What can one still do when only remainders are kept?](/read/dev.nt.division.linear-congruence.what-remainders-keep)

:::atom ring.gauss.fermat | Odd primes that are sums of two squares
Let $p$ be an odd prime number. Then $p = x^2 + y^2$ for some integers $x, y$ if and only if $p \equiv 1 \pmod 4$.
:::

Let $p = 4k + 1$. The proof has two halves.

*First half: modulo $p$ there is an $i$.* We look for an integer $a$ with $a^2 \equiv -1$. [Wilson's theorem][^wilson] says that $1 \cdot 2 \cdots (p - 1) \equiv -1$. Put $m = \frac{p-1}2 = 2k$. The factors after $m$ are $p - m, \dots, p - 1$, and they are congruent to $-m, \dots, -1$. So the product is $(-1)^m\,(m!)^2$. As $m$ is even, $a = m!$ does it. For $p = 13$ we get $6! = 720 \equiv 5$, and $5^2 = 25 \equiv -1$.

[^wilson]: In $1 \cdot 2 \cdots (p - 1)$ modulo $p$ each factor cancels its inverse. Only $1$ and $-1$ are their own inverses, and $-1$ is left. [When does a power return to 1?](/read/dev.grp.cosets.fermat-euler.what-powers-do)

*Second half: a small pair.* If $x \equiv ay$, then $x^2 + y^2 \equiv (a^2 + 1)y^2 \equiv 0$. So for [all these pairs][^lattice] $x^2 + y^2$ is a multiple of $p$. We need a pair that is so small that the multiple is $p$ itself.

[^lattice]: ![lattice]
  The points $(x, y)$ with $x \equiv 5y$ modulo $13$. For each of them $x^2 + y^2$ is a multiple of $13$. The four points on the circle have $x^2 + y^2 = 13$.

:::pause
Let $s$ be the largest integer with $s^2 < p$. How many pairs $(u, v)$ are there with $0 \le u, v \le s$? Compare this with the number of remainders modulo $p$ that $u - av$ can have.
+++
There are $(s + 1)^2$ pairs. This is more than $p$, because a prime number is not a square. But there are only $p$ remainders. So [two different pairs][^pigeon] $(u, v)$ and $(u', v')$ give the same one. Put $x = u - u'$ and $y = v - v'$. Then $x \equiv ay$, and $x$ and $y$ are not both $0$. Their absolute values are at most $s$, so $x^2 < p$ and $y^2 < p$.

Hence $0 < x^2 + y^2 < 2p$. The only multiple of $p$ in between is $p$. So $x^2 + y^2 = p$.
:::

[^pigeon]: If there are more letters than boxes, two letters share a box. That a small difference then exists is [Thue's lemma](/atom/nt.squares.thue).

::drills who

::live nt-whole/small-pair

## The whole table

Three things can happen to a prime number.

:::atom nt.whole.gaussian-table | What becomes of a prime number
Let $p$ be a prime number.

(a) If $p \equiv 3 \pmod 4$, then $p$ is a Gaussian prime.

(b) If $p \equiv 1 \pmod 4$, then $p = \pi\bar\pi$ with a Gaussian prime $\pi = x + yi$, and $\pi$ and $\bar\pi$ are not associated.

(c) We have $2 = -i(1 + i)^2$, and $1 + i$ is a Gaussian prime.

(d) Every Gaussian prime is associated to exactly one number of the following list: $1 + i$, the prime numbers $p \equiv 3 \pmod 4$, and for each prime number $p \equiv 1 \pmod 4$ the two numbers $\pi$ and $\bar\pi$ of a chosen factorisation as in (b).
:::

One says that $p$ is *inert* in (a), that it *splits* in (b), and that $2$ is *ramified*: it can be split, but its two factors are associated.

Claim (a) follows from the two last statements, and the splitting in (b) too.

*Why the factors in (b) and (c) are prime.* Their norm is a prime number. If such a number is $\alpha\beta$, then one of the norms $N(\alpha)$ and $N(\beta)$ is $1$. So it cannot be split.

*Why $\pi$ and $\bar\pi$ are not associated.* If $x - yi$ is one of $\pm(x + yi)$, then $y = 0$ or $x = 0$. If it is one of $\pm i(x + yi)$, then $x = y$ or $x = -y$. So $p$ would be a square or $2x^2$. An odd prime number is neither.

*Why there are no others.* Let $\rho$ be a Gaussian prime. Then $\rho$ divides $\rho\bar\rho = N(\rho)$. This is an integer greater than $1$, so it is a product of prime numbers, and $\rho$ divides one of them, $p$. In the table $p$ is a product of members of the list, up to a unit. So $\rho$ divides a member of the list. As this cannot be split, $\rho$ is associated to it. And only to one: if $\rho$ divided two prime numbers $p \ne q$, it would also divide $1 = ps + qt$. If two members of the list belong to the same $p$, they are $\pi$ and $\bar\pi$, and these are not associated.

[^plane]: ![plane]
  The Gaussian primes with a norm up to $50$. The circles contain the numbers with the norms $5$, $13$ and $17$. Each of these primes has two factors, and each factor four associated numbers. The primes $3$ and $7$ have only four points each, on the axes.

So one can draw [all Gaussian primes up to a given norm][^plane]. The drawing does not change if it is turned by $90°$, because this is multiplication by $i$, nor if it is reflected in the horizontal axis.

:::pause
Factor $11 + 7i$. Begin with its norm.
+++
The norm is $121 + 49 = 170 = 2 \cdot 5 \cdot 17$. By the table the norm of a Gaussian prime is a prime number or the square of one. So there are three prime factors, with the norms $2$, $5$ and $17$.

- The norm $2$ belongs only to $1 + i$, up to units. We have $\frac{11 + 7i}{1 + i} = \frac{(11 + 7i)(1 - i)}2 = 9 - 2i$.
- The norm $5$ belongs to $2 + i$ and $2 - i$. Try the first: $\frac{9 - 2i}{2 + i} = \frac{16 - 13i}5$ is not a Gaussian integer. So it is the second, and $\frac{9 - 2i}{2 - i} = 4 + i$.
- The norm of $4 + i$ is $17$.

So $11 + 7i = (1 + i)(2 - i)(4 + i)$.
:::

Now we also know why $65$ is a sum of two squares in *only* two ways. If $x^2 + y^2 = 65$, then $x + yi$ has one prime factor with the norm $5$ and one with the norm $13$. Up to units there are $2 \cdot 2$ such products, and they form two pairs of mirror images. A unit only changes signs and the order of $x$ and $y$, and so does the reflection.

:::recall guess
Is this what is chosen: for each prime number $p = 4k + 1$ one of two factors?
:::

::drills factor

::live nt-whole/sides show=factor

## Two kinds of reasons

The table joins two arguments that have little to do with each other. One is about the plane: no point is far from the grid. The other is about remainders: modulo $p$ there is an $i$.

::proofs two-kinds

The left part shows that factorisation is unique, but it does not say which primes can be split. The right part finds the factors, but it does not say that there are no others. [One can also join the two from the beginning][^kill].

[^kill]: The Gaussian integers modulo $p$ are the polynomials in $X$ over the integers modulo $p$, with $X^2 + 1$ [put equal to zero](/read/dev.ring.quotient.kill.adjoin-root). If $X^2 + 1 = (X - a)(X + a)$ there, then $p$ is not a Gaussian prime, because it divides $(i - a)(i + a) = -(1 + a^2)$ and neither factor.

:::write whole-proof proof | From memory: a small pair
Let $p$ be a prime number, and let $a$ be an integer with $a^2 \equiv -1 \pmod p$. Prove that there are integers $x$ and $y$ with $x^2 + y^2 = p$.
+++ hint
Which pairs $(x, y)$ satisfy $x^2 + y^2 \equiv 0 \pmod p$? How small a pair do you need?
+++ hint
Compare the remainders of $u - av$ for small $u$ and $v$.
+++
Let $k$ be the largest integer with $k^2 \le p$. A prime number is not a square, so $k^2 < p < (k + 1)^2$. There are $(k + 1)^2 > p$ pairs $(u, v)$ of integers from $0$ to $k$. So for two different pairs the numbers $u - av$ and $u' - av'$ have the same remainder modulo $p$.

Put $x = u - u'$ and $y = v - v'$. These are not both $0$, and $x \equiv ay \pmod p$. So $x^2 + y^2 \equiv (a^2 + 1)y^2 \equiv 0$. Moreover $|x| \le k$ and $|y| \le k$, so $0 < x^2 + y^2 \le 2k^2 < 2p$. The only multiple of $p$ between $0$ and $2p$ is $p$. So $x^2 + y^2 = p$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If something can be done in several ways, ask what is being chosen. Then count the choices.
- A sum may be a product in a larger world. There one can work with factors, as soon as one knows that they are unique.
- To carry a proof into a new world, look for the one step that used a special property of the old one. Here this was division with a small remainder, and a picture decided it.
- An equation that is hard to solve may be easy modulo $p$. Then look for a small solution among the many.
- If there are more things than places, two share a place, and their difference is worth looking at.
:::

[How does one find the two squares for a large prime?](/read/dev.nt.squares.descent.times-one-hundred-and-thirty)

## Problems

::problem x.nt.whole.two-squares

:::write machin proof | A formula for $\pi$ from two sums of squares
John Machin calculated $100$ digits of $\pi = 3.14\dots$, as [a book of 1706 reports](https://mathshistory.st-andrews.ac.uk/Biographies/Machin/), with the formula

$$\frac\pi4 = 4\arctan\frac15 - \arctan\frac1{239} .$$

Behind it are two equations: $5^2 + 1 = 2 \cdot 13$ and $239^2 + 1 = 2 \cdot 13^4$.

(a) Factor $5 + i$. Then show that $239 + i$ is a unit times $(1 + i)(3 + 2i)^4$ or a unit times $(1 + i)(3 - 2i)^4$. Which of the two?

(b) Show that $\frac{(5 + i)^4}{239 + i}$ is a unit times $2(1 + i)$.

(c) Prove the formula. You may use $0.19 < \arctan\frac15 < 0.2$ and $0 < \arctan\frac1{239} < 0.005$.
+++ hint
For (a): can $13$ divide $239 + i$?
+++ hint
For (c): when complex numbers are multiplied, their angles are added. What is the angle of $5 + i$?
+++
(a) $\frac{5 + i}{1 + i} = \frac{(5 + i)(1 - i)}2 = 3 - 2i$. So $5 + i = (1 + i)(3 - 2i)$.

The norm of $239 + i$ is $2 \cdot 13^4$. So $239 + i$ is a unit times $1 + i$ times four factors, each of them $3 + 2i$ or $3 - 2i$. If both occurred, their product $13$ would divide $239 + i$. But $13$ does not divide the imaginary part $1$. So all four are equal. And $\frac{239 + i}{3 - 2i} = \frac{(239 + i)(3 + 2i)}{13} = \frac{715 + 481i}{13} = 55 + 37i$. So it is $3 - 2i$.

(b) We have $(5 + i)^4 = (1 + i)^4(3 - 2i)^4$. Divide by a unit times $(1 + i)(3 - 2i)^4$. What is left is a unit times $(1 + i)^3 = 2i(1 + i)$.

(c) The angle of $5 + i$ is $\arctan\frac15$, and that of $239 + i$ is $\arctan\frac1{239}$. So $w = 4\arctan\frac15 - \arctan\frac1{239}$ is an angle of the quotient in (b). A unit times $2(1 + i)$ lies on one of the two diagonals, so $w$ is an odd multiple of $\frac\pi4$. And $w$ lies between $4 \cdot 0.19 - 0.005 = 0.755$ and $0.8$. The only odd multiple of $\frac\pi4 = 0.785\dots$ there is $\frac\pi4$ itself.
:::
