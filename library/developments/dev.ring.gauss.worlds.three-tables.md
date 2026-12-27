---
id: dev.ring.gauss.worlds.three-tables
title: Which primes stay prime?
status: draft
commission: the reading "which-primes-stay-prime" of the inquiry "gaussian" in docs/proposals/levels/designs/gaussian.yaml (issue 1632)
mathematics: dev.ring.gauss.worlds.three-tables/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Admit a number $i$ with $i^2 = -1$, and calculate with the numbers $x + yi$ modulo $3$. Here $x$ and $y$ are remainders modulo $3$, so there are nine numbers. Can one divide? The number $1 + i$ has the inverse $2 + i$, because $(1 + i)(2 + i) = 1 + 3i = 1$. If you try the others, you will find an inverse for each of them except $0$.

Now do the same modulo $5$. There are twenty-five numbers, and $(2 + i)(2 - i) = 5 = 0$. Two numbers that are not $0$ have the product $0$.

And modulo $2$ there are four numbers, and $(1 + i)^2 = 2i = 0$. Here one number other than $0$ even has the square $0$.

[Three small prime numbers, and three kinds of arithmetic.][^worlds]

[^worlds]: ![worlds]
  The numbers $x + yi$ modulo $2$, $3$ and $5$, with $0$ at the lower left. A hollow point is a number other than $0$ that gives $0$ with some other number than $0$.

:::write guess line
Which kind does $7$ give? And $13$? Guess, or try.
:::

## What it means to stay prime

A prime number $p$ divides a product of two whole numbers only if it divides one of the factors. Does this remain true if the factors may be [*Gaussian integers*][^gauss], the numbers $a + bi$ with whole $a$ and $b$? If it does, we say that $p$ *stays prime*.

[^gauss]: ![nearest]
  The Gaussian integers are the points of a grid of squares. The *norm* $N(a + bi) = a^2 + b^2$ is the square of the distance from $0$. It respects products. A Gaussian integer has an inverse among them only if its norm is $1$, so the *units* are $1, -1, i, -i$. The hollow point and the lines will be needed below.

That $p$ divides $a + bi$ means that it divides $a$ and $b$. In other words, $a + bi$ is $0$ [modulo $p$][^modulo]. So the question can be asked in the small tables. The number $p$ stays prime exactly if modulo $p$ a product is $0$ only if one of its factors is $0$.

[^modulo]: One calculates with $x + yi$ and forgets multiples of $p$. This ring is written $\mathbb Z[i]/(p)$. It has $p^2$ elements. [What is the value of a ring element at a point?](/read/dev.ring.points.first.what-is-a-value)

So $3$ stays prime, and $5$ and $2$ do not.

:::pause
How does one find the inverse of $x + yi$ modulo $p$? Try to do what one does with complex numbers. What can go wrong?
+++
One multiplies by $x - yi$ and gets the ordinary number $n = x^2 + y^2$. If $n$ is not $0$ modulo $p$, it has an inverse $m$ modulo $p$, and $m(x - yi)$ is the inverse of $x + yi$. The attempt fails if $x^2 + y^2$ is $0$ modulo $p$.
:::

When can $x^2 + y^2$ be $0$ modulo $p$, if $x$ and $y$ are not both $0$? Then neither of them is $0$, because $x^2 = -y^2$. So we may divide by $y$, and $a = \frac xy$ satisfies $a^2 = -1$. *There is an ordinary number whose square is $-1$ modulo $p$.*

So everything depends on this one question. If there is no such number, then one can divide by everything except $0$. One gets a field with $p^2$ elements, and $p$ stays prime.

:::pause
And if there is an $a$ with $a^2 = -1$ modulo $p$? Find two numbers that are not $0$ and have the product $0$.
+++
$(a + i)(a - i) = a^2 + 1 = 0$. Neither factor is $0$, for the coefficient of $i$ is $1$ or $-1$. So $p$ does not stay prime.
:::

For $p = 5$ we can take $a = 2$, and for $p = 2$ we can take $a = 1$. How do these two differ? With $a$ also $-a$ has the square $-1$. For odd $p$ these are two different numbers, and for $p = 2$ they are the same.

Take an odd $p$ and such an $a$. Now $i$ could be $a$, and it could just as well be $-a$. Let us write down both: we send $x + yi$ to the pair $(x + ya,\; x - ya)$ of ordinary remainders. This respects sums and [products][^products]. And nothing is lost. If both entries are $0$, then their sum $2x$ and their difference $2ya$ are $0$, and so $x = y = 0$. As there are $p^2$ numbers on both sides, every pair occurs once. So we calculate with two ordinary remainders side by side.

[^products]: A calculation with $x + yi$ uses only the usual rules and $i^2 = -1$. And $a$ and $-a$ satisfy the same equation. A pair is multiplied entry by entry. [Which pairs of remainders occur?](/read/dev.ring.crt.pair.which-remainders-occur)

It remains to see for which $p$ there is such an $a$.

## A root of minus one

Trying all remainders would take long for a large $p$. But we know [one equation that all remainders satisfy][^fermat]. If $c$ is not $0$ modulo $p$, then $c^{p-1} = 1$. Let $p$ be odd. Then $c^{(p-1)/2}$ has the square $1$, so it is $1$ or $-1$.

[^fermat]: Fermat's little theorem. [When does a power return to 1?](/read/dev.grp.cosets.fermat-euler.what-powers-do)

:::pause
Suppose that $c^{(p-1)/2} = -1$ and that $p - 1$ is divisible by $4$. Find a number whose square is $-1$.
+++
$a = c^{(p-1)/4}$. Its square is $c^{(p-1)/2} = -1$.
:::

Is there such a $c$? If not, all $p - 1$ remainders other than $0$ would be roots of the polynomial $X^{(p-1)/2} - 1$. But [a polynomial cannot have more roots modulo $p$ than its degree says][^roots]. So at most half of the remainders are roots, and for at least half of them the power is $-1$.

[^roots]: This holds in every field, for polynomials other than $0$. [Do its values determine a polynomial?](/read/dev.ring.free.values.do-values-decide)

We can say more. If $c = b^2$ is a square and not $0$, then $c^{(p-1)/2} = b^{p-1} = 1$. There are $\frac{p-1}2$ such squares, because $b$ and $-b$ have the same square and [no other number has it][^two]. So the squares are already as many roots as the polynomial can have.

[^two]: If $b^2 = d^2$ modulo $p$, then $(b - d)(b + d) = 0$, so $d = b$ or $d = -b$.

:::atom nt.reciprocity.euler-criterion | Euler's criterion
Let $p$ be an odd prime number and $c$ an integer that $p$ does not divide. Then $c^{(p-1)/2}$ is $1$ modulo $p$ if $c$ is a square modulo $p$, and it is $-1$ if $c$ is no square.
:::

Now put $c = -1$. The power $(-1)^{(p-1)/2}$ is $1$ exactly if $\frac{p-1}2$ is even.

:::atom nt.reciprocity.minus-one | When $-1$ is a square
Let $p$ be an odd prime number. There is an integer $a$ with $a^2 \equiv -1 \pmod p$ exactly if $p \equiv 1 \pmod 4$.
:::

So we know which kind of arithmetic each prime number gives.

:::atom ring.gauss.three-worlds | Three kinds of arithmetic
Let $p$ be a prime number.

(a) If $p \equiv 3 \pmod 4$, then $\mathbb Z[i]/(p)$ is a field with $p^2$ elements.

(b) If $p \equiv 1 \pmod 4$ and $a^2 \equiv -1 \pmod p$, then $x + yi \mapsto (x + ya,\; x - ya)$ is an isomorphism of $\mathbb Z[i]/(p)$ with the ring of pairs of remainders modulo $p$.

(c) If $p = 2$, then $\mathbb Z[i]/(p)$ has four elements, and $1 + i$ is not $0$ and has the square $0$.
:::

So exactly the prime numbers with the remainder $3$ modulo $4$ stay prime.

:::recall guess
The number $7$ has the remainder $3$ modulo $4$. So it gives a field, with $49$ elements. The number $13$ is of the kind of $5$. For example $5^2 = 25 = -1$ modulo $13$.
:::

::drills kinds

::live ring-gauss/own-prime

## Not prime. So is there a factor?

The number $5$ does not stay prime, and indeed $5 = (2 + i)(2 - i)$. And $1009$? It is a prime number with the remainder $1$ modulo $4$, so it does not stay prime. So it has a proper factor. Hasn't it?

Look at what we have proved. We know a number $a$ such that $1009$ divides the product $(a + i)(a - i)$ and neither factor. This is not a factorisation of $1009$. For whole numbers we would conclude that $1009$ shares something with $a + i$. Is it allowed here?

:::pause no
Calculate now with the numbers $x + y\sqrt{-5}$, where $x$ and $y$ are whole. We have $(1 + \sqrt{-5})(1 - \sqrt{-5}) = 6$. So $3$ divides the product. It divides neither factor. Is $3$ a product of two numbers of this kind, neither of which is a unit?
+++
No. Here the norm is $x^2 + 5y^2$, and it respects products. The norm of $3$ is $9$. So two factors that are not units would both have the norm $3$. But $x^2 + 5y^2 = 3$ has no solution in whole numbers.
:::

So a prime number can stop being prime and still have no proper factors. [*Not prime* and *has a factor* are two things.][^two-words] For $i$ we need something more.

[^two-words]: A number that is not $0$ and not a unit is *irreducible* if in every product that gives it one factor is a unit. Among the numbers $x + y\sqrt{-5}$ the number $3$ is irreducible and not prime. [What is a prime, and what is only irreducible?](/read/dev.ring.circle.degree.three-ways)

Let us collect everything that $1009$ and $a + i$ have in common. The set of all $1009u + (a + i)v$ with Gaussian integers $u$ and $v$ is [an ideal][^ideal]. Suppose that it consists of the multiples of *one* number $\pi$. Then $\pi$ divides both $1009$ and $a + i$. And $\pi$ is the factor that we want:

[^ideal]: A sum of two of its elements is in it, and so is every multiple of one. We write $(1009, a + i)$. An ideal that consists of the multiples of $\pi$ is written $(\pi)$.

Let $p$ be a prime number, $a^2 \equiv -1$ modulo $p$, and let $(p, a + i) = (\pi)$. The norm of $\pi$ divides $N(p) = p^2$. So it is $1$, $p$ or $p^2$.

- It is not $1$. In every number $x + yi$ of the ideal we have $x \equiv ya$ modulo $p$. For $p$ and for $a + i$ this is clear, and [it remains true for sums and multiples][^kernel]. For the number $1$ it is false. So $1$ is not in the ideal, and $\pi$ is not a unit.
- It is not $p^2$. Otherwise the other factor in $p = \pi\rho$ would have the norm $1$. So $\pi$ would be $p$ up to a unit, and $p$ would divide $a + i$.

[^kernel]: The multiple $i(x + yi) = -y + xi$ needs one line. If $x \equiv ya$, then $xa \equiv ya^2 \equiv -y$. In other words, the ideal is sent to $0$ if one puts $-a$ for $i$.

So $N(\pi) = p$. Then $p = \pi\bar\pi$, and if $\pi = x + yi$, we have written $p$ as a sum $x^2 + y^2$ of two squares.

## One generator

Why should an ideal of Gaussian integers have one generator? For whole numbers the reason is [division with remainder][^euclid], and here it is the same.

[^euclid]: Take an element $d \ne 0$ of least size in the ideal. If one divides another element by $d$, the remainder is in the ideal and smaller than $d$. So it is $0$. [Must one be able to divide in order to have one generator?](/read/dev.ring.euclid.nineteen-principal.double-the-quotient)

Let $\alpha$ and $\beta \ne 0$ be Gaussian integers. The quotient $\frac\alpha\beta$ is a point of the plane. It lies in one of the squares of the grid. The point of a square that is farthest from the corners is the middle, and its distance is $\frac{\sqrt2}2$. So there is a grid point $\kappa$ whose distance from $\frac\alpha\beta$ is less than $1$. Then $\alpha - \kappa\beta$ is smaller than $\beta$. This is the remainder.

:::atom ring.quadratic.gaussian-principal | Every ideal has one generator
Every ideal of $\mathbb Z[i]$ consists of the multiples of one number. If the ideal contains more than $0$, each of its elements of least norm, other than $0$, is such a number.
:::

So the second half is done, and it gives a recipe too. Euclid's algorithm finds $\pi$: as long as something remains, replace the larger number by the remainder. The ideal of the two numbers never changes.

:::pause
We need an $a$ with $a^2 \equiv -1$ modulo $1009$. Here $\frac{1009 - 1}2 = 504$. The number $11$ satisfies $11^{504} \equiv -1$, and $11^{252} \equiv 469$. So $a = 469$. Now carry out Euclid's algorithm with $1009$ and $469 + i$.
+++
$$\begin{aligned} 1009 &= 2 \cdot (469 + i) + (71 - 2i) \\ 469 + i &= 7 \cdot (71 - 2i) + (-28 + 15i) \\ 71 - 2i &= (-2 - i)(-28 + 15i) \end{aligned}$$

So $\pi = -28 + 15i$, and $1009 = 28^2 + 15^2$. [Three divisions][^found] were enough.
:::

[^found]: How does one find $11$? One tries $2, 3, 5, \dots$ For at least half of the remainders the power is $-1$, so this does not take long as a rule. And $11^{252}$ needs only a few multiplications, if one squares again and again.

::drills roots

::live ring-gauss/own-prime show=factor

## Which half fails?

Let us go back to $\sqrt{-5}$ and look at the prime number $3$. Modulo $3$ the number $1$ is a root of $X^2 + 5$. So there are products that are $0$ modulo $3$, exactly as for $5$ and $i$. The first half of the argument goes through. In the second half one would need one generator for the ideal $(3, 1 + \sqrt{-5})$. It would have the norm $3$, by the same reasons as above. There is no such number, and so there is no such generator. Division with remainder fails here, since [the middle of a rectangle][^rectangle] is too far from the corners.

[^rectangle]: The numbers $x + y\sqrt{-5}$ form a grid of rectangles with the sides $1$ and $\sqrt5$. The middle has the distance $\frac{\sqrt6}2$ from the corners, and this is greater than $1$. What $3$ is made of instead is told in [What does a prime split into if there is no number to divide it?](/read/dev.nt.whole.splitting.no-number-to-divide)

So in the question "which primes stay prime" there are two questions. *Does $p$ divide a product without dividing a factor?* This is decided by calculating modulo $p$, for every square root. *Has $p$ then a factor?* For this one needs a generator, and not every ring has one.

:::write whole-proof proof | A sum of two squares, from memory
Let $p$ be a prime number and $a$ an integer such that $p$ divides $a^2 + 1$. You may use that every ideal of $\mathbb Z[i]$ consists of the multiples of one number. Show that $p$ is a sum of two squares of integers.
+++ hint
Take a generator $\pi$ of the ideal of $p$ and $a + i$. Which numbers can its norm be?
+++
Let $(p, a + i) = (\pi)$. Then $\pi$ divides $p$, so $N(\pi)$ divides $p^2$.

If $N(\pi) = 1$, then $\pi$ is a unit and $1$ is in the ideal, so $1 = pu + (a + i)v$ with Gaussian integers $u, v$. Multiply by $a - i$. Then $a - i = p(a - i)u + (a^2 + 1)v$ is divisible by $p$. But the coefficient of $i$ is $-1$, a contradiction.

If $N(\pi) = p^2$, then $p = \pi\rho$ with $N(\rho) = 1$. So $\rho$ is a unit, and $p$ divides everything that $\pi$ divides, also $a + i$. This is false, because the coefficient of $i$ is $1$.

So $N(\pi) = p$. For $\pi = x + yi$ this says $x^2 + y^2 = p$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Whether a prime number stays prime can be seen in the finite ring that one gets modulo it. Look for a product that is $0$ without a factor $0$.
- To admit $i$ modulo $p$ gives something new only if $-1$ has no square root there. If it has two, one gets two copies of the remainders.
- To find a square root of $-1$, take a power of a number that is not a square.
- *Not prime* gives a product. To get a factor from it, look for one generator.
:::

## Problems

::problem x.ring.gauss.cyclic-units
