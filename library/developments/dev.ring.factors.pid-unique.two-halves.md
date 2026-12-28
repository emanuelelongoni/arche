---
id: dev.ring.factors.pid-unique.two-halves
title: Why does one generator for every ideal make factorisation unique?
status: draft
commission: the reading "why-principal-ideal-domains-factorial" of the inquiry "unique-factorisation" in docs/proposals/levels/designs/unique-factorisation.yaml (issue 1597)
mathematics: dev.ring.factors.pid-unique.two-halves/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Among the polynomials in $\cos t$ and $\sin t$ with real coefficients, [$\sin 2t$ has three factorisations][^three]:

$$\begin{aligned} \sin 2t = {}&2 \sin t \cos t \\ = {}&(\cos t + \sin t - 1) \\ &\cdot (\cos t + \sin t + 1) \\ = {}&(1 + \cos t - \sin t) \\ &\cdot (1 - \cos t + \sin t) . \end{aligned}$$

[^three]: [What is a prime, and what is only irreducible?](/read/dev.ring.circle.degree.three-ways) None of the six factors can be split with real coefficients. We call these functions the *real functions on the circle*. The *degree* of such a function is the largest $k$ for which $\cos kt$ or $\sin kt$ is needed to write it as a sum. In products degrees add up, and functions of degree $0$ are units.

Now allow complex coefficients and put $u = e^{it} = \cos t + i\sin t$. Suddenly all six factors can be split:

$$\begin{aligned} \sin t &= \tfrac1{2i}\,u^{-1}(u - 1)(u + 1) , \\ \cos t &= \tfrac12\,u^{-1}(u - i)(u + i) , \\ \cos t + \sin t - 1 &= \tfrac{1 - i}2\,u^{-1}(u - 1)(u - i) , \end{aligned}$$

and so on. The three factorisations go on, and they end in the same four factors $u - 1$, $u + 1$, $u - i$ and $u + i$. The rest are units: $u \cdot u^{-1} = 1$, and constants other than $0$ have inverses.

:::write guess line
What does a ring need, so that all factorisations of an element end in the same factors? One line.
:::

## Two things are needed

We work in an *integral domain*: a commutative ring with $1 \ne 0$ in which a product is $0$ only if a factor is. An element that is neither $0$ nor a unit is [*irreducible*, if it cannot be split into two nonunits, and *prime*][^words], if it divides a product only when it divides one of the factors. When does every element that is neither $0$ nor a unit have one factorisation into irreducible ones, up to order and units? There are two halves:

[^words]: Every prime is irreducible: if $p = ab$ is prime, it divides a factor, say $a = pc$. Then $p = pcb$, so $cb = 1$, and $b$ is a unit. The converse need not hold: $\sin t$ is irreducible among the real functions, and it divides $(\cos t + \sin t - 1)(\cos t + \sin t + 1)$, but neither factor.

- *Existence.* Every element that is neither $0$ nor a unit is a product of irreducible ones, where one factor is allowed. This holds if splitting, and splitting the factors again, always stops.
- *Uniqueness.* If two lists of irreducible factors have the same product, they are the same list, up to order and units.

The real functions have the first half, since the degrees of the factors become smaller. They do not have the second.

:::pause
Is there a ring in which the first half fails? Try "polynomials" with real coefficients in which the exponents may be any rational numbers $\ge 0$, for example $X^{1/2} + 3X^{5/3}$. Begin to split $X$.
+++
$X = X^{1/2} \cdot X^{1/2}$, and $X^{1/2} = X^{1/4} \cdot X^{1/4}$, and so on. Exponents add up in products, so no $X^q$ with $q > 0$ is a unit. And each can be split again. This never stops. Whichever way one splits $X$, both factors have only one term. For in a product the greatest exponents of the two factors add up, and so do the least ones. In $X$ the greatest exponent is also the least, so this is so in each factor, and the factor is a constant times some $X^q$. So $X$ is not a product of irreducible elements at all.
:::

:::atom ring.content.unique | Unique factorisation
An integral domain has **unique factorisation** if every element that is neither $0$ nor a unit is a product of irreducible elements, and any two such products for the same element have equally many factors, which can be ordered so that corresponding factors differ only by a unit.
:::

Is there one property from which both halves follow?

## One generator

For whole numbers there is. Take an [ideal][^ideal] $I \ne 0$ of $\mathbb{Z}$, for example all numbers $20x + 28y$ with integers $x$ and $y$. Let $g$ be the smallest positive number in it. Divide any element of $I$ by $g$. The remainder lies in $I$ and is smaller than $g$, so it is $0$. So $I$ consists of the multiples of $g$. In the example $g = 4$. The ideal that contains only $0$ is $(0)$.

[^ideal]: A subset that contains $0$, sums of its elements, and all multiples of its elements. The ideal $(a)$ consists of the multiples of $a$. Recall that $a$ divides $b$ exactly if $(b)$ lies in $(a)$.

:::atom ring.ideals.pid | One generator for every ideal
An integral domain is a **principal ideal domain** if every ideal has the form $(a)$, that is, if every ideal consists of all multiples of one element.
:::

:::pause
Let $I \ne 0$ be an ideal in the ring of polynomials with complex coefficients. Find a generator. *Hint:* what takes the place of the smallest positive number?
+++
Take a polynomial $g \ne 0$ in $I$ of least degree. Divide any $f$ in $I$ by $g$ with remainder: $f = qg + r$, where $r$ is $0$ or has smaller degree than $g$. As $r = f - qg$ lies in $I$, it is $0$. So $f$ is a multiple of $g$.
:::

The *complex functions on the circle* are the finite sums $\sum c_ku^k$ with complex $c_k$, where $k$ may be negative. Let $J$ be an ideal of this ring. Every element of $J$, multiplied by a power of $u$, becomes a polynomial in $u$ that lies in $J$ too. These polynomials form an ideal in the ring of polynomials in $u$. So they are the multiples of one of them, say of $g$. As $u$ is a unit, all elements of $J$ are multiples of $g$. So this is a principal ideal domain.

:::pause
And the real functions? Look at the ideal of all functions that vanish at the point $t = 0$. It contains $\sin t$ and $1 - \cos t$. Why has it no generator? *Hint:* $\sin t$ and $1 - \cos t$ have degree $1$.
+++
Suppose that this ideal consists of all multiples of $g$. Then $g$ lies in it, so $g$ vanishes at $t = 0$. And $g$ divides $\sin t$, so its degree is $0$ or $1$. If it is $0$, then $g$ is a constant other than $0$, and does not vanish. If it is $1$, then $\sin t$ and $1 - \cos t$ are constants times $g$. But then they have the same zeros, and $\sin t$ vanishes at $\pi$, while $1 - \cos t$ is $2$ there.
:::

::drills halves

## Splitting stops

Let us derive the first half. Suppose that one can go on splitting an element $a_0 \ne 0$: $a_0$ is split, one of its factors $a_1$ is split, one of the factors of $a_1$ is $a_2$, and so on for ever, and no factor is a unit. Each $a_{n + 1}$ divides $a_n$, say $a_n = a_{n + 1}c$, where $c$ is no unit. So [the two do not differ only by a unit][^proper]. In the language of ideals [this is a staircase][^stairs]

$$(a_0) \subset (a_1) \subset (a_2) \subset \cdots$$

in which each step is really larger.

[^proper]: If $a_{n + 1} = a_ne$, then $a_n = a_nec$. In an integral domain we may cancel $a_n \ne 0$, so $ec = 1$, and $c$ would be a unit. [When are two factorisations the same?](/read/dev.ring.factors.associates.forgetting-units)

[^stairs]: ![stairs]
  From $60$ to $12$, to $4$ and to $2$. Dividing goes down with the numbers and up with the ideals.

:::pause
Put all steps together: let $U$ be the union of all these ideals. It is an ideal, because two elements of $U$ always lie together in one $(a_n)$. In a principal ideal domain it has a generator $d$. Where on the staircase is $d$?
+++
$d$ lies in $U$, so it lies in some $(a_N)$. Then all multiples of $d$ lie in $(a_N)$, so $U$ is contained in $(a_N)$. So all later steps are equal to $(a_N)$. The staircase has only finitely many steps.
:::

:::atom ring.factors.pid-chain | The staircase ends
Let $I_0 \subseteq I_1 \subseteq I_2 \subseteq \cdots$ be ideals of a principal ideal domain. Then there is an $N$ such that $I_m = I_N$ for all $m \ge N$.
:::

So every element $a$ that is neither $0$ nor a unit is a product of irreducible elements. For suppose not. Then $a$ can be split into two nonunits, and at least one of them is again no product of irreducible elements. Go on with this one. We would get a staircase without end, in which each step is really larger. This contradicts the statement.

## With one generator, what cannot be split is prime

For the second half let $p$ be irreducible, and let $p$ divide $ab$ but not $a$. We want to see that $p$ divides $b$. Look at the ideal of all elements $px + ay$, with $x$ and $y$ in the ring. It has a generator $d$.

:::pause
$d$ divides $p$ and $a$. What can $d$ be? Does $1$ have the form $px + ay$?
+++
As $p$ is irreducible and $d$ divides it, $d$ is a unit or $p$ times a unit. In the second case $p$ would divide $a$. So $d$ is a unit, and the ideal is the whole ring. It contains $1$, so $1 = px + ay$ for some $x$ and $y$.
:::

Multiply by $b$: we get $b = pbx + aby$. Now $p$ divides both terms on the right. So $p$ divides $b$.

:::atom ring.factors.pid-prime | Irreducible is the same as prime
In a principal ideal domain an element is irreducible if and only if it is prime.
:::

And primes make two lists equal. Let $p_1p_2 \cdots p_n = q_1q_2 \cdots q_m$, all factors irreducible. As $p_1$ is prime, it divides some $q_j$. As $q_j$ cannot be split, $q_j$ is $p_1$ times a unit. Cancel $p_1$ on both sides. A unit remains on the right, but it does not disturb. Go on with $p_2$. When the $p$'s are used up, the product on the left is $1$, so no $q$ can be left. And the $q$'s cannot run out earlier, since a prime does not divide a unit.

:::atom ring.factors.matching | Primes make it unique
Let $R$ be an integral domain in which every irreducible element is prime. If an element of $R$ that is neither $0$ nor a unit is a product of irreducible elements, then it is so in only one way, up to order and units.
:::

:::atom ring.factors.pid-unique | One generator is enough
Every principal ideal domain has unique factorisation.
:::

:::recall guess
Compare with your guess. What do the complex functions have?
:::

This is the theorem behind [the one factorisation of whole numbers](/read/dev.nt.division.exponents.one-factorisation). There one uses that $px + ay = 1$ can be solved, and here this comes from the generator.

::drills generator

::live ring-factors/own-combination

## Which are the primes on the circle?

We quote that [every complex polynomial of positive degree has a zero][^fund]. A zero $a$ can be split off as a factor $u - a$. So every complex function on the circle other than $0$ is a constant times a power of $u$ times factors $u - a$ with $a \ne 0$. Constants other than $0$ and powers of $u$ are units. And $u - a$ is prime. Read the sums $\sum c_ku^k$ as expressions into which every complex number $u \ne 0$ may be put. If a product is $0$ at $u = a$, then one of its factors is, and $u - a$ divides this factor.

[^fund]: This is the [fundamental theorem of algebra](/atom/ana.complex.fundamental-algebra).

:::atom ring.localisation.pid | Sums of positive and negative powers
Let $K$ be a field. The ring of all sums $\sum_{k = -n}^n c_kX^k$ with $c_k \in K$ is a principal ideal domain. If $K = \mathbb{C}$, then up to units its prime elements are the $X - a$ with $a \ne 0$.
:::

So a complex function on the circle other than $0$ is known, up to units, by a list of points $a \ne 0$ of the plane. That every ideal has one generator holds over every field, with the same proof. The list of points needs that every complex polynomial of positive degree has a zero.

::live ring-circle/own-four show=pieces

:::write whole-proof proof | Irreducible elements are prime, from memory
Let $R$ be a principal ideal domain, and let $p$ be an irreducible element of $R$. Prove that $p$ is prime.
+++ hint
Let $p$ divide $ab$ and not $a$. Which is the smallest ideal that contains both $p$ and $a$?
+++
An irreducible element is neither $0$ nor a unit. Let $p$ divide $ab$, and suppose that $p$ does not divide $a$. We show that $p$ divides $b$.

The elements $px + ay$ with $x, y \in R$ form an ideal. By assumption it consists of the multiples of some $d$. It contains $p$ and $a$, so $p = dc$ and $a = de$ for some $c$ and $e$. As $p$ is irreducible, $c$ or $d$ is a unit. If $c$ were a unit, then $a = pc^{-1}e$ would be a multiple of $p$. So $d$ is a unit. Hence $1 = d \cdot d^{-1}$ lies in the ideal, and $1 = px + ay$ for some $x$ and $y$.

Then $b = pbx + (ab)y$. As $p$ divides $ab$, it divides both terms, and so it divides $b$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If splitting always stops and elements that cannot be split are prime, then factorisation is unique.
- If every ideal has one generator, a staircase of ideals ends at the step where the generator of the union appears.
- If every ideal has one generator, then an irreducible $p$ that does not divide $a$ gives $1 = px + ay$. Multiply by $b$.
- The real functions on the circle have the first half and not the second. The functions that vanish at $t = 0$ are an ideal without a single generator.
:::

## Problems

:::write minimal-polynomial proof | One polynomial for all equations
Let $M$ be a real $n \times n$ matrix with $n \ge 1$. For a polynomial $f = c_0 + c_1X + \cdots + c_kX^k$ with real coefficients let $f(M) = c_0 + c_1M + \cdots + c_kM^k$, where $c_0$ stands for $c_0$ times the identity matrix.

(a) Show that there is a polynomial $m \ne 0$ such that $f(M) = 0$ exactly for the multiples $f$ of $m$.

(b) Find all possible $m$, up to constant factors, for matrices of any size with $M^2 = M$.

(c) Let $m = gh$, where $g$ and $h$ have positive degree. Show that $g(M)$ and $h(M)$ are not $0$, although their product is.
+++ hint
For (a) you need to know that some $f \ne 0$ has $f(M) = 0$. Can the matrices $1, M, M^2, \dots$ all be linearly independent?
+++
(a) The polynomials $f$ with $f(M) = 0$ form an ideal, since $(f + g)(M) = f(M) + g(M)$ and $(gf)(M) = g(M)f(M)$. The ring of real polynomials is a principal ideal domain, by division with remainder as above. So the ideal consists of the multiples of one $m$. It is not $0$: the $n \times n$ matrices form a vector space of dimension $n^2$, so the $n^2 + 1$ matrices $1, M, \dots, M^{n^2}$ are linearly dependent, and this gives an $f \ne 0$ with $f(M) = 0$.

(b) If $M^2 = M$, then $X^2 - X$ is a multiple of $m$. So up to constants $m$ is one of the divisors $1$, $X$, $X - 1$, $X(X - 1)$. The first would say that the identity matrix is $0$, which is impossible. The second says $M = 0$, and the third says that $M$ is the identity matrix. The last one belongs to all other $M$ with $M^2 = M$, such as the projection of the plane to a line.

(c) $g$ has a smaller degree than $m$ and is not $0$, so it is not a multiple of $m$, and $g(M) \ne 0$. The same holds for $h$. But $g(M)h(M) = m(M) = 0$.
:::

::problem x.ring.factors.splitting
