---
id: dev.ring.factoring.degree-patterns.two-witnesses
title: What do the remainders of a polynomial say about its factors?
status: draft
commission: the reading "what-reduction-modulo-prime-prove" of the inquiry "polynomials" in docs/proposals/levels/designs/polynomials.yaml (issue 1597)
mathematics: dev.ring.factoring.degree-patterns.two-witnesses/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Look at the polynomial $f = X^4 + X^3 + X + 2$, and keep only the [remainders of the coefficients][^mod].

$$\begin{aligned} \text{modulo } 2: \quad f &= X\,(X^3 + X^2 + 1) \\ \text{modulo } 3: \quad f &= (X^2 + 1)(X^2 + X + 2) \end{aligned}$$

It can be split both times, and the four factors cannot be split further. And yet these two lines together prove that it cannot be split over the rational numbers.

[^mod]: For a prime number $p$ the remainders $0, 1, \dots, p - 1$ form a field $\mathbb{F}_p$: one can divide by all except $0$. Replacing coefficients by their remainders respects sums and products of polynomials.

:::write guess line
How can two factorisations prove that there is no factorisation? Answer in one line.
:::

## What remains of a factor

Let $f$ now be any polynomial of positive degree with integer coefficients. Suppose that it is a product $gh$ of two polynomials of positive degree with rational coefficients. Then [we may take $g$ and $h$ with integer coefficients][^frac]. Now take remainders modulo $p$. The equation $f = gh$ remains true. So a factor of $f$ leaves a factor modulo $p$.

[^frac]: This is Gauss's lemma. One moves a rational number from one factor to the other. [Can fractions help to factor an integer polynomial?](/read/dev.ring.content.descend.hidden-six)

:::pause
What can happen to the degree of a factor? Try $(2X + 1)(X + 1)$ modulo $2$ and modulo $3$. When are you sure that all degrees remain?
+++
Modulo $2$ the first factor becomes $1$, and the product becomes $X + 1$. A factor has disappeared. Modulo $3$ both factors keep their degree.

The leading coefficient of $f$ is the product of those of $g$ and $h$. If $p$ does not divide it, $p$ divides neither of the two, and both degrees remain.
:::

So let $p$ be a prime number that does not divide the leading coefficient of $f$. *If $f$ has a factor of degree $d$ over the rational numbers, it has one of degree $d$ modulo $p$.*

The factor modulo $p$ need not be *irreducible*, that is, it may be a product of two polynomials of positive degree. But over a field [a polynomial other than $0$ is a product of irreducible ones in only one way][^unique], up to order and constants. So each factor modulo $p$ is, up to a constant, a product of some of the irreducible factors. Its degree is the sum of some of their degrees.

[^unique]: [Why does one generator for every ideal make factorisation unique?](/read/dev.ring.factors.pid-unique.two-halves)

:::pause
Use this for the polynomial $f$ from the beginning. Which degrees can a factor have, judging modulo $2$? Count constants and $f$ itself as factors. Which, judging modulo $3$? You may use that the four factors at the beginning are irreducible.
+++
Modulo $2$ the irreducible factors have the degrees $1$ and $3$. Sums of some of them are $0, 1, 3, 4$. Modulo $3$ the degrees are $2$ and $2$, and the sums are $0, 2, 4$. A rational factor must satisfy both. So it has degree $0$ or $4$, and $f$ is irreducible over the rational numbers.
:::

[^rows]: ![rows]
  A row for each of the primes $2$ and $3$. Filled are the degrees that a factor may have, judging by this prime. Only a column that is filled in every row can belong to a rational factor.

One prime says "not $2$", and the other says "neither $1$ nor $3$". [Together they leave only $0$ and $4$][^rows].

::live ring-factoring/own-degrees show=few

:::atom ring.factoring.degree-patterns | What several primes say together
Let $f$ have integer coefficients and degree $n \ge 1$. For a prime number $p$ that does not divide the leading coefficient of $f$, let $S_p$ be the set of all sums of some of the degrees of the irreducible factors of $f$ modulo $p$, each taken as often as it occurs. The empty sum $0$ is allowed.

If $g$ is a polynomial with rational coefficients that divides $f$, then $\deg g$ lies in $S_p$ for every such $p$. If some of the sets $S_p$ have only $0$ and $n$ in common, then $f$ is irreducible over the rational numbers.
:::

:::recall guess
Compare with your guess.
:::

Often a single prime is enough. If $p$ does not divide the leading coefficient and $f$ is irreducible modulo $p$, then $S_p$ contains only $0$ and $n$. For our $f$ this happens modulo $11$, as a calculation shows. But for some polynomials no single prime does it, and two do. [$X^4 + 8X + 12$ is one of them][^a4]. Modulo $5$ its irreducible factors have the degrees $1$ and $3$, and modulo $17$ the degrees $2$ and $2$.

::proofs two-primes-or-one

[^a4]: That no prime does it alone follows from a theorem on the symmetries of its roots, which we do not prove here.

::drills patterns

## Does this always work?

So a new hope arises: if a polynomial is irreducible, then perhaps the degrees modulo enough primes will always prove it.

Take $X^4 + 1$. [It is irreducible over the rational numbers][^pairs]. What do the primes $2$, $3$, $5$ and $7$ say?

[^pairs]: [Which roots belong together?](/read/dev.ring.factoring.quartic.which-pairs) The proof is there, and also the factors modulo $3$, $5$ and $7$. They need a square root of $-2$, of $-1$ and of $2$.

$$\begin{aligned} 2: \ &(X^2 + 1)(X^2 + 1) \\ 3: \ &(X^2 + X - 1)(X^2 - X - 1) \\ 5: \ &(X^2 - 2)(X^2 + 2) \\ 7: \ &(X^2 - 3X + 1)(X^2 + 3X + 1) \end{aligned}$$

Each time there are two factors of degree $2$. Will this go on for ever? Then the column $2$ would stay filled in every row, and comparing degrees would never be enough, however many primes we take.

Here is a reason that treats all odd primes at once. Let $p$ be an odd prime number, and let $g$ be an irreducible factor of $X^4 + 1$ modulo $p$. We want to see that $g$ has degree $1$ or $2$.

[Make a root of $g$][^adjoin]: let $E$ be the ring of the polynomials over $\mathbb{F}_p$, where $g$ counts as $0$. As $g$ is irreducible, $E$ is a field. If $d$ is the degree of $g$, each element of $E$ is given by exactly one polynomial of degree less than $d$, so $E$ has $p^d$ elements. Let $x$ be the element that belongs to the letter $X$. As $g$ divides $X^4 + 1$, we have $x^4 = -1$, and so $x^8 = 1$.

[^adjoin]: [How does one adjoin a root?](/read/dev.ring.quotient.kill.adjoin-root)

:::pause
Show that $m^2 - 1$ is divisible by $8$ for every odd integer $m$. What follows for $x^{p^2}$?
+++
$m^2 - 1 = (m - 1)(m + 1)$ is a product of two consecutive even numbers. One of them is divisible by $4$. So the product is divisible by $8$. Hence $x^{p^2 - 1} = 1$ and $x^{p^2} = x$.
:::

So $x$ satisfies the equation $a^{p^2} = a$. Which other elements of $E$ satisfy it? With $a$ and $b$ also $ab$ does. And also $a + b$, because in characteristic $p$ [the $p$-th power of a sum is the sum of the $p$-th powers](/read/dev.ring.cancel.power-additive.a-lost-mark), and one can use this twice. The elements of $\mathbb{F}_p$ satisfy it, since [$a^p = a$ for them][^fermat].

[^fermat]: This is Fermat's little theorem. It follows from the same rule for sums: $1^p = 1$, and $(a + 1)^p = a^p + 1$, so one can go from $a$ to $a + 1$.

:::pause
Every element of $E$ is made from $x$ and elements of $\mathbb{F}_p$ by adding and multiplying. What does this say about the number of elements of $E$?
+++
So all $p^d$ elements of $E$ satisfy $a^{p^2} = a$. They are zeros of the polynomial $Y^{p^2} - Y$, and over a field this has at most $p^2$ zeros. So $p^d \le p^2$, and $d \le 2$.
:::

So all irreducible factors of $X^4 + 1$ modulo $p$ have degree $1$ or $2$. The degrees have the sum $4$, so we can always group the factors to two products of degree $2$.

:::atom ring.reduction.everywhere-split | It splits modulo every prime
The polynomial $X^4 + 1$ is irreducible in $\mathbb{Z}[X]$, the ring of polynomials with integer coefficients. But modulo every prime number it is a product of two polynomials of degree $2$. For every odd prime number $p$ at least one of $-1$, $2$, $-2$ is a square modulo $p$.
:::

The last sentence follows, because [$X^4 + 1$ is a product of two factors of degree $2$ over a field][^split] only if one of these three elements is a square there. We have learnt something about squares by looking at factors.

[^split]: This was the result of comparing coefficients on [the page "Which roots belong together?"](/read/dev.ring.factoring.quartic.which-pairs).

So a prime can prove that a polynomial has no factor of a certain degree. *But factors modulo primes do not prove that there is a rational factor of smaller positive degree.* And there are irreducible polynomials for which comparing degrees is not enough, even with all primes together.

::live ring-factoring/own-degrees show=many

::drills limits

:::write whole-proof proof | Two primes, from memory
Let $f$ be a polynomial of degree $4$ with integer coefficients and leading coefficient $1$. Modulo a prime number $p$ it is a product of irreducible polynomials of the degrees $1$ and $3$. Modulo another prime number $q$ it is a product of two irreducible polynomials of degree $2$. Prove that $f$ is not a product of two polynomials of positive degree with rational coefficients. You may use that, if there were such a product, there would be one with integer coefficients, and that factorisation over $\mathbb{F}_p$ and $\mathbb{F}_q$ is unique.
+++ hint
What are the possible degrees of the two factors? Which prime excludes which?
+++
Suppose that $f = gh$ with integer coefficients, where both degrees are positive. The product of the leading coefficients of $g$ and $h$ is $1$, so both are $\pm1$. So modulo each prime number both keep their degree. The degrees have the sum $4$. So they are $1$ and $3$ in some order, or $2$ and $2$.

Modulo $q$ each of $g$ and $h$ is, up to a constant, a product of some of the two irreducible factors of $f$ of degree $2$. So its degree is $0$, $2$ or $4$. This excludes $1$ and $3$.

Modulo $p$ each of them is, up to a constant, a product of some of the irreducible factors of the degrees $1$ and $3$. So its degree is $0$, $1$, $3$ or $4$. This excludes $2$ and $2$.

So there is no such factorisation.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For every rational factor there is one of the same degree with integer coefficients. If a prime number does not divide the leading coefficient, that one leaves a factor of the same degree modulo this prime.
- Each such prime gives a list of the degrees that it allows. Sometimes these are all degrees. A degree is possible only if it is in every one of these lists.
- Factors modulo primes do not prove that there is a rational factor of smaller positive degree. $X^4 + 1$ is irreducible over the rational numbers and is a product of two factors of degree $2$ modulo every prime number.
- For odd $p$ the number $p^2 - 1$ is divisible by $8$. This is why every irreducible factor of $X^4 + 1$ modulo $p$ has degree $1$ or $2$.
:::

## Problems

:::write primes-of-fourth-powers proof | Which primes divide $n^4 + 1$?
(a) The numbers $n^4 + 1$ for $n = 1, 2, 3, 4, 5, 6$ are $2$, $17$, $82$, $257$, $626$ and $1297$. Factor them. Which odd prime numbers appear, and what do they leave on division by $8$?

(b) Prove that every odd prime number that divides some $n^4 + 1$ leaves the remainder $1$ on division by $8$.

(c) Let $p$ be an odd prime number that does not leave the remainder $1$ on division by $8$. What are the degrees of the irreducible factors of $X^4 + 1$ modulo $p$?
+++ hint
In (b) look at the powers of $n$ modulo $p$. When do they come back to $1$ for the first time? You may use that $n^{p - 1}$ leaves the remainder $1$ if $p$ does not divide $n$.
+++
(a) $82 = 2 \cdot 41$ and $626 = 2 \cdot 313$. The other numbers are prime. The odd primes are $17$, $41$, $257$, $313$ and $1297$, and each leaves the remainder $1$.

(b) Let $p$ be odd and divide $n^4 + 1$. Modulo $p$ we have $n^4 = -1 \ne 1$ and $n^8 = 1$. Let $k \ge 1$ be the smallest exponent with $n^k = 1$ modulo $p$. Then $n^m = 1$ holds exactly if $k$ divides $m$, as one sees by dividing $m$ by $k$ with remainder. So $k$ divides $8$ and does not divide $4$. Hence $k = 8$. As $n^4 = -1$ modulo $p$, $p$ does not divide $n$, and so $n^{p - 1} = 1$. So $8$ divides $p - 1$.

(c) A factor of degree $1$ would give a zero $n$ of $X^4 + 1$ modulo $p$, so $p$ would divide $n^4 + 1$. By (b) this is impossible. As we saw on this page, the degrees are $1$ or $2$. So there are two irreducible factors, both of degree $2$.
:::

::problem x.ring.factoring.twelve
