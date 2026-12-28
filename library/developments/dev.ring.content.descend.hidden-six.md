---
id: dev.ring.content.descend.hidden-six
title: Can fractions help to factor an integer polynomial?
status: draft
commission: the reading "what-content-polynomial-carry" of the inquiry "polynomials" in docs/proposals/levels/designs/polynomials.yaml (issue 1597)
mathematics: dev.ring.content.descend.hidden-six/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Choose a polynomial $h$ with rational coefficients such that

$$h \cdot \bigl(\tfrac12X + \tfrac13\bigr)$$

has whole coefficients. Whole numbers may be negative here. Take any $h$ you like, of degree $5$ if you want. Fractions are allowed.

I know something about your $h$. Its coefficients are whole numbers, and all of them are divisible by $6$.

How can one know that?

:::write guess line
And what do you expect: is there a polynomial with whole coefficients that is a product of two polynomials of smaller degree with fractions as coefficients, but not with whole numbers? One line.
:::

## Try a small one

:::pause
Let $h = aX + b$ with rational $a$ and $b$. Which numbers have to be whole? Show that $a$ and $b$ are divisible by $6$.
+++
The product is $\tfrac a2X^2 + \bigl(\tfrac a3 + \tfrac b2\bigr)X + \tfrac b3$. So $a = 2m$ and $b = 3n$ with whole numbers $m$ and $n$. And $\tfrac a3 + \tfrac b2 = \tfrac{2m}3 + \tfrac{3n}2 = \tfrac{4m + 9n}6$ is whole. So $6$ divides $4m + 9n$. Then $3$ divides $4m$, hence $m$, and $2$ divides $9n$, hence $n$. So $a = 2m$ and $b = 3n$ are divisible by $6$.
:::

In degree $5$ this becomes a long calculation. Let us look for the reason.

First take the fractions out of the given factor: $\tfrac12X + \tfrac13 = \tfrac16(3X + 2)$. The claim is about $\tfrac16h$: if $\tfrac16h \cdot (3X + 2)$ has whole coefficients, then $\tfrac16h$ has whole coefficients. The numbers $3$ and $2$ have no common prime factor. It must be this that matters.

## What all coefficients have in common

The *content* of a polynomial with whole coefficients that is not $0$ is the greatest whole number that divides all its coefficients. The content of $20X^2 - 30X + 50$ is $10$.

:::atom ring.content.primitive | Primitive polynomials
Let $R$ be an [integral domain][^domain]. A polynomial with coefficients in $R$ is **primitive** if only units of $R$ divide all its coefficients. A polynomial over $\mathbb{Z}$ is primitive exactly if it is not $0$ and has the content $1$.
:::

[^domain]: A commutative ring with $1 \ne 0$ in which a product is $0$ only if a factor is. A *unit* is an element with an inverse in the ring.

The content can be taken out, and what remains is primitive: $20X^2 - 30X + 50 = 10(2X^2 - 3X + 5)$. With fractions one can do the same.

:::pause
Write $\tfrac12X^2 - \tfrac34X + \tfrac56$ as a rational number times a primitive polynomial with whole coefficients. The number should be positive.
+++
With the common denominator $12$ it is $\tfrac1{12}(6X^2 - 9X + 10)$. The numbers $6$, $9$ and $10$ have no common prime factor. So $6X^2 - 9X + 10$ is primitive.
:::

Every polynomial other than $0$ with rational coefficients is a rational number times a primitive one: take a common denominator, and then take out the content.

::drills content

## Clearing denominators

Let $f$ have whole coefficients, and let $f = gh$ with rational coefficients. An obvious plan is to multiply $g$ and $h$ each by a common denominator of its coefficients. Let $N$ be the product of the two numbers. We get $Nf = g_1h_1$, where $g_1$ and $h_1$ have whole coefficients. Then we want to get rid of $N$ again. Let $p$ be a prime factor of $N$. It divides all coefficients of the product $g_1h_1$.

If $p$ divides all coefficients of one of the two factors, we can divide this factor by $p$. We go on like this until $N$ is used up. But perhaps $p$ divides only some coefficients of $g_1$, and only some of $h_1$, and still all coefficients of the product?

:::pause
Try to find two such polynomials for $p = 2$. *Hint:* look at the coefficients on the clock with two hours, that is, keep only whether they are even or odd.
+++
There are none. If $g_1$ and $h_1$ both have an odd coefficient, look at the highest power with an odd coefficient in each: $X^k$ in $g_1$ and $X^l$ in $h_1$. The coefficient of the product at $X^{k + l}$ is a sum. One term of it is the product of two odd numbers. In every other term one factor belongs to a power higher than $X^k$ in $g_1$ or higher than $X^l$ in $h_1$, so it is even. So this coefficient is odd.
:::

The same works for every prime $p$, and one can say it without a sum. Replace all coefficients by their [remainders modulo $p$][^mod]. This respects sums and products. Modulo a prime a product of remainders is $0$ only if a factor is. The same is then true for polynomials with such coefficients, because the leading coefficients are multiplied. So if $g_1h_1$ becomes $0$ modulo $p$, then $g_1$ or $h_1$ does. So the plan succeeds.

::proofs term-or-remainders

In particular, if a whole number other than $\pm1$ divides all coefficients of a product, so does one of its prime factors $p$, and then $p$ divides all coefficients of one factor.

::live ring-content/own-table

[^mod]: The numbers $0, 1, \dots, p - 1$ are added and multiplied like hours on a clock with $p$ hours. [Which maps leave a quotient, and which ideals does it have?](/read/dev.ring.quotient.kill.maps-out)

:::atom ring.content.gauss | Gauss's lemma
The product of two primitive polynomials with whole coefficients is primitive.
:::

More is true: if the product has whole coefficients and one factor is primitive, then the other factor has whole coefficients too.

:::pause
Let $g$ be primitive, let $h$ have rational coefficients, and let $f = gh$ have whole coefficients. Show that $h$ has whole coefficients. *Hint:* write $h = \tfrac mn h_0$ with $h_0$ primitive and $\tfrac mn$ reduced.
+++
If $h = 0$, there is nothing to show. Otherwise let $h = \tfrac mn h_0$, where $m$ and $n \ge 1$ are whole numbers without a common prime factor and $h_0$ is primitive. Then $nf = m \cdot gh_0$. By Gauss's lemma $gh_0$ is primitive. Suppose that a prime $p$ divides $n$. Then $p$ divides all coefficients of $m \cdot gh_0$. As $p$ does not divide $m$, it divides all coefficients of $gh_0$, which is impossible. So $n = 1$, and $h = mh_0$ has whole coefficients.
:::

:::atom ring.content.descend | Fractions do not hide behind a primitive factor
Let $f$ and $g$ be polynomials with whole coefficients, and let $g$ be primitive. If $f = gh$ for a polynomial $h$ with rational coefficients, then $h$ has whole coefficients.
:::

This explains the opening. $3X + 2$ is primitive. If $\tfrac16h \cdot (3X + 2)$ has whole coefficients, then so has $\tfrac16h$. So all coefficients of $h$ are whole multiples of $6$.

::live ring-content/own-hidden

## What this says about factors

Let $f \ne 0$ have whole coefficients and let $f = gh$ with rational coefficients. Write $g = cg_0$ with a rational number $c$ and $g_0$ primitive. Then $f = g_0 \cdot (ch)$, and $ch$ has whole coefficients. We only had to move a number from one factor to the other.

Conversely, suppose that a primitive polynomial is a product of two nonunits with whole coefficients. A constant factor would divide all coefficients, so it would be $\pm1$, and this is a unit. So both factors have positive degree.

:::atom ring.content.transfer | Whole numbers and fractions agree
A primitive polynomial of positive degree with whole coefficients can be split into two nonunits among the polynomials with whole coefficients if and only if it can be split into two polynomials of positive degree with rational coefficients.
:::

*Primitive* is needed here. $2X + 4 = 2(X + 2)$ is split among the polynomials with whole coefficients, since $2$ has no inverse there. With rational coefficients $2$ is a unit, and nothing is split.

:::recall guess
So the answer to the question at the beginning is no. Compare with your guess.
:::

So, to find out whether $X^4 + 1$ splits over the rational numbers, one needs to look only for factors with whole coefficients. [Drawing the roots](/read/dev.ring.factoring.quartic.which-pairs) settles this as well.

:::pause
Let $f = X^n + c_{n - 1}X^{n - 1} + \cdots + c_0$ with whole coefficients. Show that every rational root of $f$ is a whole number and divides $c_0$.
+++
Let $\tfrac ab$ be a root, reduced and with $b \ge 1$. Then $X - \tfrac ab$ divides $f$, and so does $bX - a$, which is primitive. So $f = (bX - a)h$, where $h$ has whole coefficients. The leading coefficient of $f$ is $1$, and it is $b$ times the leading coefficient of $h$. So $b = 1$. Comparing the constant coefficients, $c_0 = -a \cdot h(0)$. So $a$ divides $c_0$.
:::

::drills transfer

## Where it fails

Which properties of the whole numbers did we use? Every whole number other than $0$, $1$ and $-1$ has a prime factor. And a prime number that divides a product divides a factor. In other rings the second can fail for elements that [cannot be split][^irr] into two nonunits. Take the numbers $a + bw$ with integers $a$ and $b$, where $w = i\sqrt5$, so that $w^2 = -5$. There

[^irr]: An element that is neither $0$ nor a unit is called *irreducible* if it cannot be split into two nonunits, and *prime* if it divides a product only if it divides a factor. [What is a prime, and what is only irreducible?](/read/dev.ring.circle.degree.three-ways)

$$\begin{aligned} &(2X + 1 + w)(2X + 1 - w) \\ &\quad = (2X + 1)^2 + 5 \\ &\quad = 2(2X^2 + 2X + 3) . \end{aligned}$$

:::pause
Show that $2X + 1 + w$ is primitive. *Hint:* is there an element $x$ other than $\pm1$ and $\pm2$ that divides $2$? For $x = a + bw$ use $N(x) = a^2 + 5b^2$, which respects products.
+++
If $x$ divides $2$, then $N(x)$ divides $N(2) = 4$. The value $2$ does not occur. If $N(x) = 1$, then $x = \pm1$, and if $N(x) = 4$, then $x = \pm2$. But $2$ does not divide $1 + w$, since $\tfrac12 + \tfrac12w$ is not one of our numbers. So only $\pm1$ divide both $2$ and $1 + w$.
:::

In the same way $2X + 1 - w$ is primitive. But their product is divisible by $2$. [Gauss's lemma fails here][^elsewhere]. And $2X^2 + 2X + 3$ is a product of two factors of degree $1$ if one admits fractions, for example $\tfrac12(2X + 1 + w)$ and $2X + 1 - w$. Without fractions [it cannot be split][^no].

[^elsewhere]: Only $1$ and $-1$ divide both $2$ and $1 + w$, and yet not every number is a combination of the two. For one can calculate modulo $2$ and put $1$ for $w$, since $1^2 = -5$ modulo $2$. Then $2$ and $1 + w$ become $0$, and $1$ does not. What the two have in common is not a number but [an ideal](/read/dev.nt.whole.splitting.no-number-to-divide). The coefficients of the two factors generate $(2, 1 + w)$ and $(2, 1 - w)$. The product of these ideals is $(2)$, and the coefficients of the product generate just this.

[^no]: A constant that divides $2$ and $3$ divides $1$. In a product $(aX + b)(cX + d)$ we would have $ac = 2$. Only $\pm1$ and $\pm2$ divide $2$, as we shall see. So $a$ or $c$ is $\pm1$, and $-\tfrac ba$ or $-\tfrac dc$ would be a root among our numbers. But the roots are $\tfrac12(-1 \pm w)$.

This is no accident. Whenever an irreducible element $q$ divides a product $ab$, but neither $a$ nor $b$, look at

$$\begin{aligned} &(qX + a)(qX + b) \\ &\quad = q^2X^2 + q(a + b)X + ab . \end{aligned}$$

Both factors are primitive, since only units divide both $q$ and $a$, or both $q$ and $b$: a divisor of $q$ is a unit or $q$ times a unit, and $q$ divides neither $a$ nor $b$. But $q$ divides the whole product. So Gauss's lemma holds only where such a $q$ does not exist.

And if each irreducible element is prime, then [two factorisations of the same element into irreducible elements agree](/read/dev.ring.factors.pid-unique.two-halves), up to order and units. For unique factorisation one also needs that every element, other than $0$ and the units, has such a factorisation. Conversely, with unique factorisation every element that is not $0$ or a unit has a prime factor, and the proof of Gauss's lemma works.

:::atom ring.factoring.gauss-converse | Gauss's lemma and unique factorisation
Let $D$ be an integral domain in which every element that is neither $0$ nor a unit is a product of irreducible elements. Then the product of two primitive polynomials with coefficients in $D$ is always primitive if and only if $D$ has unique factorisation.
:::

::drills failure

:::write whole-proof proof | Gauss's lemma, from memory
Let $g$ and $h$ be polynomials with whole coefficients. Suppose that no prime number divides all coefficients of $g$, and that none divides all coefficients of $h$. Prove that no prime number divides all coefficients of $gh$.
+++ hint
Fix a prime $p$. Look at the highest power of $X$ in $g$, and in $h$, whose coefficient $p$ does not divide.
+++
Let $p$ be a prime, $g = \sum a_iX^i$ and $h = \sum b_jX^j$. By assumption there is a largest $k$ such that $p$ does not divide $a_k$, and a largest $l$ such that $p$ does not divide $b_l$.

The coefficient of $gh$ at $X^{k + l}$ is the sum of all $a_ib_j$ with $i + j = k + l$. If $(i, j) \ne (k, l)$, then $i > k$ or $j > l$, so $p$ divides $a_i$ or $b_j$, and hence $a_ib_j$. The term $a_kb_l$ remains. As $p$ is a prime and divides neither $a_k$ nor $b_l$, it does not divide their product. So $p$ does not divide the coefficient at $X^{k + l}$.

This holds for each prime $p$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A polynomial with rational coefficients, not $0$, is a rational number times a primitive polynomial with whole coefficients.
- Gauss's lemma: products of primitive polynomials with whole coefficients are primitive. Modulo a prime, a product is $0$ only if a factor is.
- If a polynomial with whole coefficients can be split into two factors of positive degree with rational coefficients, then one can move a suitable number from one to the other, and both get whole coefficients.
- Gauss's lemma needs that every irreducible element is prime. Where an irreducible element is not prime, the lemma fails.
:::

## Problems

:::write integer-matrices proof | Matrices with whole entries
Let $M$ be an $n \times n$ matrix with whole entries.

(a) Show that every rational eigenvalue of $M$ is a whole number.

(b) Among the polynomials $f \ne 0$ with rational coefficients and leading coefficient $1$ for which $f(M) = 0$, let $m$ be one of least degree. Show that $m$ has whole coefficients. You may use that $\chi(M) = 0$ for the characteristic polynomial $\chi$, the determinant of $X$ times the identity matrix minus $M$.

(c) Let $M^k$ be the identity matrix for some $k \ge 1$, and let $n = 2$. The number $\lambda + \mu$ is whole, where $\lambda$ and $\mu$ are the complex eigenvalues of $M$. What values can it have?
+++ hint
For (b) show first that $m$ divides the characteristic polynomial.
+++
(a) The eigenvalues are the roots of $\chi$. This polynomial has whole coefficients, because one gets it from the entries by adding, subtracting and multiplying, and its leading coefficient is $1$. So its rational roots are whole numbers.

(b) Divide: $\chi = qm + r$, where $r = 0$ or $r$ has smaller degree than $m$. Then $r(M) = \chi(M) - q(M)m(M) = 0$. If $r$ were not $0$, dividing it by its leading coefficient would give a polynomial of smaller degree than $m$ of the same kind. So $r = 0$ and $\chi = qm$. Write $m = cm_0$ with $m_0$ primitive and $c > 0$ rational. Then $\chi = m_0 \cdot (cq)$, and $cq$ has whole coefficients. The leading coefficients of $m_0$ and $cq$ are whole numbers with the product $1$. So the leading coefficient of $m_0$ is $\pm1$. It is also $\tfrac1c > 0$, so $c = 1$ and $m = m_0$.

(c) If $Mv = \lambda v$ with $v \ne 0$, then $v = M^kv = \lambda^kv$, so $\lvert\lambda\rvert = 1$. In the same way $\lvert\mu\rvert = 1$. The sum $\lambda + \mu$ is the sum of the two entries of $M$ on the diagonal, so it is whole, and its absolute value is at most $2$. So it is one of $-2, -1, 0, 1, 2$. All occur: for $-2$ and $2$ take minus the identity matrix and the identity matrix, and for $s = -1, 0, 1$ the matrix with the rows $(0, -1)$ and $(1, s)$. Its eigenvalues are the roots of $X^2 - sX + 1$, and $M^2 = sM - 1$ with the identity matrix $1$. For $s = 0$ this gives $M^4 = 1$. For $s = \pm1$ it gives $M^3 = -s \cdot 1$ and $M^6 = 1$.
:::

::problem x.ring.content.product
