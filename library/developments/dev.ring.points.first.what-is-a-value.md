---
id: dev.ring.points.first.what-is-a-value
title: What is the value of a ring element at a point?
status: draft
commission: the reading "what-is-a-value" of the inquiry "ideal-points" in docs/proposals/levels/designs/ideal-points.yaml (issue 1293)
mathematics: dev.ring.points.first.what-is-a-value/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Let the number $60$ be a function. For now, the places at which it has a value are the prime numbers, and its value at $p$ is its remainder on division by $p$:

| at the prime | $2$ | $3$ | $5$ | $7$ | $11$ | $13$ | $17$ |
|---|---|---|---|---|---|---|---|
| $60$ has the value | $0$ | $0$ | $0$ | $4$ | $5$ | $8$ | $9$ |

It is a strange function, since [its values lie in a different ring at each place][^columns]. But one can work with it. It is zero at $2$, $3$ and $5$ and at no other prime. Take $60 = 6 \cdot 10$ at the prime $7$. The factors have the values $6$ and $3$, and $6 \cdot 3 = 18$ leaves the remainder $4$. The value of a product is the product of the values, if one calculates with remainders, and for sums it is the same.

[^columns]: ![sixty]
  Above each prime $p$ stand the $p$ possible values, with $0$ at the bottom. The dark ones are the values of $60$. Each column stands for a ring of its own, in which one calculates with remainders on division by $p$. The picture stops at $13$. The line on the right is a sketch of one more place, which will be explained below.

:::write guess line
Guess. Somebody has an integer in mind. For infinitely many primes they tell you the prime and the value there. Is there only one integer with these values? And what do you know if you are told only, for every prime, whether the integer is zero there?
:::

If two integers $a$ and $b$ have the same value at $p$, then $p$ divides $a - b$. If this happens at infinitely many primes, then $a - b = 0$, because an integer other than $0$ has only finitely many divisors. So the values at infinitely many primes determine the integer. For polynomials over a field it was the same: [if two of them agree at infinitely many elements, they are equal](/read/dev.ring.free.values.do-values-decide).

::live ring-points/number

The zeros alone tell less, even if one is told about every prime. One learns which primes divide the integer, but in general not how often, and not the sign: $30$, $60$ and $-60$ are zero at the same primes. If there is no zero, the integer is $1$ or $-1$. Only $0$ is zero at infinitely many primes.

Is this only a way of speaking? Or is a number a function in the same sense as a polynomial?

## Places where one reads off values

Let us look at what we used. At $p$ there is a map from $\mathbb{Z}$ to [the ring $\mathbb{Z}/p$][^fields], which is a field, and it respects sums, products and $1$. For a polynomial $f$ with real coefficients and a real number $c$, the map $f \mapsto f(c)$ is of the same kind, with the field $\mathbb{R}$. So we say:

*To read values of the elements of a commutative ring $R$ is to have a ring homomorphism $\varphi : R \to K$ to a field $K$. The value of $a$ is $\varphi(a)$.* We call such a homomorphism a *place*.

[^fields]: A *field* is a commutative ring with $1 \ne 0$ in which every element other than $0$ has an inverse. That $\mathbb{Z}/p$ is one was [shown before](/read/dev.mod.first.cyclic.one-element). In a field $xy = 0$ only if $x = 0$ or $y = 0$, for if $x \ne 0$, one can multiply by its inverse. *Ring* means a ring with $1$, and a homomorphism sends $1$ to $1$.

Here are some examples. In the lines with $\mathbb{R}[X]$ each real number goes to itself. In the fourth line a place has [two parts][^surface], a prime $p$ and the value of $X$.

| The ring | read by sending | to the field | the value of | is |
|---|---|---|---|---|
| $\mathbb{Z}$ | $n$ to its remainder | $\mathbb{Z}/7$ | $60$ | $4$ |
| $\mathbb{R}[X]$ | $X$ to $2$ | $\mathbb{R}$ | $X^2 + 1$ | $5$ |
| $\mathbb{R}[X]$ | $X$ to $i$ | $\mathbb{C}$ | $X^2 + 1$ | $0$ |
| $\mathbb{Z}[X]$ | $X$ to $2$, and then taking remainders | $\mathbb{Z}/5$ | $X^2 + 1$ | $0$ |
| $\mathbb{Z}$ | $n$ to itself | $\mathbb{Q}$ | $60$ | $60$ |

[^surface]: ![surface]
  Above each prime $p$ stand the possible values of $X$ in $\mathbb{Z}/p$, with $0$ at the bottom. Dark: those at which $X^2 + 1$ is zero. Maps to larger fields give further places, for example with values of $X$ that do not lie in $\mathbb{Z}/p$. They are not drawn.

:::pause
Let $P$ be the set of all elements of $R$ with the value $0$. It is an ideal: with two elements it contains their difference, and if $\varphi(a) = 0$, then $\varphi(ra) = \varphi(r)\varphi(a) = 0$ for every $r$ in $R$. What more can you say about it, because $K$ is a field?
+++
The value of $1$ is $1$, and $1 \ne 0$ in a field. So $1$ is not in $P$, and $P$ is not all of $R$.

If $ab$ is in $P$, then $\varphi(a)\varphi(b) = 0$ in $K$. So one factor is $0$, and $a$ or $b$ is in $P$. *Where a product is zero, one of the factors is zero.*
:::

An ideal $P$ of a commutative ring $R$ with $P \ne R$ is called [*prime*](/atom/ring.spec.prime) if, for all $a$ and $b$ in $R$, whenever $ab$ lies in $P$, so does $a$ or $b$.

Which ideals of $\mathbb{Z}$ are prime? Each ideal consists of [the multiples of one number](/read/dev.mod.first.cyclic.one-element) $n \ge 0$, and we write $(n)$ for it. The ideal $(1)$ is all of $\mathbb{Z}$. The ideal $(6)$ is not prime, as it contains $2 \cdot 3$ but neither factor. In the same way, if $n = uv$ with $1 < u, v < n$, then $(n)$ contains $uv$ but neither $u$ nor $v$. If $p$ is prime, then $(p)$ is prime, since it is the kernel of the map to the field $\mathbb{Z}/p$. And there is one more, which is easily forgotten: the ideal $(0) = \lbrace 0 \rbrace$. It consists of the elements that are zero at the last place of the table.

::drills zeros

## The field that belongs to a point

Can we go back? Suppose that somebody gives us only a prime ideal $P$ and claims that there is a place at which the elements of $P$ are zero, and no others. Is there a field in which to read the values?

Elements that differ by an element of $P$ must have the same value at such a place, and others must not. So the values correspond to the elements of [the quotient $R/P$][^quotient], and we begin with this ring.

[^quotient]: Its elements are the cosets $a + P$. Two of them are equal if and only if the difference of $a$ and $b$ lies in $P$, and one calculates by $(a + P) + (b + P) = (a + b) + P$ and $(a + P)(b + P) = ab + P$. [The results do not depend on the elements that one has chosen in the cosets](/atom/ring.quotient.ring), because $P$ is an ideal. The coset of $a$ is $0$ if and only if $a$ is in $P$.

:::pause
In $R/P$ let the product of two cosets be $0$. What follows, if $P$ is prime?
+++
$(a + P)(b + P) = 0$ means that $ab$ is in $P$. As $P$ is prime, $a$ or $b$ is in $P$, and so one of the cosets is $0$. And $R/P$ has $1 \ne 0$, because $1$ is not in $P$: an ideal that contains $1$ contains every $a = a \cdot 1$.
:::

A commutative ring with $1 \ne 0$ in which $xy = 0$ only if $x = 0$ or $y = 0$ is called an [*integral domain*](/atom/ring.forced.domain), or simply a domain. The calculation can be read in both directions. If $R/P$ is a domain, then $1$ is not in $P$, as $1 \ne 0$ in $R/P$. And if $ab$ is in $P$, then $(a + P)(b + P) = 0$, so one of the cosets is $0$, and $a$ or $b$ is in $P$.

:::atom ring.spec.quotient-domain | The quotient by a prime ideal
Let $I$ be an ideal of a commutative ring $R$. Then $R/I$ is a domain if and only if $I$ is prime.
:::

A domain need not be a field. For $P = \lbrace 0 \rbrace$ in $\mathbb{Z}$ each coset has one element only, and the quotient is $\mathbb{Z}$ up to names. But everybody knows what to do there: we take fractions. This works for every domain.

:::atom ring.fractions.inclusion | Every domain lies in a field
Let $D$ be a domain. The fractions $\frac ab$ with $a, b$ in $D$ and $b \ne 0$, where $\frac ab = \frac cd$ means $ad = bc$, form a [field](/atom/ring.fractions.field) with the usual rules $\frac ab + \frac cd = \frac{ad + bc}{bd}$ and $\frac ab \cdot \frac cd = \frac{ac}{bd}$. It is called the *field of fractions* of $D$.

The map $a \mapsto \frac a1$ from $D$ to this field is an injective ring homomorphism.
:::

Where is it used that $D$ is a domain? In the rules the denominators are multiplied, and [$bd$ must not be $0$][^check]. Also $1 \ne 0$ is needed, for $1$ is to be a denominator.

[^check]: One also has to check that sums and products do not depend on how the fractions are written, and that $\frac ab = \frac cd = \frac ef$ gives $\frac ab = \frac ef$. For the last step let $ad = bc$ and $cf = de$. Then $adf = bcf = bde$, so $d(af - be) = 0$. As $d \ne 0$, in a domain it follows that $af = be$.

So for a prime ideal $P$ we have the maps

$$R \longrightarrow R/P \longrightarrow \text{field of fractions of } R/P .$$

The second is injective, so the elements that go to $0$ are exactly those of $P$. *A prime ideal comes from a place, and it brings its own field with it.* We call a prime ideal a *point* of $R$. The value of $a$ at $P$ is $\frac{a + P}{1}$, the class of $a$, read in that field.

This field fits into every other place with the same zeros. Let $f : R \to K$ be a place with the kernel $P$. Then $\frac{a + P}{b + P} \mapsto \frac{f(a)}{f(b)}$ is a homomorphism from the field of fractions of $R/P$ to $K$, and it sends the value of $a$ at $P$ to $f(a)$. For $f(b) \ne 0$, since $b$ is not in $P$, and if $ad - bc$ is in $P$, then $f(a)f(d) = f(b)f(c)$. It is injective, because a fraction other than $0$ has an inverse, and so its image is not $0$.

Now the line in the first picture can be explained. The point $\lbrace 0 \rbrace$ of $\mathbb{Z}$ has the field $\mathbb{Q}$, and the value of $60$ there is $60$. At this point no information is lost. At $7$ one learns the remainder, and this is less.

## Maximal ideals

At the point $(p)$ for a prime number $p$ there was no need for fractions, because $\mathbb{Z}/p$ is already a field. When does this happen?

An ideal $M \ne R$ is called [*maximal*](/atom/ring.maximal.definition) if there is no ideal between $M$ and $R$ other than these two.

:::pause
Let $M$ be maximal and $a$ not in $M$. All elements $m + ra$ with $m$ in $M$ and $r$ in $R$ form an ideal, since the difference of two of them is $(m - m') + (r - r')a$, and $s(m + ra) = sm + (sr)a$. Which ideal is it, and what follows for the coset of $a$?
+++
It contains $M$, and it contains $a$, which is not in $M$. So it is all of $R$, and it contains $1$. Let $1 = m + ra$. Then $(r + M)(a + M) = 1 + M$. So the coset of $a$ has an inverse. And $1 \ne 0$ in $R/M$, because $M \ne R$. So $R/M$ is a field.
:::

:::atom ring.maximal.field | The quotient by a maximal ideal
Let $I$ be an ideal of a commutative ring $R$. Then $R/I$ is a field if and only if $I$ is maximal.
:::

[For the other direction][^other], let $R/I$ be a field. There $1 \ne 0$, so $I \ne R$. Let $J$ be an ideal that contains $I$ and an element $a$ outside $I$. The coset of $a$ has an inverse, so $ra - 1$ lies in $I$ for some $r$. Then $1 = ra - (ra - 1)$ is in $J$, and $J = R$.

[^other]: Since a field is a domain, [every maximal ideal is prime](/atom/ring.spec.maximal). The converse fails for $\lbrace 0 \rbrace$ in $\mathbb{Z}$, since $(2)$ is larger than $\lbrace 0 \rbrace$ and is not all of $\mathbb{Z}$. In $\mathbb{Z}$ it is the only exception. Every other prime ideal is $(p)$ for a prime number $p$, and $\mathbb{Z}/p$ is a field.

::drills largest

## Different maps, the same point

We began with maps to fields, and we ended with ideals. Do we lose something? The maps $\mathbb{Z} \to \mathbb{Q}$, $\mathbb{Z} \to \mathbb{R}$ and $\mathbb{Z} \to \mathbb{C}$ all have the kernel $\lbrace 0 \rbrace$. The values are the same integers each time. Only the field around them is another one.

Here is a finer case. Read the polynomials with real coefficients [at $i$ and at $-i$][^fold]. These are different maps to the same field $\mathbb{C}$. For $f = X^3 + X + 1$ the values are

$$i^3 + i + 1 = 1 , \qquad (-i)^3 - i + 1 = 1 ,$$

and for $f = X + 2$ they are $2 + i$ and $2 - i$. In general one value is [the conjugate][^conjugate] of the other, for conjugation respects sums and products and leaves the real coefficients in place. So whoever knows the value at $i$ knows the value at $-i$, and one is $0$ exactly when the other is. These are two places, but one point.

[^fold]: ![fold]
  The places $z$ and $\bar z$ give the same ideal of $\mathbb{R}[X]$. If the plane is folded along the real line, they fall on each other.

[^conjugate]: For $z = a + bi$ with real $a$ and $b$, the conjugate is $\bar z = a - bi$.

:::atom ring.points.kernels | Prime ideals are what maps to fields send to zero
Let $R$ be a commutative ring.

An ideal of $R$ is prime if and only if it is the kernel of a ring homomorphism from $R$ to a field. It is maximal if and only if it is the kernel of a *surjective* one.

Let $f : R \to K$ and $g : R \to L$ be surjective homomorphisms to fields. They have the same kernel if and only if $g = \theta f$ for an isomorphism $\theta : K \to L$.
:::

The first sentence is what we have found. For the second, let $M$ be the kernel of a surjective $f : R \to K$. Two elements $a$ and $b$ have the same image exactly when $a - b$ is in $M$. So $a + M \mapsto f(a)$ is well defined and injective. It is surjective, as $f$ is, and it respects sums, products and $1$. So $R/M$ is isomorphic to $K$. It is a field, and $M$ is maximal. Conversely, for a maximal $M$ take $R \to R/M$. (A map that is not surjective may have a maximal kernel too, such as the map of $\mathbb{Z}/2$ into a larger field.)

For the last part, if the kernels are equal, then $f(a) = f(b)$ holds exactly when $g(a) = g(b)$. So $\theta(f(a)) = g(a)$ defines an injective map. It is defined on all of $K$, because $f$ is surjective, and it reaches all of $L$, because $g$ is. It respects sums, products and $1$, because $f$ and $g$ do. Conversely, an isomorphism $\theta$ sends only $0$ to $0$, so $f$ and $\theta f$ have the same kernel. *The kernel knows which elements have equal values.* It need not know which element of the field such a value is: the values of $X$ at $i$ and at $-i$ are different, and the kernel does not say which of the two we have read.

::drills same-point

::live ring-points/two-places

## Why not only the maximal ideals?

At a maximal ideal $M$ no fractions are needed, since $R/M$ is already a field. Why do we not call only these ideals points?

Let $h : R \to S$ be a homomorphism of commutative rings. If we can read values in $S$, then we can read them in $R$: to find the value of $a$, take the value of $h(a)$. So every point of $S$ gives a point of $R$. *The ring goes one way, and the points go the other.* If the point of $S$ is the prime ideal $Q$, the elements of $R$ with the value $0$ are those with $h(a)$ in $Q$. They form a prime ideal $P$, because they are the kernel of a map to a field. The field that belongs to $P$ may be smaller than the one that belongs to $Q$. As we have seen, it fits into it, and then the value of $a$ at $P$ becomes the value of $h(a)$ at $Q$.

:::pause
Take $\mathbb{Z} \to \mathbb{Q}$. The field $\mathbb{Q}$ has a single point, the ideal $\lbrace 0 \rbrace$, and it is maximal. For an ideal that contains some $u \ne 0$ contains $u^{-1}u = 1$, and so everything. Which point of $\mathbb{Z}$ does it give?
+++
The ideal $\lbrace 0 \rbrace$ of $\mathbb{Z}$, which is not maximal. So [with maximal ideals alone](/atom/ring.points.false-pullback) the elements of $\mathbb{Z}$ that are zero at the point of $\mathbb{Q}$ would not form a point of $\mathbb{Z}$.
:::

An integer is $0$ if all its values are $0$. Is this so in every commutative ring? In $\mathbb{Z}/4$ the element $2$ is not $0$. But $2 \cdot 2 = 0$, and so at every point its value $x$ satisfies $x^2 = 0$. In a field this means $x = 0$. So $2$ is [zero at every point, and not zero][^nil].

[^nil]: In the same way every element $a$ with $a^n = 0$ for some $n \ge 1$ is zero at every point. It is called [*nilpotent*](/atom/ring.spec.nil). Conversely, an element of a commutative ring that is zero at every point is nilpotent. This is a theorem that we do not prove here. So two elements have the same values at all points if and only if their difference is nilpotent. (If $1 = 0$ in the ring, there are no points at all, and the only element is nilpotent.)

:::recall guess
Compare with your guess. An integer is known from its values at infinitely many primes. Is an element of $\mathbb{Z}/12$ known from its values at all points? No. There $6 \ne 0$, but $6 \cdot 6 = 36 = 0$. So $6$ and $0$ have the same value at every point.
:::

::drills unseen

::live ring-points/same-values

:::write whole-proof proof | A prime ideal and a field, from memory
Let $R$ be a commutative ring and $P$ an ideal of $R$. Prove that $P$ is prime if and only if there are a field $K$ and a ring homomorphism $\varphi : R \to K$ such that $P$ consists of the elements $a$ with $\varphi(a) = 0$. You may use that every domain lies in a field.
+++ hint
For one direction, what do you know about products in a field?
+++ hint
For the other, which ring does one get if all elements of $P$ are made $0$?
+++
*A kernel is prime.* Let $P$ consist of the elements $a$ with $\varphi(a) = 0$. As $\varphi(1) = 1 \ne 0$, the element $1$ is not in $P$, so $P \ne R$. If $ab$ is in $P$, then $\varphi(a)\varphi(b) = \varphi(ab) = 0$. In a field one of the factors is $0$, so $a$ or $b$ is in $P$.

*A prime ideal is a kernel.* Let $P$ be prime. In $R/P$ we have $1 \ne 0$, because $P \ne R$ and so $1$ is not in $P$. If $(a + P)(b + P) = 0$, then $ab$ is in $P$, so $a$ or $b$ is in $P$, and one of the cosets is $0$. So $R/P$ is a domain. Let $j : R/P \to K$ be an injective homomorphism to a field, and let $\varphi(a) = j(a + P)$. This is a homomorphism, since $a \mapsto a + P$ and $j$ are. And $\varphi(a) = 0$ holds if and only if $a + P = 0$, because $j$ is injective, and so if and only if $a$ is in $P$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An element of a commutative ring can be read like a function. A place is a homomorphism to a field, and the value is the image. The values need not determine the element.
- A point is a prime ideal. For each point there is a place at which exactly its elements are zero, and the elements that are zero at a given place form a point.
- To test an ideal, look at the quotient: a domain means prime, a field means maximal.
- Values in different fields need not be comparable. But for two places of the same ring one can always compare which elements they send to zero.
- If there is a homomorphism of commutative rings from $R$ to $S$, then it takes points of $S$ to points of $R$. A good notion of point must allow this.
:::

## Problems

:::write one-place proof | An equation, read at one place
If integers satisfy an equation made with sums and products, their values satisfy it at every prime. So one place can be enough to show that there is no solution.

(a) Show that there are no integers $x$ and $y$ with $15x^2 - 7y^2 = 9$.

(b) Show that $x = y = z = 0$ is the only solution of $x^2 + y^2 = 3z^2$ in integers.

(c) The equation in (b) has more solutions in real numbers. Does it have others in rational numbers?
+++ hint
In (a), try the primes at which a term disappears. Only one of them gives a contradiction at once.
+++ hint
In (b), what are the squares in $\mathbb{Z}/3$? If there is a solution other than $0$, divide by common factors first.
+++
(a) Read the equation at $5$. There $15$ is $0$, $-7$ is $3$, and $9$ is $4$. So $3y^2 = 4$ in $\mathbb{Z}/5$. Multiply by $2$: as $2 \cdot 3 = 1$, this gives $y^2 = 8 = 3$. But the squares in $\mathbb{Z}/5$ are $0$, $1$ and $4$. (At the primes $3$ and $7$, where a term disappears too, there is no contradiction. There $0, 0$ and $3, 0$ are solutions.)

(b) Let $x, y, z$ be a solution in which not all three are $0$. Divide them by their greatest common divisor $d$. Both sides of the equation are divided by $d^2$, so we have a solution again, and now no prime divides all three. Read the equation at $3$. There $x^2 + y^2 = 0$. The squares in $\mathbb{Z}/3$ are $0$ and $1$, and $0 + 1$ and $1 + 1$ are not $0$. So $x$ and $y$ are zero at $3$. This place alone says nothing about $z$. But in the integers $9$ now divides $x^2 + y^2 = 3z^2$, so $3$ divides $z^2$, and $z$ is zero at $3$ too. So $3$ divides all three, which is impossible.

(c) In the real numbers $\sqrt3, 0, 1$ is a solution. In the rational numbers there is no other. If $x, y, z$ are rational, multiply them by a common denominator $n \ge 1$. Then $nx, ny, nz$ are integers with $(nx)^2 + (ny)^2 = 3(nz)^2$, so they are $0$ by (b).
:::

The last problem finds all maximal ideals of $\mathbb{R}[X]$. It uses that one can divide polynomials with remainder, and in (d) a theorem about complex numbers.

::problem x.ring.points.real-polynomials
