---
id: dev.grp.homs.cyclic-unit-groups.which-moduli
title: For which $n$ are the units modulo $n$ cyclic?
status: draft
commission: units-general in docs/proposals/levels/designs/cyclic.yaml
purpose: >-
  For a reader who knows that the units modulo a prime are cyclic: how the units modulo n split into factors, what
  happens at powers of a prime, and which moduli have a primitive root.
raised: 2026-12-28
mathematics-changed: no
assumes:
  - {atom: grp.foundations.primitive-root-mod-p, capability: apply}
  - {atom: grp.foundations.commuting-coprime-orders, capability: apply}
  - {atom: grp.foundations.totient, capability: apply}
  - {atom: grp.products.crt, capability: apply}
  - {atom: grp.foundations.order-divides-group-order, capability: apply}
  - {atom: grp.foundations.subgroups-of-cyclic, capability: apply}
  - {atom: grp.products.order-in-product, capability: apply}
mathematics: dev.grp.homs.cyclic-unit-groups.which-moduli/mathematics.yaml
---

Modulo $9$ the powers of $2$ are [$2, 4, 8, 7, 5, 1$][^nine]. These are all six units. Modulo $8$ the square of every unit is $1$. Modulo $15$ there are eight units, and the fourth power of each of them is $1$.

[^nine]: ![nine]
  The powers of $2$ modulo $9$. The dark ones are $1$ modulo $3$: every second one, for $2$ has order two modulo $3$.

So $9$ behaves like a prime, though it is not one, and $8$ and $15$ do not. What decides?

:::write guess short | A guess
Which of the numbers $10$, $12$, $14$, $16$ and $25$ do you expect to behave like $9$, so that one unit has all units as its powers? Try the first two, and give a reason for the others if you can.
:::

## Splitting the units

All moduli on this page, and their factors, are positive whole numbers. A residue modulo $15$ is known when one knows it modulo $3$ and modulo $5$. This is the Chinese remainder theorem. And a residue is [a unit modulo $15$][^fifteen] exactly when it is a unit modulo $3$ and modulo $5$.

[^fifteen]: ![fifteen]
  The residues modulo $15$, sorted by their remainders modulo $5$ (to the right) and modulo $3$ (upwards). The units stand in the frame.

:::atom grp.homs.units-mod-n-decomposition | The units split
Let $n = m_1m_2\cdots m_r$, where no two of the factors have a common divisor except $1$. Send the unit $u$ modulo $n$ to its residues modulo $m_1, \ldots, m_r$. This is an isomorphism

$$(\mathbb{Z}/n)^\times \cong (\mathbb{Z}/m_1)^\times \times \cdots \times (\mathbb{Z}/m_r)^\times .$$
:::

:::atom grp.homs.units-mod-n-decomposition.proof-injective-then-count | Why it is an isomorphism
Reduction respects products, so the map is a homomorphism. If $u$ and $v$ have the same residue modulo every $m_i$, then every $m_i$ divides $u - v$. As no two of the $m_i$ have a common divisor except $1$, their product $n$ divides $u - v$. So the map on all residues is injective. There are $n$ residues, and $m_1 \cdots m_r = n$ possible rows of residues. So every row occurs.

A number has a common prime divisor with $n$ exactly when it has one with some $m_i$. So the units are the residues that are units in every place.
:::

:::atom grp.foundations.totient-multiplicative | How to compute $\varphi(n)$
If $m$ and $n$ have no common divisor except $1$, then $\varphi(mn) = \varphi(m)\varphi(n)$. For a prime $p$ and $e \ge 1$ we have $\varphi(p^e) = p^{e-1}(p - 1)$.
:::

The second statement is a direct count: of the $p^e$ residues modulo $p^e$, the $p^{e-1}$ multiples of $p$ are not units.

:::pause
How many units are there modulo $360 = 8 \cdot 9 \cdot 5$?
+++
$\varphi(360) = \varphi(8)\varphi(9)\varphi(5) = 4 \cdot 6 \cdot 4 = 96$.
:::

::drills split

Now we see what goes wrong modulo $15$. The units form a product of a cyclic group with two elements and a cyclic group with four. A product of two finite cyclic groups is cyclic only if their orders have no common divisor except $1$. Here both orders are even.

:::pause
Let $n$ be divisible by two different odd primes, or by $4$ and an odd prime. Show that the units modulo $n$ are not cyclic.
+++
Then $n$ is a product of two factors $q$ and $m$ without a common divisor except $1$, both larger than $2$: take for $q$ the full power of an odd prime. Then $m$ is still divisible by the other odd prime, or by $4$. For every $m > 2$ the number $\varphi(m)$ is even, because $-1$ is a unit of order two, and the order of an element divides the order of the group. So both factors of $(\mathbb{Z}/q)^\times \times (\mathbb{Z}/m)^\times$ have an element $-1$ of order two. In the product $(-1, 1)$ and $(1, -1)$ generate two different subgroups with two elements. In a cyclic group there is at most one.
:::

What is left are the numbers $p^e$ and $2p^e$ for odd primes $p$, and the powers of $2$. The factor $2$ in $2p^e$ does no harm, for modulo $2$ there is only one unit. So we look at the powers of a prime.

## Close to $1$

Let $p$ be an odd prime. The group of units modulo $p^e$ has $(p - 1)\,p^{e-1}$ elements. Modulo $p$ we know that there is a generator. The new part is the factor $p^{e-1}$. It comes from the units that are $1$ modulo $p$. There are $p^{e-1}$ of them, namely $1 + pt$ with $0 \le t < p^{e-1}$, and one of them is $1 + p$. What is its order?

Take $p = 3$. We have $4^3 = 64 = 1 + 63 = 1 + 9 \cdot 7$, and $4^9 = 1 + 27 \cdot 9709$. Each time we take the cube, [one more factor $3$][^digits] appears, and only one.

[^digits]: ![digits]
  $4$, $4^3$, $4^9$ and $4^{27}$ written with powers of $3$ instead of powers of $10$. At most the last five digits are shown. Before the last digit $1$ there is one more $0$ each time.

:::atom grp.homs.powers-near-one | One more factor each time
Let $p$ be a prime, and let $x = 1 + p^ju$ with $j \ge 1$, where $u$ is an integer that is not divisible by $p$. If $p = 2$, let $j \ge 2$. Then

$$x^p = 1 + p^{j+1}u'$$

with some integer $u'$ that is not divisible by $p$. So for every $k \ge 0$ the number $x^{p^k} - 1$ is divisible by $p^{j+k}$, but not by $p^{j+k+1}$.
:::

:::atom grp.homs.powers-near-one.proof-binomial-induction | Look at the second term
By the binomial theorem

$$(1 + p^ju)^p = 1 + p \cdot p^ju + \binom{p}{2}p^{2j}u^2 + \cdots + p^{pj}u^p .$$

For $p = 2$ the third term is already the last one, so there are only three. The second term is $p^{j+1}u$. All later terms are divisible by $p^{j+2}$. For the terms between the second and the last one, the binomial coefficient is divisible by $p$, and so the term is divisible by $p^{2j+1}$, and $2j + 1 \ge j + 2$. The last term is divisible by $p^{pj}$. If $p$ is odd, then $pj \ge 3j \ge j + 2$. If $p = 2$ and $j \ge 2$, then $2j \ge j + 2$.

So $u' = u + p \cdot (\ldots)$, and this is not divisible by $p$. Repeat this $k$ times.
:::

:::atom grp.homs.order-of-one-plus-p | The order of $1 + p$
For an odd prime $p$ and $e \ge 1$, the unit $1 + p$ has order $p^{e-1}$ modulo $p^e$. For $e \ge 2$, the unit $5 = 1 + 4$ has order $2^{e-2}$ modulo $2^e$.
:::

For $1 + p$ we have $j = 1$. Let $e \ge 2$; for $e = 1$ there is nothing to show. The power with the exponent $p^{e-1}$ is $1$ modulo $p^e$, and the one with the exponent $p^{e-2}$ is not. So the order divides $p^{e-1}$, but not $p^{e-2}$. For $5$ we have $p = 2$ and $j = 2$, and the argument is the same from $e = 3$ on. For $e = 2$ we have $5 = 1$.

::drills close-to-one

::live grp-homs/own-digits

## Powers of an odd prime

A unit $g$ modulo $n$ is called a *primitive root* modulo $n$ if every unit modulo $n$ is a power of $g$.

Now we have an element of order $p^{e-1}$. If we find one of order $p - 1$, we are done: the numbers $p - 1$ and $p^{e-1}$ have no common divisor except $1$, and in an abelian group the product of two elements with such orders has the product of the orders as its order.

Let $g$ be an integer that is a primitive root modulo $p$. It has order $p - 1$ modulo $p$. Modulo $p^e$ its order may be larger, and it depends on which integer we take: $2$ and $8$ are the same modulo $3$, but not modulo $9$. We can correct the order.

:::pause
Let the integer $g$ be a primitive root modulo $p$, and let $h = g^{p^{e-1}}$. Show that $h$ has order $p - 1$ modulo $p^e$.
+++
We have $h^{p-1} = g^{(p-1)p^{e-1}}$. The exponent is the number of all units modulo $p^e$, so this is $1$. So the order of $h$ divides $p - 1$.

Modulo $p$ we have $g^p = g$, since $g^{p-1} = 1$. So $h = g$ modulo $p$. If $h^k = 1$ modulo $p^e$, then $g^k = 1$ modulo $p$, and $p - 1$ divides $k$. So the order of $h$ is $p - 1$.
:::

:::atom grp.homs.units-mod-odd-prime-power | A primitive root for each power
Let $p$ be an odd prime and $e \ge 1$. The units modulo $p^e$ form a cyclic group with $(p - 1)\,p^{e-1}$ elements. If $h$ is a unit of order $p - 1$ modulo $p^e$, then $h(1 + p)$ is a generator.
:::

Try it with $9$. The number $2$ is a primitive root modulo $3$. So $h = 2^3 = 8$, and $8 \cdot 4 = 32 = 5$ modulo $9$. And indeed the powers of $5$ are $5, 7, 8, 4, 2, 1$.

:::pause no
Is every primitive root modulo $p$ also a primitive root modulo $p^2$? Look at $8$ modulo $3$ and modulo $9$.
+++
Modulo $3$ we have $8 = 2$, a primitive root. But modulo $9$ we have $8 = -1$, and its order is two.
:::

::drills lift

## Powers of two

Modulo $2$ there is one unit, and modulo $4$ there are two, $1$ and $3$. Modulo $8$ the group is no longer cyclic. For $e \ge 3$ we know that $5$ has order $2^{e-2}$ modulo $2^e$. This is half the number of units.

:::pause
Let $e \ge 3$. Show that no power of $5$ is $-1$ modulo $2^e$. Look modulo $4$.
+++
Modulo $4$ we have $5 = 1$, so every power of $5$ is $1$ modulo $4$. But $-1$ is $3$ modulo $4$.
:::

So the units $5^i$ and $-5^i$ with $0 \le i < 2^{e-2}$ are all different, for $5^i = -5^j$ would make a power of $5$ equal to $-1$. Together there are $2^{e-1}$ of them, and this is [all the units][^sixteen].

[^sixteen]: ![sixteen]
  The units modulo $16$. Each step to the right multiplies by $5$, from the last number one comes back to the first, and the step between the two rows is the multiplication by $-1$.

:::atom grp.homs.units-mod-power-of-two | Two generators
Let $e \ge 3$. Every unit modulo $2^e$ is $5^i$ or $-5^i$ with $0 \le i < 2^{e-2}$, and in only one way. The group of units is the direct product of $\langle -1 \rangle$, with $2$ elements, and $\langle 5 \rangle$, with $2^{e-2}$ elements. It is not cyclic.
:::

The two subgroups have only $1$ in common, and their products are all units. Both have even order, so each contains an element of order two, and in a cyclic group there is at most one.

The reason why $2$ is different can be seen above, where one more factor $p$ appeared each time. For $p = 2$ we had to assume that $j \ge 2$. The second problem below is about $3 = 1 + 2$, where $j = 1$.

## The answer

:::atom grp.homs.cyclic-unit-groups | Which moduli have a primitive root
The units modulo $n$ form a cyclic group exactly when $n$ is $1$, $2$, $4$, $p^e$ or $2p^e$, with an odd prime $p$ and $e \ge 1$.
:::

:::atom grp.homs.cyclic-unit-groups.proof-coprime-cyclic-factors | Collect the pieces
For the numbers in the list, the group is trivial, or it has two elements, or it is the group of units modulo $p^e$, which we know to be cyclic. For $2p^e$ this is because the units modulo $2$ are trivial.

Let $n$ be any other number. If $n$ is a power of $2$, it is at least $8$, and the group is not cyclic. Otherwise $n$ is divisible by two different odd primes, or by $4$ and an odd prime. Then the group of units splits into two factors of even order, and it has at least two different subgroups with two elements.
:::

:::recall guess
Of the numbers $10$, $12$, $14$, $16$ and $25$, three [are in the list][^list]: $10 = 2 \cdot 5$, $14 = 2 \cdot 7$ and $25 = 5^2$.
:::

[^list]: ![list]
  The numbers from $1$ to $40$. Dark: there is a unit such that every unit is one of its powers.

If [the group is not cyclic][^elsewhere], one can still ask for the largest order of a unit. In a product, the order of an element is the least common multiple of the orders of its entries. In a cyclic factor every order divides the largest one. So if the factors are cyclic, take a generator in each.

[^elsewhere]: The equation $x^2 = 1$ alone decides. The units modulo $n$ are cyclic exactly when it has no solutions modulo $n$ except $1$ and $-1$. And each further solution [splits $n$ into two smaller factors](/read/dev.ring.cancel.square-roots.more-than-two).

:::pause
What is the largest order of a unit modulo $35$?
+++
The factors are cyclic with $4$ and $6$ elements, so the largest order is $\operatorname{lcm}(4, 6) = 12$. There are $24$ units.
:::

::drills answer

::live grp-homs/own-modulus

## What to take with you

- To understand something modulo $n$, split $n$ into powers of primes. First ask what happens at each of them, then what the parts do together.
- To find the order of $1 + p^ju$ modulo $p^e$, follow exactly how many factors $p$ appear when one takes powers. That something is divisible by $p^k$ is only half of what one needs; one must also know that it is not divisible by $p^{k+1}$.
- In an abelian group, build an element of large order from elements whose orders have no common divisor except $1$.
- If a finite group has two different subgroups of the same size, for instance with two elements, it is not cyclic.

:::write whole-proof proof | Two parts of the theorem
(a) Let $n = qm$, where $q$ and $m$ are both larger than $2$ and have no common divisor except $1$. Prove that the units modulo $n$ do not form a cyclic group.

(b) Let $p$ be an odd prime and $e \ge 1$. Prove that the units modulo $p^e$ form a cyclic group. You may use that there is an integer $g$ that is a primitive root modulo $p$, that $1 + p$ has order $p^{e-1}$ modulo $p^e$, and that there are $(p - 1)\,p^{e-1}$ units modulo $p^e$.
+++ hint
In (a) find a unit $u$ that is $1$ modulo $q$ and $-1$ modulo $m$. What is its square?
+++ hint
In (b) find a power of $g$ whose order is $p - 1$ modulo $p^e$.
+++
(a) By the Chinese remainder theorem there is a residue $u$ modulo $n$ that is $1$ modulo $q$ and $-1$ modulo $m$, and a residue $v$ that is $-1$ modulo $q$ and $1$ modulo $m$. Then $u^2 = v^2 = 1$ modulo $q$ and modulo $m$, so modulo $n$. As $q$ and $m$ are larger than $2$, $-1$ and $1$ are different modulo each of them. So $u$ and $v$ are not $1$, and $u \neq v$. They generate two different subgroups with two elements. A finite cyclic group has at most one.

(b) Let $h = g^{p^{e-1}}$. Then $h^{p-1} = g^{(p-1)p^{e-1}} = 1$ modulo $p^e$, for the exponent is the number of all units. Modulo $p$ we have $g^p = g$, so $h = g$ modulo $p$. If $h^k = 1$ modulo $p^e$, then $g^k = 1$ modulo $p$, so $p - 1$ divides $k$. So $h$ has order $p - 1$. The numbers $p - 1$ and $p^{e-1}$ have no common divisor except $1$, and the units commute. So $h(1 + p)$ has order $(p - 1)\,p^{e-1}$. This is the number of all units, so $h(1 + p)$ generates them.
:::

## Problems

Here $C_m$ is a cyclic group with $m$ elements.

::problem x.grp.homs.aut-of-cyclic.07

::problem x.grp.homs.aut-of-cyclic.10

::problem x.grp.foundations.cyclic-by-counting.20
