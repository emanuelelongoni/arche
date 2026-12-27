---
id: dev.grp.products.crt.two-wheels
title: When is a product of cyclic groups cyclic?
status: draft
commission: cyclic in docs/proposals/levels/designs/direct.yaml
purpose: >-
  For a reader who knows cyclic groups and direct products: why the greatest common divisor decides whether a product
  of finite cyclic groups is cyclic, how a cyclic group splits at the primes, and how two congruences are solved.
raised: 2026-12-27
assumes:
  - {atom: grp.products.direct-product, capability: apply}
  - {atom: grp.foundations.subgroups-of-cyclic, capability: apply}
  - {atom: grp.foundations.lattice-of-z, capability: apply}
---

Two wheels, one with three teeth and one with four, turn together, one tooth at each step. One tooth of each wheel is marked, and at the beginning [both marks are on top][^wheels]. After how many steps are both on top again?

[^wheels]: ![wheels]
  The wheel with three teeth above, the one with four below, after $0$, $3$, $4$ and $12$ steps. The marked tooth is dark.

The first mark is on top after every third step, the second after every fourth. So both are on top after [twelve steps][^three], and on the way the pair of wheels has shown all twelve positions that it can have. None is repeated before that. For between two equal positions the number of steps is divisible by $3$ and by $4$.

[^three]: ![three]
  Each place in the grid is a position of the two wheels, the first to the right and the second upwards. The number says after how many steps it is reached.

:::pause
Now take wheels with four and with six teeth. After how many steps are both marks on top again? How many of the $24$ positions have been seen?
+++
After twelve steps, since $12$ is the least positive number that is divisible by $4$ and by $6$. So only twelve positions are seen. The other twelve never occur.
:::

The positions of a wheel with $m$ teeth are the residues modulo $m$. One step adds $1$ to both residues. Write $C_m$ for the group of these residues under addition. So the question is which elements of $C_m \times C_n$ are multiples of $(1, 1)$.

::live grp-cosets/residues show=wheels m=3 n=4 x=0

:::write guess short | A guess
For which numbers $m$ and $n$ of teeth does the pair of wheels show all $mn$ positions? Try $2$ and $3$, $2$ and $4$, $4$ and $9$.
:::

## The order of a pair

In a product the multiples are taken in each entry. So $k(1, 1) = (0, 0)$ says that $m$ divides $k$ and $n$ divides $k$. The least such $k > 0$ is $\operatorname{lcm}(m, n)$. In general $(g, h)^k = (g^k, h^k)$. So a pair $(g, h)$ has the order $\operatorname{lcm}(|g|, |h|)$, if $g$ has the finite order $|g|$ and $h$ the finite order $|h|$.

::drills orders

:::atom grp.products.crt | The Chinese remainder theorem
Let $m, n \ge 1$. The group $C_m \times C_n$ is cyclic exactly when $m$ and $n$ have no common divisor except $1$. In that case

$$x \bmod mn \ \longmapsto\ (x \bmod m,\ x \bmod n)$$

is an isomorphism from the residues modulo $mn$ to the pairs of residues. In other words, for all integers $a$ and $b$ there is an $x$ with $x \equiv a \pmod m$ and $x \equiv b \pmod n$, and it is unique modulo $mn$.
:::

:::aloud
$x \bmod n$ | x modulo n
$x \equiv a \pmod m$ | x is congruent to a modulo m
$\operatorname{lcm}(m, n)$ | the least common multiple of m and n
:::

:::atom grp.products.crt.proof-order-of-one-one | Compare the order of $(1, 1)$ with $mn$
We have $\operatorname{lcm}(m, n) \cdot \gcd(m, n) = mn$. One sees this at each prime: of its two powers in $m$ and $n$ the larger one goes into the least common multiple, the smaller one into the greatest common divisor.

If $\gcd(m, n) = 1$, then $(1, 1)$ has order $mn$. This is the number of all pairs, so $(1, 1)$ generates the group. The map sends $x$ to $x(1, 1)$. It is well defined and a homomorphism, it reaches every pair, and both groups have $mn$ elements. So it is an isomorphism.

If $\gcd(m, n) > 1$, then $l = \operatorname{lcm}(m, n)$ is less than $mn$. For every pair $l(a, b) = (la, lb) = (0, 0)$. So no element has order $mn$, and the group is not cyclic.
:::

:::recall guess
What did you expect?
:::

:::pause
Find an $x$ that leaves the remainder $2$ on division by $3$ and the remainder $1$ on division by $4$. Do it with the picture, and then with two numbers $u$ and $v$ that are $1$ for one wheel and $0$ for the other.
+++
In the grid, the place in column $2$ and row $1$ carries the number $5$. And $5$ leaves the remainders $2$ and $1$.

The number $u = 4$ is $1$ modulo $3$ and $0$ modulo $4$. The number $v = 9$ is $0$ modulo $3$ and $1$ modulo $4$. So $x = 2u + 1v = 17$, and $17 = 5$ modulo $12$.
:::

The second way has the advantage that $u$ and $v$ need to be found only once. Then they solve the task for all remainders $a$ and $b$.

::live grp-cosets/residues show=solve m=3 n=4 x=5

::drills two-remainders

## Several factors

:::atom grp.products.product-of-cyclics-cyclic-iff | Several finite factors
Let $G_1, \ldots, G_r$ be finite groups. Their product is cyclic exactly when all of them are cyclic and no two of the orders have a common divisor except $1$.
:::

This follows by adding one factor after the other. If no two of the orders have a common divisor except $1$, then the order of the third group has none with the product of the first two orders, and so on. Conversely, every factor is isomorphic to a subgroup of the product, and so is the product of any two of them. A subgroup of a cyclic group is cyclic. So if one factor is not cyclic, or if two of the orders have a common divisor larger than $1$, the product is not cyclic. So one must look at every two of the orders.

:::pause no
No number except $1$ divides all of $6$, $10$ and $15$. Is $C_6 \times C_{10} \times C_{15}$ cyclic? What is the largest order of an element?
+++
It is not cyclic, for $6$ and $10$ have the common divisor $2$. Every element is killed by $\operatorname{lcm}(6, 10, 15) = 30$, and $(1, 1, 1)$ has this order. The group has $900$ elements.
:::

::drills several-wheels

## Splitting

Read the theorem from right to left: a cyclic group whose order is $mn$, where $m, n > 1$ have no common divisor except $1$, is a product of two smaller ones. Where are they?

:::atom grp.products.eg-cyclic-coprime-factors | The residues modulo $12$
The multiples of $4$ form the subgroup $\lbrace 0, 4, 8 \rbrace$, and the multiples of $3$ the subgroup $\lbrace 0, 3, 6, 9 \rbrace$. [They meet only in $0$][^parts], and together they give everything: every residue is $4s + 3t$ with exactly one $s$ from $0$ to $2$ and one $t$ from $0$ to $3$. For if two such sums are equal, their parts differ by an element of both subgroups, so by $0$. So the $3 \cdot 4$ sums are all twelve residues.
:::

[^parts]: ![parts]
  The residues modulo $12$. The triangle joins the multiples of $4$, the square the multiples of $3$. Only $0$, which is dark, belongs to both.

For one element this says the following. Let $a$ have order $12$. As $1 = 4 - 3$, we have $a = a^4 \cdot a^{-3}$. The first factor has order $3$, the second has order $4$, and the two commute.

:::atom grp.products.cyclic-coprime-splitting | Splitting an element
Let $a$ have order $d = d_1d_2 \cdots d_r$, where no two of the $d_i$ have a common divisor except $1$. Put $a_i = a^{d/d_i}$. Then $a_i$ has order $d_i$, and every element of $\langle a \rangle$ is in exactly one way a product $x_1x_2 \cdots x_r$ with $x_i$ in $\langle a_i \rangle$. So $\langle a \rangle \cong \langle a_1 \rangle \times \cdots \times \langle a_r \rangle$.
:::

:::atom grp.products.cyclic-coprime-splitting.proof-bezout-map | Write $1$ as a sum
The exponents $e_i = \frac{d}{d_i}$ have no common prime divisor. For if a prime $p$ divides $d$, it divides exactly one of the $d_i$, and then it does not divide $e_i$, the product of the others. So there are integers $k_i$ with $k_1e_1 + \cdots + k_re_r = 1$, and

$$a = a^{k_1e_1 + \cdots + k_re_r} = a_1^{k_1}a_2^{k_2} \cdots a_r^{k_r} .$$

As the powers of $a$ commute, multiplying is a homomorphism from $\langle a_1 \rangle \times \cdots \times \langle a_r \rangle$ to $\langle a \rangle$, and by this equation it reaches $a$ and so everything. The order of $a_i$ is $d_i$. So both groups have $d$ elements, and the homomorphism is an isomorphism.
:::

:::atom grp.products.crt-prime-powers | One part for each prime
Let $n = p_1^{a_1} \cdots p_r^{a_r}$ with different primes $p_i$. Then

$$C_n \cong C_{p_1^{a_1}} \times \cdots \times C_{p_r^{a_r}} .$$
:::

This is the last statement, for a generator of $C_n$ and $d_i = p_i^{a_i}$.

Can one go on? The group $C_4$ is not a product of two smaller groups. These would have two elements each, and $C_2 \times C_2$ has no element of order $4$.

:::pause
Why can $C_{p^k}$ never be split, if $p$ is a prime and $k \ge 1$?
+++
Suppose that it is isomorphic to $G \times H$, where both groups have more than one element. The elements $(g, e)$ and the elements $(e, h)$ form two subgroups that have only $(e, e)$ in common. Both have an order divisible by $p$, so both contain a subgroup with $p$ elements. But a cyclic group has only one such subgroup. So the two subgroups would have $p$ elements in common, and not only one.
:::

::drills parts

## Wheels that do not see everything

Come back to the wheels with four and six teeth. Which twelve positions are seen? After $k$ steps the residues are $k$ modulo $4$ and $k$ modulo $6$. Both are [even or both are odd][^six].

[^six]: ![six]
  The wheel with six teeth to the right, the one with four teeth upwards. The dark positions are seen. They are twelve, so all positions in which both numbers are even or both are odd.

:::atom grp.products.crt-general-gcd | Any two moduli
Let $m, n \ge 1$, and let $a$ and $b$ be integers. Let $g = \gcd(m, n)$ and $l = \operatorname{lcm}(m, n)$.

1. There is an integer $x$ with $x \equiv a \pmod m$ and $x \equiv b \pmod n$ exactly when $a \equiv b \pmod g$.
2. $C_m \times C_n \cong C_g \times C_l$.
:::

:::atom grp.products.crt-general-gcd.proof-count-then-regroup | Count, then sort the primes
**1.** If there is such an $x$, then $a \equiv x \equiv b \pmod g$. So the positions that are seen are among the pairs with $a \equiv b \pmod g$. How many such pairs are there? For each of the $m$ residues $a$ there are $\frac{n}{g}$ residues $b$ modulo $n$. This gives $\frac{mn}{g} = l$ pairs. And $l$ positions are seen, since $(1, 1)$ has order $l$. So they are all of these pairs.

**2.** Split both groups at the primes. For each prime there are two powers, one from $m$ and one from $n$. Put the larger ones together: their product is $l$. Put the smaller ones together: their product is $g$. In each of the two collections the powers belong to different primes. So the first collection gives $C_l$, and the second gives $C_g$.
:::

For instance $C_4 \times C_6 \cong C_4 \times C_2 \times C_3 \cong C_2 \times C_{12}$.

:::pause yes
Are $C_{12} \times C_{18}$ and $C_6 \times C_{36}$ isomorphic?
+++
We have $\gcd(12, 18) = 6$ and $\operatorname{lcm}(12, 18) = 36$. At the prime $2$ [the powers][^regroup] are $4$ and $2$, at the prime $3$ they are $3$ and $9$. The larger ones give $4 \cdot 9 = 36$, the smaller ones $2 \cdot 3 = 6$.
:::

[^regroup]: ![regroup]
  The parts of $12$ and of $18$ at the primes $2$ and $3$. In each column the larger power has a ring.

::drills common-divisors

:::atom grp.classification.false-all-abelian-means-cyclic | A hope that fails
*"If every group with $n$ elements is abelian, then every group with $n$ elements is cyclic."*

Every group with four elements is abelian: if no element has order four, all squares are $e$, and then $xy = (xy)^{-1} = y^{-1}x^{-1} = yx$. But $C_2 \times C_2$ is not cyclic.
:::

## What to take with you

- To decide whether a finite group is cyclic, compare the largest order of an element with the number of elements.
- To solve several conditions at once, first solve those in which one is $1$ and the others are $0$. Then combine. This works if no two of the moduli have a common divisor except $1$.
- Split a number into its prime powers and look at one prime at a time. Then put the pieces together in another way.
- If not everything is reached, ask what all reached positions have in common. Then count, to see whether this is the only condition.

:::write whole-proof proof | The theorem from memory
Let $m, n \ge 1$.

(a) What is the order of $(1, 1)$ in $C_m \times C_n$, and why?

(b) Prove that $C_m \times C_n$ is cyclic exactly when $m$ and $n$ have no common divisor except $1$.
:::

## Problems

Here $\mathbb{Z}/n$ is the group $C_n$ of the residues modulo $n$ under addition.

::problem x.grp.products.crt.02

::problem x.grp.products.crt.01

::problem x.grp.products.crt.18
