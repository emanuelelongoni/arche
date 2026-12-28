---
id: dev.grp.abelian.exponent.hundred-factors
title: Is there one element that knows the orders of all the others?
status: draft
commission: the reading "what-exponent-which-element-has" of the inquiry "fg-abelian" in docs/proposals/levels/designs/fg-abelian.yaml
mathematics: dev.grp.abelian.exponent.hundred-factors/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Take a whole number that ends in $1$, $3$, $7$ or $9$ and multiply it by itself until there are $100$ equal factors. The last three digits of the result are $001$. For $3$ it is

$$\begin{gathered} 515\,377\,520\,732\,011\,331\,036\,461 \\ 129\,765\,621\,272\,702\,107\,522\,001 . \end{gathered}$$

Nobody has to calculate so far. Only the last three digits of each factor matter, so we work with remainders modulo $1000$. The numbers that end in $1$, $3$, $7$ or $9$ are those that have no common divisor with $1000$ except $1$. Under multiplication their remainders form a group, with $400$ elements.

In a group with $400$ elements one is only sure that the $400$th power of everything is $1$. Here the $100$th power is enough.

:::write guess line
Could fewer than $100$ factors do it for all these numbers? If you think that they could not, is there one number that shows this alone?
:::

## One exponent for all

Why is it $100$? Split $1000$ into $8 \cdot 125$. Modulo $125$ there are $100$ remainders that are not divisible by $5$, and they form a group. So $a^{100}$ has the remainder $1$ modulo $125$. Modulo $8$ the square of every odd number has the remainder $1$, and so $a^{100}$ has it too. A number that is divisible by $8$ and by $125$ is divisible by $1000$, and $a^{100} - 1$ is such a number.

This does not show that a smaller number of factors will not do. Let us give the smallest one a name.

:::atom grp.abelian.exponent-of-a-group | The exponent
Let $G$ be a group. If there is some $n \ge 1$ with $g^n = e$ for all $g \in G$, then the smallest such $n$ is the *exponent* of $G$, written $\exp(G)$.
:::

A finite group has an exponent, since $g^{|G|} = e$ for all $g$. An infinite group [may have one or not][^infinite].

[^infinite]: The infinite sequences of zeros and ones, added place by place modulo $2$, form an infinite group with the exponent $2$. The integers have no exponent. Nor have the fractions modulo $1$, although each of them has a finite order: the fraction $\frac1n$ has the order $n$, so no number serves all.

:::atom grp.abelian.maximal-order-and-exponent | What the exponent divides
Let $G$ be a group with the exponent $E$, and let $n$ be an integer. Then $g^n = e$ for all $g \in G$ if and only if $E$ divides $n$. The number $E$ is the least common multiple of the orders of the elements of $G$. If $G$ is finite, $E$ divides $|G|$.
:::

This is division with remainder. If $g^n = e$ for all $g$, write $n = qE + r$ with $0 \le r < E$. Then $g^r = g^n(g^E)^{-q} = e$ for all $g$, and as $E$ was the smallest positive number of this kind, $r = 0$. The other direction is clear. Now $g^n = e$ means that the order of $g$ divides $n$. So the numbers $n$ that serve all elements are the common multiples of all orders, and the smallest positive one is their least common multiple.

So the exponent of our group with $400$ elements divides $100$. If it were smaller than $100$, it would lack a factor $2$ or a factor $5$, and then it would divide $50$ or $20$.

:::pause
The number $3^{20}$ ends in $401$, and $3^{50}$ ends in $249$. What do you conclude, about all $400$ endings and about $3$?
+++
[Neither $20$ nor $50$ serves $3$][^circle], so the exponent divides neither of them. It is $100$. And the order of $3$ is a divisor of $100$ that divides neither $20$ nor $50$. So this order is $100$ as well.
:::

[^circle]: ![hundred]
  The powers $3^0, 3^1, \dots, 3^{99}$ modulo $1000$, once round. If one were back at $1$ before the end, then after a number of steps that divides $100$. It would divide $20$ or $50$, and there one is not at $1$.

The number $3$ shows it alone. And it does more. The order of every other ending divides $100$, that is, it divides the order of $3$. Whoever knows the order of $3$ knows a multiple of all the orders.

::drills exponent

## Must there be such an element?

The exponent collects the orders of all elements in one number. That one element has this number as its order is something else. Was it luck that we found the $3$?

:::pause no
Has every finite group an element whose order is the exponent of the group?
+++
No. The group $S_3$ of the permutations of three things has elements of the orders $1$, $2$ and $3$, so its exponent is $6$. But [no element of $S_3$ has order $6$](/atom/grp.abelian.false-exponent-attained-without-commuting). If one had, its powers would be all of $S_3$, and any two permutations of three things would commute.
:::

So an argument must use something special about the endings. They are multiplied in any order, $ab = ba$. And we know what [two commuting elements][^two] can do together.

[^two]: If $a$ and $b$ commute, and their finite orders have no common divisor except $1$, then $|ab| = |a| \cdot |b|$. For any two finite orders some product $a^kb^l$ has the order $\operatorname{lcm}(|a|, |b|)$. The product $ab$ itself need not have it: $3$ and its inverse have the order $100$, and their product has the order $1$. [More about this](/read/dev.grp.foundations.order-of-commuting-product.two-orders).

With two elements one can go on to three, and in a finite commutative group one reaches an element whose order is the least common multiple of all. This is a proof. But there is a shorter way to see it, without collecting anything.

## An element that cannot be beaten

Take an element $a$ of the largest order $m$. We want to show that it has what $3$ had: every other order divides $m$.

Suppose that this fails for some $b$. Say $|a| = 12$ and $|b| = 8$. This is not absurd at first sight, for $8$ is smaller than $12$. But $8$ does not divide $12$, and one prime is to blame. In $12 = 2^2 \cdot 3$ the prime $2$ occurs twice, in $8 = 2^3$ three times. At this prime $b$ is better.

:::pause
Make an element whose order is larger than $12$ out of $a$ and $b$. You may take powers first.
+++
Take from $a$ what it has at the prime $2$. The element $a^4$ has order $12 / 4 = 3$. Put in what $b$ has there. As $3$ and $8$ have no common divisor except $1$, the product $a^4b$ has order $3 \cdot 8 = 24$. In this example $ab$ has the order $24$ as well, but for that one has to look more closely.
:::

So $a$ was not an element of the largest order. Nothing in this depends on the numbers.

:::atom grp.abelian.exponent | One element serves for all
Let $G$ be an abelian group that has an exponent, for example a finite one. Then $G$ has an element whose order is $\exp(G)$. So the largest order of an element is a multiple of all the others.
:::

:::atom grp.abelian.exponent.proof-larger-element | Trade at one prime
All orders divide $\exp(G)$, so there is a largest one. Let $a$ have the largest order $m$, and suppose that the order $n$ of some $b$ does not divide $m$. Then some prime $p$ occurs in $n$ more often than in $m$. Write
$$m = p^ju, \quad n = p^iv, \quad i > j \ge 0,$$
where $p$ divides neither $u$ nor $v$. The power $a^{p^j}$ has order $u$, and $b^v$ has order $p^i$. These two elements commute, and $u$ and $p^i$ have no common divisor except $1$. So $a^{p^j}b^v$ has the order $p^iu$. This is larger than $p^ju = m$, against the choice of $a$.

So every order divides $m$. Then $m$ is a common multiple of all orders, and as it is itself one of them, it is the least. So $m = \exp(G)$.
:::

[One prime is enough][^trade] for the contradiction. If one wants the element itself, one looks at all primes. For each prime take the higher of the two powers, from $a$ or from $b$. This gives an element whose order is the least common multiple.

[^trade]: ![columns]
  The orders $12$ and $8$ as columns, one for each prime, and below them what the trade makes. At each prime one keeps the higher column.

::live grp-abelian/columns

::drills trade

Which step used that the group is commutative? Only the one with "these two elements commute". In $S_3$ take $a = (1\,2\,3)$ of the largest order $3$ and $b = (1\,2)$ of order $2$. The prime is $2$, there is nothing to take away from $a$, and the trade proposes $ab$. It should have the order $6$, and it has the order $2$.

:::recall guess
Fewer than $100$ factors do not serve all. Now it is also clear that some number had to show this alone, before one knows that $3$ does.
:::

## What one order decides

An element of order $\exp(G)$ generates a subgroup with $\exp(G)$ elements. In a finite commutative group no cyclic subgroup has more elements. So if one can show that $G$ has no more than $\exp(G)$ elements, then $G$ is cyclic. This is a way to prove that a group is cyclic without naming a generator.

Where could one get such a bound? All elements solve one equation, $x^E = 1$ with $E = \exp(G)$. In a field an equation of degree $E$ has at most $E$ solutions.

:::atom grp.abelian.finite-subgroup-of-field-cyclic | Finite groups inside a field
Let $F$ be a field, and let $G$ be a finite subgroup of the group of all elements of $F$ except $0$, under multiplication. Then $G$ is cyclic.
:::

:::atom grp.abelian.finite-subgroup-of-field-cyclic.proof-roots-against-exponent | Too few roots
Let $E$ be the exponent of $G$. All elements of $G$ are roots of the polynomial $X^E - 1$, and a polynomial of degree $E$ has at most $E$ roots in a field. So $|G| \le E$. As $G$ is commutative, it has an element of order $E$, and the powers of this element are $E$ elements of $G$. So they are all of $G$.
:::

In particular, modulo a prime number $p$ the remainders other than $0$ are the powers of a single one. This can also be shown [by counting the elements of each order](/read/dev.grp.foundations.primitive-root-mod-p.units-of-a-prime).

Modulo $1000$ this must fail, since there are $400$ endings and the exponent is $100$. Indeed the remainders modulo $1000$ do not form a field. There the equation $x^{100} = 1$ has $400$ solutions.

::drills one-number

:::write whole-proof proof | The theorem, from memory
Let $G$ be a finite abelian group and $a$ an element of the largest order $m$. Prove that $g^m = e$ for all $g \in G$. Say at which place you use that $G$ is abelian.
+++ hint
Suppose that the order of some $b$ does not divide $m$. What can one say about one prime?
+++
It is enough that the order of each $b \in G$ divides $m$. Suppose that the order $n$ of $b$ does not. Then there is a prime $p$ with $m = p^ju$ and $n = p^iv$, where $i > j$ and $p$ divides neither $u$ nor $v$. The elements $a^{p^j}$ and $b^v$ have the orders $u$ and $p^i$, which have no common divisor except $1$. *Because $G$ is abelian*, they commute, and so their product has the order $up^i > up^j = m$. This contradicts the choice of $a$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The exponent is the least common multiple of all orders. To find it, look for a number that serves all, and then for an element that refutes its smaller divisors.
- To refute all smaller divisors of $E$ it is enough to refute $\frac Ep$ for each prime $p$ that divides $E$.
- If elements commute, one can improve one prime at a time. So an element of the largest order is the best at every prime at once.
- A finite commutative group with no more elements than its exponent is cyclic.
:::

## Problems

:::write cyclic-test proof | A test for cyclic groups
(a) Prove that a finite abelian group $G$ is cyclic if and only if $\exp(G) = |G|$.

(b) Show that the word "abelian" cannot be left out.
+++ hint
In (a) one direction needs the theorem, and the other one does not.
+++
(a) Let $G$ be generated by $g$. Then $|g| = |G|$, and $|g|$ divides $\exp(G)$, which divides $|G|$. So $\exp(G) = |G|$. Now let $\exp(G) = |G|$. By the theorem there is an element of order $|G|$. Its powers are $|G|$ elements, so they are all of $G$.

(b) $S_3$ has the exponent $6 = |S_3|$, and it is not cyclic.
:::

:::write thousand-and-one short | The number after a thousand
There are $720$ remainders modulo $1001 = 7 \cdot 11 \cdot 13$ that have no common divisor with $1001$ except $1$. Find the exponent of the group that they form, and a remainder that has it as its order.
+++ hint
$a^n$ has the remainder $1$ modulo $1001$ exactly if it has it modulo $7$, modulo $11$ and modulo $13$.
+++ hint
Try the smallest candidate that you can think of.
+++
Modulo $7$, $11$ and $13$ the groups of the remainders other than $0$ are cyclic with $6$, $10$ and $12$ elements. So $a^{60}$ has the remainder $1$ modulo each of the three primes, and so modulo $1001$.

The number $2$ has the orders $3$, $10$ and $12$ modulo $7$, $11$ and $13$. So its order modulo $1001$ is the least common multiple of these three, which is $60$. So the exponent is $60$, and $2$ shows it alone, although modulo $7$ it does not have the largest order.
:::

:::write every-divisor proof | All orders that are possible
Let $G$ be an abelian group with the exponent $E$. Which numbers are orders of elements of $G$? Is the same true for a group that is not abelian?
+++
Exactly the divisors of $E$. Every order divides $E$. Conversely let $a$ have the order $E$, and let $d$ divide $E$. Then $a^{E/d}$ has the order $d$.

For groups that are not abelian every order still divides $E$, but some divisors may be missing, as $6$ is in $S_3$.
:::
