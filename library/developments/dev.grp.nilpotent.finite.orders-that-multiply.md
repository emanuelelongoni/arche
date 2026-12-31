---
id: dev.grp.nilpotent.finite.orders-that-multiply
title: What do the orders of elements say about a finite group?
status: draft
commission: the reading "how-many-ways-can-finite" of the inquiry "nilpotent" in docs/proposals/levels/designs/nilpotent.yaml
mathematics: dev.grp.nilpotent.finite.orders-that-multiply/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Let $C_3$ be the group with three elements and $D_4$ the group of the eight symmetries of a square. In $C_3 \times D_4$ an element of order $3$ times an element of order $4$ always has the order $12$. In the group $S_3$ of the permutations of three letters an element of order $3$ times one of order $2$ has the order $2$.

::live grp-nilpotent/coprime

About a third finite group $G$ you know only one thing: whenever the orders of $x$ and $y$ have no common prime factor, the order of $xy$ is the product of the two orders. Nobody has said that anything commutes.

:::write guess line
What can you say about $G$? Write down what you suspect, even if you do not see a proof.
:::

## One pair says little

Suppose that $x$ has the order $3$, $y$ the order $2$, and $xy$ the order $6$. Do $x$ and $y$ commute?

:::pause
Look at $C_3 \times S_3$, where $c$ generates $C_3$. Take $x = (c, (1\,2\,3))$ and $y = (e, (1\,2))$. Find the three orders. Does $xy = yx$ hold?
+++
$x$ has the order $3$ and $y$ the order $2$. The product is $(c, (1\,2\,3)(1\,2))$. Its first entry has the order $3$, and its second entry is an exchange of two letters, with the order $2$. So $xy$ has the order $6$. But the second entries of $x$ and $y$ do not commute.
:::

So from one such pair it does not follow that the two elements commute, and nothing follows about whether the group is nilpotent. (If one of the two is $e$, they commute, of course.) The property has to be used for many pairs. But how does one use something for many pairs? *One counts.*

## Fill a box

Let $p_1, \dots, p_k$ be the primes that divide the number of elements of $G$. Choose [a Sylow subgroup](/read/dev.grp.sylow.existence.full-power-subgroup) $P_i$ for each of them. The product of the numbers $|P_1|, \dots, |P_k|$ is exactly $|G|$. Now form all products

$$x_1 x_2 \cdots x_k \qquad \text{with } x_i \in P_i .$$

There are $|G|$ ways to choose the factors. In some groups different choices give the same product, and then [some elements are missed][^miss].

[^miss]: In $S_4$ take a Sylow subgroup with $8$ elements and one with $3$. They have only $e$ in common, so here the $24$ products are different. With three primes it can go wrong, for example in $A_5$, where $4 \cdot 3 \cdot 5 = 60$. Let $V$ consist of $e$ and the three double exchanges that fix $5$, and let $z = (1\,2\,3\,4\,5)$ and $b = (3\,4\,5)$. For each $g$ the products $vgz^k$ with $v \in V$ are $20$ different elements, since $gz^kg^{-1}$ has the order $5$ or is $e$, so it lies in $V$ only if it is $e$. As $b^2 = (1\,3)(2\,4)\,z^2$, the products $vb^2z^k$ are the same $20$ elements as the products $vz^k$. The $20$ products $vbz^k$ are others. For otherwise $b = vz^k$ for some $v$ and $k$. As $b$ carries $4$ to $5$ and $v$ fixes $5$, this gives $k = 1$, but $bz^{-1} = (1\,3\,2)$ does not lie in $V$. So there are exactly $40$ different products $vb^jz^k$. (It depends on the choice: with $(1\,2\,3)$ in the place of $b$ the products $vb^j$ are the $12$ elements of $A_5$ that fix $5$, only $e$ among them is a power of $z$, and one gets all $60$.)

:::pause
Suppose that orders multiply in $G$. What is the order of $x_1x_2 \cdots x_k$? Which primes divide the order of $x_2 \cdots x_k$?
+++
For $k = 0$ the group is trivial, and for $k = 1$ there is nothing to do. Let $k \ge 2$, and begin at the right. $x_{k-1}$ and $x_k$ have orders without a common prime factor, so the order of $x_{k-1}x_k$ is $o(x_{k-1})\,o(x_k)$. It contains only the primes $p_{k-1}$ and $p_k$. So one can go on with $x_{k-2}$. In the end $o(x_1 \cdots x_k) = o(x_1) \cdots o(x_k)$. And $o(x_2 \cdots x_k) = o(x_2) \cdots o(x_k)$. It is divisible exactly by those $p_j$ with $j \ge 2$ for which $x_j \ne e$, and never by $p_1$.
:::

Now suppose that two choices give the same element, $x_1x_2 \cdots x_k = y_1y_2 \cdots y_k$. Bring $y_1$ to the other side:

$$(y_1^{-1}x_1)\,x_2 \cdots x_k = y_2 \cdots y_k .$$

:::pause
Compare the orders of the two sides. What follows for $x_1$ and $y_1$?
+++
$y_1^{-1}x_1$ lies in $P_1$. So the left side has the order $o(y_1^{-1}x_1) \cdot o(x_2) \cdots o(x_k)$. The order of the right side is not divisible by $p_1$. But $o(y_1^{-1}x_1)$ is a power of $p_1$. So it is $1$, and $x_1 = y_1$. Cancel this factor and go on with $x_2$ and $y_2$.
:::

So *all $|G|$ products are different*. There are only $|G|$ elements, so [each element is exactly one of these products][^box]. This was the count. It has turned a statement on orders into a statement on all elements.

[^box]: ![box]
  One edge for each prime. Here $G = C_2 \times C_3 \times C_5$, with $2 \cdot 3 \cdot 5 = 30$ places. Every place of the box holds one element, and no element is missing.

:::pause
Let the order of $g$ be a power of $p_1$. Write $g = x_1 \cdots x_k$. What follows? Why is $P_1$ normal?
+++
The order of $g$ is $o(x_1) \cdots o(x_k)$, and it is a power of $p_1$. So all other factors are $e$, and $g = x_1$ lies in $P_1$. So $P_1$ contains *every* element whose order is a power of $p_1$. Now let $h$ be in $P_1$ and let $t$ be *any* element of $G$. Then $tht^{-1}$ has the same order as $h$, a power of $p_1$, so it lies in $P_1$ as well. So $P_1$ is normal. One may write the primes in any order, so the same holds for each $P_i$.
:::

If all Sylow subgroups are normal, [$G$ is their direct product](/read/dev.grp.sylow.all-normal.product-of-its-sylows). And [a group with $p^n$ elements is nilpotent](/read/dev.grp.nilpotent.two-series.eight-lamps), as is a product of finitely many nilpotent groups.

:::atom grp.quiet.orders-multiply | Orders that multiply
A finite group $G$ is nilpotent exactly if $o(xy) = o(x)\,o(y)$ for all $x, y$ in $G$ whose orders have no common prime factor.
:::

This appeared only in $2014$, in a paper by Benjamin Baumslag and James Wiegold. The other direction is easy: in a direct product of groups for different primes such elements have their entries in different places. So they commute, and [their orders multiply](/read/dev.grp.foundations.order-of-commuting-product.two-orders).

:::recall guess
This was your suspicion:
:::

So one learns from the orders that elements with orders without a common prime commute after all. But one learns it at the very end, after the property has been used for many pairs.

::drills count

## Subgroups that grow

The *normaliser* $N(H)$ of a subgroup $H$ consists of all $g$ with $gHg^{-1} = H$. It contains $H$. In $S_3$ let $H = \{e, s\}$ with an exchange $s$. Then $N(H) = H$: no element outside $H$ respects it. In a nilpotent group this cannot happen for a subgroup $H \ne G$.

:::atom grp.nilpotent.normaliser-condition | Normalisers grow
Let $G$ be nilpotent, and let $H$ be a subgroup with $H \ne G$. Then $N(H)$ contains $H$ and elements outside $H$.
:::

Where does one find an element of $N(H)$ outside $H$? Climb from below: $Z_0 = \{e\}$, $Z_1$ is the centre, and $[g, x] \in Z_i$ for all $g \in Z_{i+1}$ and $x \in G$. At the bottom one is inside $H$, and at the top one is not.

:::pause
Let $Z_i \subseteq H$, and let $z$ be an element of $Z_{i+1}$ that is not in $H$. Show that $z$ lies in $N(H)$.
+++
Let $h \in H$. Then $zhz^{-1} = [z, h]\,h$, and $[z, h]$ lies in $Z_i \subseteq H$. So $zhz^{-1}$ is in $H$. Hence $zHz^{-1} \subseteq H$. The same holds for $z^{-1}$, which also lies in $Z_{i+1}$, so $zHz^{-1} = H$.
:::

From $H$ one gets to $N(H)$, from there to the normaliser of $N(H)$, and so on. In a finite nilpotent group this way ends only at $G$.

:::pause
What does this say about a *maximal* subgroup $M$ of a nilpotent group, that is, one with $M \ne G$ and nothing between $M$ and $G$?
+++
$N(M)$ contains $M$ and is not equal to $M$, so it is $G$. So $M$ is normal.
:::

## The circle closes

For a finite group each of these properties now leads to the next one. Part of this circle you may know from [the groups that are the product of their Sylow subgroups](/read/dev.grp.sylow.all-normal.product-of-its-sylows). New here are the count with the orders, and the proof that normalisers grow, which climbs through the $Z_i$.

:::atom grp.nilpotent.finite-characterisation | Six ways to say it
For a finite group $G$ the following are equivalent.

(a) $G$ is nilpotent.

(b) Every subgroup $H \ne G$ is different from its normaliser.

(c) Every maximal subgroup is normal.

(d) Every Sylow subgroup is normal.

(e) $G$ is the direct product of Sylow subgroups, one for each prime that divides $|G|$.

(f) Any two elements whose orders have no common prime factor commute.
:::

We know that (a) leads to (b), (b) to (c), (d) to (e) and (e) to (f). From (f) one gets that orders multiply, and from this by the count that $G$ is nilpotent. One step is missing.

:::pause
Let every maximal subgroup be normal, and let $P$ be a Sylow subgroup that is not normal. Use this: [a subgroup that contains $N(P)$ is its own normaliser](/read/dev.grp.sylow.normaliser-self-normalising.back-inside). Find a contradiction.
+++
As $P$ is not normal, $N(P) \ne G$. In a finite group $N(P)$ then lies in some maximal subgroup $M$. As $M$ contains $N(P)$, it is its own normaliser. But $M$ is normal, so its normaliser is $G$. So $M = G$, and this is false.
:::

*You may enter the circle anywhere.* To show that a group is nilpotent, take the property that is easiest to check. To use that it is nilpotent, (e) is often a good choice, since one can then work in one Sylow subgroup at a time.

:::note
*Finite* is needed. There is an infinite group in which every subgroup $H \ne G$ is different from its normaliser, and which is not nilpotent. It is built from the symmetries of the regular polygons with $4, 8, 16, \dots$ corners, each group inside the next, [all with one common reflection][^union].
:::

[^union]: Let $A$ be the group of all its turns, and $s$ the common reflection. Each turn is the square of a turn, and $[r, s] = r^2$. So the commutators of $A$ with $s$ are all of $A$, and the rounds never end: the group is not nilpotent. Now let $H \ne G$ be a subgroup. If $H \subseteq A$, then $H$ is normal, because a reflection turns each $r$ into $r^{-1}$. If not, $H$ contains a reflection $t$, and not all turns. Let $r$ be a turn of the smallest order that is not in $H$. Then $r^2 \in H$, and $rtr^{-1} = r^2t$. So $r$ lies in $N(H)$. [Here are the details](/atom/grp.nilpotent.false-normaliser-condition-implies-nilpotent).

::drills circle

## A normal subgroup of every size

[The number of elements of a subgroup divides $|G|$](/atom/grp.cosets.lagrange). Which divisors occur? (A *divisor* is always a positive one here.)

:::atom grp.nilpotent.converse-of-lagrange | Every divisor
Let $G$ be a finite group. $G$ is nilpotent exactly if for each positive divisor $d$ of $|G|$ there is a *normal* subgroup with $d$ elements.
:::

If there is one for each divisor, there is also one for each full power of a prime, and [this is a normal Sylow subgroup][^syl]. So $G$ is nilpotent by (d). For the other direction it is enough to look at groups with $p^n$ elements, since in a direct product one may take the product of the parts.

[^syl]: A subgroup with the full power of $p$ as its number of elements is a Sylow subgroup by definition. If one of them is normal, it is the only one for $p$.

:::pause
Let $G$ have $p^n$ elements with $n \ge 0$. Show by induction that it has normal subgroups with $1, p, p^2, \dots, p^n$ elements. For $n \ge 1$ begin with the centre.
+++
For $n = 0$ the group itself will do. Let $n \ge 1$. For one element take $\{e\}$. The centre is not trivial. If an element of it has the order $p^a$ with $a \ge 1$, its power with the exponent $p^{a-1}$ has the order $p$. So the centre contains an element $z$ of order $p$. The subgroup $C$ generated by $z$ is normal, since $z$ commutes with everything. $G/C$ has $p^{n-1}$ elements. By induction it has a normal subgroup with $p^{j}$ elements for each $j$ with $0 \le j \le n - 1$. The elements of $G$ whose cosets lie in it form [a normal subgroup of $G$][^pre], with $p^{j} \cdot p$ elements. These are the numbers $p, p^2, \dots, p^n$.
:::

[^pre]: Conjugation in $G$ becomes conjugation in $G/C$. So the set of these elements goes to itself.

:::atom grp.nilpotent.false-converse-of-lagrange-implies-nilpotent | Is the word "normal" needed?
A finite group that has a subgroup with $d$ elements for each positive divisor $d$ of $|G|$ is nilpotent.
:::

This is false. $S_3$ has subgroups with $1, 2, 3$ and $6$ elements. There are three with two elements, and none of them is normal, since conjugation takes each to the others. They are Sylow subgroups, so $S_3$ is not nilpotent.

:::write whole-proof proof | Put together, with nothing in front of you
Let $G$ be a finite group with exactly two primes $p$ and $q$ in $|G|$, and let $o(xy) = o(x)\,o(y)$ whenever the orders of $x$ and $y$ have no common prime factor. Let $P$ and $Q$ be Sylow subgroups for $p$ and $q$. Show that $P$ contains every element whose order is a power of $p$, and conclude that $P$ is normal.
+++ hint
How many products $xy$ with $x \in P$ and $y \in Q$ are there? When are two of them equal?
+++
Let $xy = x'y'$ with $x, x' \in P$ and $y, y' \in Q$. Then $(x'^{-1}x)\,y = y'$. The orders of $x'^{-1}x$ and $y$ have no common prime factor. So the left side has the order $o(x'^{-1}x)\,o(y)$. The right side has a power of $q$ as its order. So $o(x'^{-1}x) = 1$, that is, $x = x'$, and then $y = y'$.

So the $|P| \cdot |Q| = |G|$ products are different, and every element of $G$ is one of them. Let the order of $g$ be a power of $p$, and let $g = xy$. Then $o(g) = o(x)\,o(y)$, so $o(y) = 1$ and $g = x \in P$.

If $h \in P$ and $g \in G$, then $ghg^{-1}$ has the same order as $h$, a power of $p$. So it lies in $P$. Hence $P$ is normal.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If orders without a common prime factor always multiply, then $|G|$ products of Sylow elements are all different, and they fill the group. So the finite group is nilpotent. One pair whose orders multiply need not commute, and it does not show that the group is nilpotent. One pair whose orders have no common prime factor and do not multiply shows that the group is not nilpotent.
- A finite group is nilpotent exactly if it is the direct product of its Sylow subgroups. It is the same that normalisers grow, or that all maximal subgroups are normal.
- Let $H \ne G$ be a subgroup of a nilpotent group $G$. In the first $Z_{i+1}$ that is not inside $H$, every element outside $H$ lies in $N(H)$.
- A finite nilpotent group has a normal subgroup for each positive divisor of $|G|$, and no other finite group has this.
:::

*What comes next?* All maximal subgroups of a finite nilpotent group are normal. [What do they have in common](/read/dev.grp.nilpotent.frattini.three-eighths)? And how does a finite group look [that just misses these properties](/read/dev.grp.nilpotent.test.two-elements)?

## Problems

:::write quotient-orders proof | One prime at a time
Let $G$ be a finite nilpotent group, and let $x \in G$ have the order $p^a q^b$ with different primes $p, q$. Show that there is exactly one way to write $x = uv = vu$ such that the order of $u$ is a power of $p$ and the order of $v$ a power of $q$. In which finite groups does this hold?
+++ hint
Look for $u$ and $v$ among the powers of $x$.
+++
As $p^a$ and $q^b$ have no common prime factor, there are integers $s, t$ with $sp^a + tq^b = 1$, by Bézout's identity. One of them may be negative. Put $u = x^{tq^b}$ and $v = x^{sp^a}$. Then $uv = vu = x$, $u^{p^a} = e$ and $v^{q^b} = e$.

Let $x = u'v' = v'u'$ be another way. Then $u'$ and $v'$ commute with $x$, so also with its powers $u$ and $v$. So $u^{-1}u'$ is a product of two commuting elements whose orders are powers of $p$, and its order is a power of $p$. In the same way the order of $vv'^{-1}$ is a power of $q$. As these two elements are equal, both are $e$.

We never used that $G$ is nilpotent. So this holds in every finite group. What is special about nilpotent groups is something else: there it is enough to know the two orders, and $uv = vu$ follows.
:::

::problem x.grp.nilpotent.finite-characterisation.16
