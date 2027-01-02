---
id: dev.grp.classification.order-4p.twenty-and-twenty-eight
title: What are the groups of order $4\ell$, and of order $18$?
status: draft
commission: two-runs in docs/proposals/levels/designs/small-groups.yaml
purpose: >-
  For a reader who knows the plan for the orders p squared times q: the plan carried out for the orders four times a
  prime from five on and for the order eighteen. In the first case the solutions of one congruence decide which groups
  there are. In the second the type of the subgroup with nine elements decides, together with the size of the part that
  an involution inverts.
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.classification.order-p-squared-q-scheme, capability: apply}
  - {atom: grp.homs.aut-of-cyclic, capability: apply}
  - {atom: grp.sylow.counting, capability: apply}
  - {atom: grp.cosets.index-two-normal, capability: apply}
---

Take the residues modulo $5$. The maps $x \mapsto cx + k$ with $c \neq 0$ form a group. It has $4 \cdot 5 = 20$ elements, since the values at $0$ and at $1$ show what $k$ and $c$ are. Let $a$ be the map $x \mapsto x + 1$, and let $b$ be the map $x \mapsto 2x$. Then $a$ has order $5$, and [$b$ has order $4$][^doubling].

[^doubling]: ![doubling]
  Doubling modulo $5$ leaves $0$ where it is and moves the other four residues round.

The product $bab^{-1}$ means: first halve, then add $1$, then double. This is $x \mapsto x + 2$. So $bab^{-1} = a^2$. In the same way $b^2ab^{-2} = a^4 = a^{-1}$. So neither $b$ nor $b^2$ commutes with $a$.

:::pause no
Is there a group with $28$ elements, with an element $a$ of order $7$ and an element $b$ of order $4$, in which neither $b$ nor $b^2$ commutes with $a$?
+++
No. The number of subgroups of order $7$ divides $4$ and leaves the remainder $1$ on division by $7$. So there is only one, and $\langle a \rangle$ is normal. So $bab^{-1} = a^t$ for some $t$, which is not $0$ modulo $7$ since $bab^{-1} \ne e$. Then $b^2ab^{-2} = a^{t^2}$, and so on. From $b^4 = e$ it follows that $t^4 = 1$ modulo $7$.

The powers of $t$ modulo $7$ are among the six residues other than $0$, and these form a group. So the order of $t$ divides $4$ and $6$. It is $1$ or $2$, and $t^2 = 1$. So $b^2$ commutes with $a$.
:::

Under multiplication there is a residue of order $4$ modulo $5$, and modulo $7$ [there is none][^seven].

[^seven]: ![seven]
  The residues other than $0$ modulo $7$, moved by $x \mapsto 2x$, by $x \mapsto 3x$ and by $x \mapsto 6x$. There are triangles, a hexagon and pairs, but no quadrilateral. The numbers $4$ and $5$ undo $2$ and $3$.

:::write guess short | A guess
How many groups with $4\ell$ elements are there, up to isomorphism, for $\ell = 5$, for $7$, for $11$ and for $13$? Do you expect the same number each time, larger numbers for larger primes, or something else?
:::

Now let us see how the residues of order $4$ decide which groups of order $4\ell$ there are, where $\ell \ge 5$ is a prime. For $\ell = 3$ the first step below can fail, and $A_4$ is an additional group.

## One congruence

Let $\ell \ge 5$ be a prime and let $G$ have $4\ell$ elements. The number of subgroups of order $\ell$ divides $4$ and leaves the remainder $1$ on division by $\ell$. Neither $2$ nor $4$ does so, since $\ell \ge 5$. So there is one such subgroup $N = \langle a \rangle$, and it is normal. A Sylow $2$-subgroup $H$ has four elements. Write $C_n$ for a cyclic group with $n$ elements. Then $H$ is $C_4$ or $V_4 = C_2 \times C_2$. The orders of $N$ and $H$ have no common factor except $1$, so $N \cap H = \lbrace e \rbrace$. So the $4\ell$ products of an element of $N$ and one of $H$ are all different, and they fill $G$. So $G$ is a semidirect product of $N$ and $H$, and we need the homomorphisms from $H$ to $\operatorname{Aut}(N)$.

:::atom grp.homs.aut-of-cyclic | The automorphisms of a cyclic group
Let $a$ generate a cyclic group with $n$ elements. Its automorphisms are the maps $x \mapsto x^k$ where $k$ and $n$ have no common divisor except $1$. If one does two of them, one after the other, the numbers $k$ are multiplied modulo $n$.
:::

For an automorphism sends $a$ to some $a^k$, and this must again be a generator. Then it sends every $x$ to $x^k$. And $a^k$ is a generator exactly if $k$ and $n$ have no common divisor except $1$. In this case $x \mapsto x^k$ is an automorphism: it is a homomorphism because the group is commutative, and its image contains a generator.

So an element $h$ of $H$ acts on $N$ by a number $t$ modulo $\ell$, with $hah^{-1} = a^t$. It is known that the residues other than $0$ modulo a prime $\ell$ form [a cyclic group](/atom/grp.abelian.finite-subgroup-of-field-cyclic), with $\ell - 1$ elements. So the solutions of $t^4 = 1$ [are easy to count][^units]. There are four if $4$ divides $\ell - 1$, and otherwise there are two.

[^units]: ![units]
  The residues other than $0$ modulo $5$, $7$ and $13$, in circles. One step clockwise is multiplication by $2$, by $3$ and by $2$. The dark dots are the solutions of $t^4 = 1$.

:::pause
Let $H = \langle b \rangle$ be cyclic of order $4$, and let $bab^{-1} = a^t$. Replace the generator $b$ by the other generator $b^{-1}$. What happens to $t$? Which solutions of $t^4 = 1$ lead to isomorphic groups?
+++
$t$ is replaced by its inverse modulo $\ell$. The solutions $1$ and $-1$ are their own inverses. If there are four solutions, the other two have order $4$, and each is the inverse of the other. So they lead to the same group. Another generator $a^j$ of $N$ changes nothing, since $(a^j)^t = (a^t)^j$. And each solution does occur. For if $t^4 = 1$, then $b^i$ can act by $a \mapsto a^{t^i}$, and this gives a semidirect product. So there are at most three groups here, for $1$, for $-1$ and for the pair of order $4$, if there is one. They are different, as we shall see.
:::

::drills one-congruence

:::pause
Now let $H = V_4$. What are the possible actions, up to renaming?
+++
Each $h$ in $H$ has $h^2 = e$, so its number has $t^2 = 1$, and it is $1$ or $-1$. If not all of them have the number $1$, then exactly two of the three elements of order $2$ have the number $-1$. For the numbers are multiplied, and the product of two different ones of the three is the third. Each of the three can be the one with the number $1$. The automorphisms of $V_4$ permute the three in every way. So up to renaming there is one action besides the trivial one.
:::

Let us name the groups. For $n \ge 3$, $D_n$ is the group of the $2n$ symmetries of a regular polygon with $n$ corners. The *dicyclic group* $\mathrm{Dic}_\ell$ is the semidirect product of $\langle a \rangle$ of order $\ell$ and $\langle b \rangle$ of order $4$ in which $bab^{-1} = a^{-1}$. (With $x = ab^2$ and $y = b$ one has $x$ of order $2\ell$, $y^2 = x^\ell$ and $yxy^{-1} = x^{-1}$.) And if $4$ divides $\ell - 1$, let $F_{4\ell}$ be the group of the maps $x \mapsto cx + k$ modulo $\ell$ with $c^4 = 1$.

:::atom grp.classification.order-4p | Four or five groups
Let $\ell \ge 5$ be a prime. The groups with $4\ell$ elements are, up to isomorphism,

- $C_{4\ell}$ and $C_{2\ell} \times C_2$,
- $D_{2\ell}$ and $\mathrm{Dic}_\ell$,
- $F_{4\ell}$, if $4$ divides $\ell - 1$.

No two of them are isomorphic.
:::

:::atom grp.classification.order-4p.proof-semidirect-cases | Read off the actions
For $H = C_4$ the number $1$ gives an abelian group in which $ab$ has order $4\ell$. This is $C_{4\ell}$. The number $-1$ gives $\mathrm{Dic}_\ell$. A number $t$ of order $4$ gives $F_{4\ell}$: there take $a$ to be $x \mapsto x + 1$ and $b$ to be $x \mapsto tx$, and $bab^{-1} = a^t$. The solutions of $c^4 = 1$ are the four powers of $t$, so the maps in $F_{4\ell}$ are the maps $a^kb^j$, that is, $x \mapsto t^jx + k$. The value at $0$ gives $k$ modulo $\ell$, and then the value at $1$ gives $t^j$, and so $j$ modulo $4$. Doing first $a^ub^v$ and then $a^kb^j$ gives $x \mapsto t^{j+v}x + t^ju + k$, that is, $a^{k + t^ju}b^{j+v}$. So these $4\ell$ maps form a group, in which $b^{-j}a^{-k}$ is the inverse of $a^kb^j$.

For $H = V_4$ the trivial action gives $C_\ell \times C_2 \times C_2$, and this is $C_{2\ell} \times C_2$.

In the other case let $z$ be the element of order $2$ in $H$ that commutes with $a$, and $s$ one of the other two. Then $r = az$ has order $2\ell$. And $srs^{-1} = a^{-1}z = r^{-1} \ne r$, so $s$ is not a power of $r$. So the group consists of the $2\ell$ powers $r^i$ and the $2\ell$ elements $r^is$. One calculates with them by the rule $sr^i = r^{-i}s$, as with the turns and the reflections in $D_{2\ell}$.

No renaming turns one of these actions into another. For $H = C_4$ the elements that act trivially are $4$, $2$ or $1$ in number, and for $H = V_4$ they are $4$ or $2$. As the orders of $N$ and $H$ are powers of different primes, actions that no renaming turns into each other give groups that are not isomorphic.
:::

::live grp-classification/square

That no two of the groups are isomorphic can also be seen from simple data.

:::atom grp.classification.order-4p-distinct | Five rows
Let $\ell \ge 5$ be a prime. The groups with $4\ell$ elements differ in the following data. The last row occurs only if $4$ divides $\ell - 1$.

| | type of the subgroups of order $4$ | elements in the centre | elements of order $2$ |
|---|---|---|---|
| $C_{4\ell}$ | $C_4$ | $4\ell$ | $1$ |
| $C_{2\ell} \times C_2$ | $V_4$ | $4\ell$ | $3$ |
| $D_{2\ell}$ | $V_4$ | $2$ | $2\ell + 1$ |
| $\mathrm{Dic}_\ell$ | $C_4$ | $2$ | $1$ |
| $F_{4\ell}$ | $C_4$ | $1$ | $\ell$ |

The first two columns are enough to tell the five apart.
:::

In the first two groups $N$ has the odd order $\ell$ and commutes with $H$, so the elements of order $2$ are those of $H$. In $D_{2\ell}$ there are $2\ell$ reflections, and the half turn is the only turn of order $2$. A turn commutes with a reflection only if it is its own inverse, and no reflection commutes with all turns. So the half turn is the only element other than $e$ in the centre.

In $\mathrm{Dic}_\ell$ the squares of $a^ib$ and $a^ib^3$ are $b^2$, and the squares of $a^i$ and $a^ib^2$ are $a^{2i}$. So $b^2$ is the only element of order $2$. It commutes with $a$ and $b$. No other element except $e$ is in the centre. For the $a^i$ and $a^ib^2$ with $a^i \ne e$ do not commute with $b$, and the $a^ib$ and $a^ib^3$ do not commute with $a$. In $F_{4\ell}$ a map $x \mapsto cx + k$ commutes with $x \mapsto x + 1$ only if $c = 1$, and with a map $x \mapsto tx$, $t \ne 1$, only if $k = 0$. So the centre is trivial. Done twice, $x \mapsto cx + k$ is $x \mapsto c^2x + (c + 1)k$. This is the identity for $c = -1$, and for $c = 1$ only if $k = 0$. So the elements of order $2$ are the $\ell$ maps $x \mapsto -x + k$.

::proofs actions-data

:::pause
Which rows would you confuse if you knew only the number of elements of order $2$?
+++
$C_{4\ell}$ and $\mathrm{Dic}_\ell$. Both have one. But only the first is commutative.
:::

::drills tell-them-apart

## Not the same number for every prime

For the orders $2\ell$ with an odd prime $\ell$ there are always two groups up to isomorphism, [$C_{2\ell}$ and $D_\ell$](/atom/grp.classification.order-2p). For the orders $\ell^2$ there are always two also, [$C_{\ell^2}$ and $C_\ell \times C_\ell$](/atom/grp.pgroups.order-p-squared-classification). Before our calculation one might have expected the following.

:::atom grp.classification.false-4p-count-constant | Always the same number
*For all primes $\ell \ge 5$ there are, up to isomorphism, equally many groups with $4\ell$ elements.*

This is false. There are five groups with $20$ elements, and four with $28$. The steps are the same for all $\ell$. But one of them is to count the solutions of $t^4 = 1$ modulo $\ell$, and their number depends on $\ell$.
:::

:::recall guess
For $\ell = 5$ and $\ell = 13$ there are five groups, since $4$ divides $\ell - 1$. For $7$ and $11$ there are four. From $5$ on the size of $\ell$ plays no part, only its remainder on division by $4$.
:::

## Eighteen

Now let $G$ have $18 = 2 \cdot 9$ elements. By Sylow's theorem it has a subgroup $P$ of order $9$ and a subgroup of order $2$. As $P$ has index $2$, it is normal. It is $C_9$ or $C_3 \times C_3$, and in both cases it is abelian. Let $b$ be an element of order $2$. It is not in $P$, since $2$ does not divide $9$. So $G$ consists of the $v$ and the $vb$ with $v$ in $P$. Conjugation by $b$ is an automorphism of $P$, which we write as $\beta(v) = bvb^{-1}$. Doing it twice changes nothing.

One could look for all such $\beta$, first for $C_9$ and then, with matrices, for $C_3 \times C_3$. There is a way that treats both together. We ask which elements of $P$ [are left alone by $\beta$][^parts], and which are inverted. An element may well be neither.

[^parts]: ![parts]
  The nine elements of $C_3 \times C_3$ with $e$ in the middle, and the three possibilities for $\beta$, up to renaming. It exchanges the two ends of each line. The light dots are the elements that it leaves alone. It moves the dark dots, but in the middle picture it inverts only two of them.

:::atom grp.classification.order-18 | Five groups
The groups with $18$ elements are, up to isomorphism,

- $C_{18}$ and $C_6 \times C_3$,
- $D_9$,
- $C_3 \times S_3$,
- the group in which an element of order $2$ inverts all elements of $C_3 \times C_3$.

No two of them are isomorphic.
:::

:::atom grp.classification.order-18.proof-fixed-and-inverted-parts | Two parts of $P$
Let $P_+$ consist of the $v$ in $P$ with $\beta(v) = v$, and $P_-$ of those with $\beta(v) = v^{-1}$. As $P$ is abelian, both are subgroups. An element of both has $v = v^{-1}$. In a group with nine elements only $e$ does so. So $P_+ \cap P_- = \lbrace e \rbrace$.

For each $v$ in $P$ the element $v\beta(v)$ lies in $P_+$, and $v\beta(v)^{-1}$ lies in $P_-$, since $\beta(\beta(v)) = v$ and $P$ is abelian. Their product is $v^2$. As $v^9 = e$, we have $v = (v^2)^5$. So each $v$ is a product of an element of $P_+$ and an element of $P_-$, and in only one way, since the two share only $e$.

So $|P_+| \cdot |P_-| = 9$, and $|P_-|$ is $1$, $3$ or $9$.

If $|P_-| = 1$, then $b$ commutes with $P$, and $G = P \times \langle b \rangle$. This gives two groups, $C_9 \times C_2 = C_{18}$ and $C_3 \times C_3 \times C_2 = C_6 \times C_3$.

If $|P_-| = 9$, then $b$ inverts every element of $P$. Inversion is an automorphism of $P$, since $P$ is abelian. So this gives one group for each $P$. For $P = C_9$ it is $D_9$.

If $|P_-| = 3$, then $P$ has two different subgroups of order $3$. A cyclic group has only one. So $P = P_+ \times P_-$ is $C_3 \times C_3$. The subgroup $P_-$ and $b$ generate a group with six elements that is not commutative, a copy of $S_3$, and $P_+$ commutes with it. The elements of $P$ in this copy are those of $P_-$, so it has only $e$ in common with $P_+$, and $3 \cdot 6 = 18$. So $G = C_3 \times S_3$.

For different groups in the list, $P$ or the number $|P_-|$ is different. Both are the same for isomorphic groups, since $P$ is the only subgroup of order $9$ and all subgroups of order $2$ are conjugate by Sylow's theorem. So no two are isomorphic.
:::

:::note
*An old acquaintance.* Every function from the real numbers to the real numbers is the sum of an even one and an odd one, $\frac{f(x) + f(-x)}2$ and $\frac{f(x) - f(-x)}2$. Here $\beta$ stands in the place of the operation that makes $f(-x)$ out of $f(x)$, and to divide by $2$ becomes to undo a square. This is the technique of [fixed and inverted elements](/atom/tech.split-by-fixed-and-inverted-elements).
:::

:::pause
The elements outside $P$ are the products $vb$ with $v$ in $P$. For which $v$ does $vb$ have order $2$? How many elements of order $2$ do the five groups have?
+++
$(vb)^2 = v \cdot bvb^{-1} \cdot b^2 = v\beta(v)$. This is $e$ exactly when $v$ lies in $P_-$. And $P$ itself contains no element of order $2$, since $9$ is odd. So $G$ has $|P_-|$ elements of order $2$. The numbers are $1$ and $1$, then $9$, then $3$, then $9$.
:::

So the number of elements of order $2$ does not tell all five apart. The two groups with one such element are $C_{18}$ and $C_6 \times C_3$. The two groups with nine are $D_9$ and the last one. In both pairs only the first group has an element of order $9$.

::drills two-parts

::live grp-classification/parts

## What to take with you

- To find how a cyclic group with $m$ elements can act by automorphisms on a cyclic group with $n$ elements, solve the congruence $t^m = 1$ modulo $n$. A new generator of the acting group may change the solution, but the semidirect product stays the same up to isomorphism.
- If an automorphism done twice changes nothing, ask what it leaves alone and what it inverts. In a finite abelian group of odd order every element is a product of one from the first part and one from the second, in exactly one way.
- The same steps for all primes do not mean the same result for all primes.

:::write whole-proof proof | One proof from memory
Let $P$ be a finite abelian group with an odd number of elements, and $\beta$ an automorphism of $P$ with $\beta(\beta(v)) = v$ for all $v$. Prove that every $v$ in $P$ is in exactly one way a product $xy$ with $\beta(x) = x$ and $\beta(y) = y^{-1}$. Where is it used that the number is odd?
+++ hint
Look at $v\beta(v)$ and $v\beta(v)^{-1}$. What is their product?
+++
Let $P_+$ be the set of all $x$ with $\beta(x) = x$ and $P_-$ the set of all $y$ with $\beta(y) = y^{-1}$. As $P$ is abelian, both are subgroups.

For $v$ in $P$ the element $v\beta(v)$ lies in $P_+$, since $\beta$ exchanges its two factors. And $\beta(v\beta(v)^{-1}) = \beta(v)v^{-1}$, so $v\beta(v)^{-1}$ lies in $P_-$. The product of the two is $v^2$. So $v^2$ is a product of the wanted kind. Let $|P| = 2k - 1$. *Here it is used that the number is odd.* Then $v^{2k} = v$, so $v = (v^2)^k$ is also such a product, as $P$ is abelian.

Let $xy = x'y'$ with $x, x'$ in $P_+$ and $y, y'$ in $P_-$. Then $z = x'^{-1}x = y'y^{-1}$ lies in both subgroups. So $z = \beta(z) = z^{-1}$ and $z^2 = e$. As $|P|$ is odd, no element has order $2$. *Here it is used a second time.* So $z = e$, which means $x = x'$ and $y = y'$.
:::

## Problems

The problems write $p$ for the prime that was called $\ell$. The last one writes $P$ and $Q$ for the subgroups that were called $N$ and $H$. The *kernel* of an action consists of the elements that act trivially, and an *involution* is an element of order $2$. In the third problem you may use that the centre of a group with $8$ elements has more than one element. In the last one *cyclic* and *not cyclic* are the two cases $C_4$ and $V_4$.

::problem x.grp.classification.orders-4p-and-p-squared-q.01

::problem x.grp.classification.orders-4p-and-p-squared-q.05

::problem x.grp.classification.orders-4p-and-p-squared-q.13

::problem x.grp.classification.orders-4p-and-p-squared-q.14
