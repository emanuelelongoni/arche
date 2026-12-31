---
id: dev.grp.solvable.commutators.order-of-factors
title: Does the order of the factors matter, and how much?
status: draft
commission: the reading "what-commutators-measure" of the inquiry "solvable" in docs/proposals/levels/designs/solvable.yaml
mathematics: dev.grp.solvable.commutators.order-of-factors/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Three books stand on a shelf. There are six ways to rearrange them, and doing nothing is one of them. Carry out all six, one after the other, each once, in an order that you choose. Then put the books back, and do it again in another order. *Do the books stand in the same way at the end?*

Try it.

::live grp-solvable/order

In the end two books have changed places, and the third is where it was. This is always so. Which two they are depends on the order. So [the order matters, but not as much as it could][^half]. Only three of the six results occur.

[^half]: There are $720$ orders, and each of the three results comes from $240$ of them. For rename the three books in the same way in all six factors. This turns an order into another one, and its result is renamed too. So the three results occur equally often.

:::write guess line
What do you think decides which results can occur? Would you expect the same for the eight elements $\pm 1, \pm i, \pm j, \pm k$ of the quaternion group, where $i^2 = j^2 = k^2 = -1$ and $ij = k = -ji$?
:::

## Exchange two neighbours

Let $G$ be any group. One gets from an order to any other one by exchanging neighbours again and again. So let us see what one exchange does. Which $c$ satisfies $ab = c \cdot ba$? There is exactly one, $c = ab(ba)^{-1}$. It is called the *commutator* of $a$ and $b$:

$$[a, b] = aba^{-1}b^{-1} .$$

It is $e$ exactly if $ab = ba$. *A commutator measures how much two elements fail to commute.*

Now let $a$ and $b$ stand in the middle of a product.

:::pause
Write $xaby$ as $c \cdot xbay$. What is $c$? Is it again a commutator?
+++
$xaby = x[a, b]bay = \bigl( x[a, b]x^{-1} \bigr) \cdot xbay$. So $c = x[a, b]x^{-1}$.

And this is a commutator, namely $[xax^{-1}, xbx^{-1}]$. For [conjugating][^conj] each of the four factors in $aba^{-1}b^{-1}$ is the same as conjugating the product.
:::

[^conj]: *Conjugating* by $x$ sends $g$ to $xgx^{-1}$. The $x^{-1}$ and $x$ between two factors cancel.

So each exchange puts one commutator in front. After many exchanges a product of commutators stands there. Let $G'$ be the subgroup that all commutators generate. It is called the *derived subgroup*. [Its elements are the products of commutators][^products], since the inverse of $[a, b]$ is $[b, a]$. We have proved the following.

[^products]: *Of any number of commutators.* The empty product $e$ is one of them.

:::atom grp.layers.reorder | Products in another order
Let $g_1, \dots, g_n$ be elements of a group $G$. If one multiplies them in another order, the result changes by a factor in $G'$. So all results lie in one coset of $G'$.
:::

:::pause
What does this say about the three books and about the quaternion group? Find $G'$ first.
+++
With three books $[(1\,2), (1\,3)] = (1\,2\,3)$. Write $a$ and $b$ as products of exchanges. Backwards these products give $a^{-1}$ and $b^{-1}$. So $aba^{-1}b^{-1}$ is a product of an even number of exchanges, and it is an even rearrangement. Hence $G'$ consists of $e$ and the two cycles of length three. The product of all six elements contains three exchanges, so it is odd, and the odd ones form the other coset.

In the quaternion group $[i, j] = ij \cdot (-i)(-j) = k \cdot k = -1$. The signs commute with everything, and any two of $i, j, k$ satisfy $ab = -ba$ if they are different. So $ab = \pm ba$ for all $a, b$ in the group, and each commutator is $1$ or $-1$. So $G' = \{1, -1\}$. And $1 \cdot (-1) \cdot i(-i) \cdot j(-j) \cdot k(-k) = -1$. So only $1$ and $-1$ can occur. If one exchanges the neighbours $-i$ and $j$ here, the result is $1$.
:::

In both cases [every element of the coset occurs][^denes].

[^denes]: This is so in every finite group, if one multiplies all its elements, each once. József Dénes and Péter Hermann proved it in 1982. It is much harder.

## Where the order does not matter

In a commutative group the order does not matter. Can one make $G$ commutative by not looking closely? One divides by a normal subgroup $N$ and calculates with cosets. [The cosets form a group](/read/dev.grp.cosets.quotient-group.cosets-form-a-group), $G/N$.

:::pause
When is $G/N$ commutative? Say it with commutators.
+++
$aN \cdot bN = bN \cdot aN$ means $abN = baN$. As $ab = [a, b]ba$, this says that $[a, b]$ lies in $N$. So $G/N$ is commutative exactly if $N$ contains all commutators, and this means $G' \subseteq N$.
:::

:::atom grp.solvable.abelian-quotient-criterion | The smallest price
Let $G$ be a group. Then $G'$ is a normal subgroup, and $G/G'$ is commutative. A quotient $G/N$ is commutative if and only if $G' \subseteq N$.
:::

$G'$ is normal, because conjugating turns commutators into commutators. So among all $N$ that make the quotient commutative, $G'$ is the smallest one. *$G/G'$ is the largest commutative image of $G$.* It is called the *abelianisation* of $G$. The criterion also shows how to find $G'$ without computing all commutators. A normal subgroup with commutative quotient bounds it from above, and the subgroup that some commutators generate bounds it from below. If the two are equal, one has found $G'$.

[For example][^square] take the eight symmetries of a square, with the quarter turn $r$ and a reflection $s$. We have $srs^{-1} = r^{-1}$, so $[s, r] = r^{-2} = r^2$. The subgroup $\{e, r^2\}$ is normal, because $r^2$ commutes with $r$ and $sr^2s^{-1} = r^{-2} = r^2$. The quotient by it has four elements, so it is commutative. Hence $G' = \{e, r^2\}$.

[^square]: ![square]
  The eight symmetries in four pairs $\{g, r^2g\}$. Between the pairs the order does not matter.

::drills derived

## One quotient answers all questions

How many homomorphisms are there from $G$ to the group $\{1, -1\}$, or to any commutative group $A$? In $A$ all commutators are $e$. So a homomorphism $f : G \to A$ sends each commutator $[a, b]$ to $[f(a), f(b)] = e$. It cannot see $G'$.

:::atom grp.solvable.abelianisation-universal-property | All maps to commutative groups
Let $A$ be a commutative group. For every homomorphism $f : G \to A$ there is exactly one homomorphism $\bar f : G/G' \to A$ with $f(g) = \bar f(gG')$ for all $g$.
:::

This is [dividing out what goes to $e$](/read/dev.grp.homs.first-isomorphism.dividing-out-the-kernel). The proof takes one line: $f$ is the same on all elements of a coset of $G'$, and this gives $\bar f$.

:::pause
How many homomorphisms are there from the symmetries of the square to $\{1, -1\}$? And from the group $A_4$ of the even rearrangements of four things? You may use that $A_4$ has a normal subgroup $V$ with four elements, and that $A_4' = V$.
+++
For the square $G/G'$ has four elements, and the square of each is $e$. It is generated by the classes of $r$ and $s$. Each of the two can go to $1$ or to $-1$, and every choice works. So there are $4$.

$A_4/V$ has three elements. An element $x$ of it satisfies $x^3 = e$, so its image satisfies $x^3 = 1$, and in $\{1, -1\}$ this leaves only $1$. So there is only the homomorphism that sends everything to $1$. In particular $A_4$ has [no subgroup with six elements][^six].
:::

[^six]: A subgroup with half of the elements is normal, and the quotient has two elements. This would be a homomorphism onto $\{1, -1\}$.

::drills maps

## A set that is almost a subgroup

The set of the commutators contains $e$. With an element it contains its inverse and all its conjugates. In all groups that we have met it is even a subgroup, [also in $S_5$][^sfive].

:::atom grp.solvable.false-derived-subgroup-is-set-of-commutators | Is every element of $G'$ a commutator?
Let $G$ be a group. Then every element of $G'$ is of the form $aba^{-1}b^{-1}$.
:::

This is false. A product of two commutators need not be one. Small groups do not warn us: [among all groups with fewer than $96$ elements][^ninetysix] there is no example.

A group in which one can see it [is made from vectors](/atom/grp.solvable.false-derived-subgroup-is-set-of-commutators.witness). Its elements are pairs $(u, A)$. Here $u$ is a vector with four entries modulo $2$, and $A$ is a table with one entry modulo $2$ for each of the six pairs of places $i < j$. One multiplies by

$$(u, A)(v, B) = (u + v,\; A + B + C),$$

where $C$ has the entry $u_iv_j$ for $i < j$. In the other order $v_iu_j$ stands there instead. So the commutator of the two is $(0, D)$ with the entries $u_iv_j + v_iu_j$. All sums of such tables belong to $G'$, and these are all $64$ tables, for with two different unit vectors $D$ has a single $1$, in any place one likes. *Now count.* If $u$ and $v$ span a plane, $D$ depends only on this plane, for $u + v$ and $v$ give the same $D$. Otherwise $D = 0$. There are $35$ planes in the space with $16$ vectors, since $15 \cdot 14$ pairs belong to them and $3 \cdot 2$ to each. So at most $36$ of the $64$ elements are commutators. (It is exactly $36$, for different planes give different $D$. To see this, let $M$ be the table with the entry $u_iv_j + v_iu_j$ for *all* $i, j$. It is known from $D$, for it is symmetric and has $0$ on the diagonal. And it sends a vector $x$ to $(v \cdot x)u + (u \cdot x)v$. If $u$ and $v$ are independent, the two numbers $v \cdot x$ and $u \cdot x$ take all four pairs of values, so the values of $M$ fill the plane.)

[^sfive]: Every commutator in $S_5$ is even. An even rearrangement that is not $e$ is a cycle of three letters, a cycle of five, or a product of two exchanges without a common letter. In the first two cases put the letters round a regular triangle or pentagon, and let $r$ be the cycle, a rotation by one corner. In the third case put the four letters round a square such that the rearrangement is the half turn $r^2$, with $r$ the quarter turn. Let $s$ be a reflection. As $srs^{-1} = r^{-1}$, we get $[s, r^k] = r^{-2k}$. For three letters $[s, r] = r^{-2} = r$, for five letters $[s, r^2] = r^{-4} = r$, and for the square $[s, r] = r^{-2} = r^2$. So every even rearrangement is a single commutator. The other groups that we have met have fewer than $96$ elements.

[^ninetysix]: This is found with a computer, which counts the commutators in each group of a list of all groups with at most $96$ elements. Such a list is part of the program GAP. A group with $96$ elements in which one needs a product consists of the triples $(q, v, t)$ with $q$ in the quaternion group, $v$ in a group $\{0, a, b, c\}$ in which $x + x = 0$ for each $x$, and $t$ modulo $3$. Here $t = 1$ acts on the others by $i \to j \to k \to i$ and $a \to b \to c \to a$. Its $G'$ has $32$ elements, and $29$ of them are commutators.

:::write whole-proof proof | The smallest price, with nothing in front of you
Let $G$ be a group and $G'$ the subgroup that is generated by all commutators $[a, b] = aba^{-1}b^{-1}$. Prove that $G'$ is normal, and that for a normal subgroup $N$ the group $G/N$ is commutative if and only if $G' \subseteq N$.
+++ hint
What is $x[a, b]x^{-1}$?
+++
For $x$ in $G$ we have $x[a, b]x^{-1} = [xax^{-1}, xbx^{-1}]$, since conjugating by $x$ respects products and inverses. An element of $G'$ is a product $c_1 \cdots c_k$ of commutators, because the inverse of $[a, b]$ is $[b, a]$. So $xc_1 \cdots c_kx^{-1} = (xc_1x^{-1}) \cdots (xc_kx^{-1})$ is again a product of commutators. Hence $G'$ is normal.

Let $N$ be normal. The cosets $aN$ and $bN$ commute exactly if $abN = baN$, that is, if $ab(ba)^{-1} = [a, b]$ lies in $N$. (Here $abN = baN$ means $ab = ban$ with $n$ in $N$, and $ban = (ban(ba)^{-1})ba$, where the bracket lies in $N$.) So $G/N$ is commutative exactly if $N$ contains all commutators. As $N$ is a subgroup, this holds exactly if it contains the subgroup $G'$ that they generate.
:::

:::recall guess
This was your guess about what decides:
:::

The coset of $G'$ in which the product lies says what is possible. The order only chooses an element of this coset. If one multiplies all elements of a finite group, each once, every element of the coset occurs. For a shorter list perhaps only some of them do. For the quaternion group $G' = \{1, -1\}$. So a product of as many quaternions as you like has at most two results, and they differ only in the sign. Compare the orders of $1, -1, i, -i$ with those of $i, -i, j, -j$.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $ab = [a, b]ba$. A commutator is the price for exchanging two neighbours.
- All products of the same elements lie in one coset of $G'$, whatever the order.
- $G/N$ is commutative exactly if $N$ contains $G'$.
- A normal subgroup with commutative quotient contains $G'$, and $G'$ contains what some commutators generate. If both are the same, this is $G'$.
- Every homomorphism from $G$ to a commutative group goes through $G \to G/G'$, in exactly one way.
- A product of commutators need not be a commutator.
:::

## Problems

:::write all-elements proof | The product of all elements
Let $G$ be a finite group with an odd number of elements. Show that the product of all elements, each once and in any order, lies in $G'$.
+++ hint
Calculate in $G/G'$, and pair each element with its inverse.
+++
All orders give results in the same coset of $G'$. So it is enough to look at one order. In a group with an odd number of elements no element except $e$ is its own inverse, for such an element would generate a subgroup with two elements, and by Lagrange's theorem $2$ would divide the number of elements. So all elements except $e$ fall into pairs $g, g^{-1}$. Multiply in the order $e, g_1, g_1^{-1}, g_2, g_2^{-1}, \dots$ The product is $e$, and it lies in $G'$. So every other order gives an element of $G'$ too.
:::

:::write central proof | No commutators, no trouble
Let $N$ be a normal subgroup of $G$ that contains no commutator except $e$. Show that every element of $N$ commutes with every element of $G$.
+++ hint
Let $n$ be in $N$ and $g$ in $G$. Where does $[g, n]$ lie?
+++
$[g, n] = (gng^{-1})n^{-1}$. As $N$ is normal, $gng^{-1}$ lies in $N$, and so does $[g, n]$. By assumption it is $e$. So $gn = ng$.
:::

::problem x.grp.solvable.derived-subgroup.05
