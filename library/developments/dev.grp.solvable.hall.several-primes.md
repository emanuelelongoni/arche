---
id: dev.grp.solvable.hall.several-primes
title: May one ask for the parts of several primes at once?
status: draft
commission: the reading "for-which-sets-primes-group" of the inquiry "solvable" in docs/proposals/levels/designs/solvable.yaml
mathematics: dev.grp.solvable.hall.several-primes/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A group has $60 = 4 \cdot 3 \cdot 5$ elements. By [Sylow's theorem](/read/dev.grp.sylow.existence.full-power-subgroup) it has a subgroup with $4$, one with $3$ and one with $5$ elements, whatever group it is. Now combine two of the primes, and ask for subgroups with $12$, with $15$ and with $20$ elements.

:::write guess line
There are [$13$ groups with $60$ elements][^thirteen], up to their names. In twelve of them all three subgroups exist. Which is the thirteenth, do you think, and which of the three does it have?
:::

The thirteenth is $A_5$, [the only one that is not solvable](/read/dev.grp.solvable.orders.harmless-numbers). The even permutations that fix the letter $5$ form a subgroup with $12$ elements. [But there is none with $15$ and none with $20$ elements.][^afive]

[^thirteen]: They stand in the list of small groups in the program GAP, where `NrSmallGroups(60)` gives $13$.

[^afive]: In a group with $15$ elements there is, by Sylow's theorem, only one subgroup with $3$ and one with $5$ elements. So both are normal, and the group is their product and cyclic. But no permutation of five letters needs $15$ steps to come back. In a group with $20$ elements there is only one subgroup with $5$, because their number divides $4$ and is $1$ more than a multiple of $5$. So all $20$ elements carry it to itself. But $A_5$ has $24$ cycles of five letters, so $6$ subgroups with $5$ elements. They are conjugate, so only $60 / 6 = 10$ elements carry one of them to itself.

## The parts of a number

Let $G$ be a finite group and $\pi$ a set of primes. Take from $n = |G|$ all prime factors that lie in $\pi$, as often as they occur. Their product $n_\pi$ is the *$\pi$-part* of $n$. A subgroup with $n_\pi$ elements is called a [*Hall subgroup*](/atom/grp.solvable.hall-subgroup) for $\pi$. For one prime this is a Sylow subgroup.

Can one just multiply a Sylow subgroup for one prime by one for another? Take the $42$ maps $x \mapsto ax + b$ with $a \ne 0$ on the numbers modulo $7$. A subgroup with two elements and one with three shall give one with six.

:::pause
How many subgroups with two and with three elements are there? For how many of the pairs $(A, B)$ is [the set $AB$ a subgroup][^six]?
+++
A map with $a \ne 1$ has exactly one fixed point. The maps of order two have $a = -1$, so there are seven, one for each fixed point. Those of order three have $a = 2$ or $a = 4$, so again there is one subgroup for each fixed point.

Let $U$ be a subgroup with six elements. The map that sends $x \mapsto ax + b$ to $a$ is a homomorphism, and only the seven translations go to $1$. $U$ contains none of them except $e$, since $7$ does not divide $6$. So the six elements of $U$ have the six different values of $a$, and $U$ is cyclic, as the numbers $a \ne 0$ modulo $7$ are. A map that generates $U$ has a fixed point, and all its powers fix this point too. So $U$ consists of the six maps with one common fixed point, and $A$ and $B$ must have the same fixed point. If they have, $AB$ consists of these six maps. Of the $49$ pairs only $7$ work.
:::

[^six]: It always has six elements, since $A$ and $B$ have only $e$ in common.

::live grp-solvable/pairs

*The choices have to fit together.* One must not make them one after the other without looking.

## Go down a ladder

A finite solvable group has a chain of normal subgroups $G = G_0 \supset G_1 \supset \cdots \supset G_n = \{e\}$, whose [layers $G_i/G_{i+1}$ are commutative, each with a power of a prime as number of elements](/read/dev.grp.solvable.maximal.friends-and-layers). Look for a subgroup of $G/G_1$, then of $G/G_2$, and so on. In each step one more layer $M$ is added below.

Suppose that we have a Hall subgroup of $G/M$, where $M$ is commutative and normal and its number of elements is a power of the prime $p$. [It has the form $L/M$](/read/dev.grp.homs.correspondence.subgroups-of-a-quotient) with a subgroup $L$ of $G$ that contains $M$.

:::pause
Let $p$ belong to $\pi$. What is a Hall subgroup of $G$? What is still missing if $p$ does not belong to $\pi$?
+++
If $p$ belongs to $\pi$, then $L$ itself is one. Each element of $L/M$ is a coset with $|M|$ elements, so $|L| = |L/M| \cdot |M|$, and this is $n_\pi$.

If $p$ does not belong to $\pi$, then $L$ is too large by the factor $|M|$. One needs a subgroup of $L$ that contains exactly one element from each coset of $M$.
:::

So for each layer one decides: *keep it, or cut it off.* [For $S_4$ and $\pi = \{2\}$][^ladder] one keeps $S_4/A_4$ with two elements, cuts off $A_4/V$ with three and keeps $V$ with four. This gives a subgroup with eight elements.

[^ladder]: ![ladder]
  The layers of $S_4$ from the top to the bottom. The middle one is cut off.

Keeping is easy. The whole question is whether one can cut.

## Cutting off a layer

Let $M$ be a commutative normal subgroup of the finite group $L$, and let $|M|$ and the number $m$ of its cosets have no common prime factor. We look for a subgroup $H$ with $L = MH$ and $M \cap H = \{e\}$. It is called a [*complement*](/read/dev.grp.products.complement.transversal-subgroup) of $M$.

One can choose one element from each coset. Such a choice $S$ is rarely a subgroup. *But one can compare two choices.* Let $S$ and $T$ be choices. In the coset $x$ let them contain $s_x$ and $t_x$. Then $s_xt_x^{-1}$ lies in $M$. As $M$ is commutative, the product over all cosets makes sense in any order. Call it the difference:

$$d(S, T) = \prod_x s_xt_x^{-1} .$$

:::pause
Let $g$ be in $L$, and let $gS$ be the choice that consists of the $gs$ with $s$ in $S$. Compute $d(gS, gT)$. And for $a$ in $M$ compute $d(aS, S)$.
+++
The coset $gx$ is met in $gs_x$ and in $gt_x$. So $d(gS, gT) = \prod gs_xt_x^{-1}g^{-1} = g\,d(S, T)\,g^{-1}$.

For $a$ in $M$ the elements $as_x$ and $s_x$ lie in the same coset. So each of the $m$ factors is $as_xs_x^{-1} = a$, and $d(aS, S) = a^m$.
:::

Also $d(S, T)\,d(T, U) = d(S, U)$. So let us not distinguish two choices if their difference is $e$. We say that they are of the same *kind*. By the first formula $L$ permutes the kinds.

Now the numbers come in. As $m$ and $|M|$ have no common factor, [each element of $M$ is $a^m$ for exactly one $a$ in $M$][^roots]. And $d(aS, T) = a^m\,d(S, T)$. So for any two kinds there is exactly one $a$ in $M$ that carries the first to the second.

[^roots]: If $a^m = b^m$, then $(ab^{-1})^m = e$. The order of $ab^{-1}$ divides $m$ and $|M|$, so it is $1$. So different elements have different powers $a^m$, and in a finite group all are reached.

:::pause
Fix a kind, and let $H$ be the subgroup of the elements of $L$ that carry it to itself. Why is $H$ a complement of $M$?
+++
Only $e$ in $M$ carries the kind to itself. So $M \cap H = \{e\}$.

Let $g$ be in $L$. It carries the kind to some kind, and there is an $a$ in $M$ that carries it to the same one. So $a^{-1}g$ lies in $H$, and $g$ lies in $MH$.
:::

:::atom grp.solvable.schur-zassenhaus-abelian-case | One can cut
Let $M$ be a commutative normal subgroup of a finite group $L$, and let $|M|$ and $|L/M|$ have no common prime factor. Then $M$ has a complement, and any two complements are conjugate.
:::

For the second part let $K$ be any complement. Then $K$ itself is a choice, and $kK = K$ for $k$ in $K$. So $K$ lies in the subgroup of those elements that carry the kind of $K$ to itself. Both have $m$ elements, so they are equal. As $M$ carries every kind to every other one, [these subgroups are conjugate][^stab].

[^stab]: Let $a$ carry one kind to another, and let $H$ consist of all elements that carry the first to itself. Then $aHa^{-1}$ consists of all elements that carry the second to itself.

## One for every set of primes

Now all steps of the ladder work.

:::atom grp.solvable.hall-existence | Hall's theorem
Let $G$ be a finite solvable group and $\pi$ a set of primes. Then $G$ has a Hall subgroup for $\pi$, and any two of them are conjugate.
:::

Philip Hall proved it in $1928$. We go down the ladder and show both parts together, by induction on the number of layers. Without a layer $G = \{e\}$, and there is only one subgroup. Otherwise let $M$ be the lowest layer. Then $G/M$ has one layer less, so the theorem holds for it, and we have seen how to get a Hall subgroup of $G$. For the second part let $H$ and $K$ be two of them. [In $G/M$ their images are Hall subgroups][^image], so they are conjugate there. Replace $H$ by a conjugate, so that $HM = KM$. If the prime of $M$ belongs to $\pi$, then $H = HM = KM = K$, by the number of elements. If not, $H$ and $K$ are complements of $M$ in $HM$, so they are conjugate.

[^image]: $HM/M$ has $|H| / |H \cap M|$ elements, so only primes in $\pi$ occur. Its index in $G/M$ is that of $HM$ in $G$, and it divides the index of $H$, so no prime of $\pi$ occurs in it.

So one can also count. The elements $g$ with $gHg^{-1} = H$ form a subgroup, the *normaliser* $N_G(H)$. [The number of subgroups conjugate to $H$](/read/dev.grp.actions.coset-spaces.conjugate-subgroups) is its index. In the group of the $42$ maps there are seven Hall subgroups with six elements, one for each point, but only one with $14$ and one with $21$ elements. For such a subgroup contains all seven translations, since they are the only subgroup with seven elements. So it belongs to a subgroup with $2$ or $3$ elements of the quotient, and the quotient is cyclic with six elements.

::drills hall

What about subgroups that contain only primes from $\pi$, but not all of the part?

:::pause
Let $K$ be a subgroup of the finite solvable group $G$, and let all prime factors of $|K|$ lie in $\pi$. Let $M$ be the lowest layer, and suppose that the claim holds for $G/M$, which has one layer less. Show that $K$ lies in a Hall subgroup of $G$.
+++
The number of elements of $KM/M$ is $|K| / |K \cap M|$, so all its prime factors lie in $\pi$. By assumption $KM/M$ lies in a Hall subgroup $L/M$ of $G/M$. So $K$ lies in $L$. If the prime $p$ of $M$ belongs to $\pi$, then $L$ is a Hall subgroup of $G$.

If not, let $H$ be a complement of $M$ in $L$. Look at the subgroup $KM$ of $L$. In it $K$ is a complement of $M$, and so is $H \cap KM$: [each coset of $M$ in $KM$ contains exactly one element of $H$][^slice]. So there is an $x$ with $K = x(H \cap KM)x^{-1} \subseteq xHx^{-1}$. And $xHx^{-1}$ is a Hall subgroup of $G$.
:::

[^slice]: As $L = MH$ and $M \cap H = \{e\}$, this is so for each coset in $L$. If the coset lies in $KM$, so does the element.

:::atom grp.solvable.hall-containment | Every one lies in a full one
Let $G$ be a finite solvable group and $K$ a subgroup such that all prime factors of $|K|$ lie in $\pi$. Then $K$ lies in a Hall subgroup of $G$ for $\pi$.
:::

:::atom grp.solvable.false-hall-subgroups-exist-in-every-group | Also in other groups?
Every finite group has a Hall subgroup for every set of primes.
:::

This is false, as $A_5$ shows with $15$ and $20$. [And it is false for every finite group that is not solvable](/read/dev.grp.solvable.complements.locked-up). For one prime it is true in every finite group, but our proof shows this only for solvable ones.

## What the conjugacy is good for

:::pause
Let $N$ be a normal subgroup of the finite group $G$. Let $N$ be solvable and $H$ a Hall subgroup of $N$. For $g$ in $G$, where does $gHg^{-1}$ lie? How can one undo it by an element of $N$?
+++
$gHg^{-1}$ lies in $gNg^{-1} = N$, and it has as many elements as $H$. So it is a Hall subgroup of $N$ for the same primes. Hence there is an $x$ in $N$ with $gHg^{-1} = xHx^{-1}$. So $x^{-1}g$ carries $H$ to itself.
:::

:::atom grp.solvable.hall-frattini-argument | A product with a normaliser
Let $N$ be a solvable normal subgroup of a finite group $G$, and let $H$ be a Hall subgroup of $N$. Then $G = N \cdot N_G(H)$, where $N_G(H)$ consists of the $g$ with $gHg^{-1} = H$.
:::

For example let $G = S_4$, $N = A_4$ and $H = \{e, (1\,2\,3), (1\,3\,2)\}$. The normaliser of $H$ consists of the six permutations that leave $4$ alone. And every permutation of four letters is a product of an even one and one of these.

:::write whole-proof proof | One can cut, with nothing in front of you
Let $M$ be a commutative normal subgroup of the finite group $L$ with $m$ cosets, and let $m$ and $|M|$ have no common prime factor. Prove that there is a subgroup $H$ with $L = MH$ and $M \cap H = \{e\}$.
+++ hint
Compare choices $S$ and $T$ of one element from each coset by $\prod s_xt_x^{-1}$.
+++
Consider the sets that contain exactly one element from each coset of $M$. For two of them, $S$ and $T$, let $s_x$ and $t_x$ be the elements in the coset $x$, and let $d(S, T)$ be the product of all $s_xt_x^{-1}$. These lie in the commutative group $M$. We have $d(S, T)d(T, U) = d(S, U)$, so $d(S, T) = e$ is an equivalence relation. Call its classes kinds.

For $g$ in $L$ the set $gS$ is again a choice, and $d(gS, gT) = g\,d(S, T)\,g^{-1}$. So $L$ permutes the kinds. For $a$ in $M$ we have $d(aS, S) = a^m$, since $M$ is normal and so $as_x$ lies in the coset $x$. Hence $d(aS, T) = a^md(S, T)$. The map $a \mapsto a^m$ on $M$ is a homomorphism. If $a^m = e$, the order of $a$ divides $m$ and $|M|$, so $a = e$. So the map is injective, and as $M$ is finite, it is bijective. So for all $S$ and $T$ there is exactly one $a$ in $M$ such that $aS$ is of the kind of $T$.

Fix a choice $S$, and let $H$ be the subgroup of the $g$ in $L$ for which $gS$ is of the kind of $S$. Then $M \cap H = \{e\}$. For $g$ in $L$ let $a$ in $M$ be such that $aS$ is of the kind of $gS$. Then $a^{-1}gS$ is of the kind of $S$, so $a^{-1}g$ lies in $H$ and $g$ in $MH$.
:::

:::recall guess
This was your guess about the thirteenth group:
:::

It is $A_5$. It has a subgroup with $12$ elements, and none with $15$ or $20$. The other twelve are solvable, so Hall's theorem gives all three at once, and nobody has to look at them one by one.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a finite solvable group there is a subgroup for every set of primes, with exactly their part of $|G|$. Any two for the same set are conjugate.
- One builds it layer by layer. Each layer is kept or cut off.
- To cut off a commutative layer, compare choices of one element from each coset. Fix one kind. The elements that carry this kind to itself form the complement.
- Choices for different primes must fit together. Of $49$ pairs only $7$ did.
- Let $N$ be a normal subgroup of $G$, and let every $gHg^{-1}$ with $g$ in $G$ be conjugate to $H$ by an element of $N$. Then $G = N \cdot N_G(H)$. This is so for a Hall subgroup $H$ of a finite solvable $N$.
- In $A_5$ the subgroups with $15$ and with $20$ elements are missing.
:::

## Problems

::problem x.grp.solvable.hall-theorems.18

::problem x.grp.solvable.hall-theorems.09

::problem x.grp.solvable.hall-theorems.15
