---
id: dev.grp.cosets.double-cosets.count
title: In how many ways can an element of a double coset be written?
status: draft
commission: double-cosets in docs/proposals/levels/designs/index.yaml
checks: dev.grp.cosets.double-cosets.count/checks/
proof_structure: dev.grp.cosets.double-cosets.count/proof-structure.yaml
purpose: >-
  For a reader who has counted the ways to write an element of HK: the same count with a fixed element between the two
  factors, why the answer now depends on that element, and how the group is a sum of pieces that need not be equal.
raised: 2026-12-27
assumes:
  - {atom: grp.cosets.product-fibres, capability: apply}
  - {atom: grp.actions.orbits-partition, capability: apply}
  - {atom: grp.actions.left-coset-action-transitive, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-index, capability: apply}
  - {atom: grp.cosets.conjugate-subgroup, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
---

In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$. Take any element $g$, and multiply it by elements of $H$ on both sides. Which elements can you reach? (In a product of permutations the right one acts first.)

From $e$ one reaches only $e$ and $(1\,2)$. But from $(1\,3)$ one reaches four elements:

$$\begin{gathered} (1\,3), \qquad (1\,2)(1\,3) = (1\,3\,2), \\ (1\,3)(1\,2) = (1\,2\,3), \qquad (1\,2)(1\,3)(1\,2) = (2\,3) . \end{gathered}$$

If one starts from another element of the group, one reaches the same two or the same four. So the group falls into [a piece of two and a piece of four][^pieces]. The cosets of a subgroup are equally large, and their size divides the order of the group. These pieces are not equal, and four does not divide six. What decides how large a piece is?

:::write guess short | A guess
There are $2 \cdot 2$ ways to choose the two factors. From $(1\,3)$ they give four elements, from $e$ only two. What do $e$ and $(1\,3)$ do differently? Say what you suspect, even if it is vague.
:::

[^pieces]: ![pieces]
  The large piece consists of two left cosets of $H$, those of $(1\,3)$ and of $(2\,3)$.

## With an element in the middle

:::atom grp.cosets.double-coset | A double coset
Let $H$ and $K$ be subgroups of a group $G$, and let $g$ be an element of $G$. The *double coset* of $g$ is

$$HgK = \lbrace hgk : h \in H,\ k \in K \rbrace .$$

If $K = \lbrace e \rbrace$, it is the coset $Hg$. If $H = \lbrace e \rbrace$, it is the coset $gK$. If $g = e$, it is the product $HK$.
:::

:::aloud
$HgK$ | H g K
:::

::drills what-it-contains

There are $|H| \cdot |K|$ pairs $(h, k)$. How many elements do they give?

If $H$ and $K$ are finite, the number of pairs is the same for each $g$. So if a piece is small, its elements must on the average be written in many ways. For the product $HK$, where $g = e$, we [know the answer](/atom/grp.cosets.product-fibres): every element is written in $|H \cap K|$ ways, because an element of $H \cap K$ can be passed from one factor to the other. Now $g$ stands in between.

:::pause
Let $hgk = h'gk'$. Bring $h$ and $h'$ to one side, and everything else to the other. Which element $x$ of $H$ do you find, and what does the other side say about it?
+++
Let $x = h^{-1}h'$. It lies in $H$. The equation gives

$$x = g\,(kk'^{-1})\,g^{-1} .$$

So $x$ also lies in the conjugate $gKg^{-1}$.
:::

An element that is to pass from $H$ to $K$ has to pass through $g$, and on the way [it is conjugated][^passing].

[^passing]: ![passing]
  To carry $x$ from the left of $g$ to the right, write $xg = g\,(g^{-1}xg)$. So $hx \cdot g \cdot k = h \cdot g \cdot (g^{-1}xg)\,k$.

So $x$ determines the second expression: $h' = hx$, and $k'$ is found from the equation. And every $x$ in $H \cap gKg^{-1}$ gives one: the pair $(hx,\ g^{-1}x^{-1}g\,k)$ lies in $H \times K$, its product is again $hgk$, and different $x$ give different pairs. There are as many expressions as there are elements $x$.

:::atom grp.cosets.double-coset-fibres | The ways to write an element of $HgK$
Fix $g$. Every element of $HgK$ can be written as $hgk$, with $h$ in $H$ and $k$ in $K$, in exactly

$$|H \cap gKg^{-1}|$$

ways. If $H$ and $K$ are finite, then

$$|HgK| = \frac{|H| \cdot |K|}{|H \cap gKg^{-1}|} .$$
:::

Let us call $H \cap gKg^{-1}$ the overlap at $g$. If $H$ and $K$ are finite, a piece is small when the overlap is large. In the opening example $K$ is $H$. At $e$ the overlap is $H$ itself, with two elements. At $(1\,3)$ the conjugate is $\lbrace e, (2\,3) \rbrace$, and the overlap is $\lbrace e \rbrace$. The sizes are $4/2$ and $4/1$.

:::aloud
$gKg^{-1}$ | g K g inverse
$H \cap gKg^{-1}$ | the intersection of H with g K g inverse
:::

Any element $agb$ of $HgK$, with $a$ in $H$ and $b$ in $K$, can take the place of $g$. It gives the same double coset, since $Ha = H$ and $bK = K$. So if $H$ and $K$ are finite, the number of elements in the overlap must stay the same. What about the overlap itself?

::drills overlap-moves

Here $HgK$ is all of $S_3$ for each of the three $g$. It is one double coset, and yet the overlap changes. How does it change?

::drills overlap-conjugate

Within one double coset the overlaps are conjugate, and so they are equally large. In two different double cosets they need not be.

::live grp-cosets/own-pair show=middle begin=0

:::recall guess
The answer is one subgroup, and it is made from $H$, $K$ and $g$. Which one is it?
:::

## Why the pieces do not meet

The two pieces of $S_3$ have no element in common. Is it always so? For cosets this needed a proof. Here we can get it from an action.

:::atom grp.actions.double-cosets | Two groups move $G$
The group of pairs $H \times K$ acts on the set $G$: the pair $(h, k)$ carries $x$ to $hxk^{-1}$. The orbit of $g$ is $HgK$. So the double cosets cut $G$ into disjoint pieces.
:::

:::pause
Why $k^{-1}$, and not $k$?
+++
Let $(h', k')$ move first and then $(h, k)$. The result is $hh'xk'^{-1}k^{-1} = (hh')x(kk')^{-1}$. That is what the product $(hh', kk')$ does, as it should be. Without the inverse one would get $hh'xk'k$, and $k$ and $k'$ would stand in the wrong order. This matters if $K$ is not abelian.

The orbit of $g$ is still $HgK$, since $k^{-1}$ runs through $K$ when $k$ does.
:::

:::pause
Which pairs $(h, k)$ leave $g$ in its place, and how many are there?
+++
The equation $hgk^{-1} = g$ says $k = g^{-1}hg$. So $h$ can be any element of $H$ for which $g^{-1}hg$ lies in $K$, that is, any element of $H \cap gKg^{-1}$. Then $k$ is known. So there is one pair for each element of the overlap.
:::

So the stabiliser of $g$ has as many elements as the overlap at $g$. If $H$ and $K$ are finite, the number of pairs divided by this is the size of the orbit, and we have found the formula for $|HgK|$ a second time.

Orbits of one action may have different sizes. So there is no reason why double cosets should be equally large. That the cosets of a subgroup are, had to be proved: multiplication by a suitable element $a$ of $G$ carries a coset $gK$ to any other. But it carries $HgK$ to $aHgK$, and this need not be a double coset of $H$ and $K$. In $S_3$, with $H = K = \lbrace e, (1\,2) \rbrace$, the coset $(1\,3)H$ is no double coset.

There is a second way to see a double coset as an orbit. The set $HgK$ is the union of the left cosets $hgK$. These are the cosets to which the elements of $H$ carry $gK$.

:::atom grp.actions.orbits-on-cosets-are-double-cosets | A subgroup moves the cosets of another
Let $H$ act on the left cosets of $K$ by $h \cdot gK = hgK$. The cosets in the orbit of $gK$ fill the double coset $HgK$.

An element $h$ of $H$ leaves $gK$ in its place exactly when $g^{-1}hg$ lies in $K$. So the stabiliser of $gK$ in $H$ is $H \cap gKg^{-1}$, and the orbit has $[H : H \cap gKg^{-1}]$ cosets.
:::

In $S_3$ each left coset of $\lbrace e, (1\,2) \rbrace$ [can be named][^names] by the number to which its elements send $3$, for $gH = g'H$ says that $g^{-1}g'$ leaves $3$ in its place. And $hgH$ is named by $h(g(3))$. Both elements of $H$ leave $3$ in its place, and $(1\,2)$ exchanges $1$ and $2$. So there is an orbit of one coset and an orbit of two. These are the two pieces.

::drills points

[^names]: ![names]
  The three cosets, named by $1$, $2$ and $3$. The arrows show what $(1\,2)$ does to them. The dark one, named $3$, is $H$ itself.

## A sum instead of a product

For cosets we have $|G| = [G : K] \cdot |K|$, because all pieces are equally large. Now each piece needs its own term.

:::atom grp.cosets.double-coset-counting | Counting by double cosets
Let $R$ consist of exactly one element from each double coset of $H$ and $K$ in $G$. If $G$ is finite, then

$$|G| = \sum_{g \in R} \frac{|H| \cdot |K|}{|H \cap gKg^{-1}|} .$$

If only $[G : K]$ is finite, one can still count cosets of $K$:

$$[G : K] = \sum_{g \in R} [H : H \cap gKg^{-1}] .$$
:::

A sum tells us less than a product. But we also know something about its terms, and this may be enough to find them all.

::drills sum

What do we know of a single term? The piece $HgK$ consists of whole left cosets of $K$. In the same way it consists of [whole right cosets of $H$][^grid]. So its size is a multiple of $|K|$ and of $|H|$.

[^grid]: ![grid]
  The large piece of the opening example, where $H = K$. Each row is a left coset of $H$, each column a right coset.

:::atom grp.cosets.double-coset-size-divisibility | The size of one piece
Let $H$ and $K$ be finite. Then $|HgK|$ is a multiple of $|H|$ and of $|K|$, and it divides $|H| \cdot |K|$.
:::

:::atom grp.cosets.false-double-coset-size-divides-order | Lagrange for double cosets?
*"In a finite group the size of every double coset divides the order of the group."*

We began with a piece of four elements in a group of six.
:::

:::pause
Suppose that $K$ is normal in $G$. What can you say about the sizes? And if $H$ is normal?
+++
If $K$ is normal, then $gKg^{-1} = K$. Every overlap is $H \cap K$, so all pieces have the same size.

If $H$ is normal, then $H = gHg^{-1}$, and the overlap at $g$ is $gHg^{-1} \cap gKg^{-1} = g(H \cap K)g^{-1}$. This may change with $g$, but it always has as many elements as $H \cap K$. So again all pieces have the same size.

This was for finite $H$ and $K$. One can also see it without counting, and then it is true in every group. If $K$ is normal, then $HgK = HKg$, and if $H$ is normal, then $HgK = gHK$. So every piece is carried to $HK$ by multiplication with a suitable element.
:::

::drills sizes

## What to take with you

- When an argument works for a product $hk$, try it for $hgk$. Carry the argument through and see where $g$ enters. In the count it changed $K$ into $gKg^{-1}$, and nothing else.
- If a set is cut into pieces, ask whether something carries each piece to each other one. If nothing does, the pieces may differ in size, and you have to add.
- A double coset can be seen in two ways through an action: as an orbit of $H \times K$ on the elements of $G$, or as the union of the cosets in one orbit of $H$ on the cosets of $K$. If $G$ is finite and $K$ has more than one element, there are fewer points to follow in the second picture.

:::write whole-proof proof | A proof from memory
Let $H$ and $K$ be finite subgroups of a group $G$, and let $g$ be in $G$. Prove that $|HgK| = |H|\,|K| \,/\, |H \cap gKg^{-1}|$.
+++ hint
How many pairs $(h', k')$ give the same element $hgk$ as a given pair?
+++
Send each pair $(h, k)$ in $H \times K$ to $hgk$. The image is $HgK$. We count the pairs that go to the same element as a given pair $(h, k)$.

Let $h'gk' = hgk$, and let $x = h^{-1}h'$. Then $x$ lies in $H$, and $x = g(kk'^{-1})g^{-1}$ lies in $gKg^{-1}$. Moreover $h' = hx$ and $k' = g^{-1}x^{-1}g\,k$, so $x$ determines the pair.

Conversely let $x$ lie in $H \cap gKg^{-1}$. Then $h' = hx$ lies in $H$, and $k' = g^{-1}x^{-1}g\,k$ lies in $K$, because $g^{-1}xg$ does. And $h'gk' = hx \cdot g \cdot g^{-1}x^{-1}g\,k = hgk$. Different $x$ give different $h'$.

So each element of $HgK$ comes from exactly $|H \cap gKg^{-1}|$ pairs. There are $|H|\,|K|$ pairs, and this gives the formula.
:::

## Problems

::problem x.tech.count-two-ways.09

::problem x.grp.actions.actions-on-cosets.17
