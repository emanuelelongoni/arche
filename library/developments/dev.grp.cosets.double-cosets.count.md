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
assumes:
  - {atom: grp.cosets.product-fibres, capability: apply}
  - {atom: grp.actions.orbits-partition, capability: apply}
  - {atom: grp.actions.left-coset-action-transitive, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-index, capability: apply}
  - {atom: grp.cosets.conjugate-subgroup, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
---

In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$. Take any element $g$, and multiply it by elements of $H$ on both sides. Which elements can you reach?

From $e$ one reaches only $e$ and $(1\,2)$. But from $(1\,3)$ one reaches four elements:

$$\begin{gathered} (1\,3), \qquad (1\,2)(1\,3) = (1\,3\,2), \\ (1\,3)(1\,2) = (1\,2\,3), \qquad (1\,2)(1\,3)(1\,2) = (2\,3) . \end{gathered}$$

So the group falls into [a piece of two and a piece of four][^pieces]. The cosets of a subgroup are equally large, and their size divides the order of the group. These pieces are not equal, and four does not divide six. What decides how large a piece is?

[^pieces]: ![pieces]
  The large piece consists of two left cosets of $H$.

## With an element in the middle

:::atom grp.cosets.double-coset | A double coset
Let $H$ and $K$ be subgroups of a group $G$, and let $g$ be an element of $G$. The *double coset* of $g$ is

$$HgK = \lbrace hgk : h \in H,\ k \in K \rbrace .$$

If $K = \lbrace e \rbrace$, it is the coset $Hg$. If $H = \lbrace e \rbrace$, it is the coset $gK$. If $g = e$, it is the product $HK$.
:::

There are $|H| \cdot |K|$ pairs $(h, k)$. How many elements do they give?

::check check-01

The number of pairs is the same for each $g$. So if a piece is small, its elements must be written in many ways. For the product $HK$ we know the answer: every element is written in $|H \cap K|$ ways, because an element of $H \cap K$ can be passed from one factor to the other. Now $g$ stands in between.

:::pause
Let $hgk = h'gk'$. Bring $h$ and $h'$ to one side, and everything else to the other. Which element $x$ of $H$ do you find, and what does the other side say about it?
+++
Let $x = h^{-1}h'$. It lies in $H$. The equation gives

$$x = g\,(kk'^{-1})\,g^{-1} .$$

So $x$ also lies in the conjugate $gKg^{-1}$.
:::

An element that is to pass from $H$ to $K$ has to pass through $g$, and on the way it is conjugated.

::check check-02

:::atom grp.cosets.double-coset-fibres | The ways to write an element of $HgK$
Fix $g$. Every element of $HgK$ can be written as $hgk$, with $h$ in $H$ and $k$ in $K$, in exactly

$$|H \cap gKg^{-1}|$$

ways. If $H$ and $K$ are finite, then

$$|HgK| = \frac{|H| \cdot |K|}{|H \cap gKg^{-1}|} .$$
:::

Let us call $H \cap gKg^{-1}$ the overlap at $g$. A piece is small if the overlap is large. In the opening example $K$ is $H$. At $e$ the overlap is $H$ itself, with two elements. At $(1\,3)$ the conjugate is $\lbrace e, (2\,3) \rbrace$, and the overlap is $\lbrace e \rbrace$. The sizes are $4/2$ and $4/1$.

Any element of $HgK$ can take the place of $g$, and gives the same double coset. So the number of elements in the overlap must stay the same. What about the overlap itself?

::check check-03

::check check-04

Within one double coset the overlaps are conjugate, and so they are equally large. In two different double cosets they need not be.

## Why the pieces do not meet

The two pieces of $S_3$ have no element in common. Is it always so? For cosets this needed a proof. Here we can get it from an action.

:::atom grp.actions.double-cosets | Two groups move $G$
The group of pairs $H \times K$ acts on the set $G$: the pair $(h, k)$ carries $x$ to $hxk^{-1}$. The orbit of $g$ is $HgK$. So the double cosets cut $G$ into disjoint pieces.
:::

:::pause
Why $k^{-1}$, and not $k$?
+++
Let $(h', k')$ move first and then $(h, k)$. The result is $hh'xk'^{-1}k^{-1} = (hh')x(kk')^{-1}$. That is what the product $(hh', kk')$ does, as it should be. Without the inverse one would get $hh'xk'k$, and $k$ and $k'$ would stand in the wrong order.

The orbit is the same, since $k^{-1}$ runs through $K$ when $k$ does.
:::

In this action the overlap appears again.

::check check-05

Orbits of one action may have different sizes. So there is no reason why double cosets should be equally large. That the cosets of a subgroup are, had to be proved: multiplication by a suitable element of $G$ carries one coset $gK$ to any other. But it carries $HgK$ to $aHgK$, and this need not be a double coset of $H$ and $K$.

There is a second way to see a double coset as an orbit. The set $HgK$ consists of the left cosets $hgK$. These are the cosets to which the elements of $H$ carry $gK$.

:::atom grp.actions.orbits-on-cosets-are-double-cosets | A subgroup moves the cosets of another
Let $H$ act on the left cosets of $K$ by $h \cdot gK = hgK$. The cosets in the orbit of $gK$ fill the double coset $HgK$.

The stabiliser of $gK$ in $H$ is $H \cap gKg^{-1}$. So the orbit has $[H : H \cap gKg^{-1}]$ cosets.
:::

In $S_3$ each coset of $\lbrace e, (1\,2) \rbrace$ can be named by the number to which its elements send $3$. The elements $e$ and $(1\,2)$ leave $3$ in its place and exchange $1$ and $2$, or leave them. So there is an orbit of one coset and an orbit of two. These are the two pieces.

::check check-06

## A sum instead of a product

For cosets we have $|G| = [G : K] \cdot |K|$, because all pieces are equally large. Now each piece needs its own term.

:::atom grp.cosets.double-coset-counting | Counting by double cosets
Let $R$ contain one element from each double coset of $H$ and $K$ in $G$. If $G$ is finite, then

$$|G| = \sum_{g \in R} \frac{|H| \cdot |K|}{|H \cap gKg^{-1}|} .$$

If only $[G : K]$ is finite, one can still count cosets of $K$:

$$[G : K] = \sum_{g \in R} [H : H \cap gKg^{-1}] .$$
:::

A sum tells us less than a product. But together with what we know of its terms it may be enough.

::check check-07

What do we know of a single term? The piece $HgK$ consists of whole left cosets of $K$. In the same way it consists of whole right cosets of $H$. So its size is a multiple of $|K|$ and of $|H|$.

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
:::

::check check-08

## What to take with you

- When you have counted the products of two things, put something between them and count again. The old argument may still work, and it shows where the new element enters. Here $K$ became $gKg^{-1}$.
- If a set is cut into pieces, ask whether something carries each piece to each other one. If nothing does, the pieces may differ in size, and you have to add.
- A double coset is an orbit: of $H \times K$ on the elements of $G$, or of $H$ on the cosets of $K$. The second picture has fewer points and is often the better one.

## Problems

::problem x.tech.count-two-ways.09

::problem x.grp.actions.actions-on-cosets.17
