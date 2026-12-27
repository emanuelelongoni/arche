---
id: dev.grp.cosets.product-formula.ambiguity
title: How many ways can an element of HK be written?
status: draft
trial: stage 1 gluing trial, iteration 2; see docs/vision/gluing-trial.md
checks: dev.grp.cosets.product-formula.ambiguity/checks/
mathematics: dev.grp.cosets.product-formula.ambiguity/mathematics.yaml
proof_structure: dev.grp.cosets.product-formula.ambiguity/proof-structure.yaml
purpose: >-
  For a reader who has met the product formula and one proof of it, and wants command of it:
  what the division by |H ∩ K| counts, where each hypothesis is spent, the same count in three
  coordinate systems, and the first place the count goes wrong.
raised: 2026-12-27
assumes:
  - {atom: grp.foundations.subgroup, capability: apply}
  - {atom: grp.foundations.intersection-of-subgroups, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-bijection, capability: state}
  - {atom: grp.cosets.product-formula, capability: state}
---

Take two subgroups $H$ and $K$ of a group, and multiply every element of $H$ by every element of $K$. How many different elements come out?

There are $|H| \cdot |K|$ products to form, and some of them may agree. Let us count in small cases.

::drills pairs-and-products

It is no surprise that some products agree. The surprise is [how evenly they do it][^even]: for $H = K = A_3$ each of the three elements comes up three times, and none is favoured. Is that always so? Here is a place to try other groups and other sets. Touch a product to see where else it occurs.

::live grp-cosets/own-pair show=ways begin=1

[^even]: ![even]
  The nine products of elements of $A_3$. Each element stands in the table three times.

:::pause
The words beside the table compare how often an element is written with the size of $H \cap K$. When do they agree? Take $\lbrace 0, 1, 2 \rbrace$ in $\mathbb{Z}/12$ for both $H$ and $K$, which is not a subgroup. What changes?
+++
Whenever $H$ and $K$ are subgroups, it seems: every element is then written equally often, and as often as there are elements in $H \cap K$.

With $\lbrace 0, 1, 2 \rbrace$ taken twice, the sums $0, 1, 2, 3, 4$ are written once, twice, three times, twice and once. There is no evenness, so there is no single number to compare with the size of the intersection.
:::

:::aloud
$|H \cap K|$ | the order of the intersection of H and K
$\mathbb{Z}/12$ | Z modulo twelve
:::

So there are two things to explain: why the count is even, and what $H \cap K$ has to do with it.

## One element, written twice

Suppose that one element has been written in two ways,

$$hk = h'k', \qquad h, h' \in H, \quad k, k' \in K .$$

The letters of $H$ and of $K$ are mixed on both sides. Before trying anything clever, sort them.

::drills sort-letters

Once sorted, the equation reads

$$h^{-1}h' = k\,k'^{-1} .$$

The left side is made of elements of $H$, so it lies in $H$. The right side is made of elements of $K$, so it lies in $K$. But this is one element. Call it $x$: it lies in $H \cap K$, and solving for the second way of writing gives

$$h' = hx, \qquad k' = x^{-1}k .$$

So the second way comes from the first by [passing $x$ across the gap][^gap] between the two factors. And this can always be done. Take any $x$ in $H \cap K$ and put $x x^{-1}$ in the middle of $hk$:

$$hk = (hx)(x^{-1}k) .$$

Nothing has changed, and since $x$ lies in both subgroups, $hx$ is again in $H$ and $x^{-1}k$ is again in $K$. Different $x$ give different ways, because they give different $hx$. We have found them all.

[^gap]: ![gap]
  What the first factor gains, the second gives up.

:::atom grp.cosets.product-fibres | When two products agree
Let $H$ and $K$ be subgroups of a group, with $h, h' \in H$ and $k, k' \in K$. Then $hk = h'k'$ exactly when

$$h' = hx \quad\text{and}\quad k' = x^{-1}k$$

for some $x \in H \cap K$.

So each element of the set $HK = \lbrace hk : h \in H,\ k \in K \rbrace$ can be written as such a product in [as many ways][^start] as $H \cap K$ has elements.
:::

[^start]: To match the ways with the elements of $H \cap K$, first choose one way to start from; it is matched with $e$. Start from another and the matching changes. None of the ways is the first by right.

::drills all-from-one

::live grp-cosets/own-pair show=pass begin=1

This settles both questions. We did use that $H$ and $K$ are subgroups, but only in passing. For $\lbrace 0, 1, 2 \rbrace$ the conclusion was false, so some step must break there. Here is the argument again, cut into its steps.

::drills where-subgroups

The smallest failure shows it best.

:::atom grp.cosets.false-product-formula-for-subsets.witness | A product that is not even
In the group $\lbrace e, a, a^2 \rbrace$ of order three, multiply the set $\lbrace e, a \rbrace$ by itself. The element $e$ is written once, $a^2$ is written once, and [$a$ is written twice][^uneven].
:::

[^uneven]: ![uneven]
  Four products, three elements. No number of ways serves for all of them.

## The count

Now the count takes one line. There are $|H| \cdot |K|$ pairs $(h, k)$. Sort them by their product. Each element of $HK$ receives $|H \cap K|$ of them, so

$$|H| \cdot |K| = |HK| \cdot |H \cap K| .$$

:::atom grp.cosets.finite-subgroup-product-cardinality | The size of a product
Let $H$ and $K$ be finite subgroups of a group. Then

$$|HK| = \frac{|H| \cdot |K|}{|H \cap K|} .$$
:::

Look for the hypothesis that is missing. We never asked $HK$ to be a subgroup, and [often it is not one][^notsub]. It is only a set, but a set inside $G$, so it cannot be larger than $G$. That alone is a strong condition. In a group of order $60$, let $H$ have order $20$ and $K$ order $30$. Then

$$\frac{20 \cdot 30}{|H \cap K|} \le 60 ,$$

so $H \cap K$ has at least ten elements. Two large subgroups cannot avoid each other.

[^notsub]: In $S_3$ the subgroups $\lbrace e, (1\,2) \rbrace$ and $\lbrace e, (1\,3) \rbrace$ have a product with four elements, and $4$ does not divide $6$.

::problem x.grp.cosets.product-of-subgroups.12

## What the set looks like

We have been counting pairs, and have hardly looked at $HK$ itself. What is it made of?

Fix $h$ and let $k$ run through $K$. The products fill the coset $hK$. So $HK$ is a union of cosets of $K$, one for each $h$ in $H$, and the only question is how many of them are different.

::drills cosets-in-hk

Two cosets $hK$ and $h'K$ are equal exactly when $h^{-1}h'$ lies in $K$. It lies in $H$ in any case. So they are equal exactly when it lies in $H \cap K$, which is to say, when $h$ and $h'$ lie in the same coset of $H \cap K$. [Each coset of $H \cap K$ in $H$ gives one coset of $K$ in $HK$][^slabs], and all of them arise so.

Here is $x = h^{-1}h'$ once more. Before, it was the difference between two ways of writing one element. Now it is the difference between two names of one coset.

[^slabs]: ![slabs]
  Below, $H$ cut by $H \cap K$. Above, $HK$ cut into cosets of $K$. The two elements in each lower piece give the same coset.

:::atom grp.cosets.product-formula | What a product is made of
Let $H$ and $K$ be subgroups of a group. The rule

$$h\,(H \cap K) \longmapsto hK$$

is a bijection from the cosets of $H \cap K$ in $H$ to the cosets of $K$ that make up $HK$. So $HK$ is made of $[H : H \cap K]$ cosets of $K$, no two of which overlap.
:::

When $H$ and $K$ are finite, this gives the formula again: there are $|H| / |H \cap K|$ cosets, each with $|K|$ elements. But nothing in the argument was finite. In $\mathbb{Z}$, with $H = 6\mathbb{Z}$ and $K = 15\mathbb{Z}$, the sums $h + k$ make up $3\mathbb{Z}$, and $H \cap K$ is $30\mathbb{Z}$. All four are infinite, and the division would mean nothing. Yet $3\mathbb{Z}$ is made of exactly five cosets of $15\mathbb{Z}$, because $6\mathbb{Z}$ is made of five cosets of $30\mathbb{Z}$.

::problem x.grp.cosets.product-of-subgroups.04

## Why it had to be even

We have found the formula twice, and the evenness once, by working them out. Is there a point of view from which it is no surprise?

We know one general reason for a map to take each of its values equally often. When a group acts, the elements that carry a point $p$ to a given place in its orbit form [a coset of the stabiliser of $p$][^orbit], and cosets all have the same size. So let us try to see $HK$ as an orbit. Pairs should act, $h$ on one side and $k$ on the other.

[^orbit]: If $g$ and $g'$ carry $p$ to the same place, then $g^{-1}g'$ brings $p$ back to itself.

:::pause
The first thing to try is that $(h, k)$ sends $g$ to $hgk$. Pairs are multiplied coordinate by coordinate. Is this an action of $H \times K$ on $G$?
+++
Let $(h', k')$ act first, and then $(h, k)$. The result is $h h' g\, k' k$. The product of the two pairs is $(hh', kk')$, and it sends $g$ to $hh' g\, kk'$. The letters of $K$ come out in the wrong order, so this is an action only if $K$ is abelian. In that case it is one, because then $k'k = kk'$.
:::

An inverse puts the letters back in order, since $(kk')^{-1} = k'^{-1}k^{-1}$. So let

$$(h, k) \cdot g = h\,g\,k^{-1} .$$

Now follow the point $e$. It is sent to $hk^{-1}$, and as $k$ runs through $K$ so does $k^{-1}$: the orbit of $e$ is $HK$. It stays where it is when $hk^{-1} = e$, that is, when $h = k$. And an element that is both an $h$ and a $k$ is an element of $H \cap K$.

:::atom grp.cosets.product-formula.proof-orbit-of-h-times-k | A product is an orbit
Let $H \times K$ act on $G$ by $(h, k) \cdot g = hgk^{-1}$. The orbit of $e$ is $HK$, and the stabiliser of $e$ is

$$D = \lbrace (x, x) : x \in H \cap K \rbrace .$$

So, when $H$ and $K$ are finite, $|H| \cdot |K| = |HK| \cdot |H \cap K|$.
:::

This time the evenness came first, before any two products had been compared. One thing is left to check. The orbit map sends $(h, k)$ to $hk^{-1}$, and we began with $hk$. Is it the same count?

::drills two-maps

It is: turning $k$ into $k^{-1}$ carries the one to the other.

::proofs three-ways

The same $x$ has now appeared three times: as what is passed across the gap, as the difference between two names of a coset, and as a pair that does not move $e$. The first way needs the least. The second says the most about the set: not only how large $HK$ is, but what it is made of. The third tells us why, and so it also tells us where to look when the number changes.

## Something in the middle

Let us make it change. Fix an element $g$ of the group, put it between the factors, and count the elements $hgk$. The set of them, $HgK$, is called a *double coset*. For $g = e$ it is $HK$. It is tempting to say that each element is again written $|H \cap K|$ times.

Is it?

Sorting the letters works as it did before, but now they have to be carried past $g$. Try it.

::drills past-g

The equation becomes

$$h^{-1}h' = g\,(k\,k'^{-1})\,g^{-1} .$$

The left side is still in $H$. The right side lies in $gKg^{-1}$, and it need not lie in $K$ any more. And any $x$ that lies in both can be passed across, past $g$:

$$hgk = (hx)\,g\,(g^{-1}x^{-1}g\,k) .$$

So within one double coset the count is even as before, with $H \cap gKg^{-1}$ in the place of $H \cap K$; and [from one double coset to the next it may change][^double]. When $H$ and $K$ are finite,

$$|HgK| = \frac{|H| \cdot |K|}{|H \cap gKg^{-1}|} .$$

[^double]: ![double]
  $S_3$, cut into double cosets of $H = K = \lbrace e, (1\,2) \rbrace$. In the small one each element is written twice, in the large one once.

:::atom tech.count-two-ways.false-double-coset-size.witness | Two double cosets of different sizes
In $S_3$ let $H = K = \lbrace e, (1\,2) \rbrace$. With $g = e$ we have $HgK = H$, which has two elements. With $g = (1\,3)$ we have $gKg^{-1} = \lbrace e, (2\,3) \rbrace$, which meets $H$ only in $e$, and $HgK$ has $2 \cdot 2 / 1 = 4$ elements.
:::

::live grp-cosets/own-pair show=middle begin=0

In the language of the action: $HgK$ is the orbit of $g$, and the stabiliser of $g$ need not be as large as the stabiliser of $e$. Within one orbit the count is always even. Between two orbits nothing promises it.

## What to take with you

- When $hk = h'k'$ with letters of two subgroups, sort them. What you get lies in both.
- To count a set of products, ask how often each is written. The division is allowed because the answer is the same for all of them, and that is where the subgroups are needed.
- $HK$ need not be a subgroup, but it is always made of whole cosets of $K$. This is true of infinite groups too.
- If a map takes every value equally often, look for a group that acts. The evenness is then the evenness of cosets.

:::write whole-proof proof | How often, with nothing in front of you
Let $H$ and $K$ be subgroups of a group, and let $g = hk$ with $h \in H$ and $k \in K$. Prove that $g$ can be written as such a product in exactly as many ways as $H \cap K$ has elements. Then give two subsets of a group for which the ways are not equally many for all products.
+++ hint
From $hk = h'k'$ bring the letters of $H$ to one side.
+++
Let $hk = h'k'$. Then $h^{-1}h' = kk'^{-1}$. The left side lies in $H$ and the right side in $K$, because both are subgroups. Call this element $x$. It lies in $H \cap K$, and $h' = hx$, $k' = x^{-1}k$.

Conversely let $x$ be any element of $H \cap K$. Then $hx \in H$ and $x^{-1}k \in K$, and $(hx)(x^{-1}k) = hk$. So $x \mapsto (hx, x^{-1}k)$ reaches every way to write $g$. Different $x$ give different $hx$, so it reaches each way once.

For the set $\lbrace 0, 1 \rbrace$ of integers, taken twice, the sum $1$ is written in two ways, and the sum $0$ in one.
:::

## Problems

The third is harder than the first two. The last is a question to explore, and may take more than one sitting.

::problem x.grp.cosets.product-of-subgroups.10

::problem x.grp.cosets.product-of-subgroups.13

::problem x.grp.cosets.product-of-subgroups.17

::problem x.grp.cosets.product-of-subgroups.19
