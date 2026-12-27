---
id: dev.grp.cosets.transversals.coordinates
title: What does one gain by choosing a point in every coset?
status: draft
commission: transversals in docs/proposals/levels/designs/fibres.yaml
purpose: >-
  For a reader who knows cosets and Lagrange's theorem: how one chosen element in each coset gives every element of the
  group two coordinates, how such choices multiply along a chain of subgroups, and what keeps the coordinates from
  multiplying as the elements do.
raised: 2026-12-27
assumes:
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.left-cosets-partition, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
---

It is ten to ten. In twenty-five minutes, what time is it?

One adds the minutes, $50 + 25 = 75$, and gets a number that no clock shows. So sixty of them [turn into an hour][^clock], and it is a quarter past ten.

[^clock]: ![clock]
  Each row is an hour, and each column a number of minutes. The dots are five minutes apart. Five steps to the right from $9{:}50$ lead over the edge and into the next row.

Counted in minutes from midnight, the times are integers, and the whole hours are the subgroup $H = 60\mathbb{Z}$. Its cosets are the times with the same number of minutes past the hour. In each coset we have picked one number to stand for it, the one from $0$ to $59$. Then every integer is a picked number plus a whole number of hours, in one way only.

Nobody forced us to pick these. What does it bring to pick at all?

:::write guess line | Could one pick better?
You may pick any sixty numbers, one from each coset. Could one pick them so well that the sum of two picked numbers is always a picked number, and nothing ever has to be carried? What is your guess?
:::

## Two coordinates

Let $H$ be a subgroup of any group $G$. The cosets of $H$ cut $G$ into pieces, and each piece is a copy of $H$. To name an element, one can say in which piece it lies, and where in the piece. The second is only possible once each piece has a marked point to start from.

:::pause
Mark an element $t$ in the coset $gH$. How do you say where $g$ lies, seen from $t$?
+++
Since $g$ lies in $tH$, it is $th$ for some $h$ in $H$, and $h = t^{-1}g$ is the only one that will do. So $h$ tells where $g$ lies.
:::

If two points of one coset were marked, an element would get two names. If none were, it would get no name. If exactly one is, then $t$ is the marked point of $gH$ and $h$ is $t^{-1}g$, so the name is unique. This is what we ask for.

:::atom grp.cosets.transversal | Transversal
Let $H$ be a subgroup of $G$. A *left transversal* of $H$ in $G$ is a set $T \subseteq G$ that contains exactly one element of each left coset $gH$. A *right transversal* contains exactly one element of each right coset $Hg$.
:::

:::aloud
$g = th$ | g is t times h
$T \subseteq G$ | T is a subset of G
:::

:::atom grp.cosets.transversal-unique-factorisation | Every element in one way
A set $T \subseteq G$ is a left transversal of $H$ exactly when every $g$ in $G$ can be written $g = th$ with $t \in T$ and $h \in H$ in one way only.
:::

So the definition asks for just what is needed: one point in each coset means one name for each element. We have shown one half. For the other half, suppose that every $g$ has exactly one name $th$. The names tell us that $g$ lies in $tH$, so each coset contains some $t$. And if $t$ and $t'$ lie in the same coset, then $t' = th$ for some $h$. So $t'$ has the names $t' \cdot e$ and $t \cdot h$, and they must agree. Hence $t = t'$.

One may always choose. If there are infinitely many cosets and no rule picks the points, one needs the axiom of choice for it. For the integers there is a rule, and it is division with remainder.

::live grp-cosets/own-points groups=s3,z12,d4z

::drills two-names

## A choice inside a choice

A calendar does not stop at hours. Days consist of hours and hours of minutes, and a time is a day, an hour from $0$ to $23$, and a minute. Here there are two subgroups, one inside the other, the whole days in the whole hours. What happens in general?

Let $K \le H \le G$. Each coset of $H$ is a union of [cosets of $K$][^nested].

[^nested]: ![nested]
  One coset of $H$ for each $s$. In it, one coset of $K$ for each $t$. The dark dots are the products $st$.

:::atom grp.cosets.coset-map-through-a-subgroup | The small cosets in a large one
Let $K \le H \le G$ and $g \in G$. The cosets of $K$ that lie in $gH$ are the $ghK$ with $h \in H$. Different cosets $hK$ in $H$ give different cosets $ghK$, so $hK \mapsto ghK$ is a bijection from the cosets of $K$ in $H$ to the cosets of $K$ in $gH$.
:::

For every element of $gH$ is some $gh$, and from $ghK = gh'K$ one can cancel $g$.

So a choice of points in $H$ can be carried into every coset of $H$. For this one needs a point in that coset to start from, and that is the first choice.

:::atom grp.cosets.transversal-product | Transversals multiply
Let $K \le H \le G$. Let $S$ be a left transversal of $H$ in $G$, and $T$ a left transversal of $K$ in $H$. Then the products $st$ with $s \in S$ and $t \in T$ are all different, and together they form a left transversal of $K$ in $G$.
:::

:::pause
Prove it with the unique names, without looking at cosets.
+++
Take $g$ in $G$. It is $sh$ for exactly one $s$ in $S$ and $h$ in $H$. And this $h$ is $tk$ for exactly one $t$ in $T$ and $k$ in $K$. So $g = stk$, and $s$, $t$ and $k$ are determined by $g$.

If $st = s't'$, then this element has the names $s \cdot t \cdot e$ and $s' \cdot t' \cdot e$, so $s = s'$ and $t = t'$. Hence the products are all different, and every $g$ is a product $st$ times an element of $K$ in one way only.
:::

::drills along-a-chain

When the numbers are finite, counting both sides gives $[G : K] = [G : H]\,[H : K]$. But we have more than the count. We have the elements.

Let us try this on the permutations of $1, 2, 3, 4$. We multiply them from right to left. Those that leave $4$ in place form a subgroup, and we call it $S_3$. In it lies $S_2$, made of the permutations that also leave $3$ in place.

:::pause
When do two permutations $\sigma$ and $\tau$ lie in the same left coset of $S_3$ in $S_4$? Find a transversal that is easy to remember.
+++
Exactly when $\sigma^{-1}\tau$ leaves $4$ in place, and that says $\sigma(4) = \tau(4)$. So there are four cosets, one for each place to which $4$ can go. The transposition $(i\,4)$ sends $4$ to $i$. A transversal is $\lbrace (1\,4), (2\,4), (3\,4), e \rbrace$.
:::

In the same way $\lbrace (1\,3), (2\,3), e \rbrace$ is a transversal of $S_2$ in $S_3$, and $S_2 = \lbrace e, (1\,2) \rbrace$. So every permutation of four things is a product $abc$ in one way only, with

$$\begin{aligned} a &\in \lbrace (1\,4), (2\,4), (3\,4), e \rbrace, \\ b &\in \lbrace (1\,3), (2\,3), e \rbrace, \\ c &\in \lbrace (1\,2), e \rbrace . \end{aligned}$$

:::pause
Find $a$, $b$ and $c$ for the permutation $\sigma = (1\,2\,3\,4)$.
+++
$\sigma$ sends $4$ to $1$, so $a = (1\,4)$. What is left is $a^{-1}\sigma = (1\,4)(1\,2\,3\,4) = (1\,2\,3)$. This sends $3$ to $1$, so $b = (1\,3)$. What is left is $(1\,3)(1\,2\,3) = (1\,2)$. Hence

$$(1\,2\,3\,4) = (1\,4)(1\,3)(1\,2) .$$
:::

There are $4 \cdot 3 \cdot 2 = 24$ such products, as many as there are permutations. And we have learned on the way that a permutation of four things needs at most three transpositions. To find them we put $4$ right first, then $3$, then $2$. So this is a way to [sort][^sort].

[^sort]: ![sort]
  Four choices, then three, then two. The dark path is $(1\,2\,3\,4)$.

::drills three-factors

## Products without repetition

Let $H$ and $K$ now be two subgroups, neither in the other. The products $hk$ usually repeat, for an element $x$ of $H \cap K$ can move from one factor to the other, as $hk = (hx)(x^{-1}k)$. Choosing points puts an end to this.

:::atom grp.cosets.product-through-transversals | Each product once
Let $H$ and $K$ be subgroups of $G$, and $T$ a left transversal of $H \cap K$ in $H$. Then every element of $HK$ can be written $tk$ with $t \in T$ and $k \in K$ in one way only.

So if $H$ and $K$ are finite, $|HK| = [H : H \cap K] \cdot |K|$.
:::

:::pause
Why does every product $hk$ have such a form, and why only one?
+++
Write $h = tx$ with $t \in T$ and $x \in H \cap K$. Then $hk = t(xk)$, and $xk$ lies in $K$.

Now let $tk = t'k'$. Then $t^{-1}t' = kk'^{-1}$. The left side lies in $H$ and the right side in $K$, so both lie in $H \cap K$. Hence $t$ and $t'$ are in the same coset of $H \cap K$. As $T$ contains only one element of it, $t = t'$, and then $k = k'$.
:::

::drills each-once

Take the symmetries $D$ of a square with the corners $1, 2, 3, 4$ in order, and again the permutations $S_3$ that leave $4$ in place. The numbers are $8$ and $6$, and $D \cap S_3 = \lbrace e, (1\,3) \rbrace$. In $S_3$ the three rotations $e$, $(1\,2\,3)$, $(1\,3\,2)$ form a left transversal of $\lbrace e, (1\,3) \rbrace$. So the $3 \cdot 8 = 24$ products of one of the three with a symmetry of the square are all different, and they are all of $S_4$.

## What the coordinates do not do

Back to the clock. The sum of two picked numbers need not be a picked number. In general, let $T$ be a left transversal and multiply two elements given by their names:

$$(th)(t'h') = t\,(h\,t')\,h' .$$

To read off the name of the product, one must first write $ht'$ with the point in front, and then the product of two points as a point times an element of $H$. The second step is the carrying. It would never happen if $T$ were a subgroup.

:::recall guess
This is what you guessed about the clock.
:::

:::pause no
Is there a transversal of $60\mathbb{Z}$ in $\mathbb{Z}$ that is a subgroup? You may pick any sixty numbers, one from each coset.
+++
A transversal has sixty elements, so it contains some $x \neq 0$. If the sum of two of its elements were always one of them, it would contain $x, 2x, 3x, \dots$, which are infinitely many. So no transversal is a subgroup, and there is no way to tell the time without carrying.
:::

Sometimes there is one. For a subgroup of index $2$ it is easy to find out.

:::atom grp.products.eg-which-transversals-are-subgroups | Two cosets
Let $N$ be a subgroup of index $2$ in $G$. The transversals of $N$ that are subgroups are the sets $\lbrace e, x \rbrace$ with $x \notin N$ and $x^2 = e$.

- In $\mathbb{Z}/4$ with $N = \lbrace 0, 2 \rbrace$ there is none.
- In $\mathbb{Z}/6$ with $N = \lbrace 0, 2, 4 \rbrace$ there is one, $\lbrace 0, 3 \rbrace$.
- In $S_3$ with $N = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ there are three, one for each transposition.
:::

For a transversal that is a subgroup must contain $e$, which is the point it has in $N$, and one $x$ outside $N$. Then $x^2$ is $e$ or $x$, and $x^2 = x$ would mean $x = e$. So $x^2 = e$. Conversely, if $x \notin N$ and $x^2 = e$, then $\lbrace e, x \rbrace$ is a subgroup with one point in each of the two cosets. In [$\mathbb{Z}/4$][^four] each element outside $N$ gives $2$ when it is doubled.

[^four]: ![four]
  Two cosets in each group, the subgroup $N$ on the left. An arc joins $x$ to $x^2$, or to $2x$ if we write a sum. A dark dot outside $N$ goes to the neutral element.

::live grp-cosets/own-points show=carry groups=z12,z8,z4,z6,s3,a3

::drills without-carrying

The sizes do not decide how many there are: $\mathbb{Z}/6$ and $S_3$ have the same size, and so have the two subgroups.

:::pause
Suppose that a transversal $T$ of $H$ is a subgroup, as $\lbrace e, (1\,2) \rbrace$ is for $H = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ in $S_3$. Then nothing is carried. Do the coordinates now multiply one by one, so that $(th)(t'h') = (tt')(hh')$?
+++
Not in general, because $h$ still has to pass $t'$. In $S_3$ take $t = e$, $h = (1\,2\,3)$, $t' = (1\,2)$ and $h' = e$. If the rule held, we would have $(1\,2\,3)(1\,2) = (1\,2)(1\,2\,3)$. But the left side is $(1\,3)$ and the right side is $(2\,3)$.

If the elements of $T$ commute with those of $H$, the rule holds.
:::

## Left and right

We have put the chosen point in front, as $th$. With right cosets it stands behind, as $ht$. Can one use the same points for both?

*A left transversal is also a right transversal.* This is false. In $S_3$ take $H = \lbrace e, (1\,2) \rbrace$ and

$$T = \lbrace e, (1\,3), (1\,3\,2) \rbrace .$$

:::atom grp.cosets.false-left-transversal-is-right-transversal.witness | One side only
This $T$ contains one element of each left coset of $H$. But $(1\,3)$ and $(1\,3\,2)$ lie in the same right coset, $H(1\,3) = \lbrace (1\,3), (1\,3\,2) \rbrace$, and no element of $T$ lies in the right coset $\lbrace (2\,3), (1\,2\,3) \rbrace$.
:::

The number of cosets is the same on both sides, but [the cosets themselves can differ][^sides], as here. With some care one point can serve for both: $\lbrace e, (1\,3), (2\,3) \rbrace$ is a transversal on the left and on the right. What one can always do is to invert. If $g^{-1} = th$, then $g = h^{-1}t^{-1}$. So the inverses of the points in a left transversal form a right transversal.

[^sides]: ![sides]
  The four elements of $S_3$ outside $H$. The rows are left cosets, the columns right cosets. The dark dots are those of $T$: one in each row, but both in one column.

::live grp-cosets/own-points show=sides groups=s3,d4s,z12

::drills both-sides

## What to take with you

- One point in each coset gives every element a name $th$, and only one. A proof about all of $G$ can then go through the names.
- For a chain of subgroups, choose step by step and multiply. The large step comes first.
- If something is written in too many ways, find what can move from one factor to the other, here $H \cap K$, and choose one element from each of its cosets in $H$.
- Do not expect the names to multiply like the elements. Ask two things: is the product of two chosen points again chosen, and do the points commute with $H$?

:::write whole-proof proof | One name each, with nothing in front of you
Let $H$ be a subgroup of a group $G$, and let $T$ be a subset of $G$. Prove that $T$ contains exactly one element of each left coset of $H$ if and only if every $g$ in $G$ is $th$ with $t \in T$ and $h \in H$ in exactly one way.
+++ hint
Translate "$g = th$ for some $h$ in $H$" into a statement about cosets.
+++
That $g = th$ for some $h$ in $H$ says that $g \in tH$, or that $t$ lies in the coset $gH$. If so, $h$ is $t^{-1}g$, and there is no choice for it. So the ways to write $g$ as $th$ correspond to the elements of $T$ in the coset $gH$.

Hence every $g$ has exactly one name if and only if every coset $gH$ contains exactly one element of $T$.
:::

## Problems

::problem x.grp.cosets.cosets.11

::problem x.grp.cosets.index.09

::problem x.grp.order.well-defined-map.11

::problem x.grp.cosets.index.15
