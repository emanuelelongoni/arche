---
id: dev.grp.foundations.subgroup-tests.what-to-check
title: How does one recognise a subgroup?
status: draft
commission: test in docs/proposals/levels/designs/subgroups.yaml
purpose: >-
  For a reader who knows the laws of a group and the order of an element: what has to be checked before a subset may be
  called a subgroup, why one condition can replace three, why products are enough in a finite set, and what happens to
  two subgroups when one takes what they have in common, or takes them together.
raised: 2026-12-27
assumes:
  - {atom: grp.foundations.group, capability: apply}
  - {atom: grp.foundations.inverse-of-product, capability: apply}
  - {atom: grp.foundations.order-of-element, capability: apply}
  - {atom: grp.zoo.s3, capability: apply}
  - {atom: ring.residues.classes, capability: apply}
---

Add two positive integers, and the sum is positive again. But the positive integers do not form a group under addition. There is no $0$ among them. Put $0$ in, and it is still not a group, for $1$ has no negative there.

Now add on a clock. The hours $0, 1, \dots, 11$ are added modulo $12$. Suppose that a set of hours contains $5$, and with any two hours, equal or not, also their sum. Then it contains

$$5,\ 10,\ 3,\ 8,\ 1,\ 6,\ 11,\ 4,\ 9,\ 2,\ 7,\ 0 .$$

[Nobody asked for $0$][^clock], and it came. And $7$ came too, which is the negative of $5$.

[^clock]: ![clock]
  Steps of $5$ on the clock. The first one, from $0$ to $5$, is red.

:::write guess short | A guess
Can it happen in a finite group that a set is closed under products, is not empty, and is still not a group?
:::

::drills closed-sets

## What the word should mean

Let $G$ be a group, and $e$ its identity. When should we say that a part of $G$ is a group *inside* $G$? The elements $0, 1, \dots, 11$ form a group on the clock, and they are also integers. But they are not a group inside the integers, since on the clock $7 + 8$ is $3$, and for integers it is $15$. The operation must be the one of $G$.

:::atom grp.foundations.subgroup | Subgroup
A subset $H$ of a group $G$ is a *subgroup* of $G$ if the product of any two elements of $H$ lies in $H$, and $H$ is a group with this product. One writes $H \le G$.
:::

The set $\lbrace e \rbrace$ and the whole group $G$ are always subgroups. A subgroup other than $G$ is called *proper*.

:::aloud
$H \le G$ | H is a subgroup of G
$\lbrace e \rbrace$ | the set with the one element e
:::

The definition leaves something open. As a group, $H$ has an identity. Must it be the $e$ of $G$? Or might it be another element, which happens to do nothing to the elements of $H$?

:::pause
Let $f$ be the identity of $H$. Then $ff = f$. What follows in $G$?
+++
Multiply by the inverse that $f$ has in $G$. This gives $f = e$.
:::

:::atom grp.foundations.subgroup-identity | Nothing new inside
A subgroup $H$ of $G$ has the same identity as $G$. The inverse of an element of $H$ is the same in $H$ and in $G$.
:::

The second claim follows from the first. If $h'$ is the inverse of $h$ in $H$, then $hh' = e$, and in $G$ only $h^{-1}$ does this.

So we need not search in $H$ for an identity and for inverses. We know what they are, and have only to see whether they are there.

## What to check

The brackets take care of themselves: $(ab)c = a(bc)$ holds for all elements of $G$, and so for those of $H$. Three things are left, the products, the identity and the inverses. [Each of them can fail alone][^alone].

[^alone]: The integers from $0$ on lack inverses. The three permutations $e$, $(1\,2)$, $(1\,3)$ have their inverses among them, but not their products. The empty set lacks only the identity: it is closed under products and inverses, because there is nothing to multiply or to invert.

Can one ask for less? If $H$ has an element $a$, and is closed under products and inverses, then $a a^{-1} = e$ is in $H$. So in place of the identity it is enough to ask for some element. And one can put products and inverses into a single question.

:::atom grp.foundations.subgroup-tests | The subgroup tests
For a subset $H$ of a group $G$ the following say the same.

(a) $H$ is a subgroup of $G$.

(b) $H$ is not empty, and for all $a$ and $b$ in $H$ the elements $ab$ and $a^{-1}$ lie in $H$.

(c) $H$ is not empty, and for all $a$ and $b$ in $H$ the element $ab^{-1}$ lies in $H$.
:::

If $H$ is a subgroup, its inverses are those of $G$, so (b) holds. If (b) holds, then $b^{-1}$ lies in $H$, and so does $ab^{-1}$. And we have just seen that (b) makes $H$ a group. The interesting step is from (c) back to (b).

:::pause
All that you may use is that $ab^{-1}$ lies in $H$ if $a$ and $b$ do. Get first $e$, then $b^{-1}$, then $ab$. Which pair do you put in each time?
+++
Take $a$ and $a$: then $aa^{-1} = e$ is in $H$.

Take $e$ and $b$: then $eb^{-1} = b^{-1}$ is in $H$.

Take $a$ and $b^{-1}$, which we have now: then $a(b^{-1})^{-1} = ab$ is in $H$.
:::

The order matters: each step uses the one before it. With addition the test asks for $a - b$. For example, the multiples of $6$ form a subgroup of the integers, since $0$ is a multiple of $6$, and the difference of two multiples of $6$ is again a multiple of $6$.

::live grp-foundations/own-set

::drills one-condition

## When products are enough

On the clock we asked only for sums, and got $0$ and the negatives as a present. Why?

:::atom grp.foundations.finite-subgroup-test | The finite test
Let $H$ be a finite subset of a group. If $H$ is not empty, and $ab$ lies in $H$ for all $a$ and $b$ in $H$, then $H$ is a subgroup.
:::

Let $a$ be in $H$. Then $a, a^2, a^3, \dots$ all lie in $H$. There is no room for infinitely many different elements, so $a^i = a^j$ for some $i < j$. Cancel $a^i$, and $a^n = e$ with $n = j - i \ge 1$. So $e$ is in $H$. And $a \cdot a^{n-1} = e$, so $a^{-1} = a^{n-1}$. This is a positive power of $a$, or it is $e$ if $n = 1$. In both cases it lies in $H$. On a line one can go on for ever. In a finite set one has to come back.

:::pause
Here is a different proof. Multiply all elements of $H$ by $a$ from the left. The results lie in $H$, and different elements stay different. How does one finish?
+++
$H$ is finite, so a map from $H$ to $H$ that keeps different elements different reaches every element. In particular it reaches $a$: there is an $x$ in $H$ with $ax = a$, and so $x = e$. Then it also reaches $e$: there is a $y$ in $H$ with $ay = e$, and $y = a^{-1}$.
:::

The first proof looks at one element and its powers. It works also for an infinite set, if each of its elements has finite order. The second proof looks at the whole set at once, and it does not mention orders. But it needs that the set is finite.

Both break down for the positive integers. The multiples $1, 2, 3, \dots$ never repeat. And adding $1$ keeps different numbers different, but it misses $1$.

:::recall guess
What did you say about finite groups? Which of the two proofs is nearer to your reason?
:::

::drills which-sets

## All subgroups of a small group

How can one be sure to have found every subgroup of a small group? Begin with what a single element $a$ brings with it: all its powers $a^n$, with $n$ positive, negative or $0$. Then see what two elements bring that do not lie in such a set together. If this is not yet the whole group, go on with a third one, and so on.

Take $S_3$, the six permutations of $1, 2, 3$: the identity, the three exchanges $(1\,2)$, $(1\,3)$, $(2\,3)$, and the two rotations $(1\,2\,3)$, $(1\,3\,2)$. In a product the right factor acts first. A single element brings $\lbrace e \rbrace$, or one of the sets

$$\lbrace e, (1\,2) \rbrace, \quad \lbrace e, (1\,3) \rbrace, \quad \lbrace e, (2\,3) \rbrace, \quad \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace .$$

:::pause
Suppose that a subgroup contains two of the three exchanges. Why is it all of $S_3$? And if it contains $(1\,2\,3)$ and an exchange?
+++
The product of two different exchanges is a rotation, for example $(1\,2)(1\,3) = (1\,3\,2)$. Each rotation is the square of the other, so $(1\,2\,3)$ is there too, and the first case leads to the second.

If a subgroup contains $c = (1\,2\,3)$ and an exchange $t$, it contains $e, c, c^2$ and $t, ct, c^2 t$. These are six different elements. For $e, c, c^2$ are different, and so are $t, ct, c^2t$, since one can cancel $t$. And if one of the first three were equal to one of the last three, $t$ would be a power of $c$.
:::

So a subgroup other than $S_3$ contains no exchange, or just one and no rotation. This leaves the sets above.

:::atom grp.foundations.eg-subgroups-of-small-groups | The subgroups of $S_3$
$S_3$ has exactly six subgroups: $\lbrace e \rbrace$, [three with two elements][^six], one with three elements, and $S_3$.
:::

[^six]: ![six]
  The six subgroups of $S_3$. Each column is an element, each row a subgroup. A dark dot says that the element belongs to the subgroup, a hollow one that it does not.

::drills what-comes-with-it

## Two subgroups together

What two subgroups have in common is a subgroup.

:::atom grp.foundations.intersection-of-subgroups | Intersections
The intersection of any non-empty family of subgroups of $G$ is a subgroup of $G$. The family may be infinite.
:::

It is not empty, since $e$ lies in each of them. If $a$ and $b$ lie in each of them, then so does $ab^{-1}$.

With the union it is different. Let $H$ and $K$ be subgroups, and suppose that neither contains the other. Take $h$ in $H$ that is not in $K$, and $k$ in $K$ that is not in $H$.

:::pause
Where can $hk$ lie?
+++
Not in $H$, for then $k = h^{-1}(hk)$ would be in $H$. Not in $K$, for then $h = (hk)k^{-1}$ would be in $K$. So it lies [outside both][^outside].
:::

[^outside]: ![outside]
  $h$ lies only in the one subgroup, $k$ only in the other, and $hk$ in neither.

:::atom grp.foundations.union-of-two-subgroups | Unions
The union of two subgroups $H$ and $K$ is a subgroup only if $H \subseteq K$ or $K \subseteq H$. So no group is the union of two proper subgroups.
:::

For if one contained the other, the larger one would be the whole group, and so not proper.

:::aloud
$H \cup K$ | H union K
$H \subseteq K$ | H is contained in K
:::

::live grp-foundations/two-subgroups

:::pause yes
Can a group be the union of *three* proper subgroups?
+++
Take four elements $e, a, b, c$, where each is its own inverse and the product of two different ones among $a, b, c$ is the third. This group is the union of $\lbrace e, a \rbrace$, $\lbrace e, b \rbrace$ and $\lbrace e, c \rbrace$. The product $ab$ does lie outside the first two. But now there is a third subgroup to receive it.
:::

::drills together

## What to take with you

- To show that $H$ is a subgroup, show that it is not empty, and that $ab^{-1}$ lies in $H$ for all $a$ and $b$ in $H$.
- If $H$ is finite and not empty, products are enough. The reason is that the inverse of an element is one of its powers with a positive exponent, or $e$.
- To show that $H$ is not a subgroup, one missing product or inverse is enough. Look for $e$ first.
- Intersections of subgroups are subgroups. The union of two subgroups is a subgroup only if one of them contains the other.

:::write whole-proof proof | Two proofs, with nothing in front of you
(a) Let $H$ be a subset of a group that is not empty, and let $ab^{-1}$ lie in $H$ for all $a$ and $b$ in $H$. Prove that $ab$ lies in $H$ for all $a$ and $b$ in $H$.

(b) Prove that no group is the union of two proper subgroups.
+++ hint
In (a) go by way of $e$ and $b^{-1}$. In (b) take one element outside each of the two subgroups.
+++
(a) Take some $a$ in $H$. Then $e = aa^{-1}$ is in $H$. For $b$ in $H$ the pair $e, b$ gives $b^{-1}$ in $H$. For $a$ and $b$ in $H$ the pair $a, b^{-1}$ gives $a(b^{-1})^{-1} = ab$ in $H$.

(b) Suppose that $G = H \cup K$ with proper subgroups. There is an $h$ that is not in $K$, so it is in $H$. There is a $k$ that is not in $H$, so it is in $K$. If $hk$ were in $H$, then $k = h^{-1}(hk)$ would be in $H$. If $hk$ were in $K$, then $h = (hk)k^{-1}$ would be in $K$. So $hk$ lies in neither, although $G$ is their union.
:::

## Problems

In the first problem two subgroups are multiplied with each other. In the second a step is missing in the proof that a subgroup cannot contain more than half of a finite group, unless it is the whole group.

::problem x.grp.foundations.subgroups.11

::problem x.grp.foundations.subgroups.10
