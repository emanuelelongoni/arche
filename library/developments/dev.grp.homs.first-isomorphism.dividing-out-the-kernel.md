---
id: dev.grp.homs.first-isomorphism.dividing-out-the-kernel
title: What does dividing out the kernel leave?
status: draft
commission: dividing-out-the-kernel in docs/proposals/levels/designs/homs.yaml
checks: dev.grp.homs.first-isomorphism.dividing-out-the-kernel/checks/
purpose: >-
  For a reader who knows that the fibres of a homomorphism are the cosets of its kernel: when a homomorphism gives a
  map on a quotient, the first isomorphism theorem, and the habit of recognising a quotient by a homomorphism with the
  right kernel.
raised: 2026-12-27
assumes:
  - {atom: grp.homs.fibres-of-homomorphism, capability: apply}
  - {atom: grp.homs.kernel-normal, capability: apply}
  - {atom: grp.homs.canonical-projection, capability: apply}
  - {atom: grp.homs.injective-iff-trivial-kernel, capability: apply}
  - {atom: grp.cosets.quotient-group, capability: apply}
---

[Wind the real line round a circle][^wind], so that a stretch of length one goes round exactly once. The number $0$ comes to lie on some point of the circle, and so do $1$, $2$, $-1$ and all other integers. Two numbers lie on the same point exactly when they differ by an integer.

[^wind]: ![wind]
  All integers come to lie on the dark point, and all the numbers $\frac14 + n$ on the light point, a quarter turn further. The numbers $\frac14$ and $1\frac14$ stand under their points.

So each point of the circle holds one coset $t + \mathbb{Z}$. And if we think of the points as rotations, by $t$ full turns, then to add numbers is to turn by one after the other. The group $\mathbb{R}/\mathbb{Z}$ is the group of rotations of the circle. We have found this out without adding a single pair of cosets.

What did it for us was a homomorphism, from the real numbers to the rotations, with the kernel $\mathbb{Z}$. Will any homomorphism do as much?

:::write guess short | A guess
Let $f$ be a homomorphism from $G$ to $H$, and divide $G$ by the kernel of $f$. What do you expect to get? Is it $H$, or a part of $H$, or can one not say?
:::

::drills count

## When a map passes to the quotient

The elements that share a value form one coset of the kernel. So there are as many cosets of the kernel as values. This suggests a map from the cosets to the values: send the coset of $a$ to $f(a)$. But the coset may have other members than $a$, and with another member the rule might give another value. Let us be careful, and first take the cosets $aN$ of any normal subgroup $N$.

:::atom grp.homs.false-any-rule-on-cosets | Not every rule is a map
*"If $f \colon G \to H$ is a homomorphism and $N$ is normal in $G$, then $aN \mapsto f(a)$ is a map from $G/N$ to $H$."*

Let $f$ send the integer $x$ to $x + 4\mathbb{Z}$, and take $N = 6\mathbb{Z}$. The rule would send $x + 6\mathbb{Z}$ to $x + 4\mathbb{Z}$. The numbers $0$ and $6$ name the same coset of $6\mathbb{Z}$, but $0 + 4\mathbb{Z}$ and $6 + 4\mathbb{Z}$ are different.
:::

:::pause
What must be true of $N$ and $f$ if the rule is to make sense? Look at the coset $N$ itself first. Is what you find enough for the other cosets?
+++
Each $n$ in $N$ is a name for the coset $N$, and so is $e$. So we need $f(n) = f(e) = e$ for every $n$ in $N$. In other words, $N$ must lie in the kernel.

This is enough. Two names of the same coset are $a$ and $an$, and $f(an) = f(a)f(n) = f(a)$.
:::

We only had to test one coset, because $f$ [is a homomorphism][^function].

[^function]: For an arbitrary function every coset has to be tested. Let $h(x) = 0$ for even $x$ and $h(x) = x$ for odd $x$. This is constant on $2\mathbb{Z}$, but not on $1 + 2\mathbb{Z}$.

::live grp-homs/own-rule

:::atom grp.homs.quotient-universal-property | Passing through a quotient
Let $f \colon G \to H$ be a homomorphism, and let $N$ be a normal subgroup of $G$. There is a map $g \colon G/N \to H$ with

$$g(aN) = f(a) \quad\text{for all } a$$

exactly when $N$ lies in the kernel of $f$. It is then [the only such map][^triangle], and it is a homomorphism. It has the same image as $f$, and its kernel consists of the cosets $kN$ with $k$ in $\ker f$.
:::

[^triangle]: ![triangle]
  One may go from $G$ to $H$ directly, or by way of the quotient. Here $\pi$ sends $a$ to $aN$.

That there is only one such $g$ is clear, since the equation says what it does to every coset. That it is a homomorphism is inherited: $g(aN \cdot bN) = f(ab) = f(a)f(b)$. It takes the same values as $f$. And $g(kN) = e$ says no more than $f(k) = e$.

::drills names

## Nothing left over

Suppose that $N$ lies in the kernel but does not fill it.

:::pause no
Let $N$ lie in the kernel of $f$, and let $k$ be an element of the kernel that is not in $N$. Is the map $aN \mapsto f(a)$ injective?
+++
The cosets $kN$ and $N$ are different, since $k$ is not in $N$. But both are sent to $e$. Something of the kernel survives in $G/N$.
:::

And if $N$ is the whole kernel, then $f(a) = f(b)$ says that $a$ and $b$ lie in the same coset of $N$. Then no two cosets have the same value.

::drills survives

So the map on the quotient is injective exactly when $N$ is the whole kernel. And if we do not look at all of $H$ but only at the values, it reaches everything too.

:::atom grp.homs.first-isomorphism | The first isomorphism theorem
Let $f \colon G \to H$ be a homomorphism with kernel $K$. The rule $aK \mapsto f(a)$ is an isomorphism from $G/K$ to the image of $f$:

$$G/\ker f \;\cong\; \operatorname{im} f .$$
:::

:::aloud
$G/\ker f$ | G modulo the kernel of f
$aK \mapsto f(a)$ | a K goes to f of a
:::

The two halves of the proof belong to the two directions of one sentence: $aK = bK$ if and only if $f(a) = f(b)$. Read from left to right, it says that the rule is a map. Read from right to left, it says that the map is injective.

:::recall guess
What did you expect? If you wrote $H$, look for a homomorphism that misses something.
:::

Every homomorphism is now taken apart into [three steps][^steps]. First it forgets: $a$ becomes $aK$. Then it gives new names: $aK$ becomes $f(a)$. At last it places the image in $H$, which may be larger. Only the first step loses anything, namely the difference between elements of one coset of the kernel.

[^steps]: ![steps]
  The homomorphism $x \mapsto 4x$ from $\mathbb{Z}/6$ to itself. From left to right: the elements, the cosets of the kernel, the values, and the values among all elements of $\mathbb{Z}/6$, listed so that the arrows do not cross. Each kind of dot belongs to one coset, except the empty dots at $1$, $3$ and $5$ on the right, which are not values.

If $G$ is finite, we can count. All cosets of the kernel have the same size, and there is one for each value. So $|G| = |\ker f| \cdot |\operatorname{im} f|$.

::live grp-homs/own-map show=steps

:::atom grp.homs.eg-circle-as-quotient | The circle
Send $t$ to the rotation of the plane about the origin by $t$ full turns. This is a homomorphism from the additive group of the real numbers, with the kernel $\mathbb{Z}$. So $\mathbb{R}/\mathbb{Z}$ is isomorphic to the group of rotations.

If one sends $t$ to $e^{2\pi i t}$ instead, one finds that $\mathbb{R}/\mathbb{Z}$ is isomorphic to the group of complex numbers of absolute value $1$.
:::

For the second version one has to know three things: $e^{2\pi i(s+t)} = e^{2\pi is}e^{2\pi it}$, so this is a homomorphism; $e^{2\pi it} = 1$ exactly when $t$ is an integer; and the values $e^{2\pi it}$, for real $t$, are exactly the complex numbers of absolute value $1$.

The theorem speaks of the image. It is easy to put the wrong group there.

:::atom grp.homs.false-quotient-is-codomain | The wrong group
*"If $f \colon G \to H$ is a homomorphism, then $G/\ker f \cong H$."*

The homomorphism $x + 2\mathbb{Z} \mapsto 2x + 4\mathbb{Z}$ from $\mathbb{Z}/2\mathbb{Z}$ to $\mathbb{Z}/4\mathbb{Z}$ has the kernel $\lbrace 0 \rbrace$. So the quotient has two elements, and $\mathbb{Z}/4\mathbb{Z}$ has four. The image is $\lbrace 0, 2 \rbrace$.
:::

The theorem can also rule things out. The image of $f$ is isomorphic to a quotient of $G$ by a normal subgroup. And each such quotient $G/N$ is an image, namely that of $a \mapsto aN$. So if one knows the normal subgroups of $G$, one knows, up to isomorphism, all groups that occur as images of homomorphisms on $G$.

::drills sizes

## Recognise it

What is the group $G/N$? One could write down cosets and multiply them. But the opening shows a better way. Look for a homomorphism from $G$ to some group that you know, with exactly $N$ as its kernel. Then the quotient is isomorphic to the image.

In this way nothing needs to be defined on cosets. One defines a map on $G$, and the theorem does the rest.

For example, what is $\mathbb{Z} \times \mathbb{Z}$ modulo the pairs $(k, k)$? If all these pairs become zero, then $(x, y)$ becomes equal to $(x - y, 0)$, for the two differ by $(y, y)$. So only the difference $x - y$ is left. Now check: $(x, y) \mapsto x - y$ is a homomorphism onto $\mathbb{Z}$, and [it is zero exactly at the pairs $(k, k)$][^slanted]. So the quotient is isomorphic to $\mathbb{Z}$.

[^slanted]: ![slanted]
  The pairs $(x, y)$ as points. Each slanted line is one coset, and the number at its end is the difference $x - y$.

::drills recognise

:::atom grp.homs.eg-cyclic-groups-as-quotients-of-z | All cyclic groups
Let $C$ be a cyclic group with generator $a$. The map $k \mapsto a^k$ is a homomorphism from $\mathbb{Z}$ to $C$, and it reaches everything. Its kernel is a subgroup of $\mathbb{Z}$, and every subgroup of $\mathbb{Z}$ is $n\mathbb{Z}$ for some $n \ge 0$. So

$$C \cong \mathbb{Z}/n\mathbb{Z} .$$

If $n = 0$, this is $\mathbb{Z}$. If not, $n$ is the order of $C$. So two cyclic groups of the same order are isomorphic.
:::

We did not have to know $n$ beforehand. The kernel told us.

:::pause
Let $S_4$ be the group of permutations of $1, 2, 3, 4$. Which quotient is recognised by the sign? Which one is recognised by the way a permutation moves [the three splittings][^splittings] $12|34$, $13|24$ and $14|23$?
+++
The kernel of the sign is the group $A_4$ of even permutations, and both signs occur. So $S_4/A_4$ is isomorphic to $\lbrace 1, -1 \rbrace$.

To follow one permutation by another is to follow one rearrangement of the splittings by another, so this too is a homomorphism. The swaps $(1\,2)$ and $(2\,3)$ exchange two splittings each, and from two different exchanges one gets all six rearrangements. So the kernel has $24 / 6 = 4$ elements. The four permutations $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$ leave all three splittings alone, so they are the kernel $V$. And $S_4/V$ is isomorphic to $S_3$.
:::

[^splittings]: ![splittings]
  The three ways to split four points into two pairs.

## How much the kernel decides

Two homomorphisms may have the same kernel. How different can they still be?

:::pause no
Let $f$ and $f'$ be two homomorphisms from $G$ onto the same group $H$, with the same kernel $K$. Must $f = f'$?
+++
On $\mathbb{Z}/3$ the maps $x \mapsto x$ and $x \mapsto -x$ both have the kernel $\lbrace 0 \rbrace$, and they are different.

But $f(a) \mapsto aK \mapsto f'(a)$ is an isomorphism followed by another one. So there is an isomorphism $\theta$ from $H$ to $H$ with $\theta(f(a)) = f'(a)$ for all $a$. The two maps differ only in the names of the values.
:::

So if a normal subgroup of $G$ is given, there is essentially one homomorphism with this kernel from $G$ onto a group. All others come from it by giving new names to the values. One can even begin with less than a homomorphism.

:::atom grp.homs.surjection-with-multiplying-fibres | A group made by a map
Let $f$ be a map from a group $G$ onto a set $X$. Suppose that the value of $f$ at $ab$ depends only on the values at $a$ and at $b$. Then there is exactly one multiplication on $X$ with

$$f(a) \cdot f(b) = f(ab) .$$

With it, $X$ is a group and $f$ is a homomorphism.
:::

The laws of a group come over from $G$, as they do for cosets. The circle can get its addition in this way too. Take its points as nothing but points. To add two of them, find numbers that lie there, add these, and see where the sum lies. Other numbers at the same points change the sum by an integer, and it lies at the same point.

## What to take with you

- To define a homomorphism on $G/N$, define one on $G$ and see that it sends $N$ to the identity.
- To find out what a quotient is, do not multiply cosets. Set the elements of $N$ equal to the identity, ask what is left of an arbitrary element, and look for the homomorphism that records it.
- When a homomorphism is given, ask three things: what does it forget, what are its values, and do they fill the group in which they lie?

:::write whole-proof proof | The theorem from memory
Let $f \colon G \to H$ be a homomorphism with kernel $K$. Prove that $aK \mapsto f(a)$ is an isomorphism from $G/K$ to the image of $f$. Say at which point you use that all of $K$ goes to $e$, and at which point that nothing else does.
+++ hint
Show first that $aK = bK$ if and only if $f(a) = f(b)$.
+++
If $aK = bK$, then $b = ak$ with $k$ in $K$, and $f(b) = f(a)f(k) = f(a)$. **Here all of $K$ goes to $e$.** So the value does not depend on the name of the coset, and the rule is a map.

If $f(a) = f(b)$, then $f(a^{-1}b) = f(a)^{-1}f(b) = e$. So $a^{-1}b$ lies in $K$, **because nothing outside $K$ goes to $e$**, and $aK = bK$. So the map is injective.

Its values are the values $f(a)$, so it reaches the whole image. And $aK \cdot bK = abK$ goes to $f(ab) = f(a)f(b)$. So it is a homomorphism, and therefore an isomorphism onto the image.
:::

## Problems

::problem x.grp.homs.first-isomorphism.02

::problem x.grp.homs.first-isomorphism.03

::problem x.grp.homs.first-isomorphism.05

::problem x.grp.homs.first-isomorphism.10

::problem x.grp.homs.first-isomorphism.04
