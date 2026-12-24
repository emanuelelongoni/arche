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
assumes:
  - {atom: grp.homs.fibres-of-homomorphism, capability: apply}
  - {atom: grp.homs.kernel-normal, capability: apply}
  - {atom: grp.homs.canonical-projection, capability: apply}
  - {atom: grp.homs.injective-iff-trivial-kernel, capability: apply}
  - {atom: grp.cosets.quotient-group, capability: apply}
---

[Wind the real line round a circle][^wind], so that a stretch of length one goes round exactly once. The number $0$ comes to lie on some point of the circle, and so do $1$, $2$, $-1$ and all other integers. Two numbers lie on the same point exactly when they differ by an integer.

[^wind]: ![wind]
  All integers come to lie on the marked point, and all the numbers $\frac14 + n$ on the point a quarter turn further.

So each point of the circle holds one coset $t + \mathbb{Z}$. And if we think of the points as rotations, by $t$ full turns, then to add numbers is to turn by one after the other. The group $\mathbb{R}/\mathbb{Z}$ is the group of rotations of the circle. We have found this out without adding a single pair of cosets.

What did it for us was a homomorphism, from the real numbers to the rotations, with the kernel $\mathbb{Z}$. Will any homomorphism do as much?

::check check-01

## When a map passes to the quotient

In each row there were as many cosets of the kernel as values. This suggests a map from the cosets to the values: send the coset $aN$ to $f(a)$. But the coset $aN$ may have other members than $a$, and with another member the rule might give another value. Let us be careful, and first allow $N$ to be any normal subgroup.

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

:::atom grp.homs.quotient-universal-property | Passing through a quotient
Let $f \colon G \to H$ be a homomorphism, and let $N$ be a normal subgroup of $G$. There is a map $g \colon G/N \to H$ with

$$g(aN) = f(a) \quad\text{for all } a$$

exactly when $N$ lies in the kernel of $f$. It is then [the only such map][^triangle], and it is a homomorphism. It has the same image as $f$, and its kernel consists of the cosets $kN$ with $k$ in $\ker f$.
:::

[^triangle]: ![triangle]
  One may go from $G$ to $H$ directly, or by way of the quotient.

That there is only one such $g$ is clear, since the equation says what it does to every coset. That it is a homomorphism is inherited: $g(aN \cdot bN) = f(ab) = f(a)f(b)$. It takes the same values as $f$. And $g(kN) = e$ says no more than $f(k) = e$.

::check check-02

::check check-03

## Nothing left over

Suppose that $N$ lies in the kernel but does not fill it. Then something of the kernel survives in $G/N$.

::check check-04

So the map on the quotient is injective exactly when $N$ is the whole kernel. And if we do not look at all of $H$ but only at the values, it reaches everything too.

:::atom grp.homs.first-isomorphism | The first isomorphism theorem
Let $f \colon G \to H$ be a homomorphism with kernel $K$. The rule $aK \mapsto f(a)$ is an isomorphism from $G/K$ to the image of $f$:

$$G/\ker f \;\cong\; \operatorname{im} f .$$
:::

::check check-05

Every homomorphism is now taken apart into three steps. First it forgets: $a$ becomes $aK$. Then it gives new names: $aK$ becomes $f(a)$. At last it places the image in $H$, which may be larger. Only the first step loses anything, namely the difference between elements of one coset of the kernel.

If $G$ is finite, we can count. All cosets of the kernel have the same size, and there is one for each value. So $|G| = |\ker f| \cdot |\operatorname{im} f|$.

:::atom grp.homs.eg-circle-as-quotient | The circle
Send $t$ to the rotation of the plane about the origin by $t$ full turns. This is a homomorphism from the additive group of the real numbers, with the kernel $\mathbb{Z}$. So $\mathbb{R}/\mathbb{Z}$ is isomorphic to the group of rotations.

If one sends $t$ to $e^{2\pi i t}$ instead, one finds that $\mathbb{R}/\mathbb{Z}$ is isomorphic to the group of complex numbers of absolute value $1$.
:::

For the second version one has to know three things: $e^{2\pi i(s+t)} = e^{2\pi is}e^{2\pi it}$, so this is a homomorphism; $e^{2\pi it} = 1$ exactly when $t$ is an integer; and every complex number of absolute value $1$ is $e^{2\pi it}$ for some real $t$.

The theorem speaks of the image. It is easy to put the wrong group there.

:::atom grp.homs.false-quotient-is-codomain | The wrong group
*"If $f \colon G \to H$ is a homomorphism, then $G/\ker f \cong H$."*

The homomorphism $x + 2\mathbb{Z} \mapsto 2x + 4\mathbb{Z}$ has the kernel $\lbrace 0 \rbrace$. So the quotient has two elements, and $\mathbb{Z}/4\mathbb{Z}$ has four. The image is $\lbrace 0, 2 \rbrace$.
:::

::check check-07

The theorem can also rule things out. The image of $f$ is isomorphic to a quotient of $G$ by a normal subgroup. So if one knows the normal subgroups of $G$, one knows what images are possible.

::check check-08

## Recognise it

What is the group $G/N$? One could write down cosets and multiply them. But the opening shows a better way. Look for a homomorphism from $G$ to some group that you know, with exactly $N$ as its kernel. Then the quotient is the image.

In this way nothing needs to be defined on cosets. One defines a map on $G$, and the theorem does the rest.

For example, what is $\mathbb{Z} \times \mathbb{Z}$ modulo the pairs $(k, k)$? If all these pairs become zero, then $(x, y)$ becomes equal to $(x - y, 0)$. So only the difference $x - y$ is left. Now check: $(x, y) \mapsto x - y$ is a homomorphism onto $\mathbb{Z}$, and it is zero exactly at the pairs $(k, k)$. The quotient is $\mathbb{Z}$.

::check check-09

:::atom grp.homs.eg-cyclic-groups-as-quotients-of-z | All cyclic groups
Let $C$ be a cyclic group with generator $a$. The map $k \mapsto a^k$ is a homomorphism from $\mathbb{Z}$ to $C$, and it reaches everything. Its kernel is a subgroup of $\mathbb{Z}$, and every subgroup of $\mathbb{Z}$ is $n\mathbb{Z}$ for some $n \ge 0$. So

$$C \cong \mathbb{Z}/n\mathbb{Z} .$$

If $n = 0$, this is $\mathbb{Z}$. If not, $n$ is the order of $C$. So two cyclic groups of the same order are isomorphic.
:::

We did not have to know $n$ beforehand. The kernel told us.

:::pause
Which quotient of $S_4$ is recognised by the sign? And which one by what a permutation does to the three splittings $12|34$, $13|24$ and $14|23$?
+++
The kernel of the sign is $A_4$, and both signs occur. So $S_4/A_4$ is isomorphic to $\lbrace 1, -1 \rbrace$.

To follow one permutation by another is to follow one rearrangement of the splittings by another, so this too is a homomorphism. The permutations that leave all three splittings alone are $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$. They form a subgroup $V$. The swaps $(1\,2)$ and $(2\,3)$ exchange two splittings each, and from two different swaps one gets all six rearrangements. So $S_4/V$ is isomorphic to $S_3$.
:::

## How much the kernel decides

Two homomorphisms may have the same kernel. How different can they still be?

::check check-10

So if a normal subgroup of $G$ is given, there is essentially one homomorphism from $G$ onto a group that has it as its kernel. All others come from it by giving new names to the values. One can even begin with less than a homomorphism.

:::atom grp.homs.surjection-with-multiplying-fibres | A group made by a map
Let $f$ be a map from a group $G$ onto a set $X$. Suppose that the value of $f$ at $ab$ depends only on the values at $a$ and at $b$. Then there is exactly one multiplication on $X$ with

$$f(a) \cdot f(b) = f(ab) .$$

With it, $X$ is a group and $f$ is a homomorphism.
:::

The laws of a group come over from $G$, as they do for cosets. And this is how the circle got its addition. At first its points are only points. To add two of them, find numbers that lie there, add these, and see where the sum lies.

## What to take with you

- To define a homomorphism on $G/N$, define one on $G$ and see that it sends $N$ to the identity.
- To find out what a quotient is, do not multiply cosets. Set the elements of $N$ equal to the identity, ask what is left of an arbitrary element, and look for the homomorphism that records it.
- When a homomorphism is given, ask three things: what does it forget, what are its values, and do they fill the group in which they lie?

## Problems

::problem x.grp.homs.first-isomorphism.02

::problem x.grp.homs.first-isomorphism.03

::problem x.grp.homs.first-isomorphism.05

::problem x.grp.homs.first-isomorphism.10

::problem x.grp.homs.first-isomorphism.04
