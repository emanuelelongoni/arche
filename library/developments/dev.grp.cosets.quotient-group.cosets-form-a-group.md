---
id: dev.grp.cosets.quotient-group.cosets-form-a-group
title: How do the cosets form a group?
status: draft
commission: cosets-form-a-group in docs/proposals/levels/designs/quotient-group.yaml
checks: dev.grp.cosets.quotient-group.cosets-form-a-group/checks/
purpose: >-
  For a reader who knows that the cosets of a normal subgroup can be multiplied through their members: the group that
  they form, how one computes in it, the order of a coset, what passes from a group to its quotients, and why a normal
  subgroup and its quotient do not determine the group.
raised: 2026-12-27
assumes:
  - {atom: grp.cosets.coset-multiplication-well-defined, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: state}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.foundations.order-of-element, capability: apply}
  - {atom: grp.foundations.isomorphic-groups, capability: read}
---

Four things can be split into two pairs in [three ways][^splittings]. If the four things are permuted, the three splittings are permuted as well. The swap $(1\,2)$, for example, leaves the first splitting as it is and exchanges the other two.

[^splittings]: ![splittings]
  $1$ goes with $2$, or with $3$, or with $4$. Exchange the names $1$ and $2$ in each, and see what comes out.

Now forget everything about a permutation except what it does to the splittings. How much is left of $S_4$?

The permutations $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$ leave all three splittings as they are. [They form a normal subgroup][^v] $V$ of $S_4$. If $v$ is one of them, then $a$ and $av$ do the same thing to the splittings. So all four members of a coset $aV$ do the same thing, and there are $24/4 = 6$ cosets.

[^v]: Each of the last three has the square $e$, and the product of two different ones is the third. So $V$ is a subgroup. And $a\,(1\,2)(3\,4)\,a^{-1}$ exchanges $a(1)$ with $a(2)$ and $a(3)$ with $a(4)$. So conjugation only gives new names to the pairs, and $V$ is normal.

Three splittings can be rearranged in six ways, and [each of the six occurs][^six]. So different cosets do different things. For instance, everything in $(1\,2)V$ exchanges the last two splittings, and everything in $(1\,2\,3)V$ moves all three round. We no longer tell the four elements of $V$ apart, and what is left is six cosets, one for each rearrangement of three things.

::live grp-cosets/splittings

[^six]: The permutations $(1\,2)$ and $(2\,3)$ exchange two splittings each, and not the same two. From two different swaps of three things one can make all six rearrangements.

And they multiply. If one permutes the four things by $b$ and then by $a$, the splittings are rearranged first by $b$ and then by $a$. So $aV$ times $bV$ is $abV$, and [the six cosets][^six-cosets] multiply like the elements of $S_3$.

[^six-cosets]: ![six]
  The $24$ elements of $S_4$. Each column is a coset of $V$, and $V$ is dark. The other even permutations are light, the odd ones hollow.

:::write guess short | A guess
Let $N$ be a normal subgroup of $G$. Suppose that you know $N$ as a group, and that you know how its cosets multiply. How much do you know about $G$? For instance, if $N$ is abelian and the cosets commute with each other, must $G$ be abelian?
:::

## The group of cosets

Let $N$ be a normal subgroup of any group $G$. We know that the rule $(aN)(bN) = abN$ does not depend on the members that are chosen. Do the cosets form a group?

:::pause
Which coset leaves every other as it is? Which coset undoes $aN$? And why may one leave out brackets?
+++
The coset of $e$, which is $N$ itself: $(eN)(aN) = eaN = aN$, and the same on the other side.

The coset $a^{-1}N$, since $(a^{-1}N)(aN) = a^{-1}aN = N$, and the same on the other side.

Both $\big((aN)(bN)\big)(cN)$ and $(aN)\big((bN)(cN)\big)$ are the coset of $abc$.
:::

Nothing had to be invented. Each law holds for cosets because it holds for their members. The one thing that needed work was that the rule makes sense, and this work was done when we asked for $N$ to be normal.

:::atom grp.cosets.quotient-group | The quotient group
Let $N$ be a normal subgroup of $G$. The cosets of $N$ form a group $G/N$ with the multiplication

$$(aN)(bN) = abN .$$

- Its identity is $N$, the inverse of $aN$ is $a^{-1}N$, and $(aN)^k = a^kN$ for every integer $k$.
- It has as many elements as $N$ has cosets, $[G:N]$. If $G$ is finite, these are $|G| / |N|$.
- $aN = bN$ exactly when $a^{-1}b$ lies in $N$. In particular, $aN$ is the identity exactly when $a$ lies in $N$.
:::

The word *coset* now has two meanings that one has to hold together. In $G$ it is a set, usually with many members. In $G/N$ it is one element. To compute with it one picks a member and works in $G$, and [at the end one asks only][^end] whether something lies in $N$.

:::aloud
$G/N$ | G modulo N
$(aN)(bN) = abN$ | a N times b N is a b N
$\cong$ | is isomorphic to
:::

[^end]: So one can think of $G/N$ as the group $G$ in which every element of $N$ has been set equal to $e$.

::live grp-cosets/splittings show=two

::drills compute

:::atom grp.cosets.eg-a4-s4-mod-v4 | The group we began with
For the subgroup $V$ of the four permutations that leave all splittings alone, $S_4/V$ has order $24/4 = 6$. It is not abelian, and it is isomorphic to $S_3$.

The group $V$ lies in the group $A_4$ of the twelve even permutations. So there is also $A_4/V$, of order $12/4 = 3$. Its elements are $V$, $(1\,2\,3)V$ and $(1\,3\,2)V$.
:::

What is left of a group depends on what one forgets. In the group of invertible matrices one may set all matrices of determinant $1$ equal to the identity. Two matrices $A$ and $B$ then become equal exactly when they have the same determinant, since this says that $A^{-1}B$ has determinant $1$. That is all that a coset still knows.

::drills what-it-knows

## The order of a coset

In $S_4$ the permutation $(1\,2\,3\,4)$ has order four. What is the order of its coset in $S_4/V$?

:::pause
Find the first power of $(1\,2\,3\,4)$ that does nothing to the splittings.
+++
The permutation itself exchanges two splittings. Its square is $(1\,3)(2\,4)$, which lies in $V$. So the coset has order two.
:::

This is how it always goes. The power $(gN)^k$ is $g^kN$, and this is the identity exactly when $g^k$ lies in $N$. So we follow the powers of $g$, not until they reach $e$, but until [they first come back into $N$][^falls].

:::atom grp.cosets.order-in-quotient | The order of a coset
Let $N$ be a normal subgroup of $G$ and let $g$ be in $G$. The order of $gN$ is the least $k \ge 1$ for which $g^k$ lies in $N$. If there is none, the order is infinite.

- If $g$ has finite order, the order of $gN$ divides it.
- If $N$ has finite index $n$, the order of $gN$ divides $n$. So $g^n$ lies in $N$ for every $g$.
:::

[^falls]: ![falls]
  The powers of an element $g$ of order twelve. The dark ones lie in $N$. The first of them after $e$ is $g^3$, so $gN$ has order three.

::live grp-cosets/falls

:::pause yes
Can $gN$ have finite order when $g$ has infinite order?
+++
In $\mathbb{Z}$ the element $1$ has infinite order. Its coset in $\mathbb{Z}/2\mathbb{Z}$ has order two.
:::

::drills orders

If $g^m = e$, then $(gN)^m$ is the identity. So the order of $gN$ divides that of $g$. Why does it divide $n$? In a finite group the order of an element divides the order of the group. We used this in $G/N$, which has $n$ elements, and it told us something about $G$, which may have infinitely many. This is a first example of what quotient groups are good for.

## What comes down

Suppose that $ab = ba$ in $G$. Then $(aN)(bN) = (bN)(aN)$ in $G/N$. An equation that holds between members holds between their cosets too. So if an equation between products and inverses holds for all elements of $G$, it holds for all elements of its quotients: compute each side with members, and then take the coset. With an *if* it is different. In $\mathbb{Z}$ it is true that $2x = 0$ only if $x = 0$. In $\mathbb{Z}/2\mathbb{Z}$ it is false.

:::atom grp.cosets.quotient-inherits | What passes to a quotient
Let $N$ be a normal subgroup of $G$.

- If some elements generate $G$, their cosets generate $G/N$.
- If $G$ is abelian, so is $G/N$. But $G/N$ may be abelian when $G$ is not. It is abelian exactly when $aba^{-1}b^{-1}$ lies in $N$ for all $a$ and $b$.
- If $g^m = e$ for every $g$ in $G$, then the same holds in $G/N$.
:::

A product of elements goes to the product of their cosets. This gives the first point. The condition for $G/N$ to be abelian is the equation $(aN)(bN) = (bN)(aN)$, with everything brought to one side.

:::pause
In $S_4$, let $a = (1\,2)$ and $b = (1\,2\,3)$. Is $S_4/V$ abelian, and is $S_4/A_4$? Try these two elements first.
+++
One finds $aba^{-1} = (1\,3\,2)$. This times $b^{-1} = (1\,3\,2)$ is $(1\,2\,3)$, which is not in $V$. So $S_4/V$ is not abelian.

It does lie in $A_4$. In fact $aba^{-1}b^{-1}$ is even for all $a$ and $b$, because each of the two occurs twice. So $S_4/A_4$ is abelian.
:::

::drills what-comes-down

:::atom grp.cosets.quotient-of-cyclic | Quotients of cyclic groups
For $n \ge 1$ the group $\mathbb{Z}/n\mathbb{Z}$ is cyclic of order $n$. Its elements are the cosets of $0, 1, \dots, n - 1$, and $1 + n\mathbb{Z}$ generates it.

If $G$ is cyclic of order $n$ and $d$ divides $n$, then the quotient of $G$ by its subgroup of order $d$ is cyclic of order $n/d$.
:::

## The way back

To pass to $G/N$ is to forget. Suppose that we still know $N$, and that we know $G/N$. If they are finite, we know how many elements $G$ had, namely $|N| \cdot |G/N|$. Can we say what group it was?

:::atom grp.cosets.false-abelian-by-abelian | A first hope
*"If $N$ and $G/N$ are abelian, then $G$ is abelian."*

In $S_3$ let $N$ be the subgroup of order three. It is abelian, and the quotient has two elements, so it is abelian too. But $S_3$ is not.
:::

:::pause
We know that the elements of $N$ commute with each other, and that the cosets commute. Find an element of $N$ and one outside $N$ in $S_3$ that do not commute. Why does neither fact speak about them?
+++
For example $(1\,2\,3)$, which lies in $N$, and $(1\,2)$, which does not. That $N$ is abelian says nothing about $(1\,2)$. And in the quotient, $(1\,2\,3)$ has become the identity, which commutes with everything.
:::

Perhaps we have only asked about the wrong property. If two groups have the same $N$ and the same quotient, are they at least the same as each other?

:::atom grp.cosets.false-same-pieces-same-group | The same pieces
*"Let $N$ be normal in $G$ and $N'$ in $G'$. If $N \cong N'$ and $G/N \cong G'/N'$, then $G \cong G'$."*

The groups $\mathbb{Z}/4$ and $\mathbb{Z}/2 \times \mathbb{Z}/2$ both have a subgroup of order two with a quotient of order two. Only the first is cyclic.
:::

Take in both groups an element outside the subgroup. [Its square][^fall] falls into the subgroup. In the second group it falls on the identity, and in the first group it does not. The quotient cannot see the difference, because it has forgotten where in $N$ things fall.

[^fall]: ![fall]
  On the left $\mathbb{Z}/4$, on the right $\mathbb{Z}/2 \times \mathbb{Z}/2$. The subgroup is dark. An arrow leads from each of the other elements to its square, which here is its double.

:::recall guess
What would you say now? Which two groups would you show to someone who thinks that $N$ and $G/N$ determine $G$?
:::

It even matters how $N$ lies in $G$, and not only what kind of group it is.

:::atom grp.cosets.false-isomorphic-normal-subgroups-isomorphic-quotients | Two subgroups of one kind
*"If $N$ and $M$ are normal in $G$ and $N \cong M$, then $G/N \cong G/M$."*

In $\mathbb{Z}/4 \times \mathbb{Z}/2$ let $N$ be generated by $(2, 0)$ and $M$ by $(0, 1)$. Both have order two. Every element of the quotient by $N$ has order one or two, but in the quotient by $M$ the coset of $(1, 0)$ has order four.
:::

One more hope. Perhaps the quotient can at least be found again inside $G$, as a subgroup. Sometimes this is so. In $S_4$ the permutations that leave $4$ in its place form a copy of $S_3$.

::drills back

So one should think of $G/N$ as a new group made from $G$. A copy of it may lie in $G$, as for $S_4$ and $V$, but it need not.

## What to take with you

- To compute in a quotient, choose members, compute in $G$, and ask at the end whether the result lies in $N$.
- An equation in $G/N$ is a membership in $G$. That $gN$ has order $k$ says that $k$ is the least exponent from $1$ on with $g^k$ in $N$, and not that $g^k = e$.
- An equation that holds for all elements comes down from $G$ to $G/N$ for nothing. Before you carry something up from $G/N$, ask what became invisible when $N$ was set equal to $e$.

:::write whole-proof proof | A proof from memory
Let $N$ be a normal subgroup of a group $G$, and let $g$ be in $G$.

(a) Prove that the order of $gN$ is the least $k \ge 1$ for which $g^k$ lies in $N$, and that it is infinite if there is no such $k$.

(b) Let $N$ have finite index $n$. Prove that $g^n$ lies in $N$. The group $G$ may be infinite.
+++ hint
What is $(gN)^k$? And in which finite group can you use Lagrange's theorem?
+++
(a) For each $k \ge 1$ we have $(gN)^k = g^kN$, by the rule for multiplying cosets. The identity of $G/N$ is $N$. And $g^kN = N$ holds exactly when $g^k$ lies in $N$. The order of $gN$ is the least $k \ge 1$ for which $(gN)^k$ is the identity, and so the least $k \ge 1$ with $g^k$ in $N$. If there is none, no power of $gN$ with $k \ge 1$ is the identity, and the order is infinite.

(b) The group $G/N$ has $n$ elements. By Lagrange's theorem the order of $gN$ divides $n$. So $(gN)^n$ is the identity. By the calculation in (a) this says that $g^n$ lies in $N$.
:::

## Problems

::problem x.grp.cosets.quotient-group.01

::problem x.grp.cosets.quotient-group.02

::problem x.grp.cosets.quotient-group.07

::problem x.grp.cosets.quotient-group.08

::problem x.grp.cosets.quotient-group.14
