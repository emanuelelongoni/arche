---
id: dev.grp.products.complements.no-copy-inside
title: How does one show that a normal subgroup has no complement?
status: draft
commission: no-copy in docs/proposals/levels/designs/complements.yaml
checks: dev.grp.products.complements.no-copy-inside/checks/
purpose: >-
  For a reader who knows what a complement is: three ways to show that there is none, by a subgroup that cannot be
  avoided, by the orders of elements and by going through the subgroups of the right order.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.products.complement, capability: apply}
  - {atom: grp.products.complement-is-transversal-subgroup, capability: apply}
  - {atom: grp.products.complement-lifts-element-orders, capability: apply}
  - {atom: grp.cosets.product-formula, capability: apply}
  - {atom: grp.zoo.q8, capability: apply}
  - {atom: grp.zoo.dn, capability: read}
---

In the quaternion group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ let $N = \lbrace \pm 1, \pm i \rbrace$. The quotient $Q_8/N$ has two elements. The group also has a subgroup with two elements, $\lbrace 1, -1 \rbrace$. Is it a complement of $N$?

It is not, since it lies inside $N$. And there is no other subgroup of order two. If you look for one, you always run into $-1$: the squares of $i$, $j$ and $k$ are all $-1$. So [every subgroup][^neck] except $\lbrace 1 \rbrace$ contains $-1$.

[^neck]: ![neck]
  The subgroups of $Q_8$. A line joins a subgroup to a larger one above it. Every way up from $\lbrace 1 \rbrace$ passes through $\lbrace 1, -1 \rbrace$, the dark dot.

:::write guess short | A guess
The group $D_4$ of the symmetries of a square also has eight elements. Which of its normal subgroups, other than $\lbrace e \rbrace$ and $D_4$, have a complement: all, some or none? Which one worries you?
:::

## A subgroup that cannot be avoided

:::pause
Let $N$ be any normal subgroup of $Q_8$ other than $\lbrace 1 \rbrace$ and $Q_8$. Why does it have no complement?
+++
A complement $H$ is not $\lbrace 1 \rbrace$, because $NH = Q_8$ and $N$ is not all of $Q_8$. So both $N$ and $H$ contain $-1$. But $N \cap H$ should be trivial.
:::

We did not need a subgroup that lies in every subgroup other than $\lbrace 1 \rbrace$. It is enough that any two subgroups other than $\lbrace 1 \rbrace$ meet outside the identity.

:::atom grp.products.no-complement-when-subgroups-all-meet | If any two subgroups meet
Let $G$ be a group in which any two subgroups other than $\lbrace e \rbrace$ have an element other than $e$ in common. Then no normal subgroup of $G$ has a complement, except $\lbrace e \rbrace$ and $G$.
:::

The proof is the one just given for $Q_8$.

::drills all-meet

Among the subgroups of $\mathbb{Z}$ other than $\lbrace 0 \rbrace$ there is no smallest one. But the subgroups $a\mathbb{Z}$ and $b\mathbb{Z}$, with $a, b \ne 0$, [share the number $ab$][^multiples]. So the statement applies all the same.

[^multiples]: ![multiples]
  The multiples of $4$ above and those of $6$ below. The dark dots are common to both.

:::atom grp.products.false-nonsimple-groups-split | Can every group be taken apart?
*"If a group has a normal subgroup other than $\lbrace e \rbrace$ and itself, then it is a semidirect product of two smaller groups."*

That would mean: it has a normal subgroup, other than these two, with a complement. The cyclic group of order four refutes this. Each of its subgroups is contained in the next larger one, so any two of them other than $\lbrace e \rbrace$ have more than $e$ in common. The same is true of a cyclic group of order $p^k$, for any prime $p$ and $k \ge 2$.
:::

For $Q_8$ we can say even more.

:::atom grp.products.q8-is-no-product | What $Q_8$ is not
Let $H$ and $K$ be subgroups of $Q_8$, both different from $Q_8$. If $H \cap K = \lbrace 1 \rbrace$, or if every element of $H$ commutes with every element of $K$, then $HK$ is not $Q_8$.
:::

If $H \cap K = \lbrace 1 \rbrace$, then one of the two is $\lbrace 1 \rbrace$, since otherwise both would contain $-1$. So $HK$ is the other one, and this is not $Q_8$.

:::pause
Prove the second part. How many elements do $H$ and $K$ have, and what do we know of groups with so few elements?
+++
They have at most four elements each, and groups with at most four elements are abelian. Suppose that $HK = Q_8$, and that every element of $H$ commutes with every element of $K$. Then all products of an element of $H$ and an element of $K$ commute with one another, and $Q_8$ would be abelian. But $ij = -ji$.
:::

## The orders of elements

In many groups there are subgroups that meet only in $e$, and the statement above says nothing. Take the group $D_4$ of the symmetries of a square, with a quarter turn $r$ and a reflection $s$. The subgroups $\langle r \rangle$ and $\langle s \rangle$ meet only in $e$. Does $M = \lbrace e, r^2 \rbrace$ have a complement?

A complement carries the orders of the quotient back into the group: each coset of $M$ would contain an element whose order is that of the coset. The order of an element is never smaller than that of its coset. So if in one coset even the least order is larger, there is no complement.

::drills orders

In $D_4$ the coset of $s$ finds nothing wrong, and the coset of $r$ shows that $M$ has no complement. So one must not stop at the first coset that passes.

## Going through the candidates

If all cosets pass, [there may still be no complement](/atom/tech.split-with-a-section.false-generators-lift-to-their-orders.witness). In a finite group there is always a third way. A complement of $N$ has $|G/N|$ elements. List the subgroups of this order, and see whether one of them meets $N$ only in $e$. Such an $H$ is a complement, because $NH$ then has $|N| \cdot |G/N| = |G|$ elements.

:::pause
Do this for $M = \lbrace e, r^2 \rbrace$ in $D_4$. Which subgroups have order four?
+++
One is $\langle r \rangle$. Any other contains a reflection $t$. Multiplication by $t$ exchanges its rotations and its reflections, so it has two of each. The two rotations form a subgroup, and the only one with two rotations is $\lbrace e, r^2 \rbrace$. So it is $\lbrace e, r^2, t, r^2t \rbrace$. There are two of them, $\lbrace e, r^2, s, r^2s \rbrace$ and $\lbrace e, r^2, rs, r^3s \rbrace$.

[All three contain $r^2$][^square]. So $M$ has no complement.
:::

[^square]: ![square]
  The subgroups of $D_4$, with a line from each to the larger ones above it. Those of order four and $M$ are dark. All three of order four lie above $M$.

:::recall guess
The three subgroups of order four are normal, and each has a complement: take a reflection that does not lie in it. Only $M$ has none.
:::

::live grp-products/candidates

::drills candidates

::proofs coset-and-candidates

It is not enough to find a copy of the quotient somewhere in the group. In the quotient $D_4/M$, with four elements, every square is trivial. In $\lbrace e, r^2, s, r^2s \rbrace$ and $\lbrace e, r^2, rs, r^3s \rbrace$ every square is $e$ too. Groups with four elements in which all squares are trivial are isomorphic, so these are two copies of the quotient. But neither is a complement.

## No simple rule

Is there a property of $N$, of $G$ or of the quotient that promises a complement?

::drills no-rule

So a normal subgroup may fail to have a complement although the quotient is cyclic, or $N$ is the centre, or $G$ is abelian. An infinite cyclic quotient does promise one: if the coset of $x$ generates $G/N$, then $\langle x \rangle$ is a complement. Another hypothesis that helps is this: if $G$ is finite and the numbers $|N|$ and $|G/N|$ are coprime, that is, have no common factor except $1$, then there is always a complement. This is the [theorem of Schur and Zassenhaus](/atom/grp.solvable.schur-zassenhaus), and its proof needs other tools.

## What to take with you

- To show that something does not exist, look for an obstacle that every candidate must meet. In $Q_8$ this is the element $-1$.
- Begin with the cheapest test. First compare the orders of cosets and elements. If this shows nothing and the group is finite, go through the subgroups of the right order.
- If the orders show no obstacle, this does not prove that there is a complement. For that you need a complement, or a theorem that gives one.

:::write whole-proof proof | One proof from memory
Prove that in $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ no normal subgroup other than $\lbrace 1 \rbrace$ and $Q_8$ has a complement. Then say which property of $Q_8$ you used, and state what you have proved for every group with this property.
+++ hint
What is the square of $i$, of $-i$, of $j$?
+++
Let $K$ be a subgroup of $Q_8$ other than $\lbrace 1 \rbrace$. It contains $-1$, or one of $\pm i, \pm j, \pm k$. The square of each of these six is $-1$. So $K$ contains $-1$ in any case.

Let $N$ be a normal subgroup other than $\lbrace 1 \rbrace$ and $Q_8$, and suppose that it has a complement $H$. If $H$ were $\lbrace 1 \rbrace$, then $NH = N$ would not be $Q_8$. So $-1$ lies in $N$ and in $H$, and $N \cap H$ is not trivial. This is a contradiction.

We used only that any two subgroups other than the trivial one have an element other than the identity in common. In every group with this property only the trivial subgroup and the whole group have complements among the normal subgroups.
:::

## Problems

::problem x.grp.products.complements-and-splitting.10

::problem x.grp.products.complements-and-splitting.08
