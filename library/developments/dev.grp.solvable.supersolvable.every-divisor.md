---
id: dev.grp.solvable.supersolvable.every-divisor
title: When does every divisor have its subgroup?
status: draft
commission: the reading "what-mean-every-chief-factor" of the inquiry "solvable" in docs/proposals/levels/designs/solvable.yaml
mathematics: dev.grp.solvable.supersolvable.every-divisor/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

The group $A_4$ of the even permutations of four letters has $12$ elements, but no subgroup with $6$. The group $S_4$ contains $A_4$ and has $24$ elements. Look in it for subgroups with $1, 2, 3, 4, 6, 8, 12$ and $24$ elements.

::live grp-solvable/generate

You find all of them. For $6$ take the permutations that leave the letter $4$ alone, and for $8$ [the symmetries of a square with the corners $1, 2, 3, 4$][^eight].

[^eight]: One gets them from $(1\,2\,3\,4)$ and $(1\,3)$.

:::write guess line
How can the larger group be better than the smaller one inside it? And which groups have a subgroup for each divisor of their order, and all their subgroups too, do you think?
:::

The answer to the first question is that a subgroup with six elements in $S_4$ need not lie in $A_4$. So *to have a subgroup for every divisor is a property that a group does not pass on to its subgroups.* For a good theory one would like a property that is passed on.

## Layers that are lines

How would one build a subgroup for a given divisor? One goes [down a chain of normal subgroups](/read/dev.grp.solvable.hall.several-primes), and keeps a layer or cuts it off. In $A_4$ the lowest layer $V$ has four elements. For a subgroup with $6$ elements one would need half of it, and this is not possible, because the elements of order three turn its three lines round. *If each layer had only a prime number of elements, there would be nothing to halve.*

:::atom grp.solvable.supersolvable-group | Supersolvable groups
A finite group $G$ is called *supersolvable* if there is a chain $G = G_0 \supset G_1 \supset \cdots \supset G_n = \{e\}$ of subgroups, each of them *normal in $G$*, such that each layer $G_i/G_{i+1}$ has a prime number of elements.
:::

[For infinite groups](/atom/grp.solvable.supersolvable-group) one asks for cyclic layers.

:::pause
Which of these are supersolvable: a commutative finite group, the symmetries of a regular polygon with $n$ corners, a group whose order is a power of a prime $p$? For the last one use that [such a group has an element $z \ne e$ that commutes with all others](/read/dev.grp.actions.class-equation.conjugating-itself).
+++
All of them. In a commutative group every subgroup is normal, and there is a subgroup with a prime number of elements by Cauchy's theorem. Divide by it and go on.

For the polygon take the rotations, with two cosets. The rotations form a cyclic group, and conjugating with a reflection turns each rotation into its inverse. So every subgroup of the rotations is normal, and one can go down in prime steps.

In a group whose order is a power of $p$ some power of $z$ has order $p$. It generates a normal subgroup with $p$ elements. Divide by it and go on.
:::

The words *normal in $G$* are the point.

:::atom grp.solvable.false-cyclic-subnormal-series-is-supersolvable | Is it enough to be normal in the one before?
Let $G = G_0 \supset G_1 \supset \cdots \supset G_n = \{e\}$, where each $G_{i+1}$ is normal in $G_i$ and each layer has a prime number of elements. Then $G$ is supersolvable.
:::

This is false. In $A_4$ the chain $A_4 \supset V \supset \{e, (1\,2)(3\,4)\} \supset \{e\}$ has layers with $3, 2, 2$ elements. But the third group is not normal in $A_4$. [One cannot divide $A_4$ by it.][^chain] Every finite solvable group has a chain of this weaker kind.

[^chain]: ![chain]
  Left the chain in $A_4$. The last step is one of three lines, and the group turns them round.

But how can one show that there is no other chain? One would have to look at all of them.

:::pause
Let $G$ have a chain as in the definition. Show that every minimal normal subgroup $N$ of $G$ has a prime number of elements. [Hint.][^smallest]
+++
Let $i$ be the largest number with $N \cap G_i \ne \{e\}$. The group $N \cap G_i$ is normal in $G$, and $N$ is minimal, so it is $N$. So $N \subseteq G_i$, and $N \cap G_{i+1} = \{e\}$. So different elements of $N$ lie in different cosets of $G_{i+1}$. Hence $|N|$ is at most the number of elements of $G_i/G_{i+1}$, and it divides it. So it is this prime.
:::

[^smallest]: Go down the chain. At which place does $N$ get lost?

:::atom grp.solvable.supersolvable-chief-factors | One chain shows it for all
Let $G$ be a finite supersolvable group. Then every chain of normal subgroups of $G$ that cannot be refined by normal subgroups of $G$ has only layers with a prime number of elements.
:::

[For the other layers][^quot] divide first. So $A_4$ and $S_4$ are not supersolvable, since they have the minimal normal subgroup $V$ with four elements.

[^quot]: If $K \subset H$ are neighbours in such a chain, then $H/K$ is a minimal normal subgroup of $G/K$. And the images of the $G_i$ show that $G/K$ is supersolvable.

## What is passed on

:::pause
Let $G$ be supersolvable with the chain $G_i$, and let $H$ be a subgroup. Which chain does one take in $H$? Which one in $G/N$?
+++
$H \cap G_i$ is normal in $H$. Two elements of $H \cap G_i$ lie in the same coset of $H \cap G_{i+1}$ exactly if they lie in the same coset of $G_{i+1}$. So the layer is a subgroup of $G_i/G_{i+1}$. It has a prime number of elements or only one, and then one leaves out a term.

In $G/N$ one takes the images $G_iN/N$. The layers are images of those of $G$.
:::

:::atom grp.solvable.supersolvable-closure | Subgroups, quotients and one way up
(a) Subgroups and quotients of supersolvable groups are supersolvable, and so is the direct product $G_1 \times G_2$ of two supersolvable groups.

(b) Let $N$ be a *cyclic* normal subgroup of $G$, and let $G/N$ be supersolvable. Then $G$ is supersolvable.
:::

For (b) a finite cyclic group $N$ has [only one subgroup of each order](/read/dev.grp.foundations.cyclic-by-counting.counts). So conjugating with $g$ carries each subgroup of $N$ to itself, and they are all normal in $G$.

:::atom grp.solvable.false-supersolvable-closed-under-extensions | And without the word cyclic?
Let $N$ be a normal subgroup of $G$, and let $N$ and $G/N$ be supersolvable. Then $G$ is supersolvable.
:::

This is false, for $N = V$ in $G = A_4$. *This is the difference to solvable groups.* There one could put together any two parts.

::drills super

## A subgroup for every divisor

:::pause
Let $G$ be supersolvable, $d$ a divisor of $|G|$, and $N$ a normal subgroup with a prime number $p$ of elements. Suppose that $G/N$ has subgroups for all divisors of its order. Find one with $d$ elements in $G$. There are two cases.
+++
Let $p$ divide $d$. Then $d/p$ divides $|G/N|$, so there is a subgroup $H/N$ with $d/p$ elements. And $H$ has $d$ elements.

Let $p$ not divide $d$. Then $d$ divides $|G|/p$, so there is a subgroup $L/N$ with $d$ elements. $L$ has $dp$ elements, and $p$ and $d$ have no common factor. So [one can cut off the layer $N$](/read/dev.grp.solvable.hall.several-primes): $N$ has a complement in $L$. It has $d$ elements.
:::

:::atom grp.solvable.supersolvable-subgroups-of-every-order | A subgroup for every divisor
Let $G$ be a finite supersolvable group. For every divisor $d$ of $|G|$ there is a subgroup with $d$ elements.
:::

And since subgroups of $G$ are supersolvable too, each of them has subgroups for all its divisors.

:::atom grp.solvable.false-subgroups-of-every-order-implies-supersolvable | Does it work the other way round?
A finite group with a subgroup for every divisor of its order is supersolvable.
:::

This is false. The witness is the group of the opening, $S_4$.

## Sort the primes

The layers of a supersolvable group have prime orders. In which order do the primes come? In the six permutations of three letters $3$ lies below and $2$ above, and it cannot be the other way round.

Look at two neighbouring layers, the lower one with $p$ elements and the upper one with $q$ elements, and let $p < q$. Divide by everything below. Then there is a normal subgroup $X$ of $G$ with $pq$ elements.

:::pause
How many subgroups with $q$ elements has $X$? Why is this subgroup normal even in $G$?
+++
By Sylow's theorem their number divides $p$ and is $1$ more than a multiple of $q$. As $p < q$, it is $1$. Conjugating with an element of $G$ carries $X$ to itself, so also its only subgroup with $q$ elements.
:::

*So one can take the larger prime below.* Such an exchange can be repeated as long as somewhere a smaller prime lies directly below a larger one. Each time [one pair fewer stands in the wrong order][^sort]. So it ends.

[^sort]: ![sort]
  A group with $2 \cdot 3 \cdot 7$ elements. Two exchanges are enough.

:::atom grp.solvable.supersolvable-sylow-tower | The largest prime lies at the bottom
Let $G$ be a finite supersolvable group. Then the chain can be chosen so that the primes do not increase from the bottom to the top. In particular the Sylow subgroup for the largest prime is normal, and there is a normal subgroup whose index is the smallest prime.
:::

::drills sort

## Maximal subgroups

:::pause
Let $M$ be a maximal subgroup of a finite supersolvable group. Which index can it have? Recall what [the index is in a solvable group](/read/dev.grp.solvable.maximal.friends-and-layers).
+++
A supersolvable group is solvable, since the layers of its chain are commutative. So the index of $M$ is the number of elements of a layer of a chain that cannot be refined. Here all these layers have a prime number of elements. So the index is a prime.
:::

:::atom grp.solvable.supersolvable-maximal-subgroups-prime-index | The index is a prime
Let $G$ be a finite supersolvable group. Then every maximal subgroup of $G$ has prime index.
:::

:::write whole-proof proof | Every divisor, with nothing in front of you
Prove that a finite supersolvable group $G$ has a subgroup with $d$ elements for each divisor $d$ of $|G|$. You may use that quotients of supersolvable groups are supersolvable, and that a commutative normal subgroup whose order and index have no common factor has a complement.
+++ hint
Use induction on $|G|$ and a normal subgroup with a prime number of elements.
+++
For $|G| = 1$ there is nothing to show. Let $|G| > 1$, and let the claim hold for all smaller supersolvable groups. The last term different from $\{e\}$ in a chain as in the definition is a normal subgroup $N$ with a prime number $p$ of elements. The group $G/N$ is supersolvable and smaller.

If $p$ divides $d$, then $d/p$ divides $|G|/p = |G/N|$. So $G/N$ has a subgroup $H/N$ with $d/p$ elements, and $H$ has $d$ elements.

If $p$ does not divide $d$, then $d$ divides $|G|/p$, because $d$ divides $p \cdot |G|/p$ and has no common factor with $p$. So $G/N$ has a subgroup $L/N$ with $d$ elements, and $|L| = dp$. The normal subgroup $N$ of $L$ is commutative, and $|N| = p$ and its index $d$ in $L$ have no common factor. So there is a subgroup $H$ with $L = NH$ and $N \cap H = \{e\}$. It has $d$ elements.
:::

:::recall guess
This was your guess about the groups that pass the test together with all their subgroups:
:::

They are exactly the supersolvable groups. That these pass, we have seen. [That no others do](/read/dev.grp.solvable.every-divisor.diamond) is harder.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A finite group is supersolvable if it has a chain with layers of prime order whose terms are all normal in the whole group.
- If one chain has such layers, every chain that cannot be refined has them. So one minimal normal subgroup with four elements excludes it.
- The property goes to subgroups and quotients. Upwards it goes over a cyclic normal subgroup, but not over every supersolvable one.
- There is a subgroup for every divisor. The converse is false, as $S_4$ shows.
- The larger primes can be sorted to the bottom, because a group with $pq$ elements has only one subgroup for the larger prime.
- Maximal subgroups have prime index.
:::

## Problems

::problem x.grp.solvable.supersolvable-groups.19

:::write triangular proof | Triangular matrices
Let $p$ be a prime, and let $B$ be the group of the invertible matrices $\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}$ with entries modulo $p$. Show that $B$ is supersolvable.
+++ hint
Which matrices have $a = d = 1$?
+++
The matrices with $a = d = 1$ form a subgroup $N$, and $\begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix} \begin{pmatrix} 1 & b' \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} 1 & b + b' \\ 0 & 1 \end{pmatrix}$. So $N$ has $p$ elements and is cyclic. It is the kernel of the homomorphism that sends a matrix to the pair $(a, d)$. So $N$ is normal, and $B/N$ is a subgroup of a commutative group. Hence $B/N$ is commutative, and so it is supersolvable. As $N$ is cyclic, $B$ is supersolvable.
:::

::problem x.grp.solvable.supersolvable-groups.16

::problem x.grp.solvable.supersolvable-groups.11
