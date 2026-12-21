---
id: dev.grp.homs.kernel.which-subgroups
title: Which subgroups are kernels?
status: draft
commission: the entry "kernel" in docs/vision/maps/quotients.md (level-2 unit "quotients", the spine; the map is on pull request 586 and is not on this branch)
checks: dev.grp.homs.kernel.which-subgroups/checks/
purpose: >-
  A homomorphism sorts its domain by value. Each non-empty fibre is a coset of the kernel, on the
  left and on the right at once, so the kernel is normal; and every normal subgroup is the kernel
  of the projection onto its quotient. The reader sees which proof covers which part of that
  theorem, what the kernel says about injectivity, and that a surjection from a group to a mere
  set has fibres that multiply exactly when the set can be made a group for which the map is a
  homomorphism.
assumes:
  - {atom: grp.cosets.quotient-group, capability: state}
  - {atom: grp.cosets.normal-subgroup, capability: state}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.compatible-partition-is-normal-cosets, capability: reconstruct}
  - {atom: grp.cosets.compatible-partition, capability: read}
  - {atom: grp.cosets.coset, capability: read}
  - {atom: grp.permutations.sign, capability: read}
---

A map out of a group sorts the elements of the group by their value: two elements go in the same pile when the map sends them to the same place. This development is about the maps for which the piles can be described completely, and about one pile in particular, the pile of the elements sent to the identity.

You are assumed to be able to say what a normal subgroup is and what the quotient group $G/N$ of a group by a normal subgroup is; to use the criterion for two cosets to be equal; and to know the theorem on the partitions of a group that are compatible with multiplication well enough to rebuild its proof. The sign of a permutation appears in the examples.

We begin with two maps, and questions to answer before reading on. They stand under *Prompt*, and the part after them gives the answers.

::atom grp.homs.pair-reduction-and-determinant

The last paragraph makes three claims about every map between groups that respects the operation. Sections 1 to 3 take them in order. The question in the title comes into view in section 4.

## 1. Maps that respect the product

::atom grp.homs.homomorphism

The definition has given us four things at once: the product rule, and the words *kernel*, *image* and *fibre*. We shall use the three words from here on and prove something about each in turn. First, the product rule alone. It mentions products and nothing else, yet a group has an identity and inverses as well.

::atom grp.homs.hom-preserves-structure

::atom grp.homs.hom-preserves-structure.proof-cancel-in-the-target

::check check-01

Some names are in common use, and the examples below use them.

::atom grp.homs.kinds-of-homomorphism

Here are some homomorphisms to keep at hand.

::atom grp.homs.eg-standard-maps

## 2. The elements sent to the identity

In both opening cases the elements sent to the identity formed a subgroup. That is the second of the three claims; the first was that such a map is what we have now called a homomorphism.

::atom grp.homs.kernel-image-subgroups

::atom grp.homs.kernel-image-subgroups.proof-subgroup-test

The symmetric group $S_3$ is small enough for several homomorphisms out of it to be laid side by side.

::atom grp.homs.eg-homomorphisms-out-of-s3

The sentence there about the two fibres of the sign looks ahead to the next section.

::check check-02

## 3. All the fibres at once

The third claim of the opening was that, for each value the map takes, the set of all elements sent to it is a coset of the kernel. The set of all elements sent to a given value is a fibre, so the claim describes every non-empty fibre in terms of one of them.

::atom grp.homs.fibres-of-homomorphism

::atom grp.homs.fibres-of-homomorphism.proof-move-to-the-identity

Three things can be read off the statement, and we shall use all of them.

Take $a = e$ in the second display. Since $f(e) = e_H$, by rule 1 of section 1, the fibre over $e_H$ is $eN = N$. The kernel is itself one of the fibres: it is the fibre over the identity, which is how it was defined.

Next, every non-empty fibre is the fibre over $f(a)$ for some $a \in G$, and so it is the coset $aN$. Conversely every left coset $aN$ is a fibre, namely the fibre over $f(a)$. So the non-empty fibres of $f$ are exactly the left cosets of $N$, and by the same display they are exactly the right cosets of $N$. If $f$ is not surjective there are also empty fibres, those over the elements of $H$ outside the image, and the statement says nothing about them.

Last, each element of $G$ lies in exactly one fibre, the one over its value. So sorting $G$ by the value of $f$ is the same as sorting it into the cosets of the kernel.

The library keeps the move made in Steps 1 to 3 of the proof as a technique of its own, [[tech.fibres-are-cosets]]. That atom states it for group actions as well, which this development does not assume.

::check check-03

## 4. Why a kernel is normal

Look once more at the display $aN = Na$. Nothing in the definition of a coset makes a left coset of a subgroup a right coset as well. For a kernel something does: both cosets are descriptions of a single set, the set of elements with the same value as $a$.

Left cosets that are right cosets are one of the forms of normality. Here is the definition again, as it stands in the library, so that its conditions can be cited by number.

::atom grp.cosets.normal-subgroup

Condition 3 is the one in front of us.

::atom grp.homs.kernel-normal-from-fibres

::atom grp.homs.kernel-normal.proof-left-and-right-fibres

Steps 1 and 2 are the computation of section 3 made again, so that this proof can be read alone. What is new is the reading of it in Steps 3 and 4. No conjugate $g k g^{-1}$ was formed anywhere.

::check check-04

So the kernel of a homomorphism defined on $G$ is always a normal subgroup of $G$. This is half of an answer to the question in the title. The other half asks for something to be built.

## 5. Every normal subgroup is a kernel

Let $N$ be a normal subgroup of $G$. To show that $N$ is a kernel we need a group and a homomorphism from $G$ to it whose kernel is exactly $N$. The group is one you know. The cosets of $N$ form the quotient group $G/N$, with the product $(aN)(bN) = abN$ and the identity $N$ ([[grp.cosets.quotient-group]]). The map is the only one in sight.

::atom grp.homs.canonical-projection

::atom grp.homs.canonical-projection.proof-read-off-the-quotient

Step 1 is the definition of the product of $G/N$ read from right to left, as the idea of the proof says. Steps 3 and 4 are the criterion for equal cosets. Since $\pi$ is surjective it has no empty fibres, so here every fibre is a coset of $N$ and every coset of $N$ is a fibre.

::check check-05

The two halves can now be put together.

::atom grp.homs.kernel-normal

Part 3 is the statement of section 3, as the atom says. Part 1 was proved in section 4, from part 3. Part 2 is the canonical projection. The library also holds a proof that covers all three parts and takes them in another order. It gets normality first, by pushing one conjugate through $f$.

::atom grp.homs.kernel-normal.proof-conjugate-lands-in-kernel

Its Step 2 verifies condition 2 of the definition of a normal subgroup, where the proof of section 4 verified condition 3. Its Step 5 gets the right coset from normality, where the proof of section 4 got normality from the right coset.

::atom grp.homs.kernel-normal.proof-left-and-right-fibres.comparison

It is worth being exact about what each proof covers. The proof by conjugation proves parts 1, 2 and 3. The proof by whole fibres proves the statement of section 4, which is part 3 and then part 1; it does not touch part 2. So part 2 has one proof here, through the projection. The comparison's remarks about the first isomorphism theorem and about preimages point to statements that this development does not prove.

Part 1 is also a way of proving that a subgroup is normal.

::atom tech.show-normal-as-a-kernel

Its third caution deserves a second reading: part 2 cannot supply the homomorphism, because its target $G/N$ is a group, and the projection a homomorphism, only once the subgroup is known to be normal. Its last application speaks of a group permuting cosets, which belongs to the study of group actions and is not assumed here.

The question in the title is answered. The kernels of the homomorphisms defined on $G$ are exactly the normal subgroups of $G$. In particular a subgroup that is not normal is not a kernel.

::atom grp.homs.false-every-subgroup-is-a-kernel

::atom grp.homs.false-every-subgroup-is-a-kernel.witness

The last sentence of the witness says more than that one rule fails. We return to it in section 7.

::check check-06

## 6. When the kernel is trivial

The kernel is one fibre, and every other non-empty fibre is a coset of it. So the kernel carries information about all of them. The simplest use of this is the case in which the kernel is as small as it can be.

::atom grp.homs.injective-iff-trivial-kernel

::atom grp.homs.injective-iff-trivial-kernel.proof-kernel-test

::atom grp.homs.injective-iff-trivial-kernel.proof-fibre-size

::atom grp.homs.injective-iff-trivial-kernel.proof-fibre-size.comparison

::check check-07

The statement mentions only the elements sent to the identity, and it is easy to forget what stands behind it. Two hypotheses do: that $f$ respects products, and that the source is a group.

::atom grp.homs.false-trivial-kernel-without-hom

::atom grp.homs.false-trivial-kernel-without-hom.witness

::check check-08

::atom grp.homs.false-trivial-kernel-monoid

::atom grp.homs.false-trivial-kernel-monoid.witness

Set this witness beside the one that shows the theorem on compatible partitions to be false for a monoid, [[grp.cosets.false-compatible-partition-in-a-monoid.witness]]. There the proof for groups turns $a \sim b$ into $e \sim a^{-1} b$; here the proof turns $f(a) = f(b)$ into $f(a^{-1} b) = e$. Each witness says of itself that the argument stops because an element has no inverse: nothing is left to carry a coincidence somewhere in the monoid back to the identity.

The comparison above called the kernel a measure of the failure of injectivity. For a finite group the measure is a number.

::atom grp.homs.order-of-image-finite-domain

::atom grp.homs.order-of-image.proof-count-the-fibres

Its Step 3 is the bijection $k \mapsto ak$ of Step 4 of the proof in section 3. The three rows of the table at the end of section 2 were cases of this equation: $5 \cdot 2 = 10$, $3 \cdot 4 = 12$ and $2 \cdot 3 = 6$.

## 7. The circle closed

So far the target of the map was a group, given in advance, and the question was what the map does to the source. Now turn the question round. Let $f$ be a map from a group $G$ onto a set $X$ that carries no operation. The fibres of $f$ partition $G$. When can they be multiplied through their members, so that the fibre containing a product depends only on the fibres containing its factors?

For a partition, with no map in sight, you know the answer.

::atom grp.cosets.compatible-partition-is-normal-cosets

A surjection adds one thing to its partition: a name for each block, the point of $X$ that the block is the fibre over. So a way of multiplying fibres is a way of multiplying points of $X$. The next statement says exactly when there is one.

::atom grp.homs.surjection-with-multiplying-fibres

::atom grp.homs.surjection-with-multiplying-fibres.proof-through-the-compatible-partition

Notice what was not assumed. In sections 1 to 6 a homomorphism needed a group to land in. Here $X$ began as a set. The operation on it, the fact that it is a group and the fact that $f$ is a homomorphism are all conclusions, and the only freedom, the choice of the operation, turns out to be no freedom at all. Notice also where the statement stops. It does not compare the group $(X, \ast)$ with the quotient group $G/N$; the atom says that this is the first isomorphism theorem, which this development does not prove.

::check check-09

Now return to the witness of section 5, the subgroup $T = \lbrace e, (1\,2) \rbrace$ of $S_3$. Sending $a$ to the left coset $aT$ is a surjection from $S_3$ onto the set of the three left cosets of $T$. Its fibre containing $e$ is the set of $a$ with $aT = T$, which is $T$ by the criterion for equal cosets, and $T$ is not normal. So condition (c) fails, and condition (b) fails with it: there is no binary operation $\ast$ at all on the set of left cosets of $T$ with $(aT) \ast (bT) = abT$ for all $a$ and $b$. The witness said that no group structure makes the coset map a homomorphism. The statement of this section gives the same conclusion without asking the operation to be a group operation.

::check check-10

Here is the circle. Let $N$ be a subset of a group $G$. The following three conditions say the same thing about $N$.

- $N$ is a normal subgroup of $G$.
- $N$ is the kernel of a homomorphism from $G$ to some group.
- $N$ is the block containing $e$ of a partition of $G$ that is compatible with multiplication.

The first two are equivalent by the theorem on kernels of section 5. The first and third are equivalent by the theorem on compatible partitions: if $N$ is normal, part 1 says that the partition into its cosets is compatible, and the block of that partition containing $e$ is $eN = N$; if $N$ is the block of $e$ in a compatible partition, part 2 says that $N$ is normal. The statement of this section joins the second and third directly, for a surjection: its fibres are a compatible partition exactly when its target can be made a group for which it is a homomorphism, and then the block of $e$ is its kernel.

## Looking back

The question was which subgroups are kernels, and the answer is the normal ones. The reason lies in the fibres. Two elements have the same value under a homomorphism exactly when they differ by an element of the kernel, on either side, so each non-empty fibre is a left coset and a right coset of the kernel at once, and a subgroup whose left and right cosets agree is normal. In the other direction a normal subgroup $N$ is the kernel of the projection of $G$ onto $G/N$, a map whose fibres are the cosets of $N$.

Two proofs of normality were shown, and they are not proofs of the same statement. The proof by conjugation covers the whole theorem on kernels. The proof by whole fibres covers the description of the fibres and the normality of the kernel, and shows why the two sides agree.

A trivial kernel means an injective homomorphism, and both words in "homomorphism of groups" are needed for that. For a finite group the order is the product of the orders of the kernel and of the image.

Last, the group in the target need not be given. A surjection from a group to a set has fibres that multiply exactly when the set can be made a group for which the surjection is a homomorphism, in one way only. What group that is, compared with the quotient by the kernel, is a question this development leaves open.

## Work

The problems are in increasing order of demand. The first asks you to decide which of five maps are homomorphisms and to find kernels and images. The second asks you to assemble the proof about injectivity from its lines, and the third to supply the missing reason in the proof by conjugation. The fourth asks for the count of section 6 and draws consequences from it, one of them by Lagrange's theorem. The last uses the technique of section 5, and its solution cites the direct product of two groups, which is not assumed here.

::problem x.grp.homs.homomorphisms.01

::problem x.grp.homs.homomorphisms.05

::problem x.grp.homs.kernels-and-projections.04

::problem x.grp.homs.homomorphisms.13

::problem x.grp.homs.kernels-and-projections.12
