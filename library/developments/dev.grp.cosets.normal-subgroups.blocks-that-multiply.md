---
id: dev.grp.cosets.normal-subgroups.blocks-that-multiply
title: When can the blocks of a partition of a group be multiplied?
status: draft
commission: the entry "blocks" in docs/vision/maps/quotients.md (level-2 unit "quotients", the spine; the map is on pull request 586 and is not on this branch)
checks: dev.grp.cosets.normal-subgroups.blocks-that-multiply/checks/
purpose: >-
  The rule (aH)(bH) = abH is tried on the cosets of a subgroup and fails in S₃: one coset, two
  names, two answers. The condition that removes the failure is found by computing, and it is that
  conjugates of elements of H stay in H; that is taken as the definition of a normal subgroup, and
  its other forms follow. Then the question is turned round: among all partitions of a group, the
  ones whose blocks multiply are exactly the partitions into the cosets of a normal subgroup, the
  block of the identity. The reader sees which single instance of the condition forces normality,
  and where the argument needs inverses.
assumes:
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.coset, capability: read}
  - {atom: grp.cosets.conjugate, capability: read}
  - {atom: grp.foundations.subgroup, capability: state}
  - {atom: grp.cosets.set-product, capability: read}
  - {atom: grp.cosets.set-product-laws, capability: read}
  - {atom: grp.order.equivalence-and-partition, capability: read}
  - {atom: grp.permutations.sign, capability: read}
---

The integers fall into six classes modulo $6$, and the classes can be added. To add the class of $2$ to the class of $5$ one adds $2$ and $5$ and takes the class of the result, which is the class of $1$. Nobody who does this stops to ask whether the answer would have been different had the first class been called the class of $8$ and the second the class of $-1$. It would not: $8 + (-1) = 7$, and $7$ lies in the class of $1$. With $14$ and $11$ the sum is $25$, and $25$ lies in the class of $1$ again.

The six classes are the cosets of the subgroup $6\mathbb{Z}$ of $\mathbb{Z}$. This development asks what made the addition of classes possible, and how far it reaches. Given a group cut into pieces, when can the pieces be multiplied by multiplying their members?

You are assumed to be able to say what a subgroup is, to have read the definitions of a coset and of a conjugate, and to use the criterion for two cosets to be equal without looking it up: for a subgroup $H$ of $G$, the cosets $aH$ and $bH$ are equal exactly when $a^{-1}b \in H$, and exactly when $b \in aH$ ([[grp.cosets.coset-equality]]). In the later sections products of subsets appear, $ST = \lbrace st : s \in S,\ t \in T \rbrace$, with the rules for computing with them ([[grp.cosets.set-product]], [[grp.cosets.set-product-laws]]), and so do the correspondence between partitions and equivalence relations and, in one example, the sign of a permutation.

## 1. A rule that uses names

Let $H$ be a subgroup of a group $G$. The addition of residue classes suggests a rule for multiplying two left cosets of $H$:

$$(aH)(bH) = abH .$$

Read it as an instruction. To multiply two cosets, pick an element of each, multiply the two elements, and take the coset that contains the product. The instruction refers to the elements $a$ and $b$, but what it is given is two cosets. A coset is a set, and when $H$ has more than one element so has each of its cosets. Every element of a coset is a representative of it, a name for it. So the rule defines something only if every choice of names leads to the same coset.

Let us try it in the smallest group that is not abelian ([[grp.classification.order-up-to-7]]). Take $G = S_3$ and $H = \lbrace e, (1\,2) \rbrace$. Permutations are composed from right to left, so that $(1\,3)(1\,2) = (1\,2\,3)$ and $(2\,3)(1\,2) = (1\,3\,2)$. The three left cosets of $H$ are

$$H = \lbrace e, (1\,2) \rbrace, \qquad (1\,3)H = \lbrace (1\,3), (1\,2\,3) \rbrace, \qquad (2\,3)H = \lbrace (2\,3), (1\,3\,2) \rbrace .$$

Multiply the coset $(1\,3)H$ by itself. It has two names, $(1\,3)$ and $(1\,2\,3)$, so there are four ways to follow the instruction:

$$(1\,3)(1\,3) = e, \qquad (1\,3)(1\,2\,3) = (1\,2), \qquad (1\,2\,3)(1\,3) = (2\,3), \qquad (1\,2\,3)(1\,2\,3) = (1\,3\,2) .$$

The first two products lie in $H$. The last two lie in $(2\,3)H$. The rule has given two answers to one question, so for this subgroup it is not a rule at all.

::check check-01

## 2. Where the failure is

Something more can be read off the four products. The two that began with the name $(1\,3)$ agree with each other, and so do the two that began with $(1\,2\,3)$. Changing the name of the second coset did no harm. Changing the name of the first did.

To see whether that is an accident, do the computation once for every group. Let $H \le G$, and let $a, a'$ be two names of one coset and $b, b'$ two names of another: $aH = a'H$ and $bH = b'H$. By the criterion for equal cosets the elements

$$n = a^{-1}a' \qquad \text{and} \qquad n' = b^{-1}b'$$

lie in $H$, and $a' = an$, $b' = bn'$. The two answers the rule can give are $abH$ and $a'b'H$. By the criterion again they are equal exactly when $(ab)^{-1}(a'b')$ lies in $H$, and

$$(ab)^{-1}(a'b') = b^{-1}a^{-1} \cdot an \cdot bn' = (b^{-1}nb)\,n' .$$

Now $n' \in H$, and $H$ is a subgroup. So $(b^{-1}nb)\,n'$ lies in $H$ exactly when $b^{-1}nb$ does: if $x n' \in H$ then $x = (xn')n'^{-1} \in H$, and if $x \in H$ then $xn' \in H$. We have found that

$$abH = a'b'H \quad \text{exactly when} \quad b^{-1}nb \in H, \qquad \text{where } n = a^{-1}a' .$$

Three things can be seen in this.

The element $n'$ has disappeared. Renaming the second coset never changes the answer, in any group and for any subgroup. This is what the four products showed.

The trouble is the element $n$ of $H$ by which the two names of the first coset differ. In the product $a\,n\,b\,n'$ it stands on the wrong side of $b$. To absorb it into $H$ it has to be carried past $b$, and what arrives on the other side is $b^{-1}nb$, not $n$. In $S_3$ the two names $(1\,3)$ and $(1\,2\,3)$ differ by $n = (1\,3)(1\,2\,3) = (1\,2)$, and with $b = (1\,3)$ we get $b^{-1}nb = (1\,3)(1\,2)(1\,3) = (2\,3)$, which is not in $H$.

Every element $n$ of $H$ and every element $b$ of $G$ can occur. Take $a = e$ and $a' = n$, which are two names of the coset $H$, and $b' = b$. So the rule gives one answer for all choices of names if and only if

$$b^{-1}nb \in H \quad \text{for all } b \in G \text{ and all } n \in H .$$

As $b$ runs over $G$ so does $g = b^{-1}$, and the condition reads: $gng^{-1} \in H$ for all $g \in G$ and $n \in H$. The element $gng^{-1}$ is the conjugate of $n$ by $g$. The condition we were led to is that $H$ contains every conjugate of each of its elements. It has a name.

::atom grp.cosets.normal-subgroup

For the moment we need only the first paragraph, the definition. The list of seven forms is a theorem, and we return to it in section 4; until then "normal" means condition 2 and nothing else. The subgroup $\lbrace e, (1\,2) \rbrace$ of $S_3$ is not normal, since the conjugate $(2\,3)$ of $(1\,2)$ lies outside it. Every subgroup of $\mathbb{Z}$ is normal, since in an abelian group $gng^{-1} = n$.

## 3. The theorem

The step of carrying an element of the subgroup past another element will be used so often that it is worth isolating.

::atom grp.cosets.move-past-normal

::atom grp.cosets.move-past-normal.proof-solve-for-the-new-element

The statement calls itself the elementwise form of condition 3. Its proof, as you see, uses the definition only.

The computation of section 2 is a proof of the following theorem. Here is the theorem as the library states it, with the proof arranged in the usual way, one direction at a time.

::atom grp.cosets.coset-multiplication-well-defined

::atom grp.cosets.coset-multiplication-well-defined.proof-change-representatives

The last sentence of the statement deserves attention, and Steps 4 and 5 are where it is earned. To prove that $H$ is normal the proof does not use the whole of the hypothesis. It uses it only for the coset $H$ itself under its two names $e$ and $h$, multiplied by one coset $bH$ under one name. That single kind of instance already contains everything: if the rule survives it, the rule survives every change of names.

::check check-02

::check check-03

The library keeps the cases of section 1 together, with a third, and its account of what they share can now be read.

::atom grp.cosets.pair-residues-quaternions-and-s3

The last paragraph of that example looks ahead in two ways. It uses the equality $aN = Na$, which is one of the forms of normality that section 4 proves, and it says that the cosets of a normal subgroup form a group, which section 5 will show. The error it guards against is kept as a false claim.

::atom grp.cosets.false-quotient-by-any-subgroup

::atom grp.cosets.false-quotient-by-any-subgroup.witness

### The habit behind the theorem

What we did in sections 1 and 2 is an instance of something to be done whenever a definition uses a name.

::atom tech.check-well-definedness

Section 2 can be read through item (b). The rule makes two choices. Changing the second name alone cost nothing, and changing the first alone carried the whole condition. Here is the same check on rules that have nothing to do with products of cosets.

::atom grp.cosets.eg-squaring-on-residues

::check check-04

And here is the check failing for a rule that looks innocent, on the same subgroup of $S_3$ as before.

::atom grp.cosets.false-gh-to-hg-well-defined

::atom grp.cosets.false-gh-to-hg-well-defined.witness

## 4. Other ways to say it

The prompt in the example of section 3 asked you to compare the left coset $(1\,3)H$ with the right coset $H(1\,3)$, and found them different. That is no coincidence. The definition of a normal subgroup was chosen because the computation produced it, but it is rarely the form in which normality is met. Sometimes one knows the cosets of $H$, sometimes the conjugacy classes of $G$. The list in the definition gave seven conditions and claimed that they are equivalent. That claim is a theorem.

::atom grp.cosets.normal-subgroup-equivalences

::atom grp.cosets.normal-subgroup.proof-cycle-of-implications

The proof is long because there are seven conditions. Its plan is short: conditions 1, 3 and 4 are tied to condition 2 by a chain, and conditions 5, 6 and 7 are each tied to it directly, or to condition 3.

Condition 7 is the one that speaks to our question. The rule of section 1 multiplied cosets through names. Condition 7 multiplies them as sets, with no names at all: the set $(aH)(bH)$ of all products of an element of $aH$ with an element of $bH$. For the subgroup $H = \lbrace e, (1\,2) \rbrace$ of $S_3$ we computed such a set in section 1: the four products of $(1\,3)H$ with itself are $e$, $(1\,2)$, $(2\,3)$ and $(1\,3\,2)$, four different elements, and a left coset of $H$ has two. So for this subgroup, which is not normal, the set product of two of its cosets is not always a coset. Condition 7 says that for a normal subgroup it always is one, and Step 10 says which: $(aH)(bH) = abH$ as sets.

Step 2 is the delicate one. It obtains equality from inclusion by using the inclusion twice, for $g$ and for $g^{-1}$. The remark after the proof says what happens if one tries to do it for a single $g$, and the library records the outcome.

::atom grp.cosets.false-one-sided-containment

::atom grp.cosets.false-one-sided-containment.witness

::check check-05

### Which subgroups are normal

With the seven forms available, here are subgroups that are normal and subgroups that are not.

::atom grp.cosets.abelian-all-normal

::atom grp.cosets.abelian-all-normal.proof-conjugation-is-trivial

Step 2 of this proof names condition 1. Its computation $ghg^{-1} = h$ gives the definition directly as well, since $h \in H$.

::atom grp.cosets.eg-normal-subgroups

Three of the five items check the definition by a direct computation. The item on the rotations of $D_n$ quotes a criterion from the library that this development does not prove, [[grp.cosets.normality-on-generators]]. The item on $V_4$ uses condition 5 and a fact about conjugacy in $S_4$ that is also quoted. The last item is worth a second look for another reason: the translations form a normal subgroup, and yet conjugation can move a translation to a different one. Normality says that the subgroup is carried to itself as a set. It does not say that its elements stay where they are, which is the remark "in general $n' \ne n$" in the statement about moving past a normal subgroup.

::check check-06

::atom grp.cosets.eg-not-normal

::atom grp.cosets.false-every-subgroup-normal

::atom grp.cosets.false-every-subgroup-normal.witness

::check check-07

## 5. The question turned round

So far the pieces were given: they were the cosets of a subgroup, and we asked when they multiply. But the opening question was about any way of cutting a group into pieces. The cosets of a subgroup are one way to partition a group, and in general there are others. In $\mathbb{Z}/3$ under addition the partition into $\lbrace 0 \rbrace$ and $\lbrace 1, 2 \rbrace$ is not the partition into the cosets of any subgroup: the subgroup would be the block that contains $0$, and the cosets of $\lbrace 0 \rbrace$ are single points. Could some partition that does not come from a subgroup have blocks that multiply?

First the question has to be put exactly.

::atom grp.cosets.compatible-partition

The second paragraph of the definition does a piece of work that should not be passed over. Once a partition of a group is compatible, its blocks do not merely have a product: they form a group, and the paragraph gives the reasons. Compatibility is the only thing to check.

::atom grp.cosets.eg-partition-of-multiplicative-integers

For the partition of a group $G$ into the left cosets of a subgroup $H$, the relation $a \sim a'$ means $aH = a'H$, and compatibility is word for word the condition of section 3 that the rule $(aH)(bH) = abH$ is well defined. So the theorem of section 3 says: the partition into the left cosets of $H$ is compatible exactly when $H$ is normal. That gives a supply of compatible partitions of a group, one for each normal subgroup. The surprise is that there are no others.

::atom grp.cosets.compatible-partition-is-normal-cosets

::atom grp.cosets.compatible-partition-is-normal-cosets.proof-block-of-the-identity

Part 1 is section 3 again, as Step 1 says; the name $G/N$ and the reference to the quotient group belong to [[grp.cosets.quotient-group]], which this development does not open. All that is new is part 2, and it is worth seeing how little it is given. A compatible partition comes with no subgroup. The proof has to produce one, and the only candidate in sight is the block that contains $e$. Everything is then obtained from one device, the line marked $(\ast)$: a relation $x \sim y$ may be multiplied on either side by any element. The last sentence of Step 5 uses condition 3 of section 4.

::check check-08

Put together with section 3, the theorem answers the question of this development. Let a group be partitioned in any way at all. If the blocks can be multiplied through their members, then one of the blocks is a normal subgroup $N$, namely the block of $e$, and the others are its cosets. Conversely the cosets of each normal subgroup form such a partition. And by the definition above the blocks of such a partition form a group.

### One theorem, proved twice

The theorem on partitions gives a second way to see why the rule of section 1 forces normality.

::atom grp.cosets.coset-multiplication-well-defined.proof-through-compatible-partitions

Notice what this proof takes from the theorem on partitions and what it does not. It takes one direction: if the rule is well defined then $H$, being the block of $e$, is normal. It uses the whole of that hypothesis, so the last sentence of the statement, about the single kind of instance, still rests on the first proof. For the other direction it goes to condition 7, and Step 3 says why: part 1 of the theorem on partitions was proved from the very theorem in hand.

::atom grp.cosets.coset-multiplication-well-defined.proof-through-compatible-partitions.comparison

## 6. Where inverses are needed

The proof of the theorem on partitions ended with a remark: inverses were used in three places. That invites the question of what happens where there are none. The definition of a compatible partition was given for a monoid, and one of its examples was a monoid, so the question makes sense.

::atom grp.cosets.false-compatible-partition-in-a-monoid

::atom grp.cosets.false-compatible-partition-in-a-monoid.witness

In this monoid the block of the identity has stopped determining the partition. The partition of $\mathbb{N}$ into single points is compatible too, since $a \sim a'$ then means $a = a'$, and it has the same block of $0$, namely $\lbrace 0 \rbrace$. So here are two compatible partitions of one monoid with the same block of the identity. In a group that cannot happen, by part 2 of the theorem.

::check check-09

## 7. The same theorem in the language of relations

A partition of a set and an equivalence relation on it are the same information ([[grp.order.equivalence-and-partition]]): the blocks are the classes. Everything in section 5 can therefore be said about relations, and the library says it there too. The general statement about an operation and an equivalence relation, with no group in sight, is this.

::atom grp.order.well-defined-operation

Condition (c) divides compatibility into two halves, one for each side. Section 2 met the two halves before they had names. For the relation "same left coset of $H$", changing the name of the second coset while the first is kept is compatibility on the left, and it held for every subgroup. Changing the name of the first is compatibility on the right, and it was the whole of the condition. The library records that one half does not give the other, with the subgroup of $S_3$ we began with.

::atom grp.order.false-one-sided-compatibility

::atom grp.order.false-one-sided-compatibility.witness

For a group, the theorem of section 5 becomes the following.

::atom grp.order.congruence-on-group

Its two parts are the two parts of the theorem on partitions in the opposite order. It has two proofs of its own in the library. One, [[grp.order.congruence-on-group.proof-class-of-the-identity]], moves every relation to the identity as the proof in section 5 did. The other, [[grp.order.congruence-on-group.proof-set-product-of-cosets]], works with whole classes multiplied as sets and never chooses a representative; the two are compared in [[grp.order.congruence-on-group.proof-set-product-of-cosets.comparison]].

## Looking back

The question was when the blocks of a partition of a group can be multiplied through their members. For the cosets of a subgroup $H$ the answer was found by computing: two names of the first coset differ by an element $n$ of $H$, that element has to be carried past $b$, and it arrives as $b^{-1}nb$. The rule gives one answer exactly when every such conjugate is again in $H$. That condition was taken as the definition of a normal subgroup, and a single kind of instance of the rule, the coset $H$ under its two names $e$ and $h$, was enough to force it.

The definition has six other forms. One of them, that the product of two cosets as sets is a coset, describes the same multiplication with no names in it.

Then the cosets were forgotten and the question was asked of an arbitrary partition. The blocks multiply exactly when the partition is the partition into the cosets of a normal subgroup, and the subgroup is recovered as the block of the identity. The proof multiplied relations by inverses in three places, and in the monoid $\mathbb{N}$, where only $0$ has an inverse, the conclusion fails.

So a normal subgroup is what a partition of a group with a multiplication on its blocks looks like from the block of $e$. The blocks then form a group. What that group is, and how to compute in it, is the subject of [[grp.cosets.quotient-group]].

## Work

The problems are in increasing order of demand. The first asks you to recognise normal subgroups in the group of section 1. The second asks you to find the false step in an argument, and the third to produce a failure of the rule in a group where it has not been shown to you. The fourth is about condition 7 for a subgroup that is not normal; its printed solution uses a counting formula that this development does not assume, and the count can also be made by listing. The fifth takes the theorem on partitions one side at a time. The last is harder and leaves the groups.

::problem x.grp.cosets.normal-subgroups.01

::problem x.grp.cosets.quotient-group.06

::problem x.grp.cosets.quotient-group.05

::problem x.grp.cosets.normal-subgroups.16

::problem x.grp.cosets.quotient-group.21

::problem x.grp.cosets.quotient-group.23
