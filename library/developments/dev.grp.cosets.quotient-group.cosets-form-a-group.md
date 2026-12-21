---
id: dev.grp.cosets.quotient-group.cosets-form-a-group
title: What group do the cosets of a normal subgroup form?
status: draft
commission: the entry "quotient" in docs/vision/maps/quotients.md (inquiry "quotients", issue 582, the spine)
checks: dev.grp.cosets.quotient-group.cosets-form-a-group/checks/
purpose: >-
  A first meeting with the group G/N, for a reader who knows that the cosets of a normal subgroup
  can be multiplied through their members. The cosets are shown to form a group by two arguments,
  one through representatives and one through products of subsets, and the reader sees which
  clause of the theorem each argument establishes. Then the group is computed in: its order, the
  rule that a coset is the identity exactly when its members lie in N, the order of a coset, and
  a run of small cases. Two false claims mark what a quotient need not be.
assumes:
  - {atom: grp.cosets.coset-multiplication-well-defined, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: state}
  - {atom: grp.cosets.lagrange, capability: state}
  - {atom: grp.cosets.index, capability: read}
  - {atom: grp.cosets.coset-space, capability: read}
  - {atom: grp.cosets.set-product, capability: read}
  - {atom: grp.cosets.set-product-laws, capability: read}
  - {atom: grp.foundations.order-of-element, capability: apply}
  - {atom: grp.cosets.order-of-element-divides, capability: state}
  - {atom: grp.foundations.isomorphic-groups, capability: read}
  - {atom: grp.foundations.cyclic-group, capability: read}
  - {atom: grp.cosets.abelian-all-normal, capability: state}
  - {atom: grp.classification.order-up-to-7, capability: read}
---

You know what the cosets of a subgroup are, when two of them are equal, and that they cut the group into pieces of one size. You also know that for some subgroups the pieces can be multiplied: choose a member of each of two cosets, multiply the members, and take the coset the product lies in. For a subgroup that is normal the answer does not depend on the members chosen. For a subgroup that is not normal there are cosets for which it does.

So for a normal subgroup $N$ of a group $G$ there is an operation on the set of cosets. A set with an operation invites a question, and it is the question of this development: is it a group, and if so, which one? We shall answer the first half in general and the second half case by case. You are assumed to be able to use the criterion for equal cosets, the theorem on multiplying cosets and the order of an element; to know the definition of a normal subgroup, the statement of Lagrange's theorem and its corollary that the order of an element of a finite group divides the order of the group, and that every subgroup of an abelian group is normal; and to have read the definitions of the index, of the product of two subsets of a group, of a cyclic group and of isomorphic groups. The examples name small groups ($V_4$, $S_3$, $D_4$, $Q_8$) and cite results about them, among them the list of the groups of order at most $7$. Where an example cites a result that this development neither assumes nor needs, the prose after it says so.

We begin with two cases in which there are only two cosets.

::atom grp.cosets.pair-rotations-in-d4-and-even-permutations-in-s3

In each case the set of cosets has two elements, "inside" and "outside", and the rule for multiplying them through their members is the multiplication of $1$ and $-1$. The numbers $1$ and $-1$ form a group under multiplication. So in these two cases the cosets form a group, and we know which.

Here is the theorem that makes the rule available in general. It is the starting point, and it is not proved again here.

::atom grp.cosets.coset-multiplication-well-defined

## 1. The statement

From now on $N$ is a normal subgroup of $G$, and $G/N$ is the set of its cosets ([[grp.cosets.coset-space]]). Since $gN = Ng$ for every $g$ (condition 3 of [[grp.cosets.normal-subgroup]]), there is no need to say left or right.

::atom grp.cosets.quotient-group

The statement has four numbered parts, and they are not of one kind. The paragraph after them writes the operation, the identity and the inverses again in additive notation.

Part 1 makes two assertions about the rule $(aN)(bN) = abN$. The first is that it is an operation on $G/N$, which is to say that the coset $abN$ is determined by the cosets $aN$ and $bN$ and not by the elements $a$ and $b$ used to name them. For a normal subgroup that is the theorem just recalled. The second assertion is new: the coset $abN$ is also the product of $aN$ and $bN$ as subsets of $G$, the set of all products $xy$ with $x \in aN$ and $y \in bN$ ([[grp.cosets.set-product]]).

Part 2 is the definition, and it stands on part 1: the words "with the operation $(aN)(bN) = abN$" make sense only once the rule is known to be an operation. Beside the definition it asserts that the operation makes $G/N$ a group, names the identity and the inverses, and gives the rule for powers.

Part 3 counts the group. Part 4 is the criterion for equal cosets for the subgroup $N$, as the statement says, read in the group $G/N$: once the identity of that group is known to be the coset $N$, the criterion tells which cosets are the identity. It is set down because it is how every computation in $G/N$ ends. To decide whether two elements of $G/N$ are equal, one decides whether an element of $G$ lies in $N$.

Before any of this is proved, it can be used.

::check check-01

## 2. The axioms come down from $G$

Two arguments follow, in this section and the next. Each of them proves that $G/N$ is a group, so that fact is proved twice. Neither of them proves the whole statement, and it is worth knowing in advance what each one does.

- The argument of this section takes from the theorem on multiplying cosets that the rule is an operation. It then proves the three group axioms, the rule for powers, part 3 and part 4. It says nothing about the product of two cosets as subsets, the second assertion of part 1.
- The argument of the next section proves part 1 entire, both assertions, and then the three group axioms. It does not prove the rule for powers, part 3 or part 4.

Each proof says this of itself in its closing remarks.

::atom grp.cosets.quotient-group.proof-axioms-descend

Look at steps 2, 3 and 4. Each is one line, and each line has the same shape: write the cosets through representatives, apply the rule, and use the corresponding axiom of $G$ on the representatives. Associativity in $G/N$ is associativity in $G$; the identity of $G/N$ is the coset of the identity of $G$; the inverse of a coset is the coset of the inverse. Nothing had to be found. That is the sense of the title of this section.

The lines are short because the work was done before they began. Each of them writes a coset as $aN$ and computes with $a$, and that is legitimate only because the outcome does not depend on $a$.

::check check-02

Steps 6 and 7 are of a different kind from the rest. Step 6 counts a set: the elements of $G/N$ are the cosets of $N$, and the index is by definition their number. Step 7 is the criterion for equal cosets, with the one addition that the identity of the group $G/N$ is now known to be the coset $N$.

## 3. The cosets multiplied as sets

The second argument does not use the theorem on multiplying cosets. It starts from an operation that every group already has on its subsets: for subsets $S$ and $T$ of $G$, the set $ST$ of all products $st$ with $s \in S$ and $t \in T$. This operation is associative, a subgroup $H$ satisfies $HH = H$, and brackets may be dropped in expressions such as $a(Nb)N$; these are parts 1 and 5 of [[grp.cosets.set-product-laws]]. The product of two subsets involves no choice. So if the product of two cosets, as sets, turns out to be a coset, there is an operation on $G/N$ with nothing to check.

::atom grp.cosets.quotient-group.proof-set-product-of-cosets

The displayed line in step 1 carries most of the proof: steps 3 and 4 are instances of it, and step 2 is the associativity of the product of subsets. Normality is used once in the line, where $Nb$ is replaced by $bN$. The line proves both assertions of part 1 together. It shows that the set product of $aN$ and $bN$ is the coset $abN$; and since the set product is determined by the two sets, so is $abN$, which is the statement that the rule on representatives is an operation.

For a subgroup that is not normal the replacement of $Nb$ by $bN$ is not available, and the set product of two cosets can fail to be a coset. One case can be computed in full.

::check check-03

The library sets the two arguments side by side.

::atom grp.cosets.quotient-group.proof-set-product-of-cosets.comparison

The last two sentences of the comparison should be read with the definition of a compatible partition beside it ([[grp.cosets.compatible-partition]]). As that definition records, in a monoid a compatible partition gives an operation on the blocks that is associative and has an identity; the computations are those of steps 2 and 3 of the first proof. Step 4 of that proof is about inverses, and the definition supplies an inverse for each block when the monoid is a group.

Now the two arguments can be put together. The second proves part 1 and the group axioms. The first proves the group axioms, the rule for powers, and parts 3 and 4. The remarks of the second proof observe that steps 5, 6 and 7 of the first use only that $G/N$ is a group under this operation, together with the index and the criterion for equal cosets; so they may be read after either proof of the axioms. A proof of the whole statement is therefore step 1 of the second proof followed by all of the first, or the second proof followed by steps 5 to 7 of the first. Neither proof atom is such a proof on its own.

::check check-04

## 4. First quotients

The group is now in hand, and the rest of this development computes in it. To *identify* a quotient is to name a group one already knows and give an isomorphism from $G/N$ to it ([[grp.foundations.isomorphic-groups]]). Nothing proved so far does that in general. In each case below it is done by hand, and the tool is most often part 4.

We start where the notation $G/N$ comes from.

::atom grp.cosets.eg-residue-classes

The example describes the cosets as a set; a transversal, which it mentions, is a choice of one element from each coset, and is not needed below. Now add the group. The equation $a + n\mathbb{Z} = n\mathbb{Z} + a$ in the example says that $n\mathbb{Z}$ is normal in $\mathbb{Z}$ (condition 3 of [[grp.cosets.normal-subgroup]]), so $\mathbb{Z}/n\mathbb{Z}$ is a group under

$$(a + n\mathbb{Z}) + (b + n\mathbb{Z}) = (a + b) + n\mathbb{Z},$$

by the additive form of the statement. Its elements are the residue classes modulo $n$ and its operation is the addition of residues; for $n \ge 1$ it has $n$ elements, since there are $n$ cosets. The rule for powers, written additively, is $k(a + N) = ka + N$. With $a = 1$ it says that the coset of an integer $k$ is $k(1 + n\mathbb{Z})$: every element of $\mathbb{Z}/n\mathbb{Z}$ is a multiple of the single element $1 + n\mathbb{Z}$.

In the next example the group and the subgroup are both infinite, and the quotient is finite.

::atom grp.cosets.eg-integer-matrices-mod-even

This is part 3 at work. The order of $M/E$ is the index $[M:E] = 16$, and the formula $|G|/|N|$ has no meaning here. Notice also how the quotient was identified. A map was defined on cosets by doing something to a representative, reducing its entries, and so it had to be checked that the result does not depend on the representative. The check was part 4: two matrices in one coset differ by an element of $E$.

The same pattern identifies a quotient of a group that need not be abelian.

::atom grp.cosets.eg-gl-mod-sl

Here part 4 does two things. It describes the cosets, since $B \in AS$ exactly when $A^{-1}B \in S$, and it shows that the map $AS \mapsto \det A$ is well defined and injective, since two cosets are equal exactly when their determinants are. A coset of $S$ is known by one number.

::check check-05

The last example of this section has a quotient that is not abelian, and identifies it by a different route: by its order and one computation.

::atom grp.cosets.eg-a4-s4-mod-v4

Three remarks. The example takes the normality of $V$ in $S_4$ from condition 5 of the definition, which is about conjugacy classes; this development does not use that condition elsewhere, and the claim that $V$ is a union of classes is the example's. In $A_4/V$ the example cites a theorem on groups of prime order, and the three cosets it lists can be seen directly to be the powers of one of them: $(1\,2\,3)^2 = (1\,3\,2)$, so $\bigl((1\,2\,3)V\bigr)^2 = (1\,3\,2)V$ by the rule for powers, and $(1\,2\,3)^3 = e$ gives $\bigl((1\,2\,3)V\bigr)^3 = V$. In $S_4/V$ the example cites another result for the conclusion that two cosets do not commute, but the computation it gives is complete without the citation: by the definition of the operation the two products are $(2\,3)V$ and $(1\,3)V$, and by part 4 these are equal exactly when $(1\,3)^{-1}(2\,3) \in V$, which fails. The identification with $S_3$ then rests on the list of groups of order $6$ ([[grp.classification.order-up-to-7]]), which is assumed.

## 5. The order of a coset

An element of $G/N$ is an element of a group, so it has an order. What is the order of $gN$, in terms of $g$ and $N$?

::atom grp.cosets.order-in-quotient

::atom grp.cosets.order-in-quotient.proof-coset-power-is-the-identity-coset

The proof draws on three clauses of the statement of section 1: the rule for powers in step 1, part 4 in step 1, and part 3 in step 4. All three were proved in steps 5 to 7 of the argument through representatives. Step 4 is the place where it matters that $G/N$ is a group and not only a set of $n$ cosets: it applies a theorem about finite groups to $G/N$.

Part 1 turns the order of a coset into a question about $G$: which powers of $g$ lie in $N$. In additive notation, which multiples.

::atom grp.cosets.eg-residues-and-circle

The first case cites another theorem for the fact that $\mathbb{Z}/n\mathbb{Z}$ is cyclic of order $n$; section 4 found that it has $n$ elements and that each is a multiple of $1 + n\mathbb{Z}$.

Parts 2 and 3 of the proposition bound the order of $gN$ from above, by divisibility. They do not say that the order of $gN$ is the order of $g$, and the last sentence of the example on $\mathbb{Q}/\mathbb{Z}$ shows how far apart the two can be. The next example makes the same point in small cases, and adds that the order of a representative is not even determined by the coset.

::atom grp.order.eg-order-in-quotient

::check check-06

What the proof of the proposition did in its last step is done often enough to have a name.

::atom tech.work-in-a-quotient

Of the two uses described there, the first is the proof above. The second cites a proof this development does not show.

::check check-07

## 6. Two groups with one quotient

The groups $D_4$ and $Q_8$ have order $8$, and each has a normal subgroup of order $2$.

::atom grp.cosets.eg-quotients-by-centre-d4-q8

The example identifies each quotient without writing down an isomorphism. It finds the order, which is $4$ by part 3, shows that every element squares to the identity, and reads the answer off the list of groups of order $4$ ([[grp.classification.order-up-to-7]]). The squares were computed by the rule for powers and part 4: $(gN)^2 = g^2N$, and this is the identity exactly when $g^2 \in N$.

The same two quotients are the subject of a guided comparison, [[grp.cosets.pair-d4-and-q8-central-quotients]], which asks whether either quotient could have been cyclic. It is not shown here.

Keep the conclusion of the example in view: two groups that are not isomorphic, a subgroup of order $2$ in each, and isomorphic quotients. So the isomorphism types of a normal subgroup and of its quotient do not together determine the group.

## 7. What a quotient need not be

Two expectations are natural after these examples, and both are false. The first comes from cases such as $S_4/V$ and $D_4/Z$, where a subgroup isomorphic to the quotient can be pointed to.

::atom grp.cosets.false-quotient-is-a-subgroup

::atom grp.cosets.false-quotient-is-a-subgroup.witness

The witness is the second half of section 6. Its second paragraph separates two things that are easy to run together. A subgroup that meets every coset of $N$ exactly once would be a copy of $G/N$ inside $G$, and there need not be one. And a copy of $G/N$ inside $G$ need not arise in that way.

::check check-08

The second expectation is that the quotient depends only on what kind of group $N$ is.

::atom grp.cosets.false-isomorphic-normal-subgroups-isomorphic-quotients

::atom grp.cosets.false-isomorphic-normal-subgroups-isomorphic-quotients.witness

Both quotients in the first witness were identified by the method of section 5. The order of each is $4$, and what tells them apart is the order of a coset, found by asking which multiples of an element lie in the subgroup.

## Looking back

The question was what group the cosets of a normal subgroup form. That they form a group was proved twice. Through representatives, each axiom for cosets is the same axiom of $G$, and the one thing that needs an argument, that the rule is an operation, is the theorem on multiplying cosets. Through products of subsets, the product of two cosets is a coset by one line that uses $Nb = bN$, and the operation needs no choice at all. The first argument also gave the rule for powers, the order $[G:N]$ and the working rule; the second also gave the agreement of the two descriptions of the product. The whole statement needs both.

Which group it is was worked out case by case, and section 4 onwards showed the means. The order is the index. Two cosets are compared by testing one element of $G$ for membership in $N$. The order of a coset $gN$ is the least $k \ge 1$ with $g^k \in N$, and it is infinite if there is no such $k$. With these, a quotient of small order can often be named from a list, and a larger one can be named by a map on cosets that is checked on representatives.

Two things a quotient need not be: isomorphic to a subgroup of $G$, and determined by the isomorphism type of $N$.

## Work

The problems are in increasing order of demand. The first two are computations in a quotient and with the order of a coset. The third asks you to assemble the proof of section 2 from its lines. The fourth tests the part of the proposition on orders that needs normality. The fifth asks for all the quotients of one group by its subgroups of order $2$, and meets the witness of section 7. The last is harder, and its method is not announced.

::problem x.grp.cosets.quotient-group.01

::problem x.grp.cosets.quotient-group.02

::problem x.grp.cosets.quotient-group.07

::problem x.grp.cosets.quotient-group.08

::problem x.grp.cosets.quotient-group.14

::problem x.grp.cosets.quotient-group.10
