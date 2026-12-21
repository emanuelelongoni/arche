---
id: dev.grp.homs.isomorphism-theorems.second-and-third
title: What is a quotient of a subgroup, and a quotient of a quotient?
status: draft
commission: the entry "second-third" in docs/vision/maps/quotients.md (level-2 unit "quotients", the spine; the map is on pull request 586 and is not on this branch)
checks: dev.grp.homs.isomorphism-theorems.second-and-third/checks/
purpose: >-
  Two questions that the correspondence theorem leaves, each answered by applying the first
  isomorphism theorem to one map. A subgroup H that does not contain N has an image in G/N; the
  image is HN/N, and restricting the projection to H shows that it is H/(H ∩ N). A normal
  subgroup M/N of the quotient can be divided out in turn; composing the two projections shows
  that the result is G/M. Each hypothesis is tested against its witness, and the part of the
  second theorem that needs no normality is separated from the part that does.
assumes:
  - {atom: grp.homs.first-isomorphism, capability: apply}
  - {atom: grp.homs.quotient-universal-property, capability: apply}
  - {atom: grp.homs.correspondence, capability: state}
  - {atom: grp.homs.image-preimage-formulas, capability: apply}
  - {atom: grp.homs.canonical-projection, capability: apply}
  - {atom: grp.homs.kernel-normal, capability: state}
  - {atom: grp.homs.kernel-image-subgroups, capability: state}
  - {atom: grp.homs.preimage-of-subgroup, capability: state}
  - {atom: grp.homs.image-of-normal-subgroup, capability: state}
  - {atom: grp.homs.injective-iff-trivial-kernel, capability: state}
  - {atom: grp.cosets.quotient-group, capability: state}
  - {atom: grp.cosets.normal-subgroup, capability: state}
  - {atom: grp.cosets.normality-is-relative, capability: state}
  - {atom: grp.homs.composite-of-homomorphisms, capability: state}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.lagrange, capability: state}
  - {atom: grp.cosets.index, capability: read}
  - {atom: grp.cosets.normaliser, capability: read}
  - {atom: grp.cosets.normaliser-universal-property, capability: read}
  - {atom: grp.foundations.subgroups-of-cyclic, capability: read}
---

Let $N$ be a normal subgroup of a group $G$, and let $\pi : G \to G/N$ be the projection, $\pi(a) = aN$. The correspondence theorem describes the subgroups of the quotient: by its part 1, every subgroup of $G/N$ is $A/N$ for exactly one subgroup $A$ of $G$ that contains $N$. That is a complete answer to the question it asks. Two further questions stand beside it, and they are the subject of this development.

The first is about a subgroup $H$ of $G$ that does not contain $N$. The correspondence does not list it, but the projection does not ignore it: $H$ has an image $\pi(H) = \lbrace hN : h \in H \rbrace$, and the image of a subgroup under a homomorphism is a subgroup ([[grp.homs.kernel-image-subgroups]]). So $\pi(H)$ is $A/N$ for exactly one subgroup $A$ containing $N$. Which subgroup is $A$? And what group is the image, described from $H$ alone?

The second is about dividing twice. By part 5 of the correspondence theorem the normal subgroups of $G/N$ are the groups $M/N$ with $M$ a normal subgroup of $G$ containing $N$. A normal subgroup can be divided out. What group is $(G/N)/(M/N)$? Part 5 states an answer in one line. We want to see where that answer comes from, and what each of its hypotheses is for.

You are assumed to be able to apply the first isomorphism theorem ([[grp.homs.first-isomorphism]]) and the universal property of the quotient ([[grp.homs.quotient-universal-property]]), to state the correspondence theorem ([[grp.homs.correspondence]]), and to use the formula $\pi^{-1}(\pi(X)) = XN$ ([[grp.homs.image-preimage-formulas]]). We begin with two cases in which everything can be listed.

::atom grp.homs.pair-integers-mod-12-and-d4-mod-half-turn

The third observation is our second question, answered in two cases. The second observation is our first question, and the pair leaves it open: it shows that three subgroups of $D_4$ have one image, and it does not say what group the image of a subgroup is. The listing already holds a warning. The subgroup $\langle s \rangle$ has two elements and its image $\lbrace N, sN \rbrace$ has two. The subgroup $\langle r \rangle$ has four elements, and its image is $\lbrace N, rN \rbrace$, because $r^2 N = N$ and $r^3 N = rN$; it has two. So the image of $H$ is sometimes as large as $H$ and sometimes smaller.

## 1. A map defined on the group

Both questions ask us to identify a group of cosets. The first isomorphism theorem is the tool for that, and it is worth recalling what it asks for. Given a homomorphism $f$, it returns an isomorphism from the domain of $f$ modulo $\ker f$ onto $\operatorname{im} f$, by the rule $a \ker f \mapsto f(a)$. So it asks for three things: a homomorphism, its kernel and its image. It does not ask us to define anything on cosets, and that is its use. The habit it supports has a name in the library, [[tech.identify-a-quotient-by-a-surjection]]: to identify a quotient, define a map on the group, where no choice of representative arises, and compute its kernel and its image.

For the first question we are given $N$, its projection $\pi$, and a subgroup $H$. The only map in sight that is defined on $H$ is $\pi$ with its domain cut down to $H$. The next statement computes its kernel and its image.

::atom grp.homs.restriction-of-projection

::atom grp.homs.restriction-of-projection.proof-kernel-and-preimage

Part 2 answers the first half of the first question. The subgroup of $G$ that contains $N$ and has the same image as $H$ is $HN$, the set of all products $hn$. Step 3 of the proof obtains it from the formula for going down to the quotient and back up, which adds the kernel.

Part 3 uses the symbol $HN/N$ for two things, and says that they agree. One is the quotient group of $HN$ by $N$, which exists because $N \trianglelefteq HN$. The other is the image $\rho(H)$, a set of cosets inside $G/N$. Step 6 shows that they are the same set of cosets with the same rule of multiplication.

::check check-01

## 2. The quotient of a subgroup

We now have a homomorphism $\rho$ on $H$, its kernel $H \cap N$, and its image $HN/N$. The first isomorphism theorem can be applied.

::atom grp.homs.second-isomorphism

::atom grp.homs.second-isomorphism.proof-restrict-the-projection

Steps 1 to 4 compute almost nothing: each cites the lemma on the restricted projection or a theorem about homomorphisms. Look in particular at Step 3. It proves that $H \cap N$ is normal in $H$ without conjugating a single element: $H \cap N$ is a kernel, and a kernel is normal. The library calls this move [[tech.show-normal-as-a-kernel]], and it has other proofs of the same shape. One of them shows that the preimage of a normal subgroup under a homomorphism is normal, because it is the kernel of that homomorphism followed by a projection ([[grp.homs.preimage-of-subgroup.proof-kernel-of-composite]]). Another, written in the language of group actions and not needed here, shows that a subgroup with two left cosets is the kernel of the action of the group on those two cosets ([[grp.cosets.index-two-normal.proof-action-on-the-two-cosets]]).

In the integers the theorem compares two familiar numbers.

::atom grp.homs.eg-gcd-and-lcm

::check check-02

The theorem says that the image of $H$ in $G/N$ is $H$ with $H \cap N$ divided out. It does not say that the image is a copy of $H$, and we saw at the start that it need not have as many elements as $H$. The stronger claim is tempting enough to be kept in the library as a false claim.

::atom grp.homs.false-hn-over-n-is-h

::atom grp.homs.false-hn-over-n-is-h.witness

The statement whose hypothesis was forgotten is this one.

::atom grp.homs.complement-copies-quotient

It has two proofs in the library. One is [[grp.homs.complement-copies-quotient.proof-move-past-the-normal-factor]], the proof that the witness takes apart. The other, [[grp.homs.complement-copies-quotient.proof-from-the-diamond]], uses the map $\rho$ of section 1: when $H \cap K = \lbrace e \rbrace$ the kernel of $\rho$ is trivial, so $\rho$ is injective, and it is an isomorphism from $H$ onto $HK/K$ whose inverse is $\psi$. Its closing remark reads the same statement off part 4 of the second theorem: with $H \cap K = \lbrace e \rbrace$, part 4 gives $H/\lbrace e \rbrace \cong HK/K$, and $H/\lbrace e \rbrace$ is a copy of $H$.

::check check-03

The second theorem is used as a move from one side of the isomorphism to the other. The library records the move, with the things to check before making it.

::atom tech.slide-across-the-diamond

## 3. What the theorem needs of $N$

Part 5 of the theorem claims more than we have used. The proof by restricting the projection forms the group $G/N$ in its first line, and for that $N$ must be normal in $G$. It reaches part 5 only in its last step, by replacing $G$ with the normaliser of $N$ ([[grp.cosets.normaliser]]), the largest subgroup in which $N$ is normal ([[grp.cosets.normaliser-universal-property]]). There is a second proof, which never forms $G/N$ and so shows directly how much normality is spent.

::atom grp.homs.second-isomorphism.proof-check-by-hand

The hypothesis $hNh^{-1} = N$ is used in Steps 1 to 4, and each of those steps conjugates an element of $N$, or all of $N$, by an element of $H$. Steps 5 to 8 conjugate nothing. Of the hypothesis they need only what Steps 1, 3 and 4 have delivered, namely that $HN$ is a subgroup and that the two sets of cosets are groups, so that $\varphi$ can be called a homomorphism.

::atom grp.homs.second-isomorphism.proof-check-by-hand.comparison

Now weaken the hypothesis once more. Let $H$ and $N$ be subgroups of $G$, and suppose nothing about conjugation. The first thing to go is part 1.

::atom grp.homs.false-product-of-subgroups-is-subgroup

::atom grp.homs.false-product-of-subgroups-is-subgroup.witness

In the witness there is no group $HN$, and so no quotient group $HN/N$. Look again at Step 5 of the proof by hand. Its chain of equivalences,

$$h(H \cap N) = h'(H \cap N) \iff h^{-1}h' \in H \cap N \iff h^{-1}h' \in N \iff hN = h'N ,$$

rests on the criterion for equal cosets, applied to the subgroup $H \cap N$ of $H$ and to the subgroup $N$ of $G$, and on the fact that $h^{-1}h'$ lies in $H$. It conjugates nothing, and it is a statement about cosets as sets. So the rule $h(H \cap N) \mapsto hN$ is still well defined and injective when neither subgroup normalises the other. What it can no longer be called, in general, is a homomorphism of groups, since $HN/N$ need not be a group. The library states what remains, with the second subgroup now called $K$ because it is no longer normal.

::atom grp.homs.diamond-indices

::atom grp.homs.diamond-index-equality

The proofs are [[grp.homs.diamond-indices.proof-match-cosets]] and [[grp.homs.diamond-index-equality.proof-match-cosets]]; the first step of the former is the chain of equivalences displayed above. There are three levels here, and it is worth keeping them apart.

- For any two subgroups $H$ and $K$ of $G$, the rule $h(H \cap K) \mapsto hK$ is a bijection from the left cosets of $H \cap K$ in $H$ onto the left cosets of $K$ that meet $H$, and $HK$ is the union of those cosets. This is part 1 of [[grp.homs.diamond-indices]].
- If $HK$ is a subgroup, the cosets of $K$ that meet $H$ are all the left cosets of $K$ in $HK$, so $[HK : K] = [H : H \cap K]$. This is [[grp.homs.diamond-index-equality]].
- If $H$ normalises $K$, both sets of cosets are groups and the bijection is an isomorphism. This is the second isomorphism theorem, parts 4 and 5.

::check check-04

One more variation suggests itself. Return to $H \le G$ and $N \trianglelefteq G$. The picture of $H$, $N$, $HN$ and $H \cap N$ looks symmetric in $H$ and $N$, and the indices match on both pairs of opposite sides. The isomorphism does not.

::atom grp.homs.false-diamond-other-side

::atom grp.homs.false-diamond-other-side.witness

::check check-05

## 4. The quotient of a quotient

We turn to the second question. Its setting has a name.

::atom grp.homs.nested-normal-pair

::atom grp.homs.third-isomorphism

The method is that of section 1: find a homomorphism, its kernel and its image. This time there are two natural maps, and so two proofs. The first starts from $G$ and goes down twice.

A word about letters before reading it. In this proof $\rho$ is the projection of $G/N$ onto $(G/N)/(M/N)$. It is not the restriction $h \mapsto hN$ of section 1, which has no part in the third theorem.

::atom grp.homs.third-isomorphism.proof-compose-projections

Step 4 does two things. The first isomorphism theorem, applied to $\psi$, gives the isomorphism $aM \mapsto (aN)(M/N)$ from $G/M$ onto $(G/N)/(M/N)$. Then the map $\varphi$ of part 2 of the statement is recovered as $\rho$ followed by the inverse of that isomorphism: $aN \mapsto (aN)(M/N) \mapsto aM$.

::check check-06

The second proof starts from $G/N$. It needs a map out of a quotient, and the universal property of the quotient supplies one without any check on representatives.

::atom grp.homs.third-isomorphism.proof-induced-map

In this proof the normality of $M/N$ is not prepared in advance. It is the conclusion of Step 2, where $M/N$ is normal because it is a kernel: the move of Step 3 in the proof of the second theorem, made again.

::atom grp.homs.third-isomorphism.proof-compose-projections.comparison

In the integers the theorem is a statement about reducing modulo one number and then modulo another.

::atom grp.homs.eg-third-theorem-in-the-integers

::check check-07

## 5. Each hypothesis and its witness

The last part of the statement names three hypotheses and says that each is needed: $N \le M$, $M \trianglelefteq G$ and $N \trianglelefteq G$. For each, the library keeps the theorem with that hypothesis dropped, as a false claim with a witness. First, containment.

::atom grp.homs.false-third-without-containment

::atom grp.homs.false-third-without-containment.witness

Next, the normality of the larger subgroup.

::atom grp.homs.false-third-without-normal-middle

::atom grp.homs.false-third-without-normal-middle.witness

Notice what survives in this case: the equality of indices, which is part 4 of the correspondence theorem and asks no normality of $M$.

Last, the normality of the smaller subgroup in the whole group. Here the tempting hypothesis is the chain $N \trianglelefteq M \trianglelefteq G$, which is weaker than a nested pair of normal subgroups because normality is not transitive ([[grp.cosets.false-normality-transitive]]).

::atom grp.homs.false-third-without-normal-bottom

::atom grp.homs.false-third-without-normal-bottom.witness

::check check-08

Part 4 of the statement, the relative form, needs one caution of the same kind. Its hypothesis is $K \trianglelefteq L$, and what the correspondence theorem returns from $K/N \trianglelefteq L/N$ is again $K \trianglelefteq L$. It does not return $K \trianglelefteq G$; the claim that it does is refuted in [[grp.homs.false-normal-upstairs-from-relative]].

Both theorems look like rules for cancelling in a fraction. The next example says how far that reading can be trusted. A companion to it, [[grp.homs.eg-cancellation-and-the-third-theorem]], does the same for the third theorem alone.

::atom grp.homs.eg-quotients-are-not-fractions

## 6. One map each

We have proved two theorems by one method. The following comparison sets them side by side. It writes $\sigma$ for the second projection, which the proof in section 4 called $\rho$.

::atom grp.homs.second-and-third-theorems-as-one-map-each

The comparison also settles how the two theorems stand to the correspondence theorem, from which we started. For the second theorem, the correspondence says that the image of $H$ is $A/N$ for one subgroup $A$ containing $N$, and the lemma of section 1 names it: $A = HN$. What the second theorem adds is a description of that image from inside $H$, as $H/(H \cap N)$. For the third theorem, the isomorphism is already a clause of part 5 of the correspondence theorem, and part 4 of [[grp.homs.third-isomorphism]] says which clause. What this development has added to that clause is two proofs of it and a witness for each hypothesis.

::check check-09

## Looking back

A subgroup $H$ that does not contain $N$ is seen in $G/N$ through its image. The image is $HN/N$, where $HN$ is the subgroup containing $N$ that the correspondence matches with it, and as a group it is $H/(H \cap N)$: the restricted projection $h \mapsto hN$ has kernel $H \cap N$. It is a copy of $H$ when $H \cap N$ is trivial. A quotient of a quotient of $G$ is a quotient of $G$: for a nested pair of normal subgroups $N \le M$, the composite of the two projections has kernel $M$, so $(G/N)/(M/N) \cong G/M$.

In both proofs the map was defined on a group and the first isomorphism theorem carried it to the quotient. Each theorem also has a proof that starts from a set of cosets, and those proofs were worth reading for what they show about hypotheses. The proof by hand of the second theorem uses of the normality of $N$ only that $H$ normalises $N$; and the equivalence at its centre uses no normality, which is why a bijection of cosets remains for any two subgroups $H$ and $K$, and an equality of indices whenever $HK$ is a subgroup. For the third theorem each of the three hypotheses has a witness against dropping it, and the equality of indices survives the loss of the normality of $M$.

## Work

The problems are in increasing order of demand. The first is the second theorem in the integers, with the isomorphism written out. The second supplies one step of the proof by restriction. The third computes four products with one normal subgroup of $S_4$. The fourth asks for the wrong step in an argument for the false claim of section 2. The fifth uses the second theorem as a tool. The sixth is the third theorem in a cyclic group, and the seventh asks for the wrong step in an argument for the first false claim of section 5. The last is harder: it is the question the witness in section 2 left for infinite groups.

::problem x.grp.homs.second-isomorphism.01

::problem x.grp.homs.second-isomorphism.03

::problem x.grp.homs.second-isomorphism.07

::problem x.grp.homs.second-isomorphism.05

::problem x.grp.homs.second-isomorphism.12

::problem x.grp.homs.correspondence.02

::problem x.grp.homs.correspondence.08

::problem x.grp.homs.second-isomorphism.14
