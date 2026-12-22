---
id: dev.grp.homs.first-isomorphism.dividing-out-the-kernel
title: What is left of a homomorphism once its kernel is divided out?
status: draft
commission: the entry "first-iso" in docs/vision/maps/quotients.md (level-2 unit "quotients", the spine; the map is on pull request 586 and is not on this branch)
checks: dev.grp.homs.first-isomorphism.dividing-out-the-kernel/checks/
purpose: >-
  First, when a homomorphism on G gives a map on G/N: exactly when N lies in the kernel, and then
  the induced map is unique and is a homomorphism. Taking N to be the whole kernel makes it
  injective, which is the first isomorphism theorem: a homomorphism is a projection, then an
  isomorphism, then an inclusion. The reader sees three proofs, each taking something different
  as given, what the theorem does not say, and the habit it pays for: to identify a quotient,
  define a map on the group and not on the cosets.
assumes:
  - {atom: grp.homs.fibres-of-homomorphism, capability: reconstruct}
  - {atom: grp.homs.kernel-normal, capability: state}
  - {atom: grp.homs.canonical-projection, capability: state}
  - {atom: grp.homs.injective-iff-trivial-kernel, capability: apply}
  - {atom: grp.homs.kernel-image-subgroups, capability: state}
  - {atom: grp.cosets.quotient-group, capability: state}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: state}
  - {atom: grp.foundations.isomorphic-groups, capability: read}
  - {atom: grp.foundations.transport-of-structure, capability: read}
  - {atom: grp.order.well-defined-map, capability: read}
  - {atom: grp.cosets.compatible-partition-is-normal-cosets, capability: read}
  - {atom: grp.permutations.sign, capability: read}
---

Let $f : G \to H$ be a homomorphism with kernel $K$. You know what $f$ does to $G$: it sorts the elements by their value, and the set of elements with the same value as $a$ is the coset $aK$, which is also $Ka$ ([[grp.homs.fibres-of-homomorphism]]). You know that $K$ is a normal subgroup of $G$ ([[grp.homs.kernel-normal]]), so that the cosets of $K$ form a group, the quotient $G/K$, and that sending each element to its coset is a homomorphism $\pi$ from $G$ onto $G/K$ whose kernel is $K$ ([[grp.homs.canonical-projection]]).

Put these side by side. Each coset $aK$ is the fibre of $f$ over $f(a)$, and each non-empty fibre of $f$ is such a coset. So the elements of the group $G/K$ are the non-empty fibres of $f$, and there is one of them for each value that $f$ takes. Passing from $G$ to $G/K$ discards exactly the distinction that $f$ never saw, the distinction between two elements of one fibre. The question of this development is what remains. Is the group $G/K$, whose product was defined inside $G$ with no reference to $H$, the same as the group of values of $f$, whose product is that of $H$?

You are assumed to be able to rebuild the description of the fibres just quoted; to state the theorem that kernels are the normal subgroups, the properties of the projection, and the facts that $G/N$ is a group and that the image of a homomorphism is a subgroup; and to use the criterion for equal cosets and the fact that a homomorphism is injective exactly when its kernel is trivial. The sign of a permutation appears in the examples.

Before any theory, count.

::check check-01

## 1. A rule on cosets

In each row of that table there were as many cosets of the kernel as values. To compare the group $G/K$ with the values we need a map between them, and there is one rule in sight: send the coset $aK$ to $f(a)$. Nothing in the way the rule is written requires the subgroup to be the kernel. For any normal subgroup $N$ of $G$ one can write

$$aN \mapsto f(a) .$$

We shall study the rule for a general $N$ first, because the general case shows which part of the answer is owed to the kernel.

A coset has as many names as it has elements, and the rule reads its value off a name. That is the danger.

::atom grp.homs.false-any-rule-on-cosets

::atom grp.homs.false-any-rule-on-cosets.witness

So the question "is this rule a map?" has content. The library has a word for the case in which the answer is yes.

::atom grp.homs.induced-homomorphism

The definition asks for a map and promises more. Here is the theorem it points to.

::atom grp.homs.quotient-universal-property

::atom grp.homs.quotient-universal-property.proof-constant-on-cosets

Part 1 answers the question about the rule: $aN \mapsto f(a)$ is a map exactly when $N \subseteq \ker f$. In the witness above, $6\mathbb{Z}$ is not contained in $4\mathbb{Z}$, and the theorem says that no map on $\mathbb{Z}/6\mathbb{Z}$ whatever satisfies $g(x + 6\mathbb{Z}) = x + 4\mathbb{Z}$ for all $x$.

Step 2 of the proof rests on a fact about maps of sets, [[grp.order.well-defined-map]]: a map on $X$ comes from a map on the classes of an equivalence relation exactly when it is constant on each class. The classes here are the cosets of $N$.

::check check-02

Part 2 says what the induced map is like, and it is worth reading slowly, because the rest of this development is a reading of it. The induced map $g$ has the same image as $f$. Its kernel is not the kernel of $f$, which is a subset of $G$, but the set of those cosets of $N$ that lie in the kernel of $f$.

::check check-03

::check check-04

The theorem is used so often that the library keeps its use as a method.

::atom tech.factor-through-the-quotient

The application named there is the subject of the next section.

## 2. The whole kernel

The induced map on $G/N$ exists when $N \subseteq \ker f$, and by the last sentence of part 2 it is injective exactly when $N = \ker f$. A larger $N$ is not allowed and a smaller one leaves a kernel behind. So take $N = K$.

::atom grp.homs.first-isomorphism

::atom grp.homs.first-isomorphism.proof-universal-property

This answers the question of the opening. The group $G/K$ and the group of values $\operatorname{im} f$ are isomorphic, and the isomorphism is the rule we began with, $aK \mapsto f(a)$. Dividing out the kernel leaves a copy of the image.

Step 2 of the proof finds the kernel of $g$ by listing it: the cosets $kK$ with $k \in K$, each of which is $K$. The last sentence of part 2 of the universal property gives the same conclusion at once, since here $N = \ker f$.

The proof has four short steps because the work was done in section 1. That is a good reason to use it and a poor reason to stop here. It does not show where the theorem comes from, and there are two other proofs that do, each in its own way.

## 3. The same theorem by hand

The second proof takes nothing from section 1. It writes the rule down and checks everything an isomorphism needs.

::atom grp.homs.first-isomorphism.proof-check-the-induced-map

The equivalence $(\ast)$ of Step 1 is the description of the fibres that you were assumed to know, with $aK = bK$ in place of $a^{-1} b \in K$. Steps 2 and 4 use nothing else. They are the two directions of $(\ast)$, and the idea of the proof says which is which.

::check check-05

The library keeps this computation as an instance of the check that a rule on names is a map.

::atom tech.check-well-definedness.eg-induced-map

Its last part is the situation of section 1 seen from this proof. For a normal subgroup $N$ inside $K$, the direction of $(\ast)$ that gives a map still holds with $N$ in place of $K$: if $aN = bN$ then $b = an$ with $n \in N \subseteq K$, so $f(b) = f(a)$. The direction that gives injectivity fails as soon as $N \ne K$: an element $k$ of $K$ outside $N$ has $f(k) = f(e)$ and $kN \ne eN$. The universal property is the first direction, stated once for every $N \subseteq K$. The first isomorphism theorem adds the second direction, which needs $N = K$.

## 4. Starting from the image

Both proofs so far begin with the group $G/K$ and build a map out of it. Each has to know that $K$ is normal, so that the cosets of $K$ can be multiplied: the proof from the universal property in its Step 1, where the universal property is quoted for the normal subgroup $K$, and the proof by hand in its Step 3, where the product of $G/K$ is used. The third proof does not begin there.

::atom grp.homs.first-isomorphism.proof-transport-from-the-image

::check check-06

Look at what was known at each step. In Step 2 (fibres multiply as their values do) the fibres were multiplied as subsets of $G$, and nothing was known about them except that each is the set of all elements which $f$ sends to one of its values. In Step 3 (carry the group structure across) they became a group, and the group law came from $\operatorname{im} f$ through the bijection of Step 1 (one fibre for each value). Only in Step 4 (recognise the cosets of the kernel) were they recognised as cosets.

The product of two cosets as sets is something you have met. Part 1 of [[grp.cosets.quotient-group]] says that for a normal subgroup $N$ the rule $(aN)(bN) = abN$ agrees with the product of the two cosets as subsets of $G$. Condition 7 of [[grp.cosets.normal-subgroup]] says more: a subgroup is normal as soon as the set product of any two of its left cosets is a left coset. Now read Step 2 together with the first half of Step 4, which finds that the fibre containing $a$ is $aK$ and uses nothing about $K$ except that it is the kernel. The non-empty fibres of $f$ are the left cosets of $K$, and the set product of two of them is again one of them. So the set product of two left cosets of $K$ is a left coset of $K$, and since $K$ is a subgroup ([[grp.homs.kernel-image-subgroups]]), condition 7 shows that $K$ is normal. The third proof did not need the normality of the kernel as an input to reach the isomorphism. What it shows about the fibres is enough to prove that normality. Only consequence 3, in Step 5, speaks of normal subgroups, and there the normality of $\ker f$ is quoted.

Step 1 used even less than Step 2. It did not use that $f$ is a homomorphism, or that $G$ is a group. What it says holds for every map between sets.

::atom grp.order.canonical-factorisation

Set this beside consequence 2 of the theorem. For a homomorphism $f$ with kernel $K$, two elements have the same value exactly when they lie in the same coset of $K$, so the classes of $\equiv_f$ are the cosets of $K$ and the set $X/{\equiv_f}$ is the set $G/K$. The projection is $\pi$, the bijection $\beta$ is $\bar f$, and the inclusion is $\iota$. The factorisation $f = \iota \circ \bar f \circ \pi$ of consequence 2 is therefore the factorisation that every map has. What the first isomorphism theorem adds for a homomorphism is that $G/K$ and $\operatorname{im} f$ are groups and that the three maps are homomorphisms, the middle one an isomorphism.

The library compares the three proofs.

::atom grp.homs.first-isomorphism.proof-transport-from-the-image.comparison

The comparison looks outward in several places: to the third isomorphism theorem, to rings, vector spaces and modules, and to the orbit–stabiliser theorem. Those are pointers to statements that this development does not prove.

One debt can now be paid. The statement [[grp.homs.surjection-with-multiplying-fibres]] starts from a surjective map $f$ from a group $G$ onto a set $X$ whose fibres multiply through their members. It concludes that $X$ has exactly one operation $\ast$ with $f(ab) = f(a) \ast f(b)$ for all $a, b \in G$, that $(X, \ast)$ is a group, and that $f$ is a homomorphism onto it whose kernel is the fibre $N$ containing $e$. It leaves the comparison of $(X, \ast)$ with $G/N$ to the first isomorphism theorem, and consequence 1 supplies it: $f$ is a surjective homomorphism onto $(X, \ast)$ with kernel $N$, so $aN \mapsto f(a)$ is an isomorphism from $G/N$ onto $(X, \ast)$.

## 5. What the theorem says, and what it does not

The theorem identifies $G/\ker f$ with the image of $f$. Each of its three consequences is easy to misremember, and we take them in turn.

### The image is not the target

Consequence 1 has a hypothesis.

::atom grp.homs.false-quotient-is-codomain

::atom grp.homs.false-quotient-is-codomain.witness

The part of the witness about the winding homomorphism is a warning about method. To refute "$G/\ker f \cong H$" it is not enough to observe that the image is a proper subgroup of $H$; one has to show that the quotient and the target are not isomorphic, and the two finite witnesses do it by counting.

Counting is also what the theorem gives when one asks only for sizes.

::atom grp.homs.order-of-image-index

This follows from the theorem: $\bar f$ is a bijection from the set $G/K$ of cosets of $K = \ker f$ onto $\operatorname{im} f$, and the number of cosets of $K$ is the index $[G : K]$. No finiteness is needed for that argument. When $G$ is finite, $[G : K] = |G| / |K|$ by part 3 of [[grp.cosets.quotient-group]], so that $|G| = |\operatorname{im} f| \cdot |K|$.

### A subgroup of the target, not of the source

Consequence 2 says that $G/\ker f$ is isomorphic to a subgroup of $H$, whether or not $f$ is onto. The extreme case is an injective homomorphism. Its kernel is trivial ([[grp.homs.injective-iff-trivial-kernel]]), so nothing is divided out.

::atom grp.homs.eg-embedding-onto-image

The subgroup in consequence 2 is a subgroup of the target. It is tempting to look for the quotient inside the source as well, since its elements are made of elements of $G$.

::atom grp.homs.false-quotient-embeds

::atom grp.homs.false-quotient-embeds.witness

The witness $Q_8$ and the count of its elements of order $2$ are all that the refutation needs. The sentences of the witness about groups of smaller order report a computer search, and its closing remark about complements points to a subject that is not treated here.

### Images, quotients and subgroups

Consequence 3 says that, up to isomorphism, the images of the homomorphisms out of $G$ are the quotients of $G$ by its normal subgroups. There is a companion statement about the homomorphisms into a group. It is simpler, and it is an equality of sets where consequence 3 is an isomorphism of groups.

::atom grp.homs.subgroups-are-images

Its proof is [[grp.homs.subgroups-are-images.proof]]. The two statements should not be run together. A subgroup of $H$ is the image of a homomorphism into $H$. A quotient of $G$ is isomorphic to the image of a homomorphism out of $G$, and that image lies in the target of the homomorphism, which need not be $G$.

::check check-07

::check check-08

## 6. Define the map on the group

Section 1 began with the danger of a rule that reads its value off the name of a coset. The first isomorphism theorem removes the danger in the commonest case, in which the aim is to recognise a quotient.

::atom grp.homs.eg-define-on-the-group-not-the-cosets

::atom tech.identify-a-quotient-by-a-surjection

The two cautions under "What to check" are the two halves of this development. If $N$ is known to be normal and only $N \subseteq \ker f$ has been shown, section 1 applies, and the induced map is a homomorphism that need not be injective. If $f$ is not onto $H$, section 5 applies, and the quotient is isomorphic to the image.

::check check-09

Here is the method at work seven times.

::atom grp.homs.eg-quotients-by-surjections

The second row is worked out in [[grp.homs.eg-circle-as-quotient]]. The sixth row deserves to be seen in full, because in it the subgroup $N$ is not known beforehand.

::atom grp.homs.eg-cyclic-groups-as-quotients-of-z

## 7. What the quotient remembers of the subgroup

The notation $G/N$ suggests that the quotient depends on two groups. It depends on a group and on a subgroup of it, which is a different thing.

::atom grp.homs.false-iso-subgroups-iso-quotients

::atom grp.homs.false-iso-subgroups-iso-quotients.witness

The infinite witness needs nothing beyond counting cosets. The finite witness finds its two quotients by a theorem on quotients of direct products, [[grp.homs.quotient-of-product]], which this development does not assume.

The converse fails too.

::atom grp.homs.false-iso-quotients-iso-kernels

::atom grp.homs.false-iso-quotients-iso-kernels.witness

So, inside one group $G$, two normal subgroups can be isomorphic while the quotients by them are not, and the quotients can be isomorphic while the subgroups are not. The first isomorphism theorem is about something finer than groups taken up to isomorphism: a normal subgroup $N$ of $G$ as a subset of $G$, and the homomorphisms out of $G$ whose kernel is $N$.

The library sets this out in a comparison of three descriptions. Its matching between compatible partitions and normal subgroups quotes a theorem, [[grp.cosets.compatible-partition-is-normal-cosets]]. Its matching between normal subgroups and surjective homomorphisms, taken up to an isomorphism of the target, is argued inside the comparison itself, from the first isomorphism theorem. No statement atom and no proof atom carries that matching, so it rests on that argument alone. The remaining matching is put together from the other two and the description of the fibres.

::atom grp.homs.partition-normal-subgroup-kernel

::check check-10

## Looking back

The question was what is left of a homomorphism $f : G \to H$ once its kernel $K$ is divided out. What is left is its image: the rule $aK \mapsto f(a)$ is an isomorphism from $G/K$ onto $\operatorname{im} f$, and $f$ is the projection onto $G/K$, then this isomorphism, then the inclusion of the image in $H$.

The rule $aN \mapsto f(a)$ was studied for every normal subgroup $N$. It is a map exactly when $N \subseteq K$, and then it is a homomorphism with the image of $f$ and with kernel the set of cosets of $N$ inside $K$. It is injective exactly when $N = K$. These are the two directions of one equivalence, $f(a) = f(b)$ if and only if $aK = bK$: the direction from cosets to values makes the rule a map, and the direction from values to cosets makes it injective.

Three proofs were shown. The proof from the universal property takes the induced map as given and adds injectivity. The proof by hand takes the group $G/K$ as given and checks one map. The proof from the image takes the group $\operatorname{im} f$ as given, multiplies the fibres as sets, and recognises them as the cosets of $K$ at the end.

The theorem gives $G/K \cong H$ when $f$ is onto. When $f$ is not onto it gives only $G/K \cong \operatorname{im} f$, and it does not say that $G/K$ is isomorphic to a subgroup of $G$. Two normal subgroups of one group can be isomorphic while the quotients by them are not, and the quotients can be isomorphic while the subgroups are not.

In practice the theorem is used to recognise a quotient: write a homomorphism on the group, find its image and its kernel, and quote the theorem. Nothing is defined on a coset.

## Work

The problems are in increasing order of demand. The first asks for kernels, images and the isomorphisms that result. Two of its three parts are set in direct products of groups of residues, which are not assumed here. The second asks which rules on residues are maps, and for the general rule. The third asks you to order the lines of a proof that uses the universal property, and the fourth to supply a missing step in another. The fifth applies the method of section 6 to the symmetries of a square; it uses a direct product of two groups of order two, which is not assumed here. The last is a set of true-or-false questions, and its solutions cite Lagrange's theorem.

::problem x.grp.homs.first-isomorphism.02

::problem x.grp.homs.first-isomorphism.03

::problem x.grp.homs.first-isomorphism.08

::problem x.grp.homs.first-isomorphism.10

::problem x.grp.homs.first-isomorphism.05

::problem x.grp.homs.first-isomorphism.04
