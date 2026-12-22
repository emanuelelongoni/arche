---
id: dev.grp.products.complement.homomorphic-section
title: What makes a choice of representatives a homomorphism?
status: draft
commission: the entry "section" in docs/vision/maps/complements.md (inquiry "complements", issue 584, the spine)
checks: dev.grp.products.complement.homomorphic-section/checks/
purpose: >-
  The choice of one element in each coset of a normal subgroup N, read as a map s from G/N to G
  with π ∘ s the identity. The complements of N are exactly the images of the sections that are
  homomorphisms, and each determines the other. This gives a way to look for a complement, by
  lifting generators of the quotient and testing their relations, and a first theorem of
  existence: an infinite cyclic quotient always comes back. The same choice seen from G is an
  endomorphism r with r ∘ r = r.
assumes:
  - {atom: grp.products.complement-is-transversal-subgroup, capability: reconstruct}
  - {atom: grp.products.complement, capability: state}
  - {atom: grp.homs.homs-from-cyclic, capability: apply}
  - {atom: grp.homs.canonical-projection, capability: read}
  - {atom: grp.order.transversal-section-correspondence, capability: read}
  - {atom: grp.products.semidirect-unique-factorisation, capability: read}
  - {atom: grp.homs.quotient-universal-property, capability: read}
---

Let $N$ be a normal subgroup of a group $G$. The development before this one asked whether the quotient $G/N$ can be found again inside $G$, and it gave a definition and a way to read it. A *complement* of $N$ is a subgroup $H$ with $NH = G$ and $N \cap H = \lbrace e \rbrace$ ([[grp.products.complement]]), and a subgroup is a complement of $N$ exactly when it contains exactly one element of each coset of $N$ ([[grp.products.complement-is-transversal-subgroup]]). A complement is a transversal that is a subgroup.

That sentence tells us what to look for. It does not tell us how to look. Take the cyclic group $\mathbb{Z}/12$ and its subgroup $\lbrace 0, 4, 8 \rbrace$. There are four cosets with three elements each, so there are $3^4 = 81$ ways of choosing one element from each. To test one of them against the definition we must ask whether the four chosen elements form a subgroup, and nothing in the definition says which of the $81$ to try first.

This development keeps the question and changes the way the choice is written down. A choice of one element in each coset is a rule that takes a coset and returns an element of it. It is a function, and its domain is $G/N$. Because $N$ is normal, $G/N$ is a group, so we may ask of this function what we ask of any map between groups: is it a homomorphism? We shall see that the answer is yes exactly when the chosen elements form a subgroup. The gain is practical. A homomorphism is known as soon as it is known on generators, and so the search among subsets becomes a test on a few elements.

You are assumed to be able to reproduce the argument that a complement is a transversal that is a subgroup, and to state the definition of a complement. You should have read the statement that the projection $\pi : G \to G/N$, $\pi(g) = gN$, is a surjective homomorphism with kernel $N$ whose fibre over a coset is that coset ([[grp.homs.canonical-projection]]). And you should be able to use the theorem on homomorphisms out of a cyclic group ([[grp.homs.homs-from-cyclic]]). We shall use it in this form. Let $a$ generate a cyclic group $A$ and let $h$ be an element of a group. If $a$ has infinite order, there is exactly one homomorphism out of $A$ that sends $a$ to $h$. If $a$ has finite order $m$, there is one exactly when $h^m = e$, and then only one. In both cases a homomorphism out of $A$ is determined by where it sends $a$.

## 1. The choice, read as a map

::atom grp.products.section-of-quotient-map

The definition has three levels, and it is worth keeping them apart. A *section* is any choice at all; it always exists, and it is a map of sets. A *normalised* section chooses $e$ from the coset $N$. A *homomorphic* section respects the product of $G/N$, and the definition has already shown one group, cyclic of order $4$, in which no section does.

The last part of the definition says that a section and a transversal are two records of one choice: the transversal is the set of chosen elements, and the section remembers which coset each was chosen from. This is a fact about equivalence relations on sets, [[grp.order.transversal-section-correspondence]], applied to the relation of lying in the same coset. If you have read the development on Lagrange's theorem, you met the word there for a subgroup $H$ that need not be normal, where $G/H$ is only a set. What is new here is that the domain of the section is a group.

::check check-01

::check check-02

## 2. Homomorphic sections are complements

The development before this one opened with two quotients of order $2$ ([[grp.products.pair-c4-and-s3-over-c2]]). In $S_3$ over $A_3$ a transposition $\tau$ can be chosen from the coset of the transpositions, and the rule $s(A_3) = e$, $s(\tau A_3) = \tau$ is then a homomorphism, because $\tau^2 = e$. In the cyclic group of order $4$ no choice works. The first case is an instance of a theorem.

::atom grp.products.split-iff-section

::atom grp.products.split-iff-section.proof-invert-the-restricted-projection

Read Step 2 again for what it asks of $s$. That $s$ is injective came from $\pi \circ s = \mathrm{id}$ alone. So did the fact that the image contains exactly one element of each coset, as it had to, since the definition of a section already told us that the image of every section is a transversal. The hypothesis that $s$ is a homomorphism was used once, to make the image a subgroup. The proof atom records this in its list of hypotheses.

So the image of any section is a transversal, and the image of a homomorphic section is a transversal that is a subgroup. The converse holds as well: a section whose image is a subgroup is a homomorphism. To see this, let $s$ be a section whose image $H$ is a subgroup. Then $H$ is a subgroup containing exactly one element of each coset, so it is a complement of $N$. Now $s$ is a map into $H$ with $\pi|_H \circ s = \mathrm{id}$, and $\pi|_H$ is a bijection with inverse $s_H$, by Step 1. So $s = s_H$, which is a homomorphism. This is the argument of Step 3, which never used that $s$ was a homomorphism to begin with. We have an answer to the question of the title:

> A section of $\pi$ is a homomorphism exactly when its image is a subgroup of $G$.

Part (c) of the theorem says more than that complements and homomorphic sections exist together. Each complement is the image of exactly one homomorphic section, so counting one kind of object counts the other.

::check check-03

::check check-04

::check check-05

## 3. Looking for a complement on generators

Here is what the change of language buys. Suppose the elements of a set $S$ generate $G/N$. Every element of $G/N$ is then a product of elements of $S$ and their inverses, so a homomorphism out of $G/N$ is determined by its values on $S$. A homomorphic section $s$ is therefore known once we know the element $s(x)$ for each $x \in S$, and $s(x)$ is one of the elements of the coset $x$. We call an element of the coset $x$ a *lift* of $x$.

A choice of lifts need not come from a homomorphic section. If a product of elements of $S$ and their inverses is the identity of $G/N$, then the same product of their images under a homomorphism $s$ is $s$ of the identity, which is $e$. So every relation that holds among the generators in $G/N$ must hold among their lifts in $G$. This is a necessary condition, and we have argued no more than that.

For a cyclic quotient the condition is also sufficient, and we can say exactly what it is. Let $G/N$ be cyclic of finite order $m$, generated by the coset $xN$. Let $g \in G$. By the theorem on homomorphisms out of a cyclic group there is a homomorphism $s : G/N \to G$ with $s(xN) = g$ exactly when $g^m = e$, and then only one. When is this $s$ a section? The maps $\pi \circ s$ and the identity are both homomorphisms out of the cyclic group $G/N$, so they are equal exactly when they agree on the generator $xN$, that is, when $\pi(g) = xN$, that is, when $g$ lies in the coset $xN$. Conversely a homomorphic section $s$ sends $xN$ to an element $g$ of the coset $xN$, and $g^m = s\bigl((xN)^m\bigr) = s(N) = e$. So

$$s \mapsto s(xN)$$

is a bijection from the homomorphic sections of $\pi$ to the elements $g$ of the coset $xN$ with $g^m = e$. By part (c) of the theorem of section 2, these elements are also in bijection with the complements of $N$: the complement belonging to $g$ is the image of $s$, which is $\langle g \rangle$.

So for a cyclic quotient of order $m$ the search of the introduction shrinks to one coset and one equation. For $m = 2$ it is the test met in [[grp.products.eg-which-transversals-are-subgroups]]: the complements of a normal subgroup of index $2$ are the sets $\lbrace e, g \rbrace$ with $g \notin N$ and $g^2 = e$. In $\mathbb{Z}/12$ over $\lbrace 0, 4, 8 \rbrace$ the quotient is cyclic of order $4$, generated by the coset $\lbrace 1, 5, 9 \rbrace$, and instead of $81$ transversals there are three elements to test.

::check check-06

The general method is recorded in the library as a technique. Two things about its statement should be said before you read it. First, it is stated for any surjective homomorphism $\pi : G \to Q$ with kernel $N$; our case is $Q = G/N$ with $\pi$ the projection, as the technique itself notes. Second, it is stated for a group $Q$ given by generators and relators, and its step (c) rests on von Dyck's theorem ([[grp.free.von-dyck]]), which this development does not assume. If presentations are new to you, read it with a cyclic $Q$ in mind: then $S$ has one element $x$, there is one relator $x^m$ or none, and step (c) is the theorem on homomorphisms out of a cyclic group, as we have just used it.

::atom tech.split-with-a-section

One sentence of the technique should be read with care: "a homomorphic section exists exactly when some choice of lifts passes the check in (b)". No proof atom of the library holds this statement; it rests on the technique's own text. One half of it is the necessary condition argued above. The other half is the technique's step (c), and so rests on von Dyck's theorem. For a cyclic quotient both halves were argued above from the theorem on homomorphisms out of a cyclic group, and this development uses the sentence in that case only.

::atom tech.split-with-a-section.eg-sign

The example works with the sign $S_n \to \lbrace 1, -1 \rbrace$ and not with the projection $S_n \to S_n/A_n$, as the technique allows. Its conclusion can also be reached without leaving the projection. $A_n$ has index $2$ in $S_n$, so by the test for index $2$ quoted above its complements are the sets $\lbrace e, t \rbrace$ with $t \notin A_n$ and $t^2 = e$. These are the subgroups $\langle t \rangle$ with $t$ an odd permutation of order $2$.

When the quotient needs two or more generators, there may be relations that involve several of them, and then the orders of the lifts need not settle the matter.

::atom tech.split-with-a-section.false-generators-lift-to-their-orders

::atom tech.split-with-a-section.false-generators-lift-to-their-orders.witness

The first part of the witness is the necessary condition of this section at work. A homomorphic section of $D_4 \to D_4/Z$ would send $x$ and $y$ to lifts $s'$ and $t'$ with $(s' t')^2 = e$, because $(xy)^2$ is the identity of the quotient; and the computation shows that no pair of lifts has this property. The witness also makes two statements that no smaller example exists. The second of them rests on a computer check that is not in this library, and nothing in this development depends on either.

The library records a second caution beside the technique, [[tech.split-with-a-section.false-abstractly-split-means-split]]: the method works with the given map $\pi$, and the atom refutes the step from an isomorphism of $G$ with a semidirect product of $N$ by $G/N$ to a section of $\pi$. Its witness uses the semidirect product, which this development does not define, and we do not show it.

## 4. A quotient with nothing to check

A cyclic group of finite order $m$ put one condition on the lift of its generator. An infinite cyclic group puts none.

::atom grp.products.infinite-cyclic-quotient-splits

::atom grp.products.infinite-cyclic-quotient-splits.proof-define-the-section-on-a-generator

The argument of section 3 can be repeated with no equation to satisfy. Let $G/N$ be infinite cyclic, generated by $xN$. For every $g$ in the coset $xN$ there is exactly one homomorphism $s : G/N \to G$ with $s(xN) = g$, and it is a section because $\pi \circ s$ and the identity agree on the generator. Every homomorphic section sends $xN$ to an element of that coset. So $s \mapsto s(xN)$ is a bijection from the homomorphic sections of $\pi$ to the elements of the coset $xN$, and by part (c) of the theorem of section 2 the complements of $N$ are the subgroups $\langle g \rangle$ with $g \in xN$, different elements $g$ of the coset giving different complements. The coset $xN$ has as many elements as $N$, so $N$ has as many complements as it has elements.

This agrees with the last sentence of the theorem. An infinite cyclic group generated by $xN$ has one other generator, $x^{-1}N$: if $(xN)^k$ generates, then $xN = (xN)^{kj}$ for some integer $j$, and $kj = 1$ because $xN$ has infinite order. If $yN = x^{-1}N$ then $y^{-1}$ lies in $xN$, and $\langle y \rangle = \langle y^{-1} \rangle$.

The library keeps a second proof, [[grp.products.infinite-cyclic-quotient-splits.proof-exponents-in-the-quotient]], which checks the two conditions $N \langle x \rangle = G$ and $N \cap \langle x \rangle = \lbrace e \rbrace$ one element at a time. It proves the shorter statement [[grp.products.lift-of-infinite-cyclic-generator-complements]], which says nothing about other complements, and [[grp.products.infinite-cyclic-quotient-splits.proof-exponents-in-the-quotient.comparison]] sets the two proofs side by side.

::check check-07

The word "infinite" in the theorem cannot be removed.

::atom grp.products.false-cyclic-quotient-splits

::atom grp.products.false-cyclic-quotient-splits.witness

This is the example inside the definition of section 1, seen now as a failed check: the quotient is cyclic of order $2$, the equation is $g^2 = e$, and neither element of the coset $\lbrace a, a^3 \rbrace$ satisfies it. A finite cyclic quotient may come back or not. Section 3 says which: it comes back exactly when the coset of a generator, of order $m$, contains an element $g$ with $g^m = e$.

::check check-08

## 5. The same choice, seen from the group

A section $s$ is a map out of $G/N$. Following the projection by it gives a map from $G$ to itself,

$$r = s \circ \pi : G \to G ,$$

which sends each element to the chosen representative of its coset. Suppose $s$ is a homomorphic section, with image the complement $H$, so that $s = s_H$. Then $r$ is a homomorphism from $G$ to $G$, an *endomorphism*. Every element of $G$ is $nh$ with $n \in N$ and $h \in H$, in exactly one way ([[grp.products.semidirect-unique-factorisation]]). The element $nh$ lies in the coset $Nh = hN$, and the one element of $H$ in that coset is $h$. So

$$r(nh) = h .$$

In particular $r(h) = h$ for $h \in H$, and so $r(r(g)) = r(g)$ for every $g$. Applying $r$ twice is the same as applying it once.

The next theorem starts from this property. It is written in the notation $G = N \rtimes H$, which means that $N$ is normal in $G$ and $H$ is a complement of $N$ ([[grp.products.semidirect-decomposition]]).

::atom grp.products.semidirect-by-retraction

::atom grp.products.semidirect-by-retraction.proof-kernel-and-image

A warning about one letter. In Step 1 of this proof $\pi$ is the map $G \to H$, $nh \mapsto h$. It is not our projection $G \to G/N$; the two differ by the isomorphism $h \mapsto hN$ from $H$ to $G/N$.

Fix the normal subgroup $N$. The theorem says that an endomorphism $r$ with $r \circ r = r$ and kernel $N$ has as its image a complement of $N$, and that each complement $H$ of $N$ is the image of exactly one such endomorphism, $r(nh) = h$. An endomorphism $r$ with $r \circ r = r$ is called *idempotent*. So the complements of $N$ are in bijection with the idempotent endomorphisms of $G$ that have kernel $N$.

The theorem can also be read with $H$ fixed. An idempotent endomorphism with image $H$, regarded as a map from $G$ onto $H$, is a homomorphism that leaves every element of $H$ where it is. Maps of this kind have a name.

::atom grp.products.retraction-onto-subgroup

Let $\rho : G \to H$ be a retraction of $G$ onto a subgroup $H$, and let $r$ be $\rho$ followed by the inclusion $\iota$ of $H$ in $G$. Then $r \circ r = \iota \circ (\rho \circ \iota) \circ \rho = \iota \circ \rho = r$, the image of $r$ is $H$ because $\rho$ is onto, and the kernel of $r$ is the kernel of $\rho$. By the theorem, $\ker \rho$ is a normal subgroup with complement $H$. In the other direction, if $H$ is a complement of a normal subgroup $N$, the map $G \to H$, $nh \mapsto h$, is a surjective homomorphism with kernel $N$ that is the identity on $H$ ([[grp.products.semidirect-unique-factorisation]]), and so it is a retraction of $G$ onto $H$ with kernel $N$. So a subgroup $H$ of $G$ is a complement of some normal subgroup exactly when there is a retraction of $G$ onto $H$, and the normal subgroup is then the kernel of the retraction.

Notice which subgroup is retracted onto. Here it is the complement $H$, and the kernel is $N$. The last paragraph of the definition speaks of a retraction onto a *normal* subgroup, which in our setting would be a retraction onto $N$ itself. That is a different condition, and this development does not take it up.

::check check-09

::check check-10

The theorem gives a second route between homomorphic sections and complements, through the endomorphism $r = s \circ \pi$. The library keeps it as a second proof. Its target is the shorter of two statements.

::atom grp.products.complement-exists-iff-section-exists

::atom grp.products.split-iff-section.proof-through-idempotent-endomorphisms

Step 2 of this proof uses the universal property of the quotient ([[grp.homs.quotient-universal-property]]): a homomorphism $f$ out of $G$ whose kernel contains $N$ is $\bar f \circ \pi$ for exactly one homomorphism $\bar f$ out of $G/N$.

::atom grp.products.split-iff-section.proof-through-idempotent-endomorphisms.comparison

## 6. Coordinates from a section

This section is for the reader who has read the development on torsors, and nothing else in this development uses it. Its subject is what a section gives when it is not assumed to be a homomorphism, and what the homomorphism property then adds.

That development showed a definition and a statement which apply here. A *family of $D$-torsors* is a surjection $p : E \to B$ with a free action of a group $D$ on $E$ whose orbits are the fibres of $p$ ([[grp.actions.family-of-torsors]]). A section $s$ of such a family gives a bijection $B \times D \to E$, $(b, x) \mapsto x \cdot s(b)$, and once one section is chosen the others are the maps $b \mapsto c(b) \cdot s(b)$, one for each function $c : B \to D$ ([[grp.actions.sections-of-a-family-of-torsors]]).

The example below applies this to the projection $\pi : G \to G/N$. Its third part compares the product of $G$, written in the coordinates that a homomorphic section gives, with the product of the external semidirect product ([[grp.products.semidirect-product]]). This development does not assume that construction. If you have not met it, read the third part as far as the second displayed formula, which says how the two coordinates of a product are computed when $s$ is a homomorphic section.

::atom grp.products.eg-quotient-map-as-family-of-torsors

So every section, homomorphic or not, lays $G$ out as the set $G/N \times N$. It is a bijection of the same kind as the one a transversal gave in the development on Lagrange's theorem. In the coordinate $G/N$ the layout respects the product whatever the section, because $\pi$ is a homomorphism. The section matters in the coordinate $N$. The product of the representatives $s(x)\, s(y)$ lies in the coset $xy$, but it may differ from the representative $s(xy)$, by the factor $s(x)\, s(y)\, s(xy)^{-1}$ in $N$. Asking the section to be a homomorphism is asking that this factor be always $e$: that the representative of a product be the product of the representatives.

By the statement quoted above, with $B = G/N$ and $D = N$, once one section $s$ is chosen the sections of $\pi$ are the maps $x \mapsto c(x)\, s(x)$, one for each function $c : G/N \to N$. That statement is about maps of sets. It does not say which functions $c$ carry a homomorphic section to another homomorphic section, and we do not pursue the question here.

## Looking back

The question was what makes a choice of coset representatives a homomorphism. A choice of one element in each coset of $N$ is a section $s$ of the projection $\pi$, and its image is a transversal. The section is a homomorphism exactly when the transversal is a subgroup, and then the transversal is a complement of $N$. Complements of $N$ and homomorphic sections of $\pi$ determine each other.

The same choice was written in a third way. For a fixed normal subgroup $N$ we have met three kinds of object:

- a complement $H$ of $N$, a subgroup of $G$;
- a homomorphic section $s$ of $\pi$, a map $G/N \to G$;
- an idempotent endomorphism $r$ of $G$ with kernel $N$, a map $G \to G$.

Each determines the other two: $H$ is the image of $s$ and the image of $r$; $s$ is the inverse of $\pi|_H$; and $r = s \circ \pi$ is the map $nh \mapsto h$. The comparison of the two proofs says the same: sections, complements and idempotent endomorphisms with kernel $N$ are three descriptions of one thing.

The description by a section is the one that can be computed with. A homomorphic section is determined by the lifts of a generating set, and those lifts must satisfy in $G$ every relation the generators satisfy in $G/N$. For a cyclic quotient this is one equation $g^m = e$ on the elements of one coset, or no equation at all when the quotient is infinite, and in that case every lift of a generator generates a complement. For a quotient that needs several generators the relations between them must be tested too, and the symmetries of the square over their centre show that the orders of the lifts do not suffice.

## Work

In the first problem the test on lifts has been carried out wrongly at one step, and you are asked to find it. The second asks whether the theorem of section 4 survives when the quotient is $\mathbb{Z} \times \mathbb{Z}$, which needs two generators. The last is harder: the lift that first suggests itself may have the wrong order, and then one of its powers has to be used in its place. Its solution uses the count that decides whether a subgroup of a finite group is a complement ([[grp.products.semidirect-finite-criterion]]).

::problem x.tech.split-with-a-section.03

::problem x.grp.products.complements-and-splitting.11

::problem x.grp.products.complements-and-splitting.15
