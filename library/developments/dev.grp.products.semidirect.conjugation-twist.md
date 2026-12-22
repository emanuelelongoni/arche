---
id: dev.grp.products.semidirect.conjugation-twist
title: What does a group remember besides a normal subgroup and a copy of the quotient?
status: draft
commission: the entry "twist" in docs/vision/maps/complements.md (inquiry "complements", issue 584, the spine)
checks: dev.grp.products.semidirect.conjugation-twist/checks/
purpose: >-
  For a reader who has a normal subgroup N with a complement H and knows that every element is
  nh in exactly one way: how two such elements are multiplied. Moving h past n costs a
  conjugation, so the product is fixed by N, H and the homomorphism from H to Aut(N) given by
  conjugation. Any two groups and any such homomorphism build a group, the semidirect product,
  and the recognition theorem says that a group with a complemented normal subgroup is one of
  these. The reader names dihedral groups, symmetric groups and groups of affine maps in this
  form, computes inverses and powers in it, and sees that N and H without the action do not fix
  the group.
assumes:
  - {atom: grp.products.semidirect-unique-factorisation, capability: apply}
  - {atom: grp.products.complement, capability: state}
  - {atom: grp.products.semidirect-decomposition, capability: state}
  - {atom: grp.products.complement-is-transversal-subgroup, capability: read}
  - {atom: grp.products.semidirect-finite-criterion, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: apply}
  - {atom: grp.cosets.transversal-unique-factorisation, capability: read}
  - {atom: grp.cosets.conjugate, capability: read}
  - {atom: grp.cosets.normaliser, capability: read}
  - {atom: grp.cosets.index-two-normal, capability: apply}
  - {atom: grp.cosets.lagrange, capability: read}
  - {atom: grp.cosets.product-formula, capability: read}
  - {atom: grp.homs.homomorphism, capability: apply}
  - {atom: grp.homs.automorphism-group, capability: read}
  - {atom: grp.homs.conjugation-automorphism, capability: read}
  - {atom: grp.homs.kernel-normal, capability: read}
  - {atom: grp.homs.kernel-image-subgroups, capability: read}
  - {atom: grp.homs.first-isomorphism, capability: read}
  - {atom: grp.homs.aut-of-cyclic, capability: read}
  - {atom: grp.homs.homs-from-cyclic, capability: read}
  - {atom: grp.products.direct-product, capability: read}
  - {atom: grp.permutations.symmetric-group, capability: read}
  - {atom: grp.permutations.alternating-group, capability: read}
  - {atom: grp.zoo.s3, capability: read}
  - {atom: grp.zoo.dn, capability: read}
  - {atom: grp.zoo.dn-vertex-labelling, capability: read}
  - {atom: grp.zoo.dn-order, capability: read}
  - {atom: grp.zoo.infinite-dihedral, capability: read}
  - {atom: grp.foundations.order-of-power, capability: read}
  - {atom: grp.zoo.q8, capability: read}
---

Let $N$ be a normal subgroup of a group $G$, and suppose that $N$ has a complement: a subgroup $H$ with $NH = G$ and $N \cap H = \lbrace e \rbrace$, for which we write $G = N \rtimes H$ ([[grp.products.semidirect-decomposition]]). You know what this gives. The subgroup $H$ has exactly one element in each coset of $N$ ([[grp.products.complement-is-transversal-subgroup]]), it is isomorphic to $G/N$, and every element of $G$ is $nh$ for exactly one pair $(n, h)$ with $n \in N$ and $h \in H$ ([[grp.products.semidirect-unique-factorisation]]). So the map

$$N \times H \to G, \qquad (n, h) \mapsto nh,$$

is a bijection. As a set, $G$ is the set of pairs.

A set $T$ with exactly one element in each right coset of $N$ would have given a bijection of this kind: every element of $G$ is $nt$ for exactly one pair with $n \in N$ and $t \in T$ ([[grp.cosets.transversal-unique-factorisation]]). What a complement adds is that the representatives are closed under multiplication: for $h, k \in H$ the product $hk$ is again in $H$, so it is again one of the chosen representatives. With a transversal that is only a set there is no reason for the product of two representatives to be a representative.

A group is more than a set, and the bijection does not yet say how two elements are multiplied. Given $nh$ and $mk$, with $n, m \in N$ and $h, k \in H$, their product is some element of $G$, so it is $n'h'$ for exactly one pair $(n', h')$. This development asks how $n'$ and $h'$ are found from $n, h, m, k$, and what has to be known about $G$ to find them. The answer will tell us what $G$ remembers besides the two groups $N$ and $H$.

You are assumed to use unique factorisation freely, to know the definitions of a complement and of the notation $G = N \rtimes H$, and to have read what an automorphism of a group is and that the automorphisms of a group form a group under composition ([[grp.homs.automorphism-group]]). We begin with two groups of order $6$.

::atom grp.products.pair-s3-and-c6-conjugation

::check check-01

## 1. The cost of moving $h$ past $m$

The computation that the two cases share is short enough to repeat. In the product $nh \cdot mk$ the two elements of $N$ are separated by $h$. Insert $h^{-1}h$ after $m$:

$$nh \cdot mk = n\,(h m h^{-1})\,h k .$$

This is an identity in any group. What makes it useful here is that $N$ is normal, so $h m h^{-1}$ is again an element of $N$. The right side is then an element of $N$ followed by an element of $H$, and by unique factorisation these are the two coordinates of the product:

$$n' = n \cdot h m h^{-1}, \qquad h' = hk .$$

The second coordinates are multiplied in $H$ as if $N$ were not there. The first coordinates are multiplied in $N$, after $m$ has been replaced by its conjugate under $h$. So to multiply in $G$ it is enough to know the multiplication of $N$, the multiplication of $H$, and for each $h \in H$ the map $m \mapsto h m h^{-1}$ of $N$ to itself. In $C_6$ every one of these maps is the identity. In $S_3$ one of them is inversion.

Conjugation is a map you have met on the whole group.

::atom grp.homs.conjugation-automorphism

The letters $g$ and $h$ of this statement are any two elements of $G$. We want the statement for an element $h$ of our complement $H$, with $c_h$ applied only to elements of $N$. Since $N$ is normal, $c_h$ maps $N$ into $N$, and so does $c_{h^{-1}}$. The two are inverse to each other on $G$ by conclusion 1, so they are inverse to each other on $N$, and the restriction of $c_h$ to $N$ is a bijection of $N$. It respects products because $c_h$ does. So it is an automorphism of $N$, which we write $\varphi_h$. Conclusion 2, read on $N$, says $\varphi_h \circ \varphi_k = \varphi_{hk}$. So

$$\varphi : H \to \operatorname{Aut}(N), \qquad \varphi_h(n) = h n h^{-1},$$

is a homomorphism. It is called the *conjugation action* of $H$ on $N$ ([[grp.products.semidirect-decomposition]]). The automorphism $\varphi_h$ need not be conjugation by any element of $N$: in $S_3$ conjugation by $t$ is inversion on $A_3$, which moves $c$ to $c^{-1} \ne c$, while $A_3$ is abelian, so conjugation by an element of $A_3$ is the identity of $A_3$.

With this notation the rule for products reads

$$(nh)(mk) = \bigl(n\,\varphi_h(m)\bigr)\,(hk) .$$

Three things enter it: the group $N$, the group $H$, and the homomorphism $\varphi$. Nothing else about $G$ was used.

## 2. Starting from the three ingredients

That suggests turning the computation round. Suppose we are given two groups $N$ and $H$, not as subgroups of one group but each on its own, and a homomorphism from $H$ to $\operatorname{Aut}(N)$. Can the rule be used as a definition of a multiplication on the pairs? Here are two groups whose elements arrive as pairs, with the rule read off from them.

::atom grp.products.pair-triangle-and-affine-maps

Note the order of the subscripts in $f_{b,a}$: the translation part is written first, so that it is the first coordinate of the pair.

::atom grp.products.semidirect-product

Three remarks on the definition. The two groups do not enter it in the same way: $H$ acts and $N$ is acted on. The homomorphism $\varphi$ is part of the data, and the same two groups may have more than one: for $\mathbb{Z}/3$ and $\mathbb{Z}/2$ the opening comparison used the trivial one and the one that sends the generator of $\mathbb{Z}/2$ to inversion. And when the action is trivial the rule is $(n_1, h_1)(n_2, h_2) = (n_1 n_2,\ h_1 h_2)$, which is the multiplication of the direct product $N \times H$ ([[grp.products.direct-product]]).

::check check-02

The part on cyclic factors puts two conditions on the integer $t$, and each has a job.

::check check-03

The definition calls $N \rtimes_\varphi H$ a product. That it is a group has to be proved.

::atom grp.products.semidirect-product-is-a-group

::atom grp.products.semidirect-product-is-a-group.proof-check-the-axioms

The proof used two different things about $\varphi$, and it is worth keeping them apart. Each $\varphi_h$ is a homomorphism of $N$: this was used in Steps 2, 3 and 4. And $\varphi$ is a homomorphism from $H$: this was used in Step 2, for $\varphi_{h_1} \circ \varphi_{h_2} = \varphi_{h_1 h_2}$, in Step 3, for $\varphi_e = \mathrm{id}_N$, and in Step 4, for the inverse of $\varphi_h$. One may ask whether both are needed. Take the second away first.

::atom grp.products.false-semidirect-needs-only-a-map

::atom grp.products.false-semidirect-needs-only-a-map.witness

Before taking the first away, here is another proof of the theorem. It is the reason the next false claim is tempting.

::atom grp.products.semidirect-product-is-a-group.proof-realise-as-permutations

::atom grp.products.semidirect-product-is-a-group.proof-realise-as-permutations.comparison

The second proof realises each pair $(n, h)$ as a bijection of the set $N$, labelled by $h$. So perhaps the maps $\varphi_h$ need only be bijections of $N$, as long as $\varphi$ composes correctly.

::atom grp.products.false-semidirect-twist-by-bijections

::atom grp.products.false-semidirect-twist-by-bijections.witness

::check check-04

## 3. What the product contains

We built $N \rtimes_\varphi H$ from outside. The next statement looks inside it.

::atom grp.products.semidirect-structure

::atom grp.products.semidirect-structure.proof-projection-and-inclusions

Read conclusions 1, 2 and 3 together. The subgroup $\widehat{N}$ is normal, $\widehat{H}$ is a subgroup, the two meet only in the identity, and every element is a product of an element of $\widehat{N}$ and an element of $\widehat{H}$. So $\widehat{H}$ is a complement of $\widehat{N}$, and in the notation for subgroups

$$N \rtimes_\varphi H = \widehat{N} \rtimes \widehat{H} .$$

Every semidirect product built from outside is therefore an example of the situation we started from: a normal subgroup with a complement. Conclusion 5 says which conjugation action that complement has. It is $\varphi$, once $N$ is identified with $\widehat{N}$ by $\iota_N$ and $H$ with $\widehat{H}$ by $\iota_H$. The homomorphism that was put in as a twist of the first coordinate comes out as conjugation.

## 4. Every complement arises this way

Now return to a group $G$ with a normal subgroup $N$ and a complement $H$. Section 1 found the rule for products in $G$, and section 2 made a group out of that rule. They should be the same group.

::atom grp.products.internal-semidirect-product

The same symbol $\varphi$ is used in conclusions 1 and 2 for the conjugation action, and $\mu$ for the bijection $(n, h) \mapsto nh$ of the opening paragraph. Conclusion 2 says that this bijection is an isomorphism when the pairs are multiplied by the twisted rule.

::atom grp.products.internal-semidirect-product.proof-move-h-past-n

Step 2 is the computation of section 1 read from right to left. The other steps are short, and each hypothesis is spent in one place.

::check check-05

::check check-06

We can now answer the question of the title. Conclusions 1 and 2 start from a group with a normal subgroup $N$ and a complement $H$; they produce a homomorphism $\varphi : H \to \operatorname{Aut}(N)$ and show that $G$ is isomorphic to $N \rtimes_\varphi H$. Conclusion 3, with the statement of section 3, starts from two groups and a homomorphism; the semidirect product has a normal subgroup and a complement that are copies of the two groups, and its conjugation action is the homomorphism we started from. So besides $N$ and $H$ the group remembers the conjugation action of $H$ on $N$, and these three determine it up to isomorphism: it is isomorphic to the group built from them.

### The same isomorphism, told with a section

This subsection is for the reader who knows the sections of the quotient map $G \to G/N$ ([[grp.products.section-of-quotient-map]]) and families of torsors ([[grp.actions.family-of-torsors]]). Nothing later depends on it.

::atom grp.products.eg-quotient-map-as-family-of-torsors

Our complement $H$ gives a section. Each coset of $N$ contains exactly one element of $H$, so we may let $s(x)$ be the element of $H$ in the coset $x$; then $s(hN) = h$ for $h \in H$. This section is homomorphic: for $h, k \in H$ the product $hk$ lies in $H$ and in the coset $(hN)(kN)$, so $s\bigl((hN)(kN)\bigr) = hk = s(hN)\,s(kN)$. For this section $\psi_{hN}$ is conjugation by $h$ on $N$, which is $\varphi_h$, and the isomorphism $(n, hN) \mapsto n\,s(hN) = nh$ of the example is the map $\mu$ of the recognition theorem with the second coordinate $h$ renamed $hN$. The first two parts of the example hold for every section. The third is where the subgroup is used: with a section that is not homomorphic, the element $s(x_1)\,s(x_2)$ need not be the chosen representative $s(x_1 x_2)$, and the last paragraph of that part says why the coordinates then do not give a semidirect product.

### When a hypothesis is missing

The recognition theorem has three hypotheses on the pair of subgroups: $N$ is normal, $NH = G$, and $N \cap H = \lbrace e \rbrace$. The next statement keeps the multiplication map and weakens all three. Its letters differ: the subgroup acted on is $K$, the acting subgroup is still $H$, and $K$ is only required to be normalised by $H$.

::atom grp.products.multiplication-from-semidirect

::atom grp.products.multiplication-from-semidirect.proof-move-h-past-k

So the multiplication map is a homomorphism as soon as the action exists. What the hypothesis $N \cap H = \lbrace e \rbrace$ buys is that the map is injective, and conclusion 3 says exactly what is lost without it.

::atom grp.products.false-trivial-intersection-not-needed

::atom grp.products.false-trivial-intersection-not-needed.witness

::check check-07

The twisted rule on the pairs is not a matter of taste either. With the componentwise rule on the pairs, the multiplication map fails to be a homomorphism already in $S_3$.

::atom grp.products.false-multiplication-is-homomorphism

::atom grp.products.false-multiplication-is-homomorphism.witness

In this witness neither of the two subgroups normalises the other, since conjugating $(1\,3)$ by $(1\,2)$, or $(1\,2)$ by $(1\,3)$, gives $(2\,3)$; and the witness shows that no rule on the pairs works. In section 1 we had a normal subgroup and a complement, and the twisted rule worked.

## 5. Homomorphisms out of a semidirect product

Every element of $N \rtimes_\varphi H$ is $(n, e)(e, h)$, so a homomorphism out of it is known once it is known on $\widehat{N}$ and on $\widehat{H}$. The next statement says which pairs of homomorphisms on the two factors come from a homomorphism of the whole group.

::atom grp.products.semidirect-universal-property

::atom grp.products.semidirect-universal-property.proof-define-on-the-two-factors

Condition $(\ast)$ is conclusion 5 of the statement of section 3, carried into $K$. With this statement the isomorphism of the recognition theorem can be obtained without multiplying pairs by hand. The library keeps conclusion 2 of that theorem as a statement of its own, and the second proof is a proof of it.

::atom grp.products.internal-semidirect-multiplication-isomorphism

::atom grp.products.internal-semidirect-product.proof-by-universal-property

::atom grp.products.internal-semidirect-product.proof-by-universal-property.comparison

## 6. Naming a group

The recognition theorem is used to give a group a name of the form $N \rtimes_\varphi H$. The work is to find a normal subgroup and a complement, and then to compute the conjugation action. A name such as $C_n \rtimes_{-1} C_2$ replaces the two subgroups by standard groups isomorphic to them, and the next statement says what that replacement does to the action.

::atom grp.products.semidirect-relabel-factors

The dihedral groups are the first family. In the next statement the rotation and the reflection are written $r$ and $s$; the example after it writes them $\rho$ and $\sigma$.

::atom grp.products.dihedral-as-semidirect

::atom grp.products.dihedral-as-semidirect.proof-rotations-and-one-reflection

The same groups can be reached from outside, starting from the pairs and using the statement of section 5.

::atom grp.products.eg-dihedral

::check check-08

The symmetric groups are a second family.

::atom grp.products.eg-sn-by-a-transposition

The third family returns to the affine maps of section 2, over any field. Here the subscripts are in the other order: $f_{a,b}$ is $x \mapsto ax + b$.

::atom grp.products.eg-affine-maps

The example reaches the decomposition by a criterion that this development does not prove ([[grp.products.semidirect-by-retraction]]). It can also be checked from the definition. A map $f_{a,b}$ determines $b$, its value at $0$, and then $a$, its value at $1$ less $b$. So $f_{a,b} \mapsto a$ is a well-defined map, and the formula $f_{a,b} \circ f_{c,d} = f_{ac,\,ad+b}$ shows that it is a homomorphism from $\operatorname{Aff}(F)$ to the multiplicative group $F^\ast$. Its kernel is the set of maps $f_{1,b}$, which is $N$, so $N$ is normal ([[grp.homs.kernel-normal]]). Every map is a product of an element of $N$ and an element of $H$, since $f_{1,b} \circ f_{a,0}$ is $x \mapsto ax + b$. And a map that is both $x \mapsto x + b$ and $x \mapsto ax$ has $b = 0$, by its value at $0$, and then $a = 1$, by its value at $1$; so $N \cap H$ is trivial.

## 7. Computing in a semidirect product

In a direct product everything is done coordinate by coordinate. In a semidirect product the second coordinate still is, by conclusion 4 of the statement of section 3, and the first need not be. Inverses were found in section 2. Powers are next.

::atom grp.products.semidirect-inverse-and-powers

::atom grp.products.semidirect-inverse-and-powers.proof-induct-on-the-exponent

::check check-09

Three habits from direct products fail here, and each is recorded with its witness. The first is about powers and orders.

::atom grp.products.false-semidirect-powers-coordinatewise

::atom grp.products.false-semidirect-powers-coordinatewise.witness

The second is about commutativity.

::atom grp.products.false-semidirect-of-abelian-is-abelian

::atom grp.products.false-semidirect-of-abelian-is-abelian.witness

The third is about the order of the factors.

::atom grp.products.false-semidirect-symmetric

::atom grp.products.false-semidirect-symmetric.witness

The second failure can be put to use. The next atom argues that a semidirect product with a non-trivial action is never abelian, and uses this to make groups.

::atom tech.build-a-semidirect-product

## 8. Two parts without the action

Section 4 said that $N$, $H$ and the conjugation action determine $G$ up to isomorphism. The next statement says this for two groups at once. Its letters are not ours: here $\varphi$ and $\psi$ are isomorphisms between the two normal subgroups and between the two complements, and neither is an action. Condition $(\dagger)$ says that these isomorphisms carry conjugation by $h$ on $N$ to conjugation by $\psi(h)$ on $N'$.

::atom grp.classification.split-data-determine-group

Its proof is [[grp.classification.split-data-determine-group.proof-forced-multiplication]], which this development does not show.

The statement needs $(\dagger)$. One may hope that it is not needed: that the normal subgroup and the complement, or the normal subgroup and the quotient, which is isomorphic to the complement, are enough.

::atom grp.extensions.false-kernel-and-quotient-determine-group

::atom grp.extensions.false-kernel-and-quotient-determine-group.witness

The second pair of the witness is the pair this development opened with, and there both normal subgroups have complements. In $C_6$ the subgroup $\langle g^2 \rangle$ has the complement $\langle g^3 \rangle$, and in $S_3$ the subgroup $A_3$ has the complement $\langle t \rangle$. The two normal subgroups are cyclic of order $3$ and the two complements have order $2$, so the parts are isomorphic. The groups are not: $C_6$ is abelian, and in $S_3$ we found $t c t^{-1} = c^{-1} \ne c$, so $tc \ne ct$. So a normal subgroup and a complement, taken as two groups, do not determine the group, even though a complement exists. The first pair of the witness, $C_4$ and $V_4$, differs in the other way that the witness names, which does not concern the action and is not taken up here.

::check check-10

## Looking back

A normal subgroup $N$ with a complement $H$ gives every element of $G$ two coordinates, and the question was how the coordinates of a product are found. The second coordinates are multiplied in $H$. The first are multiplied in $N$ after a conjugation, because moving $h$ past $m$ replaces $m$ by $h m h^{-1}$. So the group remembers one thing besides $N$ and $H$: the homomorphism $\varphi : H \to \operatorname{Aut}(N)$ given by conjugation.

The same rule, applied to two groups and a homomorphism given in advance, defines the semidirect product $N \rtimes_\varphi H$. It is a group because each $\varphi_h$ respects the product of $N$ and because $\varphi$ respects the product of $H$. Neither condition can simply be dropped: each of the two false claims of section 2 has a witness. Inside it the two groups reappear as a normal subgroup and a complement, and $\varphi$ reappears as conjugation. The recognition theorem says that a group with a normal subgroup and a complement is isomorphic, by the map $(n, h) \mapsto nh$, to the semidirect product formed with its conjugation action.

When the action is trivial the rule is the componentwise one and the semidirect product is the direct product. This development has not asked which conditions on $G$, $N$ and $H$ make the conjugation action trivial.

## Work

The first problem is computation with the twisted rule. The second supplies a step of the proof of section 4 and asks where normality enters. The third multiplies in $A_4$ by moving an element of the complement past an element of the normal subgroup. The fourth asks for a proof, by ordering its lines, that $\widehat{N}$ is normal without the projection. The last uses the statement of section 5.

::problem x.grp.products.semidirect-product.01

::problem x.grp.products.internal-semidirect-product.02

::problem x.grp.products.internal-semidirect-product.01

::problem x.grp.products.semidirect-product.09

::problem x.grp.products.semidirect-product.12
