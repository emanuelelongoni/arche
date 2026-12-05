---
id: lesson.grp.extensions.split-extensions
title: Split extensions, sections and complements
cluster: grp.extensions
state: draft
assumes:
  - id: grp.extensions.extension
    reason: Every statement is about an extension 1 → N → G → Q → 1 and uses equivalence of extensions as defined there (an isomorphism of middle groups that is the identity on N and on Q).
  - id: grp.products.complement
    reason: Statement (b) of split-iff-complement and statement (c) of retraction-gives-direct-product are about complements of the kernel, and the false statements are about whether complements exist.
  - id: grp.products.semidirect-product
    reason: Statement (c) of split-iff-complement names the extension N → N ⋊_φ Q → Q, and the step from (b) to (c) of its proof multiplies in N ⋊_φ Q by the rule (n, x)(m, y) = (n φ(x)(m), xy).
  - id: grp.products.internal-semidirect-product
    reason: The step from (b) to (c) of the proof of split-iff-complement is that theorem, redone so that the maps to N and to Q are kept in view; the example of S_4 over V_4 is read through it.
  - id: grp.products.direct-product
    reason: Statement (b) of retraction-gives-direct-product names the extension N → N × Q → Q, and Proof B maps G into N × Q.
  - id: grp.products.product-universal-property
    reason: Proof B of retraction-gives-direct-product builds the homomorphism G → N × Q from its two components r and π.
  - id: grp.products.normal-trivial-intersection-commute
    reason: Proof A of retraction-gives-direct-product uses that a normal complement commutes elementwise with the kernel, to see that the projection onto the kernel is a homomorphism.
  - id: grp.free.free-group
    reason: The proof of free-quotient-splits uses the universal property of a free group, both the existence and the uniqueness of the homomorphism extending a map on the basis.
  - id: grp.cosets.product-formula
    reason: Several solutions find the order of a complement as |G|/|N| from |NK| = |N||K|/|N ∩ K|.
  - id: grp.extensions.equivalence-is-isomorphism
    reason: The step from (b) to (c) of the proof of split-iff-complement builds an equivalence from the standard extension to the given one and uses that equivalence of extensions is symmetric.
  - id: grp.extensions.outer-action
    reason: The remark under split-iff-complement identifies the action φ, for an abelian kernel, with the action of Q on N by conjugation by lifts.
  - id: grp.classification.order-up-to-7
    reason: The minimality claims in the witnesses to false-split-means-direct and false-complement-passes-down run through the list of groups of order at most 7.
  - id: grp.cosets.dedekind-law
    reason: The solutions of Exercises 5(a) and 8 intersect the factorisation G = NK with a subgroup by Dedekind's law.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The solution of Exercise 9 uses that a cyclic group has exactly one subgroup of each order dividing its order.
  - id: grp.pgroups.maximal-subgroups
    reason: The solution of Exercise 10 uses that a maximal subgroup of a finite p-group is normal of index p.
  - id: grp.products.complements-in-intermediate-and-quotient
    reason: The paragraph on why false-complement-passes-down is tempting cites it for the fact that a complement of N passes to every quotient G/M with M ≤ N normal.
  - id: grp.products.dihedral-as-semidirect
    reason: The example eg-standard-split cites it for D_n = ⟨r⟩ ⋊ ⟨s⟩.
  - id: grp.products.sn-as-semidirect
    reason: The example eg-standard-split cites it for S_n = A_n ⋊ ⟨(1 2)⟩.
  - id: grp.zoo.d4
    reason: The solution of Exercise 3 takes the list of normal subgroups of D_4 from it.
  - id: grp.zoo.q8
    reason: The solution of Exercise 3 takes the list of normal subgroups of Q_8 from it.
  - id: grp.zoo.dn
    reason: The solution of Exercise 12 takes the centre of D_n from it, trivial for odd n and ⟨r^{n/2}⟩ for even n.
  - id: grp.permutations.alternating-group
    reason: The solution of Exercise 4(a) uses that A_n is the kernel of the sign homomorphism.
  - id: grp.linear.special-linear-group
    reason: The solution of Exercise 4(b) uses that SL_n(F) is the kernel of the determinant on GL_n(F).
  - id: grp.linear.order-of-gl
    reason: The solution of Exercise 6 uses |GL_2(F_3)| = (9 − 1)(9 − 3) = 48 to find |SL_2(F_3)| = 24.
techniques: [tech.split-with-a-section, tech.rule-out-a-complement-by-element-orders, tech.recognise-a-product-from-inside, tech.build-a-semidirect-product, tech.apply-dedekind-modular-law, tech.extend-from-a-free-basis, tech.test-against-infinite-groups, tech.define-on-generators-and-check-relations, tech.map-into-a-product-by-components, tech.trap-a-commutator-in-two-normal-subgroups, tech.supplement-a-maximal-subgroup, tech.compare-sizes-to-force-equality, tech.tabulate-and-guess]
connections:
  - from: grp.extensions.split-iff-complement
    rel: equivalent-to
    to: grp.products.split-iff-section
    reason: Both say that complements of a normal subgroup N correspond one to one to homomorphic sections of G → G/N, by taking the image; this lesson states it for an extension and adds the equivalence with the extension N → N ⋊_φ Q → Q.
  - from: grp.extensions.retraction-gives-direct-product
    rel: equivalent-to
    to: grp.products.retraction-gives-direct-factor
    reason: Both say that a retraction onto N exists exactly when N has a normal complement; this lesson adds that the extension is then equivalent, not only isomorphic, to N → N × Q → Q.
  - from: grp.extensions.free-quotient-splits
    rel: generalises
    to: grp.products.infinite-cyclic-quotient-splits
    reason: The infinite cyclic group is the free group on one element, so the statement for free quotients contains the one for the quotient Z.
  - from: grp.extensions.split-iff-class-zero
    rel: uses
    to: grp.extensions.split-iff-complement
    reason: For an abelian kernel, a section is homomorphic exactly when its factor set is zero, and the class of the factor set is zero exactly when some section is homomorphic, which by split-iff-complement means a complement exists.
  - from: grp.extensions.complements-and-h1
    rel: uses
    to: grp.extensions.split-iff-complement
    reason: The complements of A in A ⋊ Q are counted there through the homomorphic sections, which split-iff-complement puts in bijection with them.
  - from: grp.extensions.false-complement-passes-down
    rel: contrasts-with
    to: grp.products.complements-in-intermediate-and-quotient
    reason: A complement of N passes to every subgroup containing N and to every quotient by a normal subgroup inside N, but not to a smaller normal subgroup.
checks:
  scripts: [checks/split_extensions.py]
  attack: {date: 2026-12-05, objections: 16, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the units changed in round 1 and the units with an error or gap (15 units, the introduction and the front matter); the round-2 fixes were not re-attacked"}
---

# Split extensions, sections and complements

Throughout, an *extension of $N$ by $Q$* is a sequence of groups and homomorphisms

$$1 \longrightarrow N \xrightarrow{\ i\ } G \xrightarrow{\ \pi\ } Q \longrightarrow 1$$

with $i$ injective, $\pi$ surjective and the image $i(N)$ equal to the kernel of $\pi$ ([[grp.extensions.extension]]). We call $N$ the kernel and $Q$ the quotient; some books say "an extension of $Q$ by $N$" for the same thing. Two extensions of $N$ by $Q$, with middle groups $G$ and $G'$ and maps $i, \pi$ and $i', \pi'$, are *equivalent* if there is an isomorphism $\theta : G \to G'$ with $\theta \circ i = i'$ and $\pi' \circ \theta = \pi$. The identity of a group is written $e$, with three exceptions: $0$ in groups written additively, $1$ in $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$, and $I$, the identity matrix, in $SL_2(\mathbb{F}_3)$ in Exercise 6. In an exact sequence such as the one above, $1$ stands for the trivial group.

For a homomorphism $\varphi : Q \to \mathrm{Aut}(N)$, the semidirect product $N \rtimes_\varphi Q$ is the set $N \times Q$ with $(n, x)(m, y) = (n\, \varphi(x)(m),\ xy)$ ([[grp.products.semidirect-product]]). The *standard extension* of $\varphi$ is

$$1 \longrightarrow N \xrightarrow{\ \iota\ } N \rtimes_\varphi Q \xrightarrow{\ p\ } Q \longrightarrow 1, \qquad \iota(n) = (n, e), \quad p(n, x) = x .$$

Both maps are homomorphisms: $(n, e)(m, e) = (n\, \varphi(e)(m), e) = (nm, e)$ because $\varphi(e)$ is the identity of $N$, and $p$ reads off the second coordinate, which multiplies as in $Q$. The kernel of $p$ is $N \times \lbrace e \rbrace = \iota(N)$. When $\varphi$ is trivial this is the direct product $N \times Q$ with the maps $n \mapsto (n, e)$ and $(n, x) \mapsto x$, the *direct-product extension*.

## Two cases first

<!-- unit: kind=pair id=grp.extensions.pair-d4-and-q8-over-c4 check=attacked,script -->
**Two groups of order 8 over a cyclic subgroup of order 4.**

*Case 1: $D_4$ and its rotations.* The symmetries of a square form $D_4 = \lbrace e, r, r^2, r^3, s, rs, r^2 s, r^3 s \rbrace$, where $r$ is a quarter turn, $s$ is a reflection and $s r s^{-1} = r^{-1}$. Let $N = \langle r \rangle$, of order $4$ and index $2$, hence normal. The quotient $D_4 / N$ has order $2$. Conjugation by any element outside $N$ inverts $N$: $s r s^{-1} = r^{-1}$, and $(r^i s) r (r^i s)^{-1} = r^i (s r s^{-1}) r^{-i} = r^{-1}$. The reflection $s$ has order $2$, so $\langle s \rangle = \lbrace e, s \rbrace$ is a subgroup. It meets $N$ only in $e$, and $N \langle s \rangle$ contains all eight elements $r^i$ and $r^i s$. So the quotient, a group of order $2$, has a copy inside $D_4$ that sits beside $N$.

*Case 2: $Q_8$ and the subgroup $\langle i \rangle$.* The quaternion group is $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ with $i^2 = j^2 = k^2 = -1$, $ij = k = -ji$, and $-1$ central. Let $N = \langle i \rangle = \lbrace 1, i, -1, -i \rbrace$, of order $4$ and index $2$, hence normal. Again the quotient has order $2$, and again conjugation by an element outside $N$ inverts $N$: $j i j^{-1} = j i (-j) = -j(ij) = -jk = -i$, and the same holds for $-j$, $k$ and $-k$, since each of them is $j$ times an element of $N$, which commutes with $i$. But the four elements outside $N$, namely $\pm j$ and $\pm k$, all have order $4$, since each squares to $-1$. A subgroup $K$ with $K \cap N = \lbrace 1 \rbrace$ and $NK = Q_8$ would have order $8 \cdot 1 / 4 = 2$, by the product formula ([[grp.cosets.product-formula]]), so it would consist of $1$ and an element of order $2$ outside $N$. There is none.

**Prompt.** In both cases there is a cyclic normal subgroup of order $4$, the quotient has order $2$, and the quotient acts on the subgroup in the same way, by inversion. What can be done in Case 1 that cannot be done in Case 2? Phrase it in terms of the quotient map.

<details>
<summary>What the two cases share, and where they part</summary>

They share the kernel ($C_4$), the quotient ($C_2$) and the action of the quotient on the kernel (inversion). They differ in whether the generator of the quotient can be *lifted* to an element of the same order. Let $\pi$ be the quotient map and $x$ the non-identity element of the quotient. In $D_4$ the lift $s$ of $x$ has order $2$, so the rule $e \mapsto e$, $x \mapsto s$ is a homomorphism from the quotient back into $D_4$ whose composite with $\pi$ is the identity; its image $\lbrace e, s \rbrace$ is a subgroup meeting $N$ only in $e$. In $Q_8$ every lift of $x$ has order $4$: its square is $-1$, which lies in $N$. No homomorphism from the quotient back to $Q_8$ composes with $\pi$ to give the identity, and no subgroup sits beside $N$.

So the kernel, the quotient and the action do not decide whether the quotient can be copied back into the group. This lesson names that property (*split*) and shows that three ways of saying it are the same: a lift that is a homomorphism, a subgroup beside $N$, and a description of $G$ as a semidirect product.

</details>

## Statements

<!-- unit: kind=definition id=grp.extensions.section check=attacked -->
**Definition (section).** Let $1 \to N \xrightarrow{i} G \xrightarrow{\pi} Q \to 1$ be an extension. A *section* is a function $s : Q \to G$ with $\pi(s(x)) = x$ for every $x \in Q$. It is *normalised* if $s(e) = e$.

A section is the same thing as a *transversal* of $i(N)$: a subset of $G$ containing exactly one element of each coset of $i(N)$. The cosets of $i(N)$ are the fibres $\pi^{-1}(x)$, so choosing $s(x)$ in the fibre over each $x$ is choosing one element of each coset, and $s \mapsto s(Q)$ is a bijection from sections to transversals. (Left and right cosets of $i(N)$ coincide, since $i(N)$ is normal.) A section always exists; when $Q$ is infinite, choosing one element from each fibre uses the axiom of choice. If $N$ and $Q$ are finite, each fibre has $|N|$ elements, so there are $|N|^{|Q|}$ sections, of which $|N|^{|Q| - 1}$ are normalised.

A section is not required to be a homomorphism, and in general none is.

<!-- unit: kind=definition id=grp.extensions.split-extension check=attacked -->
**Definition (split extension).** An extension $1 \to N \xrightarrow{i} G \xrightarrow{\pi} Q \to 1$ *splits*, or is a *split extension*, if some section $s : Q \to G$ is a homomorphism. Such a section is a *homomorphic section*, or a *splitting*. A homomorphic section is normalised, because a homomorphism sends $e$ to $e$, and it is injective, because $s(x) = s(y)$ gives $x = \pi(s(x)) = \pi(s(y)) = y$.

<!-- unit: kind=theorem id=grp.extensions.split-iff-complement check=attacked -->
**Theorem (three faces of splitting).** Let $1 \to N \xrightarrow{i} G \xrightarrow{\pi} Q \to 1$ be an extension. The following are equivalent.

- (a) The extension splits.
- (b) $i(N)$ has a complement in $G$: a subgroup $K$ with $i(N) \cap K = \lbrace e \rbrace$ and $i(N) K = G$ ([[grp.products.complement]]).
- (c) The extension is equivalent to the standard extension $1 \to N \to N \rtimes_\varphi Q \to Q \to 1$ of some homomorphism $\varphi : Q \to \mathrm{Aut}(N)$.

Moreover, the rule $s \mapsto s(Q)$ is a bijection from the set of homomorphic sections to the set of complements of $i(N)$. Its inverse sends a complement $K$ to $(\pi|_K)^{-1}$, where $\pi|_K : K \to Q$ is the restriction of $\pi$, which is an isomorphism. In particular every complement of $i(N)$ is isomorphic to $Q$. And for a complement $K$, with $t = (\pi|_K)^{-1}$, the extension is equivalent to the standard extension of the homomorphism $\varphi : Q \to \mathrm{Aut}(N)$ given by $\varphi(x)(n) = i^{-1}\big(t(x)\, i(n)\, t(x)^{-1}\big)$, through the isomorphism $\theta : N \rtimes_\varphi Q \to G$, $\theta(n, x) = i(n)\, t(x)$. So $\varphi(x)$ is conjugation by the element of $K$ lying over $x$, carried to $N$ by $i$.

The homomorphism $\varphi$ obtained in this way may depend on the complement chosen; see [[grp.extensions.eg-s3-times-c2]]. When $N$ is abelian it does not: it is the action of $Q$ on $N$ by conjugation by lifts ([[grp.extensions.outer-action]]).

<!-- unit: kind=theorem id=grp.extensions.retraction-gives-direct-product check=attacked -->
**Theorem (retractions and direct products).** Let $1 \to N \xrightarrow{i} G \xrightarrow{\pi} Q \to 1$ be an extension. The following are equivalent.

- (a) There is a *retraction*: a homomorphism $r : G \to N$ with $r \circ i = \mathrm{id}_N$.
- (b) The extension is equivalent to the direct-product extension $1 \to N \to N \times Q \to Q \to 1$.
- (c) $i(N)$ has a normal complement in $G$.

Moreover, $r \mapsto \ker r$ is a bijection from retractions to normal complements of $i(N)$. When these conditions hold the extension splits. The converse fails: a homomorphic section alone gives only a semidirect product ([[grp.extensions.false-split-means-direct]]).

<!-- unit: kind=theorem id=grp.extensions.free-quotient-splits check=attacked -->
**Theorem (a free quotient splits).** Let $F$ be a free group on a set $X$ ([[grp.free.free-group]]), and let $1 \to N \xrightarrow{i} G \xrightarrow{\pi} F \to 1$ be an extension. For every choice of elements $g_x \in G$ with $\pi(g_x) = x$, one for each $x \in X$, there is exactly one homomorphic section $s$ with $s(x) = g_x$ for all $x \in X$, and every homomorphic section arises in this way. In particular the extension splits and $G$ is isomorphic to $N \rtimes_\varphi F$ for some $\varphi$.

The case where $X$ has one element is the case $F \cong \mathbb{Z}$: if $G/M$ is infinite cyclic for a normal subgroup $M$, then $M$ has a complement, namely the subgroup generated by any element of $G$ whose coset generates $G/M$.

## Proofs

<!-- unit: kind=proof id=grp.extensions.split-iff-complement.proof-image-of-the-section of=grp.extensions.split-iff-complement check=attacked -->
**Proof that the three faces agree.**

*Idea.* A homomorphic section carries $Q$ isomorphically onto its image, and that image is a complement. Conversely, $\pi$ restricted to a complement is an isomorphism onto $Q$, whose inverse is a homomorphic section, and writing every element as (element of $i(N)$)(element of the complement) identifies $G$ with a semidirect product.

Write $\bar N = i(N)$, a normal subgroup of $G$ because it is the kernel of $\pi$.

*(a) implies (b).* Let $s$ be a homomorphic section and $K = s(Q)$; it is a subgroup because it is the image of a homomorphism. If $g \in \bar N \cap K$, then $g = s(x)$ for some $x$, and $x = \pi(s(x)) = \pi(g) = e$, so $g = s(e) = e$. So $\bar N \cap K = \lbrace e \rbrace$. Let $g \in G$ and put $x = \pi(g)$. Then $\pi(g\, s(x)^{-1}) = \pi(g)\, \pi(s(x))^{-1} = x x^{-1} = e$, so $n = g\, s(x)^{-1}$ lies in $\ker \pi = \bar N$, and $g = n\, s(x) \in \bar N K$. So $\bar N K = G$ and $K$ is a complement.

*(b) implies (c).* Let $K$ be a complement. The restriction $\pi|_K : K \to Q$ is a homomorphism. It is injective: its kernel is $K \cap \ker \pi = K \cap \bar N = \lbrace e \rbrace$. It is surjective: given $x \in Q$ pick $g$ with $\pi(g) = x$ and write $g = nk$ with $n \in \bar N$, $k \in K$; then $\pi(k) = \pi(n)^{-1} \pi(g) = x$. Let $t = (\pi|_K)^{-1} : Q \to K$, an isomorphism; it is a homomorphic section. For $x \in Q$ and $n \in N$, the element $t(x)\, i(n)\, t(x)^{-1}$ lies in $\bar N$ because $\bar N$ is normal, so we may define

$$\varphi(x)(n) = i^{-1}\big(t(x)\, i(n)\, t(x)^{-1}\big) .$$

Each $\varphi(x)$ is conjugation by $t(x)$ on $\bar N$, carried to $N$ by the isomorphism $i : N \to \bar N$, so it is an automorphism of $N$. And $\varphi$ is a homomorphism: $t(xy) = t(x) t(y)$, so conjugation by $t(xy)$ is conjugation by $t(y)$ followed by conjugation by $t(x)$, that is $\varphi(xy) = \varphi(x) \circ \varphi(y)$. Define $\theta : N \rtimes_\varphi Q \to G$ by $\theta(n, x) = i(n)\, t(x)$. It is a homomorphism:

$$\theta\big((n, x)(m, y)\big) = \theta\big(n\, \varphi(x)(m),\ xy\big) = i(n)\, t(x)\, i(m)\, t(x)^{-1}\, t(x)\, t(y) = i(n)\, t(x) \cdot i(m)\, t(y) = \theta(n, x)\, \theta(m, y) ,$$

using $i(\varphi(x)(m)) = t(x)\, i(m)\, t(x)^{-1}$ and $t(xy) = t(x) t(y)$. It is surjective, because $G = \bar N K$ and $K = t(Q)$. It is injective: if $i(n)\, t(x) = e$ then applying $\pi$ gives $x = e$, so $i(n) = e$ and $n = e$. Finally $\theta(\iota(n)) = \theta(n, e) = i(n)$ and $\pi(\theta(n, x)) = \pi(i(n))\, \pi(t(x)) = x = p(n, x)$. So $\theta$ is an equivalence from the standard extension of $\varphi$ to the given one, and since equivalence is symmetric ([[grp.extensions.equivalence-is-isomorphism]]) the given extension is equivalent to the standard one. This $\varphi$ and this $\theta$ are the ones named in the last part of the statement.

*(c) implies (a).* Let $\theta : G \to N \rtimes_\varphi Q$ be an equivalence, so $\theta \circ i = \iota$ and $p \circ \theta = \pi$. The map $u : Q \to N \rtimes_\varphi Q$, $u(x) = (e, x)$, is a homomorphism, because $(e, x)(e, y) = (e\, \varphi(x)(e), xy) = (e, xy)$, and $p(u(x)) = x$. Put $s = \theta^{-1} \circ u$. It is a homomorphism, and $\pi(s(x)) = p(\theta(\theta^{-1}(u(x)))) = p(u(x)) = x$. So $s$ is a homomorphic section.

*The bijection.* Step (a) to (b) sends a homomorphic section $s$ to the complement $s(Q)$, and step (b) to (c) sends a complement $K$ to the homomorphic section $(\pi|_K)^{-1}$, whose image is $K$. In the other order: given $s$, let $K = s(Q)$. Then $\pi|_K \circ s = \mathrm{id}_Q$, and $s$ maps $Q$ onto $K$, so $s$ is the inverse of the bijection $\pi|_K$: $s = (\pi|_K)^{-1}$. So the two rules are inverse to each other. $\blacksquare$

*Uses.* [[grp.extensions.extension]], [[grp.extensions.equivalence-is-isomorphism]], [[grp.products.complement]], [[grp.products.semidirect-product]].
*Packaging.* A cycle of three implications, then a check that two maps are mutually inverse. The step from (b) to (c) is [[grp.products.internal-semidirect-product]] with the maps $i$ and $\pi$ kept in view; all three steps rest on the one idea in the Idea line, so this is one proof, not three.

<!-- unit: kind=proof id=grp.extensions.retraction-gives-direct-product.proof-kernel-of-the-retraction of=grp.extensions.retraction-gives-direct-product check=attacked -->
**Proof A: the kernel of the retraction is the complement.**

*Idea.* The kernel of a retraction is a normal subgroup that meets $i(N)$ only in $e$ and, with it, fills $G$; conversely a normal complement commutes with $i(N)$, so projecting onto $i(N)$ is a homomorphism.

Write $\bar N = i(N)$.

*(a) implies (c).* Let $r$ be a retraction and $K = \ker r$, a normal subgroup. If $i(n) \in K$ then $n = r(i(n)) = e$; so $\bar N \cap K = \lbrace e \rbrace$. For $g \in G$ put $n = r(g)$. Then $r(i(n)^{-1} g) = r(i(n))^{-1} r(g) = n^{-1} n = e$, so $i(n)^{-1} g \in K$ and $g = i(n) \cdot i(n)^{-1} g \in \bar N K$. So $K$ is a normal complement.

*(c) implies (a).* Let $K$ be a normal complement. Since $\bar N$ and $K$ are normal with $\bar N \cap K = \lbrace e \rbrace$, every element of $\bar N$ commutes with every element of $K$ ([[grp.products.normal-trivial-intersection-commute]]): for $a \in \bar N$, $k \in K$ the commutator $a k a^{-1} k^{-1}$ is $a \cdot (k a^{-1} k^{-1})$, in $\bar N$, and $(a k a^{-1}) \cdot k^{-1}$, in $K$, so it is $e$. Every $g \in G$ is $g = ak$ with $a \in \bar N$, $k \in K$, and in only one way: $ak = a'k'$ gives $a'^{-1} a = k' k^{-1} \in \bar N \cap K = \lbrace e \rbrace$. Define $r(ak) = i^{-1}(a)$. Then $r(ak \cdot a'k') = r(a a' \cdot k k') = i^{-1}(a a') = r(ak)\, r(a'k')$, using $k a' = a' k$. So $r$ is a homomorphism, and $r(i(n)) = n$. Its kernel is $K$.

*The bijection.* A retraction $r$ is determined by its kernel $K$: since $G = \bar N K$, every element is $i(n) k$ with $k \in K$, and $r(i(n) k) = n$. And the retraction built from $K$ in the step (c) to (a) has kernel $K$. So $r \mapsto \ker r$ is a bijection.

*The extension splits.* A normal complement is in particular a complement, so when (c) holds the extension splits by [[grp.extensions.split-iff-complement]].

*(c) implies (b).* Let $K$ be a normal complement. By [[grp.extensions.split-iff-complement]], with $t = (\pi|_K)^{-1}$ the extension is equivalent to the standard extension of $\varphi(x)(n) = i^{-1}(t(x)\, i(n)\, t(x)^{-1})$. Since $t(x) \in K$ commutes with every element of $\bar N$, $\varphi(x)$ is the identity for every $x$. So $N \rtimes_\varphi Q$ is $N \times Q$, and the extension is equivalent to the direct-product extension.

*(b) implies (a).* Let $\theta : G \to N \times Q$ be an equivalence and let $\mathrm{pr}_1 : N \times Q \to N$ be the first projection, a homomorphism. Then $r = \mathrm{pr}_1 \circ \theta$ is a homomorphism with $r(i(n)) = \mathrm{pr}_1(n, e) = n$. $\blacksquare$

*Uses.* [[grp.extensions.split-iff-complement]], [[grp.products.normal-trivial-intersection-commute]], [[grp.products.direct-product]].
*Packaging.* Direct; (a) and (c) are shown equivalent, with the bijection between retractions and normal complements, then (c) gives (b) and (b) gives (a).

<!-- unit: kind=proof id=grp.extensions.retraction-gives-direct-product.proof-map-into-the-product of=grp.extensions.retraction-gives-direct-product check=attacked -->
**Proof B: map $G$ into $N \times Q$ by its two components.**

*Idea.* A retraction $r$ and the quotient map $\pi$ are two homomorphisms out of $G$, so together they give one homomorphism $G \to N \times Q$; it is an isomorphism compatible with both ends.

Write $\bar N = i(N)$.

*(a) implies (b).* Let $r$ be a retraction. By the universal property of the direct product ([[grp.products.product-universal-property]]), $\theta(g) = (r(g), \pi(g))$ is a homomorphism $G \to N \times Q$. It is injective: if $r(g) = e$ and $\pi(g) = e$, then $g \in \ker \pi = \bar N$, say $g = i(n)$, and $n = r(i(n)) = r(g) = e$, so $g = e$. It is surjective: given $(n, x)$, pick $g$ with $\pi(g) = x$ and put $g' = i(n\, r(g)^{-1})\, g$. Then $r(g') = n\, r(g)^{-1} r(g) = n$ and $\pi(g') = \pi(g) = x$, because $i(\cdot)$ lies in $\ker \pi$. Finally $\theta(i(n)) = (n, e)$ and the second coordinate of $\theta(g)$ is $\pi(g)$. So $\theta$ is an equivalence to the direct-product extension.

*(b) implies (c).* Let $\theta : G \to N \times Q$ be an equivalence. The subgroup $\lbrace e \rbrace \times Q$ is normal in $N \times Q$, meets $N \times \lbrace e \rbrace$ only in $(e, e)$, and with it gives all of $N \times Q$. The isomorphism $\theta^{-1}$ carries $N \times \lbrace e \rbrace = \theta(\bar N)$ to $\bar N$ and carries these three properties along, so $K = \theta^{-1}(\lbrace e \rbrace \times Q)$ is a normal complement of $\bar N$.

*(c) implies (a).* As in Proof A: a normal complement commutes elementwise with $\bar N$, and $r(ak) = i^{-1}(a)$ is a retraction.

*The rest of the statement.* For a retraction $r$, the equivalence $\theta$ built from it in the step from (a) to (b) has $\theta^{-1}(\lbrace e \rbrace \times Q) = \lbrace g \in G : r(g) = e \rbrace = \ker r$, since $\theta(g) = (r(g), \pi(g))$; so the normal complement that the step from (b) to (c) finds from this $\theta$ is $\ker r$. That $r \mapsto \ker r$ is a bijection from retractions to normal complements is proved by Proof A's argument, repeated here: every element of $G$ is $i(n)\, k$ with $n \in N$ and $k \in K = \ker r$, and $r(i(n)\, k) = n$, so $r$ is determined by its kernel; and the retraction $r(ak) = i^{-1}(a)$ built from a normal complement $K$ in the step from (c) to (a) has kernel $K$. Finally, a normal complement is a complement, so the extension splits by [[grp.extensions.split-iff-complement]]. $\blacksquare$

*Uses.* [[grp.products.product-universal-property]], [[grp.products.direct-product]], [[grp.products.normal-trivial-intersection-commute]], [[grp.extensions.split-iff-complement]].
*Packaging.* Direct; a cycle of three implications, then the bijection and the splitting by the same argument as in Proof A.

**Comparing the two proofs.** Both need the same small fact for (c) implies (a): two normal subgroups with trivial intersection commute. They differ in how the direct product appears. Proof A finds the complement first, as the kernel of $r$, and gets the direct product by quoting [[grp.extensions.split-iff-complement]] with a trivial action; it shows where the complement comes from and why it is unique given $r$. Proof B writes down the isomorphism $g \mapsto (r(g), \pi(g))$ at once and never mentions a complement until it needs one; it shows that the equivalence is built from the two maps the problem supplies. Proof B generalises better: whenever two homomorphisms out of $G$ have kernels that meet only in $e$, the same map into the product is injective, and a count or a direct argument then gives surjectivity; [[grp.products.crt]] is proved in this way. Proof A's route, find a complement first and then quote [[grp.extensions.split-iff-complement]], is the one that survives when only a homomorphic section is given: the image of the section is a complement, by the last part of [[grp.extensions.split-iff-complement]], and quoting that theorem gives a semidirect product whose action need no longer be trivial. Proof B has nothing to start from, since without a retraction there is no first component. For the bijection between retractions and normal complements, and for the splitting, Proof B uses Proof A's argument; what is its own is the equivalence $g \mapsto (r(g), \pi(g))$.

<!-- unit: kind=proof id=grp.extensions.free-quotient-splits.proof-lift-a-basis of=grp.extensions.free-quotient-splits check=attacked -->
**Proof that a free quotient splits.**

*Idea.* A homomorphism out of a free group may send the basis anywhere, so send each basis element to a chosen lift of itself; the composite with $\pi$ then agrees with the identity on the basis, hence everywhere.

Since $\pi$ is surjective, for each $x \in X$ the fibre $\pi^{-1}(x)$ is not empty, and we choose $g_x$ in it (for infinite $X$ this uses the axiom of choice). By the universal property of the free group $F$ on $X$ ([[grp.free.free-group]]), there is exactly one homomorphism $s : F \to G$ with $s(x) = g_x$ for every $x \in X$. Now $\pi \circ s : F \to F$ and $\mathrm{id}_F$ are two homomorphisms that agree on $X$, because $\pi(s(x)) = \pi(g_x) = x$. By the uniqueness half of the universal property, applied to the map $X \to F$ sending each $x$ to itself, they are equal. So $s$ is a homomorphic section with $s(x) = g_x$, and it is the only homomorphism with these values on $X$.

Conversely, any homomorphic section $s'$ satisfies $\pi(s'(x)) = x$, so $g_x = s'(x)$ is an admissible choice; and $s'$ agrees on $X$ with the homomorphism $s$ built from that choice, so $s' = s$ by the uniqueness half of the universal property.

By [[grp.extensions.split-iff-complement]], the extension is then equivalent to a standard extension $1 \to N \to N \rtimes_\varphi F \to F \to 1$, and in particular $G \cong N \rtimes_\varphi F$.

For the last statement: if $G/M$ is generated by $cM$ and is infinite cyclic, it is free on the one element $cM$, so taking $g_{cM} = c$ gives a homomorphic section $s$ of the quotient map, whose image is $\langle c \rangle$. By [[grp.extensions.split-iff-complement]], $\langle c \rangle$ is a complement of $M$. $\blacksquare$

*Uses.* [[grp.free.free-group]], [[grp.extensions.split-iff-complement]].
*Packaging.* Direct.

No proof by a different idea is known to the writer: every proof chooses lifts of a basis and appeals to freeness.

## Examples and false neighbours

<!-- unit: kind=example id=grp.extensions.eg-standard-split check=attacked -->
**Example (every semidirect product splits).** In the standard extension of $\varphi : Q \to \mathrm{Aut}(N)$, the map $u(x) = (e, x)$ is a homomorphic section, as in the last step of the proof of [[grp.extensions.split-iff-complement]], and its image $\lbrace e \rbrace \times Q$ is a complement of $N \times \lbrace e \rbrace$. The dihedral group $D_n = \langle r \rangle \rtimes \langle s \rangle$ ([[grp.products.dihedral-as-semidirect]]), $S_n = A_n \rtimes \langle (1\,2) \rangle$ ([[grp.products.sn-as-semidirect]]) and every direct product are instances. In a direct product $N \times Q$ the first projection is a retraction as well.

<!-- unit: kind=example id=grp.extensions.eg-s4-over-v4 check=attacked,script -->
**Example ($S_4$ over the Klein four-group).** Let $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, a normal subgroup of $S_4$ of order $4$. A complement has order $24/4 = 6$ by the product formula. The stabiliser $H_4$ of the point $4$ is a copy of $S_3$, of order $6$, and it meets $V$ only in $e$, since every non-identity element of $V$ moves every point. So $H_4$ is a complement, and by [[grp.extensions.split-iff-complement]] $S_4 \cong V \rtimes S_3$, with $S_3$ acting on $V$ by conjugation, which permutes the three non-identity elements of $V$. The complements of $V$ are exactly the four point stabilisers $H_1, H_2, H_3, H_4$; they are conjugate to one another, and none of them is normal. So by [[grp.extensions.retraction-gives-direct-product]] there is no retraction $S_4 \to V$, although the extension splits in four ways.

<!-- unit: kind=example id=grp.extensions.eg-s3-times-c2 check=attacked,script -->
**Example (the action in a splitting depends on the complement).** Let $G = S_3 \times C_2$ with $C_2 = \lbrace 0, 1 \rbrace$ written additively, and $N = S_3 \times \lbrace 0 \rbrace$, with quotient of order $2$. A complement is a subgroup $\lbrace e, t \rbrace$ with $t$ of order $2$ outside $N$, so $t = (\sigma, 1)$ with $\sigma^2 = e$: there are four complements, for $\sigma = e$ and for the three transpositions. The complement generated by $(e, 1)$ is normal (it is central), and it gives the direct-product description with trivial action. The complement generated by $((1\,2), 1)$ acts on $N$ by conjugation by $(1\,2)$, which moves four of the six elements of $S_3$. So the extension is equivalent to the standard extensions of two different homomorphisms $\varphi$, one trivial and one not. That is why item (c) of [[grp.extensions.split-iff-complement]] can say only "for some $\varphi$": the last part of that theorem fixes $\varphi$ once a complement is chosen, but the extension alone does not fix it. This needs a non-abelian kernel: for abelian $N$, conjugation by $t(x)$ on $N$ depends only on $x$, because two lifts of $x$ differ by an element of $N$, which commutes with $N$.

<!-- unit: kind=example id=grp.extensions.eg-z-squared-over-z check=attacked -->
**Example (a free quotient, with many complements).** Let $\pi : \mathbb{Z}^2 \to \mathbb{Z}$, $\pi(a, b) = a + b$, with kernel $N = \lbrace (a, -a) \rbrace$. The quotient is free on the element $1$. The lifts of $1$ are the elements $(1 + k, -k)$, $k \in \mathbb{Z}$, and by [[grp.extensions.free-quotient-splits]] each gives a homomorphic section $m \mapsto (m(1 + k), -mk)$ and a complement, the subgroup it generates. These complements are all different: the one for $k$ contains exactly one element mapping to $1$, namely $(1 + k, -k)$. So $N$ has infinitely many complements, one for each element of the coset $\pi^{-1}(1)$; all are normal because $\mathbb{Z}^2$ is abelian.

<!-- unit: kind=false-statement id=grp.extensions.false-every-extension-splits check=attacked,script -->
**False: "every extension splits."**

*Why it is tempting.* Each coset of $N$ has elements, and one can always choose one from each; it is easy to forget that the choice must also respect multiplication.

*Witness.* $C_4 = \lbrace 0, 1, 2, 3 \rbrace$ with $N = \lbrace 0, 2 \rbrace$ and quotient of order $2$. A complement would be a subgroup of order $2$ other than $N$. The only element of order $2$ in $C_4$ is $2$, which lies in $N$, so there is none. Order $4$ is the least possible: a group of order $1$, $2$ or $3$ is trivial or cyclic of prime order, so its only normal subgroups are $\lbrace e \rbrace$ and the whole group, which have the complements $G$ and $\lbrace e \rbrace$.

*Where the argument fails.* A section always exists. It is homomorphic only if $s(x)^2 = s(x^2) = s(e) = e$ for the generator $x$ of the quotient, that is, only if some lift of $x$ has order $2$. Both lifts of $x$, namely $1$ and $3$, have order $4$.

<!-- unit: kind=false-statement id=grp.extensions.false-split-means-direct check=attacked,script -->
**False: "a split extension of $N$ by $Q$ has middle group $N \times Q$."**

*Why it is tempting.* A homomorphic section puts a copy of $Q$ inside $G$ beside $N$, and every element is then a product of an element of $N$ and an element of the copy, as in a direct product.

*Witness.* $S_3$ with $N = A_3 = \langle (1\,2\,3) \rangle$. The subgroup $\langle (1\,2) \rangle$ is a complement (there are three, one for each transposition), so the extension splits. But $S_3$ is not abelian, while $C_3 \times C_2$ is; so $S_3 \not\cong A_3 \times C_2$. Order $6$ is the least possible: every group of order at most $5$ is abelian ([[grp.classification.order-up-to-7]]), and in an abelian group every complement is normal, so by [[grp.extensions.retraction-gives-direct-product]] a split extension with abelian middle group is equivalent to the direct-product one.

*Where the argument fails.* Products $nk$ multiply as $(nk)(n'k') = n (k n' k^{-1}) \cdot k k'$. The factor $k n' k^{-1}$ equals $n'$ only if the complement centralises $N$. In $S_3$ conjugation by $(1\,2)$ inverts $A_3$. The extra hypothesis that the complement is normal is exactly what [[grp.extensions.retraction-gives-direct-product]] adds.

<!-- unit: kind=false-statement id=grp.extensions.false-complement-passes-down check=attacked,script -->
**False: "if a proper normal subgroup $N$ of $G$ has a complement, then so has every normal subgroup of $G$ contained in $N$."**

*Why it is tempting.* A complement does pass to every subgroup that contains $N$ (Exercise 8) and to every quotient $G/M$ with $M \le N$ normal ([[grp.products.complements-in-intermediate-and-quotient]]). Smaller normal subgroups look as though they should be easier to complement.

*Witness.* $G = C_4 \times C_2$, written additively. Let $N = C_4 \times \lbrace 0 \rbrace = \langle (1, 0) \rangle$, which has the complement $\lbrace 0 \rbrace \times C_2 = \langle (0, 1) \rangle$. Let $M = \langle (2, 0) \rangle \le N$, normal since $G$ is abelian. A complement of $M$ would have order $4$. The subgroups of order $4$ are $\langle (1, 0) \rangle$, $\langle (1, 1) \rangle$ and $\langle (2, 0), (0, 1) \rangle$, and each contains $(2, 0)$: $2 \cdot (1, 1) = (2, 0)$. So $M$ has no complement. The dihedral group $D_4$ is a second witness: $\langle r \rangle$ has the complement $\langle s \rangle$, and the centre $\langle r^2 \rangle$ lies in all three subgroups of order $4$. Order $8$ is the least possible: in a group of order at most $7$ (the cyclic groups, $V_4$ and $S_3$, by [[grp.classification.order-up-to-7]]) every normal subgroup has a complement except the subgroup of order $2$ in $C_4$, and the only normal subgroup of $C_4$ containing it and different from $C_4$ is itself, which has no complement.

*Where the argument fails.* A complement of $M$ in $G$ would pass to the intermediate subgroup $N$: by Exercise 8, applied to $M \le N \le G$, if $L$ complements $M$ in $G$ then $N \cap L$ complements $M$ in $N$. So $M$ can have a complement in $G$ only if it already has one inside $N$, and the complement $K$ of $N$ does not help with that. Here $N \cong C_4$ and $M$ is its subgroup of order $2$, which has no complement in $N$ ([[grp.extensions.false-every-extension-splits]]); so $M$ has none in $G$.

<!-- unit: kind=false-statement id=grp.extensions.false-abstract-product-means-split check=attacked -->
**False: "if $G$ is isomorphic to $N \times (G/N)$, then $N$ has a complement in $G$."**

*Why it is tempting.* The isomorphism type of $G$ is that of the direct-product extension, which splits; it seems that the splitting should be visible in $G$.

*Witness.* Let $T$ be the direct sum of countably many copies of $\mathbb{Z}/2$ (sequences with finitely many non-zero terms), let $G = \mathbb{Z} \oplus T$ and $N = 2\mathbb{Z} \oplus 0$. Then $N \cong \mathbb{Z}$ and $G/N \cong \mathbb{Z}/2 \oplus T \cong T$, because adding one more copy of $\mathbb{Z}/2$ to a countable direct sum of copies gives a countable direct sum of copies. So $N \times (G/N) \cong \mathbb{Z} \oplus T = G$. Suppose $K$ were a complement of $N$. Then $K \cong G/N \cong T$ by [[grp.extensions.split-iff-complement]], so every element of $K$ has order at most $2$. An element $(a, t)$ of $G$ with $2(a, t) = 0$ has $2a = 0$, so $a = 0$. So $K \subseteq 0 \oplus T$, and then $N + K \subseteq 2\mathbb{Z} \oplus T$, which does not contain $(1, 0)$. So $N + K \ne G$, a contradiction.

*Where the argument fails.* An isomorphism $G \cong N \times (G/N)$ need not carry the subgroup $N$ to $N \times 0$, nor be compatible with the quotient map; [[grp.extensions.retraction-gives-direct-product]] asks for an *equivalence*, which is compatible with both. For finite abelian groups the statement is true (Exercise 13), and the proof there counts homomorphisms, which is where finiteness enters.

<!-- unit: kind=false-statement id=grp.extensions.false-free-abelian-quotient-splits check=attacked,script -->
**False: "an extension whose quotient is free abelian splits."** (The hypothesis "free" in [[grp.extensions.free-quotient-splits]], weakened to "free abelian".)

*Why it is tempting.* A free abelian group also has a basis, and homomorphisms out of it may also send the basis anywhere, provided the images commute.

*Witness.* Let $G$ be the group of integer matrices

$$h(x, y, z) = \begin{pmatrix} 1 & x & z \\ 0 & 1 & y \\ 0 & 0 & 1 \end{pmatrix}, \qquad x, y, z \in \mathbb{Z},$$

under multiplication. Multiplying out gives $h(x, y, z)\, h(x', y', z') = h(x + x', y + y', z + z' + x y')$. So $p(h(x, y, z)) = (x, y)$ is a homomorphism onto $\mathbb{Z}^2$, free abelian on $(1, 0)$ and $(0, 1)$, with kernel $N = \lbrace h(0, 0, z) \rbrace$. Write $X = h(1, 0, 0)$, $Y = h(0, 1, 0)$, $Z = h(0, 0, 1)$. The elements of $G$ lying over $(1, 0)$ are the $X Z^a$ and those over $(0, 1)$ are the $Y Z^b$, for $a, b \in \mathbb{Z}$. A complement of $N$ would be isomorphic to $\mathbb{Z}^2$, hence abelian, and would contain an element over $(1, 0)$ and one over $(0, 1)$. But for all $a, b$,

$$(X Z^a)^{-1} (Y Z^b)^{-1} (X Z^a)(Y Z^b) = Z \ne e ,$$

so no two such elements commute. So $N$ has no complement.

*Where the argument fails.* A homomorphism out of $\mathbb{Z}^2$ is fixed by the images of the basis only if those images commute; the universal property of a free abelian group is stated for abelian targets. In $G$ the lifts of the two basis elements never commute.

## Exercises

<!-- unit: kind=exercise id=x.grp.extensions.split-extensions.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each of the following, with $N$ the named normal subgroup and $\pi : G \to G/N$ the quotient map, find the number of sections, of normalised sections and of homomorphic sections.

(a) $G = C_4 = \lbrace 0, 1, 2, 3 \rbrace$, $N = \lbrace 0, 2 \rbrace$.
(b) $G = S_3$, $N = A_3$.
(c) $G = C_4 \times C_2$, $N = C_4 \times \lbrace 0 \rbrace$.

<details>
<summary>Solution</summary>

**Answer.** (a) $4$, $2$, $0$. (b) $9$, $3$, $3$. (c) $16$, $4$, $2$.

In each case the quotient has order $2$, say $\lbrace e, x \rbrace$, and there are two cosets of $N$, each with $|N|$ elements. A section chooses one element of each coset: $|N|^2$ sections. A normalised one must choose $e$ in $N$: $|N|$ of them. A homomorphic section is normalised, and then the only condition left is $s(x)s(x) = s(x^2) = s(e) = e$; the products involving $e$ hold automatically. So the homomorphic sections correspond to the elements of order $2$ in the coset $\pi^{-1}(x)$.

(a) $|N| = 2$. The coset is $\lbrace 1, 3 \rbrace$, both of order $4$: no homomorphic section.
(b) $|N| = 3$. The coset is the set of three transpositions, each of order $2$: three homomorphic sections.
(c) $|N| = 4$. The coset is $\lbrace (0,1), (1,1), (2,1), (3,1) \rbrace$; the elements of order $2$ are $(0, 1)$ and $(2, 1)$, while $(1, 1)$ and $(3, 1)$ have order $4$. Two homomorphic sections.

**Techniques.** [[tech.split-with-a-section]]: a homomorphic section is found by lifting the generator of the quotient and checking that its one relation, $x^2 = e$, still holds for the lift.

**Where else.** The two homomorphic sections in (c) give two complements, $\langle (0, 1) \rangle$ and $\langle (2, 1) \rangle$, as [[grp.extensions.split-iff-complement]] predicts; the same count by elements of order $2$ settles [[grp.extensions.pair-d4-and-q8-over-c4]]. Sections that are not homomorphic are measured by their factor sets in [[grp.extensions.factor-set]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.split-extensions.02 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 2.** Supply the missing statement, with its reason, in this proof that if $s$ is a homomorphic section of $\pi : G \to Q$, with kernel $N$, then $G = N\, s(Q)$.

> Let $g \in G$ and put $x = \pi(g)$. Then $\underline{\qquad\qquad}$, so $n = g\, s(x)^{-1}$ lies in $N$. Hence $g = n\, s(x) \in N\, s(Q)$.

<details>
<summary>Solution</summary>

**Answer.** $\pi(g\, s(x)^{-1}) = e$.

Reason: $\pi$ is a homomorphism, so $\pi(g\, s(x)^{-1}) = \pi(g)\, \pi(s(x))^{-1}$; and $\pi(s(x)) = x$ because $s$ is a section, so this is $x x^{-1} = e$. An element mapped to $e$ by $\pi$ lies in its kernel $N$. Note that this step does not use that $s$ is a homomorphism: every element of $G$ is $n\, s(\pi(g))$ for any section $s$. The homomorphism property is needed for the other half, that $s(Q)$ is a subgroup.

**Techniques.** None from the registry. The step applies the homomorphism property of $\pi$ and the definition of a section.

**Where else.** Writing $g = n\, s(\pi(g))$ for an arbitrary section is the first line of the construction of the factor set in [[grp.extensions.factor-set]] and of the transfer in [[grp.extensions.transfer]], where the section is a transversal.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.split-extensions.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** For every normal subgroup $N$ of $D_4 = \langle r, s \rangle$ (with $r^4 = s^2 = e$ and $s r s^{-1} = r^{-1}$), and then for every normal subgroup of $Q_8$, find the number of complements of $N$. Include $N = \lbrace e \rbrace$ and $N = G$.

<details>
<summary>Solution</summary>

**Answer.** In $D_4$: $\lbrace e \rbrace$ has $1$; the centre $\langle r^2 \rangle$ has $0$; $\langle r \rangle$ has $4$; $\lbrace e, r^2, s, r^2 s \rbrace$ has $2$; $\lbrace e, r^2, rs, r^3 s \rbrace$ has $2$; $D_4$ has $1$. In $Q_8$: $\lbrace 1 \rbrace$ and $Q_8$ have $1$ each; $\lbrace \pm 1 \rbrace$, $\langle i \rangle$, $\langle j \rangle$ and $\langle k \rangle$ have $0$.

The normal subgroups of $D_4$ and of $Q_8$ are those listed ([[grp.zoo.d4]], [[grp.zoo.q8]]). A complement $K$ of $N$ meets $N$ only in $e$ and has $NK = G$, so $|K| = |G|/|N|$ by the product formula. The only complement of $\lbrace e \rbrace$ is $G$, and the only complement of $G$ is $\lbrace e \rbrace$.

*$D_4$, the centre.* A complement has order $4$. The subgroups of order $4$ are $\langle r \rangle$ and the two Klein four-subgroups listed, and all three contain $r^2$. None.

*$D_4$, $\langle r \rangle$.* A complement is $\lbrace e, t \rbrace$ with $t$ of order $2$ outside $\langle r \rangle$. All four reflections $s, rs, r^2 s, r^3 s$ have order $2$, since $(r^i s)^2 = r^i (s r^i s^{-1}) = r^i r^{-i} = e$. Four complements.

*$D_4$, the Klein four-subgroups.* A complement is $\lbrace e, t \rbrace$ with $t$ of order $2$ outside the subgroup. The elements of order $2$ are $r^2$ and the four reflections. For $\lbrace e, r^2, s, r^2 s \rbrace$ this leaves $rs$ and $r^3 s$; for $\lbrace e, r^2, rs, r^3 s \rbrace$ it leaves $s$ and $r^2 s$. Two each.

*$Q_8$.* Every element other than $\pm 1$ has order $4$ and squares to $-1$, so every subgroup other than $\lbrace 1 \rbrace$ contains $-1$. A proper normal subgroup $N \ne \lbrace 1 \rbrace$ would need a complement $K \ne \lbrace 1 \rbrace$, and then $-1 \in N \cap K$. None.

**Techniques.** [[tech.rule-out-a-complement-by-element-orders]].

**Where else.** The same argument shows the centre of [[grp.zoo.sl2-f3]] has no complement ([[grp.products.false-centre-has-complement]]); [[grp.extensions.false-complement-passes-down]] uses it for the centre of $D_4$. The four complements of $\langle r \rangle$ fall into two conjugacy classes, $\lbrace \langle s \rangle, \langle r^2 s \rangle \rbrace$ and $\lbrace \langle rs \rangle, \langle r^3 s \rangle \rbrace$, an instance of [[grp.extensions.false-complements-are-conjugate]] in a non-abelian group.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.split-extensions.04 form=true-false marking=rule level=2 check=attacked -->
**Exercise 4.** True or false? Give a proof or a witness for each.

(a) For every $n \ge 2$, the extension $1 \to A_n \to S_n \to \lbrace \pm 1 \rbrace \to 1$ given by the sign splits.
(b) For every field $F$ and every $n \ge 1$, the extension $1 \to SL_n(F) \to GL_n(F) \to F^\ast \to 1$ given by the determinant splits.
(c) The extension $1 \to \mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}/\mathbb{Z} \to 1$ of additive groups splits.
(d) For every $n \ge 2$, the extension $1 \to n\mathbb{Z} \to \mathbb{Z} \to \mathbb{Z}/n \to 1$ splits.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False. (d) False.

(a) $A_n$ is the kernel of the sign ([[grp.permutations.alternating-group]]). The transposition $(1\,2)$ has sign $-1$ and order $2$, so $\lbrace e, (1\,2) \rbrace$ is a subgroup of order $2$ meeting $A_n$ only in $e$. Since $A_n$ has index $2$, $A_n \langle (1\,2) \rangle$ is $A_n \cup A_n (1\,2) = S_n$. So $\langle (1\,2) \rangle$ is a complement, and the extension splits by [[grp.extensions.split-iff-complement]]. A homomorphic section is $1 \mapsto e$, $-1 \mapsto (1\,2)$.

(b) For $a \in F^\ast$ let $d(a)$ be the diagonal matrix with entries $a, 1, \dots, 1$. Then $d(a)\, d(b) = d(ab)$ and $\det d(a) = a$, so $d : F^\ast \to GL_n(F)$ is a homomorphic section of the determinant ([[grp.linear.special-linear-group]]). The extension splits, and $GL_n(F) \cong SL_n(F) \rtimes F^\ast$.

(c) Suppose $K \le \mathbb{Q}$ were a complement of $\mathbb{Z}$. $K \ne 0$, since otherwise $\mathbb{Z} = \mathbb{Z} + K = \mathbb{Q}$, which is false as $1/2 \notin \mathbb{Z}$. Take a non-zero $a/b \in K$ with $a, b$ integers and $b \ge 1$. Then $b \cdot (a/b) = a$ lies in $K$ (a subgroup is closed under adding an element to itself) and in $\mathbb{Z}$, and $a \ne 0$. So $K \cap \mathbb{Z} \ne 0$, a contradiction.

(d) Suppose $K \le \mathbb{Z}$ were a complement of $n\mathbb{Z}$. $K \ne 0$, since $n\mathbb{Z} \ne \mathbb{Z}$. Take $k \ne 0$ in $K$; then $nk$ is a non-zero element of $K \cap n\mathbb{Z}$, a contradiction.

The two false cases share one reason: in $\mathbb{Q}$, and so in $\mathbb{Z}$, any two non-zero subgroups meet in a non-zero element, so a non-zero proper subgroup can never have a complement.

**Techniques.** [[tech.test-against-infinite-groups]].

**Where else.** The same "any two non-zero subgroups meet" argument shows that $\mathbb{Q}$ and the Prüfer groups are not direct sums of two non-zero subgroups ([[grp.zoo.q-and-q-mod-z]]). The section $d$ in (b) shows that the determinant is surjective, which with [[grp.linear.order-of-gl]] gives $|SL_n(\mathbb{F}_q)| = |GL_n(\mathbb{F}_q)| / (q - 1)$.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.split-extensions.05 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 5.** Let $N$ be a normal subgroup of $G$ with a complement $K$. True or false? Give a proof or a witness for each.

(a) For every normal subgroup $M$ of $G$ with $M \le N$, the subgroup $N/M$ has a complement in $G/M$.
(b) Any two complements of $N$ in $G$ are isomorphic.
(c) Any two complements of $N$ in $G$ are conjugate in $G$.
(d) For every subgroup $H$ of $G$, the subgroup $N \cap H$ has a complement in $H$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False. (d) False.

(a) $KM$ is a subgroup because $M$ is normal, and it contains $M$. We show $KM/M$ is a complement of $N/M$ in $G/M$. Products: $(N/M)(KM/M) = NKM/M = G/M$, since $NK = G$. Intersection: a coset $gM$ lies in both $N/M$ and $KM/M$ exactly when $g \in N \cap KM$, because both $N$ and $KM$ are unions of cosets of $M$. By Dedekind's law ([[grp.cosets.dedekind-law]]) with $M \le N$, $N \cap KM = N \cap MK = M(N \cap K) = M$. So the intersection is the coset $M$ alone, the identity of $G/M$.

(b) Each complement $K'$ is isomorphic to $G/N$, through the restriction of the quotient map, by [[grp.extensions.split-iff-complement]]; so any two are isomorphic to each other.

(c) $G = V_4 = \lbrace e, a, b, ab \rbrace$ and $N = \langle a \rangle$. Both $\langle b \rangle$ and $\langle ab \rangle$ are complements, and in an abelian group each subgroup is its only conjugate.

(d) $G = C_4 \times C_2$, $N = C_4 \times \lbrace 0 \rbrace$ with complement $\lbrace 0 \rbrace \times C_2$, and $H = \langle (1, 1) \rangle$, cyclic of order $4$. Then $N \cap H = \lbrace (0, 0), (2, 0) \rbrace$ is the subgroup of order $2$ of the cyclic group $H$, and its only possible complement in $H$ would be another subgroup of order $2$ of $H$, of which there is none.

**Techniques.** [[tech.apply-dedekind-modular-law]] in (a).

**Where else.** Part (a) with Exercise 8 is [[grp.products.complements-in-intermediate-and-quotient]]. Which complements are conjugate is counted by $H^1$ in [[grp.extensions.complements-and-h1]], and (c) is [[grp.extensions.false-complements-are-conjugate]]. Part (d) shows that the condition $N \le H$ in Exercise 8 cannot be dropped.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.split-extensions.06 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 6.** Find a group $G$ with a normal subgroup $N$ of order $2$ such that $G/N \cong A_4$ and $N$ has no complement in $G$.

<details>
<summary>Solution</summary>

**Answer.** $G = SL_2(\mathbb{F}_3)$, the $2 \times 2$ matrices of determinant $1$ over the field with three elements, and $N = \lbrace I, -I \rbrace$.

*Order.* $GL_2(\mathbb{F}_3)$ has order $(9 - 1)(9 - 3) = 48$ ([[grp.linear.order-of-gl]]), and the determinant maps it onto $\mathbb{F}_3^\ast$, of order $2$, with kernel $SL_2(\mathbb{F}_3)$. So $|G| = 24$. $N$ is central, hence normal.

*Only one element of order $2$.* Let $A \in G$ with $A^2 = I$. Then $(A - I)(A + I) = 0$. If $A \ne \pm I$, neither factor is $0$, so both are singular non-zero matrices: $A$ has an eigenvector with eigenvalue $1$ and one with eigenvalue $-1$, which are independent, so in that basis $A$ is diagonal with entries $1, -1$, and $\det A = -1 \ne 1$. So the only elements with $A^2 = I$ are $\pm I$, and $-I$ is the only element of order $2$.

*The quotient is $A_4$.* $G$ permutes the four lines through $0$ in $\mathbb{F}_3^2$ (each line is $\lbrace 0, v, -v \rbrace$ for a non-zero $v$, and $9 - 1 = 8$ non-zero vectors give $4$ lines). A matrix fixing every line has every non-zero vector as an eigenvector, so it is a scalar $\lambda I$; with $\lambda^2 = \det = 1$ this means $\lambda = \pm 1$. So the kernel of $G \to S_4$ is $N$, and $G/N$ is isomorphic to a subgroup of $S_4$ of order $12$. Call that subgroup $H$. It has index $2$ in $S_4$, so it is normal, and the quotient $S_4/H$ has order $2$; so for every $g \in S_4$ the coset $g^2 H = (gH)^2$ is the identity coset $H$, that is, $H$ contains the square of every element of $S_4$. Every $3$-cycle $c$ is a square, $c = (c^2)^2$, so the subgroup contains the eight $3$-cycles. Every product of two disjoint transpositions is the square of a $4$-cycle, for example $(1\,3)(2\,4) = (1\,2\,3\,4)^2$, so the subgroup contains those three as well. With $e$ these are the twelve elements of $A_4$, so the subgroup contains $A_4$; having order $12$, it is $A_4$.

*No complement.* A complement $K$ would be isomorphic to $G/N \cong A_4$ ([[grp.extensions.split-iff-complement]]), and $A_4$ contains $(1\,2)(3\,4)$, of order $2$. So $K$ would contain an element of order $2$; the only one is $-I \in N$, which contradicts $N \cap K = \lbrace I \rbrace$.

The split extension with the same kernel and quotient is $C_2 \times A_4$: it is $C_2 \rtimes_\varphi A_4$ for some $\varphi : A_4 \to \mathrm{Aut}(C_2)$, and $\mathrm{Aut}(C_2)$ is trivial, so $\varphi$ is trivial. Writing $C_2 = \lbrace e, c \rbrace$, it has seven elements of order $2$, namely $(c, e)$ and, for each of the three involutions $v$ of $A_4$, the elements $(e, v)$ and $(c, v)$.

**Techniques.** [[tech.rule-out-a-complement-by-element-orders]].

**Where else.** The same unique involution makes $Q_8$ non-split over its centre (Exercise 3), and $Q_8$ is the Sylow $2$-subgroup of [[grp.zoo.sl2-f3]]. Central extensions with a unique involution reappear in [[grp.extensions.central-extension]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.split-extensions.07 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 7.** The following argument claims that $Q_8$ splits over its centre $Z = \lbrace 1, -1 \rbrace$. Exactly one step is wrong. Which, and why?

> Let $\pi : Q_8 \to Q_8 / Z$ be the quotient map, and put $a = \pi(i)$, $b = \pi(j)$.
> (1) The square of every element of $Q_8$ lies in $Z$, so every element of $Q_8/Z$ has order at most $2$; the quotient has order $4$, so it is the Klein four-group $\lbrace e, a, b, ab \rbrace$, with $a^2 = b^2 = e$ and $ab = ba$.
> (2) Define $s : Q_8/Z \to Q_8$ by $s(e) = 1$, $s(a) = i$, $s(b) = j$ and $s(ab) = k$.
> (3) Then $\pi(s(y)) = y$ for each of the four elements $y$; for $ab$ this is $\pi(k) = \pi(ij) = \pi(i)\pi(j) = ab$.
> (4) A map out of $\lbrace e, a, b, ab \rbrace$ that sends $e$ to $1$ and is given on the generators $a$, $b$ and on their product $ab$ by the product of their images is a homomorphism, so $s$ is a homomorphism.
> (5) So $s$ is a homomorphic section, and the extension splits with complement $\lbrace 1, i, j, k \rbrace$.

<details>
<summary>Solution</summary>

**Answer.** Step (4).

Prescribing images of generators defines a homomorphism only if the images satisfy the relations of the group. The Klein four-group has the relations $a^2 = e$ and $b^2 = e$, but $s(a)^2 = i^2 = -1 \ne 1 = s(e)$. So $s$ is not a homomorphism: $s(a)s(a) \ne s(a^2)$. Steps (1), (2) and (3) are correct computations, and (5) follows correctly from (4); the set $\lbrace 1, i, j, k \rbrace$ is not even a subgroup, since $i^2 = -1$ is not in it.

No repair is possible: every element of $Q_8$ outside $Z$ has order $4$, so no lift of $a$ has order $2$, and $Z$ has no complement.

**Techniques.** [[tech.define-on-generators-and-check-relations]].

**Where else.** The same check, that the relations hold among the chosen images, is what fails for every lift in [[grp.extensions.false-free-abelian-quotient-splits]] and is vacuous for a free group in [[grp.extensions.free-quotient-splits]]. It is the method of [[grp.free.universal-property]] for presented groups.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.split-extensions.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** The lines below, put in the right order, prove: if $K$ is a complement of a normal subgroup $N$ of $G$, and $H$ is a subgroup with $N \le H \le G$, then $H \cap K$ is a complement of $N$ in $H$. Two lines do not belong. Give the order, and name the two lines that do not belong.

- **A.** Next, it remains to show that $N(H \cap K) = H$. Dedekind's law, applied to the subgroups $N$, $K$ and $H$ with $N \le H$, gives $N(K \cap H) = NK \cap H$.
- **B.** Since $K$ is normal in $G$, the subgroup $H \cap K$ is normal in $H$.
- **C.** Let $N$, $K$ and $H$ be as stated. Then $N$ is normal in $H$, since it is normal in $G$, and $H \cap K$ is a subgroup of $H$.
- **D.** Hence $N(H \cap K) = H$; together with the trivial intersection found first, $H \cap K$ is a complement of $N$ in $H$.
- **E.** Since $NK = G$, the right-hand side of that equation is $G \cap H = H$.
- **F.** Since $H \cap K \le K$ and $K \cong G/N$, also $H \cap K \cong G/N$.
- **G.** First, $N \cap (H \cap K) \subseteq N \cap K = \lbrace e \rbrace$, so $N$ meets $H \cap K$ only in $e$.

<details>
<summary>Solution</summary>

**Answer.** C, G, A, E, D. Lines B and F do not belong.

C sets the scene. G is labelled "First" and proves the intersection is trivial. A begins "Next, it remains", so it follows G, and it states the equation $N(K \cap H) = NK \cap H$. E evaluates the right-hand side of that equation, and D concludes, referring back to G as "the trivial intersection found first".

Line B is false in general: a complement need not be normal (in $S_3$ the complement $\langle (1\,2) \rangle$ of $A_3$ is not), and the proof does not need it. Line F is false too: $H \cap K$ is a complement of $N$ in $H$, so it is isomorphic to $H/N$, not to $G/N$; and a subgroup of a group isomorphic to $G/N$ need not be isomorphic to $G/N$.

**Techniques.** [[tech.apply-dedekind-modular-law]].

**Where else.** The statement is half of [[grp.products.complements-in-intermediate-and-quotient]]; Dedekind's law itself is [[grp.cosets.dedekind-law]], and Exercise 5(a) uses it to pass a complement to a quotient. Exercise 5(d) shows that $N \le H$ cannot be dropped.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.split-extensions.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $n \ge 1$, let $d$ divide $n$, and let $N$ be the subgroup of order $d$ of the cyclic group $C_n$. Prove that $N$ has a complement in $C_n$ if and only if $\gcd(d, n/d) = 1$.

<details>
<summary>Solution</summary>

Write $m = n/d$ and $g = \gcd(d, m)$. The cyclic group $C_n$ has exactly one subgroup of each order dividing $n$ ([[grp.foundations.subgroups-of-cyclic]]); let $M$ be the one of order $m$.

*A complement must be $M$.* If $K$ is a complement, then $|N K| = |N| |K| / |N \cap K| = d |K|$ by the product formula, and $NK = C_n$, so $|K| = m$ and $K = M$.

*$|N \cap M| = g$.* $N \cap M$ is a subgroup of both, so its order divides $d$ and $m$, hence divides $g$. Conversely $N$ is cyclic (a subgroup of a cyclic group) and $g$ divides $d$, so $N$ has a subgroup of order $g$; it is a subgroup of $C_n$ of order $g$, hence the one subgroup of $C_n$ of that order. The same holds for $M$. So both $N$ and $M$ contain the subgroup of order $g$, and $|N \cap M| \ge g$. Hence $|N \cap M| = g$.

*Conclusion.* If $g > 1$, the only candidate $M$ meets $N$ in more than the identity, so $N$ has no complement. If $g = 1$, then $N \cap M$ is trivial and $|NM| = dm / 1 = n$, so $NM = C_n$ and $M$ is a complement. $\blacksquare$

For example, the subgroup of order $2$ of $C_4$ has no complement ($\gcd(2, 2) = 2$), while that of $C_6$ has ($\gcd(2, 3) = 1$), and $C_6 \cong C_2 \times C_3$.

**Techniques.** [[tech.compare-sizes-to-force-equality]].

**Where else.** The case $g = 1$ is the splitting $C_n \cong C_d \times C_m$ of [[grp.products.crt]]. Coprime orders guarantee a complement in general by [[grp.extensions.schur-zassenhaus-abelian-kernel]]; here, conversely, without coprimality there is none.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.split-extensions.10 form=prove marking=judged level=3 check=attacked -->
**Exercise 10.** Let $P$ be a finite $p$-group, $p$ a prime, and let $\Phi(P)$ be the intersection of all maximal subgroups of $P$. Let $N$ be a normal subgroup of $P$ of order $p$. Prove that $N$ has a complement in $P$ if and only if $N \not\le \Phi(P)$.

<details>
<summary>Solution</summary>

*If $N$ has a complement $K$, then $N \not\le \Phi(P)$.* By the product formula $|K| = |P| / p$, so $K$ has index $p$. It is a maximal subgroup: if $K < L \le P$, then $p = [P : K] = [P : L]\,[L : K]$ with $[L : K] > 1$, so $[L : K] = p$ and $L = P$. Since $N \cap K = \lbrace e \rbrace$ and $N \ne \lbrace e \rbrace$, $N \not\le K$. So $N$ is not contained in this maximal subgroup, hence not in $\Phi(P)$. (When $P = N$, the complement is $\lbrace e \rbrace$, which is the maximal subgroup of a group of order $p$.)

*If $N \not\le \Phi(P)$, then $N$ has a complement.* There is a maximal subgroup $M$ with $N \not\le M$. Every maximal subgroup of a finite $p$-group is normal of index $p$ ([[grp.pgroups.maximal-subgroups]]). $N \cap M$ is a proper subgroup of $N$, which has prime order $p$, so $N \cap M = \lbrace e \rbrace$. $NM$ is a subgroup, because $M$ is normal, and it strictly contains $M$, because $N \not\le M$; by maximality $NM = P$. So $M$ is a complement of $N$, and a normal one. $\blacksquare$

In the second half the complement found is normal, so by [[grp.extensions.retraction-gives-direct-product]] $N$ is then a direct factor of $P$. For example in $D_4$, $\Phi(D_4) = \langle r^2 \rangle$, the centre, which has no complement (Exercise 3); in $C_4 \times C_2$ the subgroup $\langle (0, 1) \rangle$ is not in $\Phi = \langle (2, 0) \rangle$ and is a direct factor.

**Techniques.** [[tech.supplement-a-maximal-subgroup]].

**Where else.** The same move, a normal subgroup outside a maximal subgroup filling the group, appears in [[grp.nilpotent.frattini-nilpotent]] and [[grp.permutations.primitive-group]]. The definition of $\Phi$ used here is [[grp.nilpotent.frattini-subgroup-definition]]; that $\Phi$ is the set of non-generators is [[grp.nilpotent.frattini-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.split-extensions.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $N$ be a normal subgroup of $G$ with $G/N$ infinite cyclic.

(a) Fix a generator $c$ of $G/N$; it is a coset of $N$, so a subset of $G$. Show that $t \mapsto \langle t \rangle$ is a bijection from the set $c$ to the set of complements of $N$.
(b) Construct a group $G$ with a normal subgroup $N$ of order $3$ and $G/N$ infinite cyclic, such that no complement of $N$ is normal.

<details>
<summary>Solution</summary>

(a) Let $\pi : G \to G/N$ be the quotient map, and recall that the coset $c$ is the set $\pi^{-1}(c)$. Since $G/N$ is infinite cyclic, it is free on the one element $c$, so each $t \in \pi^{-1}(c)$ gives a homomorphism $s_t : G/N \to G$ with $s_t(c^k) = t^k$, and $\pi \circ s_t$ is the identity, as it is a homomorphism fixing the generator $c$. Its image $\langle t \rangle$ is a complement of $N$ by [[grp.extensions.split-iff-complement]]. Conversely, if $K$ is a complement, then $\pi|_K : K \to G/N$ is an isomorphism, so $K = \langle t \rangle$ for the one element $t \in K$ with $\pi(t) = c$. Distinct $t, t' \in \pi^{-1}(c)$ give distinct complements: $\langle t \rangle$ contains only one element over $c$, since $\pi|_{\langle t \rangle}$ is injective. So $t \mapsto \langle t \rangle$ is a bijection from $\pi^{-1}(c)$ to the complements.

(b) Let $C_3 = \lbrace 0, 1, 2 \rbrace$ under addition and let $\varphi : \mathbb{Z} \to \mathrm{Aut}(C_3)$ send $k$ to multiplication by $(-1)^k$; it is a homomorphism because $(-1)^{k + l} = (-1)^k (-1)^l$. Let $G = C_3 \rtimes_\varphi \mathbb{Z}$, with $(a, k)(b, l) = (a + (-1)^k b,\ k + l)$, and $N = C_3 \times \lbrace 0 \rbrace$, the kernel of $(a, k) \mapsto k$, so $G/N \cong \mathbb{Z}$. $G$ is not abelian: $(0, 1)(1, 0) = (2, 1)$ while $(1, 0)(0, 1) = (1, 1)$. If some complement $K$ of $N$ were normal, then by [[grp.extensions.retraction-gives-direct-product]] $G$ would be isomorphic to $N \times \mathbb{Z} \cong C_3 \times \mathbb{Z}$, which is abelian. So no complement of $N$ is normal. By (a), the complements are the three subgroups $\langle (a, 1) \rangle$, $a \in C_3$. $\blacksquare$

**Techniques.** [[tech.extend-from-a-free-basis]] in (a); [[tech.build-a-semidirect-product]] in (b).

**Where else.** Part (a) is [[grp.products.infinite-cyclic-quotient-splits]] with the complements counted. Lifting a basis of a free quotient is how [[grp.extensions.free-quotient-splits]] is proved. The group in (b) is built like the infinite dihedral group $\mathbb{Z} \rtimes C_2$ ([[grp.zoo.infinite-dihedral]]), with the roles of the finite and the infinite factor exchanged.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.split-extensions.12 form=explore marking=judged level=3 check=attacked -->
**Exercise 12.** For $n \ge 3$ let $Z$ be the centre of the dihedral group $D_n = \langle r, s \rangle$ of order $2n$.

(a) For $n = 3, 4, \dots, 12$, decide whether $Z$ has a complement in $D_n$.
(b) State a rule, and prove it.
(c) When a complement exists, describe $D_n$ as a direct product.

<details>
<summary>Solution</summary>

(a) The centre of $D_n$ is trivial for $n$ odd and $\lbrace e, r^{n/2} \rbrace$ for $n$ even ([[grp.zoo.dn]]). A trivial subgroup has the complement $D_n$. The table, for the even $n$:

| $n$ | 4 | 6 | 8 | 10 | 12 |
|---|---|---|---|---|---|
| complement of $Z$ | no | yes | no | yes | no |

and "yes" for every odd $n$.

(b) *Rule.* For odd $n$ always; for even $n$, exactly when $n \equiv 2 \pmod 4$, and then there are exactly two complements, $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$.

*Proof.* Let $n$ be even. A complement $K$ of $Z$ has order $2n/2 = n$, so index $2$. A subgroup of index $2$ is normal, and the quotient has order $2$, so for every $g \in D_n$ the coset $g^2 K = (gK)^2$ is the identity coset: $K$ contains every square, in particular $r^2$. So $K$ contains $R_2 = \langle r^2 \rangle$, of order $n/2$, hence of index $4$ in $D_n$, with cosets $R_2$, $r R_2$, $s R_2$, $rs R_2$. Being of order $n$, $K$ is $R_2$ together with exactly one other of these cosets, giving three candidates: $\langle r \rangle = R_2 \cup r R_2$, $R_2 \cup s R_2$ and $R_2 \cup rs R_2$. The last two are subgroups: products of two elements of $s R_2$ are $r^{2i} s\, r^{2j} s = r^{2i - 2j} \in R_2$, and similarly for $rs R_2$ and for mixed products. The rotations in each of the last two are exactly the even powers of $r$.

Now $r^{n/2} \in \langle r \rangle$ always, so $\langle r \rangle$ is never a complement. And $r^{n/2}$ is an even power of $r$ exactly when $n/2$ is even (the powers $r^k$, $0 \le k < n$, are distinct, and $n$ is even, so "even power" is well defined). So if $n \equiv 0 \pmod 4$ all three candidates contain $Z$, and there is no complement. If $n \equiv 2 \pmod 4$, then $Z$ meets $R_2 \cup s R_2$ and $R_2 \cup rs R_2$ only in $e$; each has order $n$, so by the product formula it is a complement. $\blacksquare$

(c) When $n \equiv 2 \pmod 4$, the complement $K = \langle r^2, s \rangle$ has index $2$, so it is normal, and by [[grp.extensions.retraction-gives-direct-product]] $D_n \cong Z \times K$. Here $r^2$ has order $n/2$ and $s r^2 s^{-1} = r^{-2}$, so $K \cong D_{n/2}$. So $D_n \cong C_2 \times D_{n/2}$ when $n/2$ is odd: $D_6 \cong C_2 \times S_3$, $D_{10} \cong C_2 \times D_5$. When $n$ is odd, $Z = \lbrace e \rbrace$ and its only complement is $D_n$ itself, which is normal, so the description is $D_n = \lbrace e \rbrace \times D_n$, with nothing gained.

*What else a reader might find.* A complement of a central subgroup is always normal, since it is normalised by itself and centralised by the central subgroup, which together give $G$; so a split central extension is direct ([[grp.extensions.split-central-is-direct]]). Comparing with Exercise 9: the centre of $D_n$ behaves like the subgroup of order $2$ in $C_n$, complemented exactly when $2$ and $n/2$ are coprime.

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** The same table-then-proof route is taken for the subgroups of $C_n$ in Exercise 9. Showing that a subgroup of index $2$ contains every square is the first step in finding the subgroups of index $2$ of [[grp.zoo.dn]] and of [[grp.zoo.s4]], and it is used for $S_4$ in Exercise 6 of this lesson.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.split-extensions.13 form=prove marking=judged level=4 check=attacked -->
**Exercise 13.** Let $G$ be a finite abelian group and $N$ a subgroup, and suppose that $G$ is isomorphic to $N \times (G/N)$, by some isomorphism about which nothing else is known. Prove that $N$ has a complement in $G$, so that $G = N \times K$ internally.

<details>
<summary>Solution</summary>

Write $Q = G/N$ and $\pi : G \to Q$ for the quotient map. For groups $A$ and $B$ with $B$ abelian, the set $\mathrm{Hom}(A, B)$ of homomorphisms is a group under pointwise multiplication, $(\alpha\beta)(a) = \alpha(a)\beta(a)$: the product of two homomorphisms is a homomorphism because $B$ is abelian. For finite $A$ and $B$ it is finite.

Consider $\Pi : \mathrm{Hom}(Q, G) \to \mathrm{Hom}(Q, Q)$, $\Pi(\alpha) = \pi \circ \alpha$. It is a homomorphism of groups, since $\pi(\alpha(x)\beta(x)) = \pi(\alpha(x))\, \pi(\beta(x))$. Its kernel is the set of $\alpha$ with $\alpha(Q) \le \ker \pi = N$, which is $\mathrm{Hom}(Q, N)$ viewed inside $\mathrm{Hom}(Q, G)$. So the image of $\Pi$ has $|\mathrm{Hom}(Q, G)| / |\mathrm{Hom}(Q, N)|$ elements.

An isomorphism $G \cong N \times Q$ gives a bijection $\mathrm{Hom}(Q, G) \to \mathrm{Hom}(Q, N \times Q)$, by composing with it. Homomorphisms into a direct product are pairs of homomorphisms into the factors ([[grp.products.product-universal-property]]), so

$$|\mathrm{Hom}(Q, G)| = |\mathrm{Hom}(Q, N)| \cdot |\mathrm{Hom}(Q, Q)| .$$

Hence the image of $\Pi$ has $|\mathrm{Hom}(Q, Q)|$ elements and is a subset of $\mathrm{Hom}(Q, Q)$, so it is all of it. In particular the identity of $Q$ is $\pi \circ s$ for some homomorphism $s : Q \to G$, which is a homomorphic section. By [[grp.extensions.split-iff-complement]], $K = s(Q)$ is a complement of $N$; it is normal because $G$ is abelian, and so $G = N \times K$ internally ([[grp.extensions.retraction-gives-direct-product]]). $\blacksquare$

*Where the hypotheses were used.* Finiteness, to divide and compare the numbers of homomorphisms. Commutativity of $G$, to make $\mathrm{Hom}(Q, G)$ a group so that $\Pi$ has fibres of equal size, and to make the complement normal. [[grp.extensions.false-abstract-product-means-split]] shows that finiteness cannot be dropped.

**Techniques.** [[tech.compare-sizes-to-force-equality]].

**Where else.** Counting homomorphisms to detect a structure is the method of [[grp.products.hom-counts-determine-group]] and of [[grp.products.cancellation]], whose infinite failure [[grp.products.false-cancellation-for-infinite-groups]] uses the same kind of group as the witness to [[grp.extensions.false-abstract-product-means-split]].

</details>

## Techniques in this lesson

**[[tech.split-with-a-section]]: build a homomorphism back from $Q$ whose composite with the quotient map is the identity.** This is the content of the definition of a split extension, and the lesson's theorems are its toolkit: [[grp.extensions.split-iff-complement]] turns a homomorphic section into a complement and a semidirect product, and [[grp.extensions.free-quotient-splits]] builds one by lifting a basis. Used in the pair (a lift of order $2$ in $D_4$) and in Exercise 1. Exercises 11 and 13 also end with a homomorphic section, but they tag the more specific moves that produce it. Where else: [[grp.products.split-iff-section]], [[grp.abelian.torsion-subgroup]], [[grp.solvable.schur-zassenhaus]].

**[[tech.rule-out-a-complement-by-element-orders]]: a complement would need elements of certain orders outside the kernel, and there are none.** Used in the pair ($Q_8$), in [[grp.extensions.false-every-extension-splits]], in Exercise 3 and in Exercise 6 ($SL_2(\mathbb{F}_3)$). Where else: [[grp.products.false-centre-has-complement]], [[grp.extensions.false-abelian-by-abelian-central-or-split]], [[grp.products.false-cyclic-by-cyclic-splits]].

**[[tech.recognise-a-product-from-inside]]: a normal subgroup and a subgroup meeting it in $e$ and filling the group give a semidirect product, direct when the second is normal too.** Used in the step from (b) to (c) of [[grp.extensions.split-iff-complement.proof-image-of-the-section]], in Proof A of [[grp.extensions.retraction-gives-direct-product]] and in [[grp.extensions.eg-s4-over-v4]]. Where else: [[grp.products.internal-semidirect-product]], [[grp.products.internal-direct-product]], [[grp.products.sn-as-semidirect]].

**[[tech.build-a-semidirect-product]]: choose $N$, $H$ and a homomorphism $H \to \mathrm{Aut}(N)$, and form $N \rtimes H$.** Used in Exercise 11(b), to build $C_3 \rtimes \mathbb{Z}$. Where else: [[grp.products.semidirect-product]], [[grp.products.dihedral-as-semidirect]], [[grp.products.order-p-cubed-as-semidirect]].

**[[tech.apply-dedekind-modular-law]]: intersect a factorisation $G = NK$ with a subgroup containing $N$.** Used in Exercise 5(a) and Exercise 8. Where else: [[grp.cosets.dedekind-law]], [[grp.products.complements-in-intermediate-and-quotient]].

**[[tech.extend-from-a-free-basis]]: a homomorphism out of a free group may send the basis anywhere.** Used in the proof of [[grp.extensions.free-quotient-splits]] and in Exercise 11(a). Where else: [[grp.free.universal-property]], [[grp.free.free-group-needs-rank-generators]].

**[[tech.test-against-infinite-groups]]: check a statement in $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{Q}/\mathbb{Z}$ or a free group.** Used in Exercise 4(c) and (d), and in the witnesses to [[grp.extensions.false-abstract-product-means-split]] and [[grp.extensions.false-free-abelian-quotient-splits]]. Where else: [[grp.products.false-cancellation-for-infinite-groups]], [[grp.zoo.q-and-q-mod-z]].

**[[tech.define-on-generators-and-check-relations]]: prescribe images of generators, then check every defining relation among them.** Used in Exercise 7, where the check fails, and in the reason why [[grp.extensions.false-free-abelian-quotient-splits]] is false. Where else: [[grp.free.universal-property]], [[grp.free.heisenberg-presentation]].

**[[tech.map-into-a-product-by-components]]: give a homomorphism into $A \times B$ by giving one into each factor.** Used in Proof B of [[grp.extensions.retraction-gives-direct-product]]. Where else: [[grp.products.crt]], [[grp.products.product-universal-property]].

**[[tech.trap-a-commutator-in-two-normal-subgroups]]: $aka^{-1}k^{-1}$ lies in both of two normal subgroups, so in their intersection.** Used in the step from (c) to (a) of Proof A of [[grp.extensions.retraction-gives-direct-product]]. Where else: [[grp.products.normal-trivial-intersection-commute]], [[grp.products.internal-direct-product]].

**[[tech.supplement-a-maximal-subgroup]]: a normal subgroup not inside a maximal subgroup $M$ fills the group with $M$.** Used in Exercise 10. Where else: [[grp.nilpotent.frattini-nilpotent]], [[grp.permutations.primitive-group]], [[grp.linear.iwasawa]].

**[[tech.compare-sizes-to-force-equality]]: between finite sets of equal size, an inclusion is an equality.** Used in Exercise 9 (the intersection $N \cap M$) and Exercise 13 (the image of $\Pi$ is all of $\mathrm{Hom}(Q, Q)$). Where else: [[grp.cosets.product-formula]], [[grp.products.coprime-normal-subgroups]].

**[[tech.tabulate-and-guess]]: compute a run of cases, tabulate, conjecture.** Used in Exercise 12. Where else: [[x.grp.actions.orbit-stabiliser.14]] (the order of $GL_n(\mathbb{F}_p)$), and the explore exercise on kernel and quotient $C_p$ planned for [[lesson.grp.extensions.extension-problem]].

Exercise 2 uses none of these techniques; its solution says so and says what it does instead.

## Connections

- **What the lesson uses.** The definition of an extension and of equivalence ([[grp.extensions.extension]], [[grp.extensions.equivalence-is-isomorphism]]); complements and the two semidirect-product theorems of the cluster on products ([[grp.products.complement]], [[grp.products.semidirect-product]], [[grp.products.internal-semidirect-product]]); the universal properties of the direct product and of a free group.
- **Same statements, other language.** [[grp.extensions.split-iff-complement]] is [[grp.products.split-iff-section]] for an extension, with the semidirect-product description added; [[grp.extensions.retraction-gives-direct-product]] is [[grp.products.retraction-gives-direct-factor]] with "isomorphic" sharpened to "equivalent"; [[grp.extensions.free-quotient-splits]] contains [[grp.products.infinite-cyclic-quotient-splits]].
- **What uses it.** For an abelian kernel, a section is homomorphic exactly when its factor set vanishes, so the extension splits exactly when its class is zero ([[grp.extensions.split-iff-class-zero]]); the complements of $A$ in $A \rtimes Q$ are counted through homomorphic sections, as derivations ([[grp.extensions.complements-and-h1]]); Schur–Zassenhaus ([[grp.extensions.schur-zassenhaus-abelian-kernel]]) and Burnside's normal complement theorem ([[grp.extensions.burnside-normal-complement]]) are existence theorems for complements. A split central extension is direct ([[grp.extensions.split-central-is-direct]]).
- **What it is easily confused with.** Splitting with being a direct product ([[grp.extensions.false-split-means-direct]]); an abstract isomorphism $G \cong N \times Q$ with an equivalence of extensions ([[grp.extensions.false-abstract-product-means-split]]); complements passing up to intermediate subgroups and down to quotients, which they do, with passing to smaller normal subgroups, which they do not ([[grp.extensions.false-complement-passes-down]], [[grp.products.complements-in-intermediate-and-quotient]]).

## Check record

Written on 5 December 2026 and attacked twice the same day. Round 1 read the whole lesson, so every unit is marked `attacked`; round 2 re-read the units changed after round 1 and the units they rest on. The changes made after round 2 were not attacked again (see the end of this section). No unit is disputed.

**Script.** `checks/split_extensions.py` builds every finite group used here as an explicit multiplication (cyclic groups, $V_4$, $S_3$, $D_n$, $Q_8$, $S_4$, products, $GL_2(\mathbb{F}_p)$ and $SL_2(\mathbb{F}_3)$ as matrices) and enumerates subgroups, complements and sections by brute force. It asserts every concrete claim of the units marked `script`: the pair (orders, the action by inversion, the complement $\langle s \rangle$, no complement in $Q_8$); the examples of $S_4$ over $V_4$ (four complements, the point stabilisers, conjugate, none normal) and of $S_3 \times C_2$ (four complements, one normal, conjugation by $(1\,2)$ moving four elements); the witnesses to the false statements that every extension splits, that split means direct and that complements pass down, together with the minimality claims, checked over every group of order below $4$, $6$ and $8$ respectively as listed by [[grp.classification.order-up-to-7]]; the multiplication rule and the commutator identity for the integer Heisenberg group, symbolically; and the answers to Exercises 1, 3, 5 (the witnesses in (c) and (d)) and 6 (order $24$, the unique involution, the action on four lines with kernel $\lbrace \pm I \rbrace$ and image $A_4$, that every element of $A_4$ is a square in $S_4$ with $(1\,3)(2\,4) = (1\,2\,3\,4)^2$, no complement, $\mathrm{Aut}(C_2)$ trivial, and seven involutions in $C_2 \times A_4$). For the false statement that complements pass down it also asserts that $M$ has no complement inside $N$.

It also checks, as instances only, which do not earn the mark: that $s \mapsto s(Q)$ is a bijection from homomorphic sections onto complements for every normal subgroup of $D_4$, $Q_8$, $C_4 \times C_2$ and $S_3$ and for $S_4$ over $V_4$; Exercise 4(a) for $n \le 5$ and 4(b) for $GL_2(\mathbb{F}_p)$, $p = 2, 3, 5$; Exercise 8 for every intermediate subgroup in three groups; Exercise 9 for $n \le 24$ by brute force; Exercise 10 for nine $p$-groups; Exercise 12 for $3 \le n \le 16$; and Exercise 13 for every subgroup of every product of at most three cyclic groups of order at most $16$. The theorems, the proofs, the infinite witnesses and the exercises with general statements are marked `attacked` only, without `script`.

### Attack, round 1 (5 December 2026)

The attacker read the whole lesson, recomputed every finite claim by brute force and re-derived every proof by hand, and found no error. It raised ten objections; all ten were checked and all ten are fixed.

| No. | Unit | Severity | Objection | Answer |
|---|---|---|---|---|
| 1 | `grp.extensions.retraction-gives-direct-product.proof-map-into-the-product` (comparison paragraph) | unclear | Said that "the first half of Proof A" survives with only a homomorphic section, but that half uses the kernel of a retraction, which a section does not give. | Fixed. The sentence now says that Proof A's route survives (find a complement, then quote the semidirect-product theorem), the complement being the image of the section by the step from (a) to (b) of the proof of split-iff-complement; and that Proof B has nothing to start from. |
| 2 | `grp.extensions.split-iff-complement` | gap | The statement named no particular φ, yet Proof A, the examples of $S_4$ over $V_4$ and of $S_3 \times C_2$, and the remark under the theorem cite it for the φ built from a complement. | Fixed. The "Moreover" paragraph now states that for a complement $K$, with $t = (\pi\vert_K)^{-1}$, the extension is equivalent to the standard extension of $\varphi(x)(n) = i^{-1}(t(x)\, i(n)\, t(x)^{-1})$ through $\theta(n, x) = i(n)\, t(x)$; the proof already constructs exactly this, and now says so at the end of its step from (b) to (c). The remark now refers to "the φ obtained in this way". |
| 3 | `x.grp.extensions.split-extensions.06` | gap | The argument that the order-12 subgroup of $S_4$ is $A_4$ showed only that it contains $e$ and the eight 3-cycles. | Fixed. Added that every double transposition is the square of a 4-cycle, e.g. $(1\,3)(2\,4) = (1\,2\,3\,4)^2$, so the subgroup contains all of $A_4$ and, by order, equals it. The script now asserts this. |
| 4 | Introduction | nit | "its two obvious maps". | Fixed: the maps are written out, $n \mapsto (n, e)$ and $(n, x) \mapsto x$. |
| 5 | `x.grp.extensions.split-extensions.12` | nit | Part (c) was answered only for $n \equiv 2 \pmod 4$, though a complement also exists for odd $n$. | Fixed: a sentence for odd $n$, where $Z$ is trivial and the description is $D_n = \lbrace e \rbrace \times D_n$. |
| 6 | `x.grp.extensions.split-extensions.12`, `x.grp.extensions.split-extensions.13` | unclear | "(Exercise 6)" read as an exercise of the zoo unit; "the witness above" in Exercise 13 pointed at nothing in that exercise. | Fixed: "Exercise 6 of this lesson", and "the witness to [[grp.extensions.false-abstract-product-means-split]]". |
| 7 | `x.grp.extensions.split-extensions.06` | nit | "The split extension" with no reason for uniqueness. | Fixed: $\mathrm{Aut}(C_2)$ is trivial, so the only action is trivial; the seven involutions are now listed. Both are asserted by the script. |
| 8 | `grp.extensions.false-complement-passes-down` | nit | The "where the argument fails" paragraph was hedged and did not connect the lack of a complement inside $N$ to the failure. | Fixed: by Exercise 8, a complement of $M$ in $G$ would give one of $M$ in $N$, and $M$ has none in $N \cong C_4$. The script now asserts the last fact for this $N$ and $M$. |
| 9 | `grp.extensions.free-quotient-splits.proof-lift-a-basis` | nit | That every homomorphic section arises from a choice of lifts used the uniqueness half of the universal property without saying so. | Fixed: the sentence now says that $s'$ agrees on $X$ with the $s$ built from $g_x = s'(x)$, so $s' = s$ by uniqueness. |
| 10 | Front matter `assumes` | nit | Six units cited in proofs, remarks or solutions were missing from `assumes`. | Fixed: added [[grp.extensions.equivalence-is-isomorphism]], [[grp.extensions.outer-action]], [[grp.classification.order-up-to-7]], [[grp.cosets.dedekind-law]], [[grp.foundations.subgroups-of-cyclic]] and [[grp.pgroups.maximal-subgroups]], each with the place it is used. |

### Attack, round 2 (5 December 2026)

**Units examined.** The introduction (both paragraphs); [[grp.extensions.split-iff-complement]] (statement, "Moreover" paragraph and remark) and [[grp.extensions.split-iff-complement.proof-image-of-the-section]]; [[grp.extensions.retraction-gives-direct-product]] and both its proofs, [[grp.extensions.retraction-gives-direct-product.proof-kernel-of-the-retraction]] and [[grp.extensions.retraction-gives-direct-product.proof-map-into-the-product]] with the comparison paragraph; [[grp.extensions.free-quotient-splits]] and [[grp.extensions.free-quotient-splits.proof-lift-a-basis]]; [[grp.extensions.eg-s4-over-v4]], [[grp.extensions.eg-s3-times-c2]] and [[grp.extensions.eg-standard-split]]; [[grp.extensions.false-complement-passes-down]] and Exercise 8, which it cites; Exercises 6, 12 and 13 in full; the front matter (`assumes`) and the round-1 table. These units were already marked `attacked` and stay so.

The attacker recomputed the finite claims of these units by brute force ($SL_2(\mathbb{F}_3)$ and its action on the four lines, the squares of $S_4$, conjugation by $(1\,2)$ on $S_3$, the complements of the centre of $D_n$ for $3 \le n \le 16$), re-derived every proof in scope by hand, and found no error. It judged round-1 objections 1 to 9 resolved and objection 10 partly resolved. It raised six objections; all six were checked and all six are fixed.

| No. | Unit | Severity | Objection | Answer |
|---|---|---|---|---|
| 1 | `grp.extensions.retraction-gives-direct-product.proof-map-into-the-product` | gap | Proof B proved only that (a), (b) and (c) are equivalent, not the "Moreover" bijection $r \mapsto \ker r$ nor that the extension then splits; neither proof wrote out the splitting. | Fixed. Proof B now ends with a paragraph showing that the complement it finds from the equivalence built from $r$ is $\ker r$, proving the bijection by Proof A's argument (said so), and deducing the splitting from [[grp.extensions.split-iff-complement]]; its Uses and Packaging lines say so. Proof A ([[grp.extensions.retraction-gives-direct-product.proof-kernel-of-the-retraction]]) now has a line deducing the splitting, and its Packaging line names the bijection. |
| 2 | `grp.extensions.retraction-gives-direct-product.proof-map-into-the-product` (comparison paragraph) | nit | "The semidirect-product theorem" was unlinked and could be read as [[grp.products.internal-semidirect-product]]; the fact that the image of a section is a complement was cited from a step of a proof, though it is now part of the statement. | Fixed. Both places now quote [[grp.extensions.split-iff-complement]], and the image of the section is a complement "by the last part of" it. A sentence now says that for the bijection and the splitting Proof B uses Proof A's argument. |
| 3 | `grp.extensions.eg-s3-times-c2` | unclear | "Split-iff-complement can say only 'for some φ'" read oddly once the theorem's last part names a φ for each complement. | Fixed. The sentence now says that item (c) can say only "for some φ", because the last part fixes φ once a complement is chosen while the extension alone does not. |
| 4 | `x.grp.extensions.split-extensions.06` | nit | That a subgroup of index $2$ contains every square was asserted without the reason, which the lesson gave only later, in Exercise 12. | Fixed. The reason is now given in place: the quotient has order $2$, so $g^2 H = (gH)^2 = H$. The conclusion (the squares of $S_4$ lie in $A_4$) was already asserted by the script. |
| 5 | Introduction | nit | The convention "identity $e$, and $1$ is the trivial group" was contradicted by $1$ in $Q_8$, $I$ in $SL_2(\mathbb{F}_3)$ and $0$ in additive groups. | Fixed. The convention now names the three exceptions ($0$ additively, $1$ in $Q_8$, $I$ in $SL_2(\mathbb{F}_3)$) and says that $1$ in an exact sequence is the trivial group. The introduction is not a unit. |
| 6 | Front matter `assumes` | nit | Units cited as warrants in solutions and examples were still missing from `assumes`. | Fixed. `assumes` now lists, each with the place it is used: [[grp.linear.order-of-gl]] (Exercise 6), [[grp.zoo.dn]] (Exercise 12), [[grp.zoo.d4]] and [[grp.zoo.q8]] (Exercise 3), [[grp.permutations.alternating-group]] and [[grp.linear.special-linear-group]] (Exercise 4), [[grp.products.dihedral-as-semidirect]] and [[grp.products.sn-as-semidirect]] (eg-standard-split), and also [[grp.products.complements-in-intermediate-and-quotient]], which the false statement on complements passing down cites as a warrant. Units cited only under "Where else" or as forward references are not prerequisites and are not listed. |

**Units changed after round 2, not attacked again.** [[grp.extensions.retraction-gives-direct-product.proof-map-into-the-product]] (new closing paragraph, Uses, Packaging and comparison paragraph), [[grp.extensions.retraction-gives-direct-product.proof-kernel-of-the-retraction]] (the line on splitting and the Packaging line), [[grp.extensions.eg-s3-times-c2]] (one sentence), [[x.grp.extensions.split-extensions.06]] (one reason added), and, outside the units, the introduction's convention on identities and the front matter's `assumes`. No new concrete claim was introduced, so the script is unchanged and the `script` marks stand.
