---
id: lesson.grp.products.complements-and-splitting
title: Complements, sections and split extensions
cluster: grp.products
state: draft
assumes:
  - id: grp.products.internal-semidirect-product
    reason: A complement is exactly the second factor of an internal semidirect product; the theorem on crossed homomorphisms is stated inside such a product, and the remark after it carries the result to every external product N x|_phi H.
  - id: grp.products.semidirect-unique-factorisation
    reason: The proofs on crossed homomorphisms and the solutions of Exercises 17 and 18 use that every element of NH is nh for exactly one pair; part 1 of the theorem on isomorphic complements quotes that a complement is a copy of G/N.
  - id: grp.products.semidirect-by-retraction
    reason: Proof B of the theorem on sections passes through the idempotent endomorphism s o pi and this criterion.
  - id: grp.products.semidirect-finite-criterion
    reason: The examples on S_n, S_4 and GL_2(F_3) and the solutions of Exercises 1, 2 and 15 recognise a complement by N cap H = 1 and |N||H| = |G|.
  - id: grp.products.semidirect-intermediate-subgroups
    reason: Parts 1 and 3 of the theorem on intermediate subgroups and quotients restate parts 1 and 2 of that theorem in the language of complements; its proof is cited for them.
  - id: grp.products.semidirect-product
    reason: The remark after the theorem on crossed homomorphisms, Exercise 9(b), Exercise 8(c) and Exercise 20 use external semidirect products and the notation C_n x|_t C_m.
  - id: grp.products.semidirect-direct-iff-trivial-action
    reason: The solution of Exercise 9(b) uses that the second factor of N x|_phi H is normal only for the trivial action.
  - id: grp.products.direct-factor
    reason: The theorem on retractions is about direct factors, and the false statements and exercises on direct factors use the definition.
  - id: grp.products.direct-factor-quotient
    reason: Both proofs of the theorem on retractions use that the projection onto one factor of an internal direct product is a homomorphism.
  - id: grp.products.factors-in-product
    reason: Proof B of the theorem on retractions uses that N x 1 and 1 x Q are normal subgroups of N x Q meeting trivially and generating it.
  - id: grp.cosets.normal-subgroup
    reason: Every statement is about a normal subgroup N; the proof of the theorem on isomorphic complements uses gNg^-1 = N.
  - id: grp.cosets.quotient-group
    reason: Sections are maps out of G/N, and the theorem on sections, the theorem on infinite cyclic quotients and part 3 of the theorem on intermediate subgroups work in G/N.
  - id: grp.cosets.dedekind-law
    reason: The proof of the theorem on intermediate subgroups and quotients and the solution of Exercise 5 intersect the factorisation G = NH with a subgroup.
  - id: grp.cosets.centre
    reason: The false statement on centres, Exercises 1, 2, 11 and 19 and the example of GL_2(F_3) use the centre.
  - id: grp.cosets.centraliser
    reason: Part 4 of the theorem on crossed homomorphisms and the solution of Exercise 12 use the centraliser C_N(H).
  - id: grp.homs.first-isomorphism
    reason: Part 4 of the theorem on crossed homomorphisms counts a class of complements as the index of a kernel.
  - id: grp.homs.quotient-universal-property
    reason: Proof B of the theorem on sections factors an endomorphism through G/N.
  - id: grp.homs.kernel-normal
    reason: Proof A of the theorem on retractions shows that the kernel of the retraction is normal, and the solution of Exercise 16 that the translations are normal, by exhibiting them as kernels.
  - id: grp.homs.homs-from-cyclic
    reason: Proof A of the theorem on infinite cyclic quotients defines a homomorphism out of an infinite cyclic group by the image of a generator, and the false statement on cyclic quotients and the solution of Exercise 6 use the condition for a finite cyclic group.
  - id: grp.permutations.alternating-group
    reason: The example on A_n in S_n, the pair and Exercises 3 and 7 use that A_n is the normal subgroup of even permutations, of index 2.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: The example on A_n in S_n and the solution of Exercise 7 sort complements into conjugacy classes by cycle type.
  - id: grp.actions.stabilisers-conjugate
    reason: The example on V_4 in S_4 uses that conjugation carries the stabiliser of a point to the stabiliser of its image.
  - id: grp.actions.orbit-stabiliser
    reason: The solution of Exercise 12 and the example of GL_2(F_3) count conjugate subgroups as an index.
  - id: grp.zoo.dn
    reason: The examples and exercises on dihedral groups use D_n = <r, s> of order 2n with r^n = s^2 = e and s r s^-1 = r^-1.
  - id: grp.zoo.q8
    reason: The false statement on centres and Exercises 1 and 3 use the subgroups of Q_8.
  - id: grp.zoo.a4
    reason: The solution of Exercise 1 uses that the normal subgroups of A_4 are 1, V_4 and A_4.
  - id: grp.products.semidirect-structure
    reason: The solution of Exercise 9(b) uses that the second factor of an external semidirect product is a complement of the first.
  - id: grp.classification.order-up-to-7
    reason: The example on V_4 in S_4 uses that a non-cyclic group of order 6 is a copy of S_3; the minimality claims of the false statement on smaller normal subgroups and of Exercise 8(b) check every group of order at most 7; the solution of Exercise 9(a) takes S_3 from it as the only non-abelian group of order below 8.
  - id: grp.classification.order-8
    reason: The solution of Exercise 9(a) lists the non-abelian groups of order 8.
  - id: grp.classification.order-2p
    reason: The solution of Exercise 9(a) uses that the non-abelian group of order 10 is D_5.
  - id: grp.pgroups.order-p-squared
    reason: The solution of Exercise 9(b) uses that a group of order p^2 is abelian.
  - id: grp.homs.correspondence
    reason: The solution of Exercise 5 lists the subgroups of S_4 containing V_4 through the subgroups of S_4/V_4.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The solution of Exercise 10(b) uses that a cyclic group has one subgroup of each order dividing its order.
  - id: grp.foundations.order-of-power
    reason: The solution of Exercise 15 computes the order of a power of an element.
  - id: grp.pgroups.elementary-abelian
    reason: The solutions of Exercises 13 and 14 treat an elementary abelian p-group as a vector space over F_p.
  - id: grp.abelian.primary-decomposition
    reason: The solution of Exercise 14 splits a finite abelian group into its primary parts.
  - id: grp.products.crt-congruences
    reason: The solution of Exercise 14 shows that each primary component of an element is a power of it.
  - id: grp.zoo.infinite-dihedral
    reason: The example on the infinite dihedral group takes the group, as maps of Z, from there.
  - id: grp.actions.cauchy
    reason: The false statement on centres and the solution of Exercise 15 use that a group of order divisible by a prime p has an element of order p, and the solution of Exercise 2(b) that a group of order 6 has elements of orders 2 and 3.
  - id: grp.cosets.lagrange
    reason: The solution of Exercise 15 uses that the order of an element of N divides |N|.
techniques: [tech.split-with-a-section, tech.choose-a-section-and-measure-its-failure, tech.recognise-a-product-from-inside, tech.apply-dedekind-modular-law, tech.show-normal-as-a-kernel, tech.rule-out-a-complement-by-element-orders, tech.map-into-a-product-by-components, tech.extend-from-a-free-basis, tech.pin-down-a-map-by-generator-images, tech.act-by-conjugation-on-subgroups, tech.do-linear-algebra-over-fp, tech.argue-one-prime-at-a-time, tech.search-the-small-groups-first, tech.tabulate-and-guess, tech.drop-a-hypothesis]
connections:
  - from: grp.products.complement
    rel: specialises
    to: grp.extensions.extension
    reason: G is an extension of G/N by N, and it is split exactly when the quotient map has a homomorphic section, which by the theorem on sections is when N has a complement.
  - from: grp.products.split-iff-section
    rel: equivalent-to
    to: grp.products.semidirect-by-retraction
    reason: A homomorphic section s gives the idempotent endomorphism s o pi with kernel N and image s(G/N), and an idempotent endomorphism with kernel N factors as s o pi; Proof B of the theorem on sections is this translation.
  - from: grp.products.complements-are-isomorphic
    rel: uses
    to: grp.products.semidirect-unique-factorisation
    reason: Part 1, that a complement is a copy of G/N, is quoted from that theorem.
  - from: grp.products.complements-and-crossed-homomorphisms
    rel: equivalent-to
    to: grp.extensions.complements-and-h1
    reason: It is the same statement; the extensions cluster calls the crossed homomorphisms derivations and the quotient Z^1/B^1 the first cohomology group.
  - from: grp.products.complements-and-crossed-homomorphisms
    rel: same-idea-as
    to: grp.extensions.factor-set
    reason: Both measure how far a chosen section is from being a homomorphism; crossed homomorphisms record the change between two homomorphic sections, factor sets the failure of one section.
  - from: grp.solvable.schur-zassenhaus
    rel: generalises
    to: grp.products.complement
    reason: It supplies a complement, unique up to conjugacy, whenever the order and the index of the normal subgroup are coprime; Exercise 15 is the case of a cyclic quotient.
  - from: grp.products.retraction-gives-direct-factor
    rel: equivalent-to
    to: grp.extensions.retraction-gives-direct-product
    reason: The same theorem in the language of extensions, where the retraction is a homomorphism G -> N restricting to the identity.
  - from: grp.products.retraction-gives-direct-factor
    rel: contrasts-with
    to: grp.products.semidirect-by-retraction
    reason: A retraction onto the normal subgroup gives a direct product; an idempotent endomorphism with image the complement, that is a retraction onto the complement, gives only a semidirect product.
  - from: grp.products.infinite-cyclic-quotient-splits
    rel: specialises
    to: grp.extensions.free-quotient-splits
    reason: The infinite cyclic group is the free group of rank 1, and both proofs define a section on a free basis with no relation to check.
  - from: grp.products.complements-in-intermediate-and-quotient
    rel: uses
    to: grp.products.semidirect-intermediate-subgroups
    reason: Parts 1 and 3 are that theorem read with H as a complement, and the proof cites it for them; part 2 is not in that theorem and is proved here.
checks:
  scripts: [checks/complements_and_splitting.py]
  attack: {date: 2026-12-05, objections: 15, open: 0, note: "one round so far: round 1 read the whole lesson; second round pending"}
---

# Complements, sections and split extensions

Throughout, $G$ is a group with identity $e$ and $N \trianglelefteq G$ is a normal subgroup. The map $\pi : G \to G/N$, $\pi(g) = gN$, is the quotient map ([[grp.cosets.quotient-group]]); left and right cosets of $N$ agree, $gN = Ng$. For subsets $A, B$ of $G$, $AB = \lbrace ab : a \in A,\ b \in B \rbrace$. The dihedral group $D_n$ has order $2n$ and is generated by $r$ and $s$ with $r^n = s^2 = e$ and $s r s^{-1} = r^{-1}$ ([[grp.zoo.dn]]). Permutations compose right to left.

## Two cases first

<!-- unit: kind=pair id=grp.products.pair-c4-and-s3-over-c2 check=attacked,script -->
**Two quotients of order $2$: can the quotient be found again inside the group?**

*Case 1: the cyclic group of order $4$.* Let $C_4 = \lbrace e, a, a^2, a^3 \rbrace$ with $a$ of order $4$, and let $N = \lbrace e, a^2 \rbrace$. The quotient $C_4 / N$ has two elements, the cosets $N$ and $aN = \lbrace a, a^3 \rbrace$. Try to choose one element from each coset so that the two chosen elements form a subgroup. A subgroup contains $e$, so the choice from $N$ must be $e$. From $aN$ we may choose $a$ or $a^3$. But $\lbrace e, a \rbrace$ is not a subgroup, since $a \cdot a = a^2$ is not in it, and $\lbrace e, a^3 \rbrace$ is not one either, since $a^3 a^3 = a^2$. There is no way to do it. The reason is that both elements of $aN$ have order $4$, while a subgroup with two elements is $\lbrace e, x \rbrace$ with $x$ of order $2$, and the only element of order $2$ in $C_4$ is $a^2$, which lies in $N$.

*Case 2: the symmetric group on three letters.* Let $N = A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, the even permutations, of index $2$ in $S_3$ ([[grp.permutations.alternating-group]]). The other coset is the set of the three transpositions $(1\,2)$, $(1\,3)$, $(2\,3)$. Again the choice from $N$ must be $e$. Now each choice of a transposition $\tau$ works: $\lbrace e, \tau \rbrace$ is a subgroup because $\tau^2 = e$. So there are exactly three ways, and they give the three subgroups $\langle (1\,2) \rangle$, $\langle (1\,3) \rangle$, $\langle (2\,3) \rangle$. Each meets $A_3$ only in $e$, and $A_3$ times it is all of $S_3$.

**Prompt.** In each case a successful choice is a rule $s$ that sends each coset of $N$ to one of its own elements. When the choice succeeds, what kind of map is $s : G/N \to G$? What does the chosen subgroup have in common with $N$, and what do the two generate? What property of the elements of the non-identity coset decided the matter?

<details>
<summary>What the two cases share</summary>

A successful choice is a subgroup $H$ that contains exactly one element of each coset of $N$. Containing at least one element of each coset says $NH = G$; containing at most one says $N \cap H = \lbrace e \rbrace$. Such an $H$ is a *complement* of $N$ ([[grp.products.complement]]).

The rule $s$ then satisfies $\pi(s(x)) = x$ for each coset $x$, and it is a homomorphism: in $S_3$ with the choice $\tau$, $s(N) = e$ and $s(\tau A_3) = \tau$, and $s(\tau A_3)\, s(\tau A_3) = \tau^2 = e = s(\tau A_3 \cdot \tau A_3)$. Conversely a homomorphism $s$ with $\pi \circ s$ the identity has a subgroup as its image, which meets each coset once. So complements and homomorphic sections are the same thing seen two ways ([[grp.products.split-iff-section]]).

For a quotient of order $2$ the whole question is whether the non-identity coset contains an element of order $2$. In $S_3$ it does, in three ways; in $C_4$ it does not, although $C_4$ does contain a subgroup isomorphic to $C_4/N$, namely $N$ itself. A subgroup isomorphic to the quotient is not enough: it must also miss $N$. The three complements in $S_3$ are conjugate to one another; whether complements are always conjugate is the subject of [[grp.products.complements-are-isomorphic]] and [[grp.products.false-complements-conjugate]].

</details>

## Statements

<!-- unit: kind=definition id=grp.products.complement check=attacked -->
**Definition (complement; split; section; retraction).** Let $N \trianglelefteq G$.

1. A *complement* of $N$ in $G$ is a subgroup $H \le G$ with $NH = G$ and $N \cap H = \lbrace e \rbrace$. If $N$ has a complement, $N$ is *complemented*, and $G$ *splits over $N$*: the extension of $G/N$ by $N$ is *split*. Then $G = N \rtimes H$ is an internal semidirect product ([[grp.products.internal-semidirect-product]]).
2. A *section* of $\pi$ is a map $s : G/N \to G$ with $\pi \circ s = \mathrm{id}_{G/N}$, that is, $s(x) \in x$ for every coset $x$. It is a *homomorphic section* if $s$ is a homomorphism.
3. For a subgroup $N \le G$, normal or not, a *retraction* of $G$ onto $N$ is a homomorphism $r : G \to N$ with $r(n) = n$ for every $n \in N$.

*A complement is a transversal that is a subgroup.* A subgroup $H$ is a complement of $N$ exactly when it contains exactly one element of each coset of $N$. Indeed, $g \in NH$ holds exactly when $g = nh$ for some $n \in N$, $h \in H$, that is, when $h = n^{-1} g \in Ng$ for some $h \in H$; so $NH = G$ says that every coset meets $H$. And two different elements $h \ne h'$ of $H$ lie in one coset exactly when $h' h^{-1} \in N$, which gives an element $h' h^{-1} \ne e$ of $N \cap H$; conversely a non-identity $m \in N \cap H$ puts $e$ and $m$ in the coset $N$. So $N \cap H = \lbrace e \rbrace$ says that no coset meets $H$ twice.

<!-- unit: kind=definition id=grp.products.crossed-homomorphism check=attacked -->
**Definition (crossed homomorphism).** Let $H$ and $N$ be groups and $\varphi : H \to \operatorname{Aut}(N)$ a homomorphism, $h \mapsto \varphi_h$. A *crossed homomorphism* from $H$ to $N$ is a map $d : H \to N$ with

$$d(hk) = d(h)\, \varphi_h\bigl(d(k)\bigr) \qquad \text{for all } h, k \in H .$$

Write $Z^1(H, N)$ for the set of them (not to be confused with a centre). Every crossed homomorphism has $d(e) = e$, since $d(e) = d(e \cdot e) = d(e)\, \varphi_e(d(e)) = d(e)^2$. For $n \in N$ the map

$$\delta_n : H \to N, \qquad \delta_n(h) = n\, \varphi_h(n)^{-1}$$

is a crossed homomorphism, because $\delta_n(h)\, \varphi_h(\delta_n(k)) = n\, \varphi_h(n)^{-1}\, \varphi_h(n)\, \varphi_h(\varphi_k(n))^{-1} = n\, \varphi_{hk}(n)^{-1} = \delta_n(hk)$, using that $\varphi_h$ is a homomorphism and $\varphi_h \circ \varphi_k = \varphi_{hk}$. These are the *principal* crossed homomorphisms; write $B^1(H, N)$ for the set of them. When the action is trivial, a crossed homomorphism is a homomorphism and every principal one is trivial. Crossed homomorphisms are also called derivations or $1$-cocycles ([[grp.extensions.derivation]]).

In this lesson the action is always conjugation inside a group $G$ containing $N$ as a normal subgroup and $H$ as a subgroup: $\varphi_h(n) = h n h^{-1}$. Then $\delta_n(h) = n h n^{-1} h^{-1}$.

<!-- unit: kind=theorem id=grp.products.split-iff-section check=attacked -->
**Theorem (complements are images of homomorphic sections).** Let $N \trianglelefteq G$.

1. If $H$ is a complement of $N$, the restriction $\pi|_H : H \to G/N$ is an isomorphism, and its inverse $s_H : G/N \to G$ is a homomorphic section with image $H$.
2. If $s$ is a homomorphic section of $\pi$, then $s$ is injective and $s(G/N)$ is a complement of $N$.
3. The maps $H \mapsto s_H$ and $s \mapsto s(G/N)$ are inverse bijections between the complements of $N$ and the homomorphic sections of $\pi$.

So $G$ splits over $N$ exactly when $\pi$ has a homomorphic section.

<!-- unit: kind=theorem id=grp.products.complements-are-isomorphic check=attacked -->
**Theorem (complements: isomorphic, and conjugate only through $N$).** Let $H$ be a complement of $N$ in $G$.

1. $H \cong G/N$. So any two complements of $N$ are isomorphic.
2. For every $g \in G$, the conjugate $gHg^{-1}$ is a complement of $N$.
3. If $g = nh$ with $n \in N$ and $h \in H$, then $gHg^{-1} = nHn^{-1}$. Hence the conjugates of $H$ in $G$ are exactly the subgroups $nHn^{-1}$ with $n \in N$, and two complements of $N$ are conjugate in $G$ if and only if they are conjugate by an element of $N$.

<!-- unit: kind=theorem id=grp.products.complements-and-crossed-homomorphisms check=attacked -->
**Theorem (all complements from one).** Let $N \trianglelefteq G$ with a complement $H$, and let $H$ act on $N$ by conjugation, $\varphi_h(n) = hnh^{-1}$. For a map $d : H \to N$ put

$$H_d = \lbrace d(h)\, h : h \in H \rbrace .$$

1. $H_d$ is a subgroup of $G$ if and only if $d$ is a crossed homomorphism, and then $H_d$ is a complement of $N$.
2. Every complement $K$ of $N$ is $H_d$ for exactly one crossed homomorphism $d$: $d(h)$ is the element of $N$ with $d(h)\, h \in K$. So $d \mapsto H_d$ is a bijection from $Z^1(H, N)$ to the set of complements of $N$, and it sends the trivial map to $H$.
3. For $n \in N$ and $d \in Z^1(H, N)$, $\; n H_d n^{-1} = H_{d'}$ with $d'(h) = n\, d(h)\, \varphi_h(n)^{-1}$. In particular $nHn^{-1} = H_{\delta_n}$.
4. Suppose $N$ is abelian. Then $Z^1(H, N)$ is an abelian group under $(d d')(h) = d(h)\, d'(h)$; the map $n \mapsto \delta_n$ is a homomorphism $N \to Z^1(H, N)$ with image $B^1(H, N)$ and kernel the centraliser $C_N(H) = \lbrace n \in N : nh = hn \text{ for all } h \in H \rbrace$; and $H_d$, $H_{d'}$ are conjugate in $G$ if and only if $d' d^{-1} \in B^1(H, N)$. So the conjugacy classes of complements of $N$ correspond one to one to the elements of $Z^1(H, N) / B^1(H, N)$, and each class has $[N : C_N(H)]$ members.

By [[grp.products.internal-semidirect-product]] the same holds in an external product $N \rtimes_\varphi H$ for any action $\varphi$: the complements of $\widehat{N}$ are the sets $\lbrace (d(h), h) : h \in H \rbrace$ with $d \in Z^1(H, N)$.

<!-- unit: kind=theorem id=grp.products.retraction-gives-direct-factor check=attacked -->
**Theorem (retractions and direct factors).** Let $N \trianglelefteq G$. The following are equivalent.

- (a) $N$ is a direct factor of $G$ ([[grp.products.direct-factor]]).
- (b) There is a retraction $r : G \to N$.
- (c) $N$ has a complement that is normal in $G$.

More precisely, $r \mapsto \ker r$ is a bijection from the retractions of $G$ onto $N$ to the normal complements of $N$; its inverse sends $K$ to the map $nk \mapsto n$ ($n \in N$, $k \in K$).

The hypothesis $N \trianglelefteq G$ is used: without it a retraction exists for some subgroups that are not direct factors ([[grp.products.false-retraction-without-normality]]).

<!-- unit: kind=theorem id=grp.products.infinite-cyclic-quotient-splits check=attacked -->
**Theorem (an infinite cyclic quotient splits).** Let $N \trianglelefteq G$ with $G/N$ infinite cyclic, and let $x \in G$ be such that $xN$ generates $G/N$. Then $\langle x \rangle$ is a complement of $N$, it is infinite cyclic, and $G = N \rtimes \langle x \rangle$. Every complement of $N$ is of this form: it is $\langle y \rangle$ for some $y$ with $yN$ a generator of $G/N$.

<!-- unit: kind=theorem id=grp.products.complements-in-intermediate-and-quotient check=attacked -->
**Theorem (complements in subgroups and quotients).** Let $H$ be a complement of $N$ in $G$.

1. If $N \le K \le G$, then $K \cap H$ is a complement of $N$ in $K$.
2. If $H \le L \le G$, then $L \cap N \trianglelefteq L$ and $H$ is a complement of $L \cap N$ in $L$.
3. If $M \trianglelefteq G$ and $M \le N$, then $N/M \trianglelefteq G/M$ and $HM/M$ is a complement of $N/M$ in $G/M$.

So being complemented passes from $N$ to $N$ inside a larger subgroup and to $N/M$ in a quotient. It does not pass to normal subgroups of $G$ contained in $N$ ([[grp.products.false-complement-passes-to-smaller-normal]]).

## Proofs

<!-- unit: kind=proof id=grp.products.split-iff-section.proof-invert-the-restricted-projection of=grp.products.split-iff-section check=attacked -->
**Proof A of the theorem on sections: invert the projection on the complement.**

*Idea.* A complement meets each coset once, so $\pi$ restricted to it is a bijection onto $G/N$; its inverse is the section. Conversely the image of a homomorphic section meets each coset once.

*Part 1.* The restriction $\pi|_H$ is a homomorphism, being the restriction of one. It is surjective and injective because $H$ contains exactly one element of each coset of $N$ (the remark after [[grp.products.complement]]): every coset $x$ is $\pi(h)$ for one and only one $h \in H$. So $\pi|_H$ is an isomorphism $H \to G/N$, and its inverse $s_H$ is an isomorphism $G/N \to H$, hence a homomorphism $G/N \to G$ with image $H$. For a coset $x$, $s_H(x)$ is the element $h \in H$ with $\pi(h) = x$, so $\pi(s_H(x)) = x$.

*Part 2.* Let $s$ be a homomorphic section. If $s(x) = s(y)$ then $x = \pi(s(x)) = \pi(s(y)) = y$, so $s$ is injective. Its image $H = s(G/N)$ is a subgroup, being the image of a homomorphism. Each coset $x$ contains the element $s(x)$ of $H$. If $h \in H$ lies in the coset $x$, write $h = s(y)$; then $x = \pi(h) = \pi(s(y)) = y$, so $h = s(x)$. So $H$ contains exactly one element of each coset, and is a complement.

*Part 3.* Starting from a complement $H$, the image of $s_H$ is $H$ (part 1). Starting from a homomorphic section $s$ with image $H$, the map $s_H$ is the inverse of $\pi|_H$, and $s$ is a map into $H$ with $\pi|_H \circ s = \mathrm{id}$; so $s = s_H$. The two maps are therefore inverse to each other. $\blacksquare$

*Uses.* [[grp.products.complement]], [[grp.cosets.quotient-group]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.split-iff-section.proof-through-idempotent-endomorphisms of=grp.products.split-iff-section check=attacked -->
**Proof B of parts 1 and 2: through an idempotent endomorphism.**

*Idea.* Composing a homomorphic section with $\pi$ gives an endomorphism $r = s \circ \pi$ of $G$ with $r \circ r = r$, kernel $N$ and image $s(G/N)$; the retraction criterion of the previous lesson turns such an endomorphism into a semidirect decomposition, and back.

*From a section.* Let $s$ be a homomorphic section and $r = s \circ \pi : G \to G$, a homomorphism. Then $r \circ r = s \circ (\pi \circ s) \circ \pi = s \circ \pi = r$. The kernel of $r$ contains $N = \ker \pi$; and if $r(g) = e$ then $\pi(g) = \pi(s(\pi(g))) = \pi(r(g)) = \pi(e) = N$, so $g \in N$. Thus $\ker r = N$. Since $\pi$ is surjective, $r(G) = s(G/N)$. By [[grp.products.semidirect-by-retraction]], $G = N \rtimes s(G/N)$, that is, $s(G/N)$ is a complement of $N$.

*From a complement.* Let $H$ be a complement. By [[grp.products.semidirect-by-retraction]] there is an endomorphism $r$ of $G$ with $r \circ r = r$, kernel $N$ and image $H$, namely $r(nh) = h$. Since $N \le \ker r$, the universal property of the quotient ([[grp.homs.quotient-universal-property]]) gives a homomorphism $s : G/N \to G$ with $r = s \circ \pi$, and its image is $r(G) = H$. For $g = nh$ we have $\pi(r(g)) = hN = nhN = \pi(g)$, the middle equality because $n \in N$ and $hN = Nh$. So $\pi \circ s \circ \pi = \pi \circ r = \pi$, and since $\pi$ is surjective, $\pi \circ s = \mathrm{id}_{G/N}$. So $s$ is a homomorphic section with image $H$. $\blacksquare$

*Uses.* [[grp.products.semidirect-by-retraction]], [[grp.homs.quotient-universal-property]].
*Packaging.* Direct, by translation into an equivalent criterion.

**Comparing the two proofs.** Proof A works with the cosets directly and needs nothing beyond the definition of a complement. Proof B does no work with cosets at all: it moves the question to idempotent endomorphisms, where the previous lesson has already done the work. The two ideas are different: Proof A inverts a bijection, Proof B factors an endomorphism through a quotient. Proof B shows something Proof A hides, that sections, complements and idempotent endomorphisms with kernel $N$ are three descriptions of one thing. Proof A is the one that generalises to sections that are not homomorphisms: every section, homomorphic or not, has as its image a set meeting each coset once, which is where [[tech.choose-a-section-and-measure-its-failure]] starts.

<!-- unit: kind=proof id=grp.products.complements-are-isomorphic.proof-conjugate-by-the-n-part of=grp.products.complements-are-isomorphic check=attacked -->
**Proof of the theorem on isomorphic complements: conjugate by the $N$-part.**

*Idea.* Write $g = nh$ with $h$ in the complement $H$. Conjugating $H$ by $h$ does nothing, so conjugating by $g$ is conjugating by $n$.

*Part 1.* By [[grp.products.split-iff-section]], part 1, $\pi|_H$ is an isomorphism $H \to G/N$; this is also part 3 of [[grp.products.semidirect-unique-factorisation]]. Two complements, each isomorphic to $G/N$, are isomorphic to each other.

*Part 2.* Conjugation by $g$ is an automorphism of $G$, so $gHg^{-1}$ is a subgroup. Since $N$ is normal, $gNg^{-1} = N$ ([[grp.cosets.normal-subgroup]]). Conjugation by $g$ is a bijection of $G$, so it carries intersections to intersections and products of subsets to products: $N \cap gHg^{-1} = gNg^{-1} \cap gHg^{-1} = g(N \cap H)g^{-1} = \lbrace e \rbrace$, and $N \cdot gHg^{-1} = gNg^{-1} \cdot gHg^{-1} = g(NH)g^{-1} = gGg^{-1} = G$. So $gHg^{-1}$ is a complement.

*Part 3.* If $g = nh$ with $n \in N$, $h \in H$, then $gHg^{-1} = n(hHh^{-1})n^{-1} = nHn^{-1}$, because $hHh^{-1} = H$ for $h \in H$. Every $g \in G$ can be written so, since $NH = G$. Hence the set of conjugates $gHg^{-1}$, $g \in G$, equals the set of conjugates $nHn^{-1}$, $n \in N$. Finally, if $K$ is a complement and $K = gHg^{-1}$ for some $g \in G$, then $K = nHn^{-1}$ for some $n \in N$; conversely each $nHn^{-1}$ is a conjugate of $H$ in $G$. $\blacksquare$

*Uses.* [[grp.products.split-iff-section]] or [[grp.products.semidirect-unique-factorisation]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct.

No proof by a different idea is offered. Letting $G$ act on its complements by conjugation and noting that $H$ lies in the stabiliser of $H$ gives the same factorisation $g = nh$ in other words.

<!-- unit: kind=proof id=grp.products.complements-and-crossed-homomorphisms.proof-one-point-in-each-coset of=grp.products.complements-and-crossed-homomorphisms check=attacked -->
**Proof A of the theorem on crossed homomorphisms: one point in each coset.**

*Idea.* The cosets of $N$ are the sets $Nh$ with $h \in H$, one for each $h$. A complement picks one point $d(h)h$ from each; multiplying two such points and moving $h$ past $d(k)$ gives the crossed rule.

Throughout we use unique factorisation ([[grp.products.semidirect-unique-factorisation]]): every element of $G$ is $mh$ with $m \in N$, $h \in H$, for exactly one pair. In particular the coset $Nh$ contains $d(l)\, l$ only for $l = h$.

*Part 1.* Let $d : H \to N$ be a map. For $h, k \in H$,

$$\bigl(d(h)\, h\bigr)\bigl(d(k)\, k\bigr) = d(h)\, \bigl(h\, d(k)\, h^{-1}\bigr)\, hk = d(h)\, \varphi_h\bigl(d(k)\bigr) \cdot hk ,$$

with $d(h)\varphi_h(d(k)) \in N$ and $hk \in H$. This element lies in $H_d$ exactly when it equals $d(l)\, l$ for some $l \in H$, and by unique factorisation exactly when $l = hk$ and $d(hk) = d(h)\, \varphi_h(d(k))$. So $H_d$ is closed under multiplication if and only if $d$ is a crossed homomorphism.

If $d$ is a crossed homomorphism, $d(e) = e$ (the definition [[grp.products.crossed-homomorphism]]), so $e = d(e)\, e \in H_d$; and the inverse of $d(h)h$ is $h^{-1} d(h)^{-1} = \varphi_{h^{-1}}(d(h)^{-1})\, h^{-1}$, which equals $d(h^{-1})\, h^{-1}$ because $e = d(h^{-1} h) = d(h^{-1})\, \varphi_{h^{-1}}(d(h))$. So $H_d$ is a subgroup. Conversely, if $H_d$ is a subgroup it is closed under multiplication, so $d$ is crossed. Each coset $Nh$ contains exactly one element of $H_d$, namely $d(h)h$, by unique factorisation; so a subgroup $H_d$ is a complement (the remark after [[grp.products.complement]]).

*Part 2.* Let $K$ be a complement. It contains exactly one element of each coset $Nh$, and that element is $m h$ for a unique $m \in N$; call it $d(h)$. Then $K = H_d$, and $d$ is crossed by part 1. If also $K = H_{d'}$, then $d(h)h$ and $d'(h)h$ are both the element of $K$ in $Nh$, so $d = d'$. The trivial map gives $H_d = H$.

*Part 3.* For $n \in N$ and $h \in H$,

$$n\, d(h)\, h\, n^{-1} = n\, d(h)\, \bigl(h n^{-1} h^{-1}\bigr)\, h = \bigl(n\, d(h)\, \varphi_h(n)^{-1}\bigr)\, h = d'(h)\, h ,$$

so $n H_d n^{-1} = H_{d'}$. This set is a subgroup, being a conjugate of one, so $d'$ is crossed by part 1. With $d$ trivial, $d' = \delta_n$.

*Part 4.* Let $N$ be abelian. If $d, d'$ are crossed then

$$(dd')(hk) = d(h)\, \varphi_h(d(k))\, d'(h)\, \varphi_h(d'(k)) = (dd')(h)\, \varphi_h\bigl((dd')(k)\bigr),$$

rearranging in the abelian group $N$ and using that $\varphi_h$ is a homomorphism. The trivial map is crossed, and the pointwise inverse $h \mapsto d(h)^{-1}$ is crossed by the same rearrangement. So $Z^1(H, N)$ is a group, abelian because $N$ is. The map $n \mapsto \delta_n$ is a homomorphism: $\delta_{nm}(h) = nm\, \varphi_h(nm)^{-1} = n \varphi_h(n)^{-1} \cdot m \varphi_h(m)^{-1} = \delta_n(h)\, \delta_m(h)$, again because $N$ is abelian. Its image is $B^1(H, N)$ by definition, which is therefore a subgroup. Its kernel is the set of $n$ with $\varphi_h(n) = n$, that is $hnh^{-1} = n$, for all $h$: the centraliser $C_N(H)$.

By [[grp.products.complements-are-isomorphic]], part 3, $H_d$ and $H_{d'}$ are conjugate in $G$ exactly when $H_{d'} = n H_d n^{-1}$ for some $n \in N$. By part 3 of this theorem and the uniqueness in part 2, that happens exactly when $d'(h) = n\, d(h)\, \varphi_h(n)^{-1} = \delta_n(h)\, d(h)$ for all $h$ (using again that $N$ is abelian), that is, when $d' d^{-1} = \delta_n \in B^1(H, N)$. So the conjugacy class of $H_d$ is $\lbrace H_{d''} : d'' \in d\, B^1(H, N) \rbrace$, and classes correspond to cosets of $B^1(H, N)$. Since $d \mapsto H_d$ is injective, the class of $H_d$ has $|B^1(H, N)|$ members, and $|B^1(H, N)| = [N : C_N(H)]$ by the first isomorphism theorem ([[grp.homs.first-isomorphism]]) applied to $n \mapsto \delta_n$. $\blacksquare$

*Uses.* [[grp.products.semidirect-unique-factorisation]], [[grp.products.complement]], [[grp.products.crossed-homomorphism]], [[grp.products.complements-are-isomorphic]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct, part by part.

<!-- unit: kind=proof id=grp.products.complements-and-crossed-homomorphisms.proof-measure-the-section of=grp.products.complements-and-crossed-homomorphisms check=attacked -->
**Proof B of parts 1 and 2: compare every section with the one given by $H$.**

*Idea.* Identify $G/N$ with $H$. Every section is then $h \mapsto d(h)h$ for a map $d : H \to N$, and the failure of this section to be a homomorphism, measured by $\sigma(h)\sigma(k)\sigma(hk)^{-1}$, is exactly the failure of $d$ to be crossed.

The map $\iota : H \to G/N$, $h \mapsto hN$, is an isomorphism ([[grp.products.split-iff-section]], part 1). By the same theorem, the complements of $N$ are the images of the homomorphic sections $s$ of $\pi$, and $s \mapsto s \circ \iota$ is a bijection from sections of $\pi$ to maps $\sigma : H \to G$ with $\sigma(h) \in hN = Nh$ for every $h$; $s$ is a homomorphism exactly when $\sigma$ is, and they have the same image. Every such $\sigma$ is $\sigma(h) = d(h)h$ for exactly one map $d : H \to N$, namely $d(h) = \sigma(h)h^{-1}$, and the image of $\sigma$ is $H_d$.

Measure the failure of $\sigma$ to be a homomorphism by $f(h, k) = \sigma(h)\sigma(k)\sigma(hk)^{-1}$:

$$f(h, k) = d(h)\, h\, d(k)\, k\, (hk)^{-1} d(hk)^{-1} = d(h)\, \varphi_h\bigl(d(k)\bigr)\, d(hk)^{-1} .$$

So $\sigma$ is a homomorphism, that is $f(h, k) = e$ for all $h, k$, exactly when $d$ is a crossed homomorphism. Hence the complements of $N$ are the sets $H_d$ with $d$ crossed, each arising from exactly one $d$ because different maps $d$ give different sections. If $H_d$ is a subgroup then, meeting each coset once, it is a complement, so it is the image of a homomorphic section, which is $\sigma$ itself; so $d$ is crossed. This gives parts 1 and 2. $\blacksquare$

*Uses.* [[grp.products.split-iff-section]], [[grp.products.crossed-homomorphism]].
*Packaging.* Direct: a dictionary between sections and maps into $N$, and one computation.

**Comparing the two proofs.** Both rest on the same computation, $d(h)h \cdot d(k)k = d(h)\varphi_h(d(k)) \cdot hk$, so by the standard of this library they are one idea in two packagings. Proof A works with subsets and gets the bijection of part 2 by hand from unique factorisation. Proof B gets the bijection for free from [[grp.products.split-iff-section]] and shows where crossed homomorphisms come from: they are what is left of the homomorphism condition once one homomorphic section has been fixed and the others are measured against it. That viewpoint is the one that generalises: dropping the requirement that a section be a homomorphism at all, the function $f$ becomes a factor set ([[grp.extensions.factor-set]]). Parts 3 and 4 are proved only in Proof A.

<!-- unit: kind=proof id=grp.products.retraction-gives-direct-factor.proof-kernel-of-the-retraction of=grp.products.retraction-gives-direct-factor check=attacked -->
**Proof A of the theorem on retractions: the kernel is the other factor.**

*Idea.* The kernel $K$ of a retraction is normal, meets $N$ only in $e$, and every $g$ factors as $r(g) \cdot r(g)^{-1} g$ with the second factor in $K$.

*(a) implies (b).* If $G$ is the internal direct product of $N$ and $K$, the map $nk \mapsto n$ is a homomorphism $G \to N$ with kernel $K$ ([[grp.products.direct-factor-quotient]], part 1, with the roles of the factors exchanged). It sends each $n \in N$ to $n$, so it is a retraction.

*(b) implies (a) and (c).* Let $r$ be a retraction and $K = \ker r$, a normal subgroup of $G$ because it is a kernel ([[grp.homs.kernel-normal]]). If $g \in N \cap K$ then $g = r(g) = e$, the first equality because $r$ is the identity on $N$, the second because $g \in K$. For any $g \in G$ put $k = r(g)^{-1} g$. Since $r(g) \in N$, $r(r(g)) = r(g)$, and so $r(k) = r(g)^{-1} r(g) = e$: $k \in K$. Hence $g = r(g)\, k \in NK$, and $NK = G$. Now $N$ and $K$ are both normal, $NK = G$ and $N \cap K = \lbrace e \rbrace$, so $G$ is the internal direct product of $N$ and $K$ ([[grp.products.direct-factor]]). In particular $K$ is a normal complement of $N$.

*(c) implies (a).* A normal complement $K$ of the normal subgroup $N$ satisfies the three conditions of the definition of an internal direct product.

*The bijection.* From $r$ we obtained the normal complement $\ker r$, and $r(nk) = r(n) r(k) = n$ for $n \in N$, $k \in \ker r$; so $r$ is the map $nk \mapsto n$ built from $\ker r$. From a normal complement $K$, the map $nk \mapsto n$ is a retraction (as in (a) implies (b)) whose kernel is $K$. The two constructions are inverse. $\blacksquare$

*Uses.* [[grp.products.direct-factor]], [[grp.products.direct-factor-quotient]], [[grp.homs.kernel-normal]].
*Packaging.* A cycle of implications.

<!-- unit: kind=proof id=grp.products.retraction-gives-direct-factor.proof-map-into-the-product of=grp.products.retraction-gives-direct-factor check=attacked -->
**Proof B of (b) implies (a): map $G$ into $N \times G/N$.**

*Idea.* A retraction and the quotient map are two homomorphisms out of $G$; together they give a homomorphism into the product, and it is an isomorphism.

Let $r$ be a retraction and define $\theta : G \to N \times G/N$ by $\theta(g) = (r(g), gN)$. Both coordinates are homomorphisms, the second because $N$ is normal, so $\theta$ is a homomorphism. If $\theta(g)$ is the identity then $g \in N$ and $g = r(g) = e$; so $\theta$ is injective. Given $(n, xN)$, put $g = n\, r(x)^{-1} x$. Then $r(g) = n\, r(x)^{-1} r(x) = n$, and $gN = xN$ because $g = (n\, r(x)^{-1})\, x \in Nx = xN$. So $\theta$ is surjective, hence an isomorphism. In $N \times G/N$ the subgroups $N \times \lbrace N \rbrace$ and $\lbrace e \rbrace \times G/N$ are normal, meet only in the identity and together give the whole product ([[grp.products.factors-in-product]]). Their preimages under $\theta$ are $N$ (since $\theta(n) = (n, N)$, and $\theta(g) \in N \times \lbrace N \rbrace$ forces $g \in N$) and $\ker r$. An isomorphism carries these three properties back, so $G$ is the internal direct product of $N$ and $\ker r$. $\blacksquare$

*Uses.* [[grp.products.complement]], [[grp.products.direct-factor]], [[grp.products.factors-in-product]], [[grp.cosets.quotient-group]].
*Packaging.* Direct: an explicit isomorphism.

**Comparing the two proofs.** Proof A builds the other factor, $\ker r$, and checks the three conditions inside $G$. Proof B never names the other factor until the end: it shows at once that $G \cong N \times G/N$, which is more than (a) says, since it identifies the direct complement with the quotient. Proof B is the one that generalises to a map into a product of several quotients ([[tech.map-into-a-product-by-components]]); Proof A is the one that shows, when $N$ is not normal, exactly which step breaks, since without normality of $N$ it still gives $G = \ker r \rtimes N$.

<!-- unit: kind=proof id=grp.products.infinite-cyclic-quotient-splits.proof-define-the-section-on-a-generator of=grp.products.infinite-cyclic-quotient-splits check=attacked -->
**Proof A of the theorem on infinite cyclic quotients: define the section on a generator.**

*Idea.* A homomorphism out of an infinite cyclic group may send the generator anywhere, so any preimage of a generator defines a homomorphic section.

The element $xN$ generates $G/N$ and has infinite order. By [[grp.homs.homs-from-cyclic]] there is exactly one homomorphism $s : G/N \to G$ with $s(xN) = x$, namely $s(x^k N) = x^k$. The composite $\pi \circ s$ is a homomorphism $G/N \to G/N$ with $\pi(s(xN)) = xN$, so it agrees with the identity on the generator $xN$, and two homomorphisms out of a cyclic group that agree on a generator are equal. So $s$ is a homomorphic section, and its image is $\lbrace x^k : k \in \mathbb{Z} \rbrace = \langle x \rangle$. By [[grp.products.split-iff-section]], $\langle x \rangle$ is a complement of $N$, and $s$ is an isomorphism from $G/N$ onto it, so $\langle x \rangle$ is infinite cyclic. Then $G = N \rtimes \langle x \rangle$ by [[grp.products.internal-semidirect-product]].

If $K$ is any complement, $\pi|_K : K \to G/N$ is an isomorphism by [[grp.products.split-iff-section]], so $K$ is infinite cyclic, $K = \langle y \rangle$, and $\pi(y) = yN$ generates $G/N$. $\blacksquare$

*Uses.* [[grp.homs.homs-from-cyclic]], [[grp.products.split-iff-section]], [[grp.products.internal-semidirect-product]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.infinite-cyclic-quotient-splits.proof-exponents-in-the-quotient of=grp.products.infinite-cyclic-quotient-splits check=attacked -->
**Proof B that $\langle x \rangle$ is a complement: compare exponents in the quotient.**

*Idea.* Read every equation in $G/N$, where $xN$ has infinite order and generates.

*$N \langle x \rangle = G$.* Let $g \in G$. Since $xN$ generates $G/N$, $gN = (xN)^k = x^k N$ for some integer $k$, so $g \in x^k N = N x^k \subseteq N \langle x \rangle$.

*$N \cap \langle x \rangle = \lbrace e \rbrace$.* Let $x^k \in N$. Then $(xN)^k = x^k N = N$, the identity of $G/N$, and since $xN$ has infinite order, $k = 0$ and $x^k = e$.

So $\langle x \rangle$ is a complement. If $x$ had finite order $m \ge 1$, then $(xN)^m = N$ would contradict the infinite order of $xN$; so $\langle x \rangle$ is infinite cyclic. $\blacksquare$

*Uses.* [[grp.cosets.quotient-group]], [[grp.products.complement]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof B checks the two conditions of a complement elementwise and uses the infinite order of $xN$ in the intersection step. Proof A uses it in the existence of $s$: a homomorphism out of a cyclic group of finite order $m$ may send the generator only to an element $y$ with $y^m = e$. That is exactly where a finite cyclic quotient can fail to split ([[grp.products.false-cyclic-quotient-splits]]). Proof A is the one that generalises: the same argument splits every extension whose quotient is a free group, by sending a free basis anywhere ([[grp.extensions.free-quotient-splits]]). The two proofs have different packagings of one fact, that $k \mapsto x^k N$ is injective, and are close to being one idea.

<!-- unit: kind=proof id=grp.products.complements-in-intermediate-and-quotient.proof-dedekind-on-the-factorisation of=grp.products.complements-in-intermediate-and-quotient check=attacked -->
**Proof of the theorem on subgroups and quotients: intersect the factorisation.**

*Idea.* Dedekind's law lets the factorisation $G = NH$ pass to any subgroup that contains one of the two factors.

Dedekind's law ([[grp.cosets.dedekind-law]]) says: if $A \le C$ then $A(B \cap C) = AB \cap C$ for subgroups $A, B, C$.

*Part 1.* With $A = N$, $B = H$, $C = K$: $N(H \cap K) = NH \cap K = G \cap K = K$. Also $N \cap (K \cap H) \subseteq N \cap H = \lbrace e \rbrace$, and $N \trianglelefteq K$ because $N$ is normal in $G$. So $K \cap H$ is a complement of $N$ in $K$. This is part 1 of [[grp.products.semidirect-intermediate-subgroups]].

*Part 2.* With $A = H$, $B = N$, $C = L$: $H(N \cap L) = HN \cap L = L$, using $HN = NH = G$, which holds because $N$ is normal. The subgroup $L \cap N$ is normal in $L$: for $l \in L$, $l(L \cap N)l^{-1} \subseteq L \cap lNl^{-1} = L \cap N$. So $(L \cap N)H = H(L \cap N) = L$, the first equality because the product of a normal subgroup and a subgroup does not depend on the order. Finally $(L \cap N) \cap H \subseteq N \cap H = \lbrace e \rbrace$.

*Part 3.* This is part 2 of [[grp.products.semidirect-intermediate-subgroups]]. Directly: $N/M$ is the image of the normal subgroup $N$ under the surjection $G \to G/M$, so it is normal. The products are $(N/M)(HM/M) = NHM/M = G/M$. If a coset $xM$ lies in both $N/M$ and $HM/M$, then $xM = nM = hM$ with $n \in N$ and $h \in H$; so $h \in nM \subseteq N$, because $M \le N$, hence $h \in N \cap H = \lbrace e \rbrace$ and $xM = M$. $\blacksquare$

*Uses.* [[grp.cosets.dedekind-law]], [[grp.products.semidirect-intermediate-subgroups]].
*Packaging.* Direct.

## Examples and false neighbours

<!-- unit: kind=example id=grp.products.eg-complements-of-an-in-sn check=attacked,script -->
**Example (the complements of $A_n$ in $S_n$).** Let $n \ge 2$. A complement $H$ of $A_n$ is isomorphic to $S_n / A_n$, of order $2$ ([[grp.products.complements-are-isomorphic]]), so $H = \lbrace e, \tau \rbrace$ with $\tau$ an involution, and $H \cap A_n = \lbrace e \rbrace$ says $\tau$ is odd. Conversely, for an odd involution $\tau$, the subgroup $\langle \tau \rangle$ has order $2$, meets $A_n$ only in $e$, and $|A_n| \cdot 2 = |S_n|$, so it is a complement ([[grp.products.semidirect-finite-criterion]]). Different involutions give different subgroups. So the complements of $A_n$ correspond one to one to the odd involutions.

An involution is a product of $k \ge 1$ disjoint transpositions, its sign is $(-1)^k$, and the number with exactly $k$ transpositions is $n! / (2^k\, k!\, (n - 2k)!)$. Two complements $\langle \tau \rangle$, $\langle \tau' \rangle$ are conjugate exactly when $\tau$ and $\tau'$ are, since each is the only non-identity element of its subgroup, that is, when they have the same cycle type ([[grp.permutations.conjugacy-is-cycle-type]]). So the conjugacy classes of complements correspond to the odd numbers $k$ with $2k \le n$.

- $n = 3$: the $3$ transpositions; one class.
- $n = 4$: the $6$ transpositions (a product of two transpositions is even); one class.
- $n = 5$: the $10$ transpositions; one class.

From $n = 6$ on there is a second class, formed by the products of three disjoint transpositions (Exercise 7).

<!-- unit: kind=example id=grp.products.eg-complements-of-klein-in-s4 check=attacked,script -->
**Example (the complements of $V_4$ in $S_4$).** Let $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, normal in $S_4$, and let $\mathrm{Stab}(i)$ be the stabiliser of the point $i$, a copy of $S_3$ of order $6$.

*Each point stabiliser is a complement.* A product of two disjoint transpositions moves every point, so $\mathrm{Stab}(i) \cap V_4 = \lbrace e \rbrace$, and $4 \cdot 6 = 24$; by [[grp.products.semidirect-finite-criterion]] it is a complement.

*There are no others.* A complement $H$ has order $6$. No element of $S_4$ has order $6$ (the orders of the cycle types are $1$, $2$, $3$, $4$), so $H$ is not cyclic, and a non-cyclic group of order $6$ is a copy of $S_3$ ([[grp.classification.order-up-to-7]]). It contains an element of order $3$, a $3$-cycle $c$, which fixes one point $i$; and its three elements of order $2$ each conjugate $c$ to $c^{-1}$, as the three reflections of $S_3$ do with a rotation. The involutions of $S_4$ are the six transpositions and the three elements of $V_4$, so the three involutions of $H$, which avoid $V_4$, are transpositions. A transposition $(a\,b)$ with $a$ or $b$ equal to $i$ carries $c$ to a $3$-cycle moving $i$, not to $c^{-1}$; so the three involutions of $H$ fix $i$, and $H$, generated by $c$ and one of them, lies in $\mathrm{Stab}(i)$. Comparing orders, $H = \mathrm{Stab}(i)$.

*One class.* By [[grp.actions.stabilisers-conjugate]], $v\, \mathrm{Stab}(4)\, v^{-1} = \mathrm{Stab}(v(4))$, and the four elements of $V_4$ send $4$ to $4, 3, 2, 1$. So the four complements are conjugate, as [[grp.products.complements-are-isomorphic]] predicts, by elements of $V_4$ alone. In the language of [[grp.products.complements-and-crossed-homomorphisms]], $V_4$ is abelian, no non-identity element of $V_4$ commutes with every element of $\mathrm{Stab}(4)$, so $C_{V_4}(\mathrm{Stab}(4)) = \lbrace e \rbrace$ and the class has $[V_4 : \lbrace e \rbrace] = 4$ members.

<!-- unit: kind=example id=grp.products.eg-complements-in-d4 check=attacked,script -->
**Example (the complements of the rotations in $D_4$, by crossed homomorphisms).** Number the corners of a square $1, 2, 3, 4$ anticlockwise and let $r = (1\,2\,3\,4)$, $s = (2\,4)$, so $D_4 = \lbrace r^i s^j \rbrace$. Let $N = \langle r \rangle$, of index $2$, and $H = \langle s \rangle$, a complement. Conjugation by $s$ inverts $N$: $\varphi_s(r^i) = r^{-i}$.

*Crossed homomorphisms.* A crossed homomorphism $d : H \to N$ has $d(e) = e$ and is fixed by $x = d(s) = r^i$. The crossed rule for the pair $(s, s)$ reads $e = d(s^2) = d(s)\, \varphi_s(d(s)) = r^i r^{-i}$, which holds for every $i$; the rule for pairs involving $e$ holds because $d(e) = e$. So all four choices work, and the four complements are $H_d = \lbrace e, r^i s \rbrace = \langle r^i s \rangle$, $i = 0, 1, 2, 3$. In cycles: $s = (2\,4)$ and $r^2 s = (1\,3)$ are the reflections in the diagonals, and $rs = (1\,2)(3\,4)$ and $r^3 s = (1\,4)(2\,3)$ the reflections in the lines through midpoints of opposite edges.

*Classes.* The principal crossed homomorphisms are $\delta_{r^j}(s) = r^j \varphi_s(r^j)^{-1} = r^{2j}$, so $B^1(H, N) = \lbrace d : d(s) \in \lbrace e, r^2 \rbrace \rbrace$ has two elements, and $C_N(H) = \lbrace r^j : r^{-j} = r^j \rbrace = \lbrace e, r^2 \rbrace$ has index $2$ in $N$. By part 4 of [[grp.products.complements-and-crossed-homomorphisms]] there are $4 / 2 = 2$ classes of $2$: $\lbrace \langle s \rangle, \langle r^2 s \rangle \rbrace$ and $\lbrace \langle rs \rangle, \langle r^3 s \rangle \rbrace$. A reflection in a diagonal is never conjugate to a reflection in a line through edge midpoints, as the geometry suggests.

<!-- unit: kind=example id=grp.products.eg-quaternion-in-sl2-and-gl2-f3 check=attacked,script -->
**Example (a non-abelian normal subgroup with two classes of complements).** Work with $2 \times 2$ matrices over the field $\mathbb{F}_3$ with three elements. $GL_2(\mathbb{F}_3)$ has order $48$ and $SL_2(\mathbb{F}_3)$, the matrices of determinant $1$, has order $24$. Let

$$i = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}, \quad j = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}, \quad k = ij = \begin{pmatrix} 1 & -1 \\ -1 & -1 \end{pmatrix} .$$

Then $i^2 = j^2 = k^2 = -I$ and $ji = -k$, so $Q = \lbrace \pm I, \pm i, \pm j, \pm k \rbrace$ is a copy of $Q_8$ ([[grp.zoo.q8]]). The elements of $SL_2(\mathbb{F}_3)$ have orders $1$ (one element), $2$ (one, namely $-I$), $4$ (six), $3$ (eight) and $6$ (eight), and $Q$ is the set of those of order dividing $4$. Conjugation preserves determinants and orders, so $Q$ is normal in $GL_2(\mathbb{F}_3)$.

*In $SL_2(\mathbb{F}_3)$.* A complement of $Q$ has order $3$. The eight elements of order $3$ give four subgroups of order $3$, each meeting $Q$ only in $I$ (no element of $Q$ has order $3$), so each is a complement. Let $u = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, of order $3$, and $P = \langle u \rangle$. The only elements of $Q$ commuting with $u$ are $\pm I$, so by Exercise 12 the complement $P$ has $8/2 = 4$ conjugates. So all four complements are conjugate, and no Sylow theorem was needed to see it.

*In $GL_2(\mathbb{F}_3)$.* Let $v = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$, of order $2$ and determinant $-1$. Then $v u v^{-1} = u^{-1}$, so $H = \langle u, v \rangle$ is a copy of $S_3$ of order $6$. Its elements of determinant $1$ form $\langle u \rangle$, which meets $Q$ only in $I$, so $H \cap Q = \lbrace I \rbrace$ and, as $8 \cdot 6 = 48$, $H$ is a complement of $Q$. The centraliser $C_Q(H)$ lies in $C_Q(u) = \lbrace \pm I \rbrace$ and contains it, so the class of $H$ has $[Q : C_Q(H)] = 4$ members (Exercise 12, or the proof of part 3 of [[grp.products.complements-are-isomorphic]] together with the count of conjugates by elements of $Q$).

A second complement is $H' = \langle u, -v \rangle$: since $-I$ is central, $-v$ has order $2$, determinant $-1$, and inverts $u$. In the notation of [[grp.products.complements-and-crossed-homomorphisms]], $H' = H_d$ for the map $d(h) = I$ if $\det h = 1$ and $d(h) = -I$ if $\det h = -1$. If $H'$ were conjugate to $H$, it would be $nHn^{-1} = H_{\delta_n}$ for some $n \in Q$ (parts 2 and 3 of that theorem), so $d = \delta_n$. Then $\delta_n(u) = n u n^{-1} u^{-1} = d(u) = I$ would make $n$ commute with $u$, so $n = \pm I$, and then $\delta_n$ is trivial, contradicting $d(v) = -I$. So $H$ and $H'$ lie in different classes. Note that $Q$ is not abelian, so part 4 of the theorem does not apply; parts 2 and 3 do.

*There are exactly eight complements.* A complement $K$ has order $6$; its elements of determinant $1$ form a subgroup of index at most $2$ that meets $Q$ only in $I$ and lies in $SL_2(\mathbb{F}_3)$, so it has order at most $24/8 = 3$, because $(K \cap SL_2(\mathbb{F}_3))\,Q$ has $8\,|K \cap SL_2(\mathbb{F}_3)|$ elements, all in $SL_2(\mathbb{F}_3)$; and at least $6/2 = 3$. So it is one of the four subgroups of order $3$. Every element of order $3$ in $GL_2(\mathbb{F}_3)$ has determinant $1$ (its determinant $\pm 1$ has cube $1$), so these four are all the subgroups of order $3$, and they are conjugate. The normaliser of $P$ has order $48 / 4 = 12$ ([[grp.actions.orbit-stabiliser]]), and it contains the group $\langle u, v, -I \rangle$ of order $12$, so equals it. A complement $K$ containing $P$ has $P$ as a subgroup of index $2$, hence normal in $K$, so $K$ lies in this normaliser. The subgroups of order $6$ of the normaliser that contain $P$ correspond to the subgroups of order $2$ of the quotient by $P$, which has order $4$ and is generated by the images of $v$ and $-I$, two commuting elements of order $2$; so there are three, namely $H$, $H'$ and $\langle u, -I \rangle$, and the last contains $-I \in Q$. So each subgroup of order $3$ lies in exactly two complements, and there are $4 \times 2 = 8$ complements. The class of $H$ has four of them. The other four form one class too: $C_Q(H')$ lies in $C_Q(u) = \lbrace \pm I \rbrace$ and contains it, since $-I$ is central, so by Exercise 12 the class of $H'$ also has $[Q : C_Q(H')] = 4$ members; it is disjoint from the class of $H$, so it consists of the remaining four. So the eight complements fall into exactly two classes of four. The script confirms the count and the classes by listing all subgroups.

<!-- unit: kind=example id=grp.products.eg-infinite-dihedral-complements check=attacked -->
**Example (the infinite dihedral group).** Let $D_\infty$ be the group of maps of $\mathbb{Z}$ to itself of the form $x \mapsto x + k$ (translations $t_k$) and $x \mapsto -x + k$ (reflections $\rho_k$), $k \in \mathbb{Z}$, under composition ([[grp.zoo.infinite-dihedral]]). The translations form a normal subgroup $N \cong \mathbb{Z}$ of index $2$: it is the kernel of the homomorphism to $\lbrace \pm 1 \rbrace$ recording the coefficient of $x$. Each reflection has $\rho_k^2 = \mathrm{id}$, so $\langle \rho_k \rangle$ is a complement; and every complement has order $2$, so is generated by an element of order $2$ outside $N$, a reflection. So the complements are the subgroups $\langle \rho_k \rangle$, one for each $k \in \mathbb{Z}$.

Conjugation gives $t_m \rho_k t_m^{-1} = \rho_{k + 2m}$ and $\rho_m \rho_k \rho_m^{-1} = \rho_{2m - k}$, so it keeps $k$ modulo $2$, and translations reach every $k$ of the same parity. So there are two conjugacy classes: the $\rho_k$ with $k$ even, each fixing the integer $k/2$, and those with $k$ odd, which fix no integer. Crossed homomorphisms say the same: $d(\rho_0) = t_k$ may be any translation, since $t_k\, \rho_0 t_k \rho_0^{-1} = t_k t_{-k}$ is the identity; the principal ones have $\delta_{t_m}(\rho_0) = t_m t_m = t_{2m}$. So $Z^1 \cong \mathbb{Z}$, $B^1 \cong 2\mathbb{Z}$, and $Z^1/B^1$ has two elements.

<!-- unit: kind=example id=grp.products.eg-integers-do-not-split check=attacked -->
**Example (a finite cyclic quotient of $\mathbb{Z}$).** Let $n \ge 2$. The subgroup $n\mathbb{Z}$ of $\mathbb{Z}$ has no complement. A complement $H$ would be $m\mathbb{Z}$ for some $m \ge 0$. If $m \ge 1$ then $nm \in n\mathbb{Z} \cap m\mathbb{Z}$ and $nm \ne 0$; if $m = 0$ then $n\mathbb{Z} + H = n\mathbb{Z} \ne \mathbb{Z}$. Here $\mathbb{Z}/n\mathbb{Z}$ is finite cyclic; compare [[grp.products.infinite-cyclic-quotient-splits]], where the quotient is infinite cyclic and a complement always exists. A finite cyclic quotient of the same order can also occur in a split extension, such as the projection of $C_n \times \mathbb{Z}$ onto $C_n$.

<!-- unit: kind=false-statement id=grp.products.false-complements-conjugate check=attacked,script -->
**False statement.** *Any two complements of a normal subgroup are conjugate.*

*Why it is tempting.* Any two complements are isomorphic ([[grp.products.complements-are-isomorphic]]), and in $S_3$, $S_4$ and $SL_2(\mathbb{F}_3)$ above they were all conjugate. The Schur–Zassenhaus theorem ([[grp.solvable.schur-zassenhaus]]) even makes them conjugate whenever $|N|$ and $[G:N]$ are coprime.

*Witness.* $V_4 = \lbrace e, a, b, ab \rbrace$ with $N = \langle a \rangle$. Both $\langle b \rangle$ and $\langle ab \rangle$ are complements. In an abelian group conjugation does nothing, so two different subgroups are never conjugate. This is the smallest witness: in a group of order $1$, $2$ or $3$ the only normal subgroups are $\lbrace e \rbrace$ and the whole group, with the unique complements $G$ and $\lbrace e \rbrace$. In $D_4$ the four complements of $\langle r \rangle$ fall into two classes (the example above).

*Where the argument fails.* An isomorphism between two complements $H$ and $K$ is given by sending $h \in H$ to the element of $K$ in the coset $Nh$, that is $h \mapsto d(h)h$; to be conjugation by one element $n$ it would need $d = \delta_n$. In $V_4$ the crossed homomorphisms from $\langle b \rangle$ to $\langle a \rangle$ are the two homomorphisms, while the only principal one is trivial, so the map $b \mapsto ab$ is not conjugation.

<!-- unit: kind=false-statement id=grp.products.false-complement-passes-to-smaller-normal check=attacked,script -->
**False statement.** *If $N$ has a complement in $G$, then so does every normal subgroup of $G$ contained in $N$.*

*Why it is tempting.* A complement passes to every subgroup containing $N$ and to every quotient by a normal subgroup inside $N$ ([[grp.products.complements-in-intermediate-and-quotient]]); one expects it to pass downwards too.

*Witness.* $D_4$ with $N = \langle r \rangle$, complemented by $\langle s \rangle$, and $M = \langle r^2 \rangle$, the centre, normal and contained in $N$. A complement of $M$ would have order $4$, but the three subgroups of order $4$, namely $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$, all contain $r^2$. The abelian group $C_4 \times C_2$, with $N = C_4 \times 1$ and $M$ its subgroup of order $2$, is another witness of the same order. With $N$ a proper subgroup, no witness has order below $8$: the script checks every group of order at most $7$, which are the cyclic groups, $V_4$ and $S_3$ ([[grp.classification.order-up-to-7]]). If $N = G$ is allowed, $C_4$ is a witness, since $G$ always has the complement $\lbrace e \rbrace$.

*Where the argument fails.* To build a complement of $M$ one would combine a complement $H$ of $N$ with a complement $L$ of $M$ inside $N$. In $D_4$ there is no such $L$: $M$ has no complement even in $N = C_4$. And even when $L$ exists, the product $LH$ need not be a subgroup (Exercise 8).

<!-- unit: kind=false-statement id=grp.products.false-cyclic-quotient-splits check=attacked,script -->
**False statement.** *A normal subgroup with cyclic quotient, or of prime index, has a complement.*

*Why it is tempting.* An infinite cyclic quotient always splits ([[grp.products.infinite-cyclic-quotient-splits]]), and a quotient of prime order "is" a cyclic group of that order, which one expects to find inside.

*Witness.* $C_4 = \langle a \rangle$ with $N = \langle a^2 \rangle$, of index $2$ with cyclic quotient. A complement would be a subgroup of order $2$ other than $N$, and $N$ is the only subgroup of order $2$. This is Case 1 of the pair, and the smallest witness, since in groups of order $2$ and $3$ every normal subgroup is $\lbrace e \rbrace$ or the whole group.

*Where the argument fails.* Dropping the word "infinite" from the theorem breaks Proof A at its one step: a homomorphism from a cyclic group of order $m$ may send the generator only to an element $y$ with $y^m = e$ ([[grp.homs.homs-from-cyclic]]), and both preimages $a$, $a^3$ of the generator of $C_4/N$ have order $4$, not dividing $2$.

<!-- unit: kind=false-statement id=grp.products.false-complemented-is-direct-factor check=attacked,script -->
**False statement.** *A normal subgroup with a complement is a direct factor.*

*Why it is tempting.* It holds in every abelian group, where the complement is automatically normal, and it holds for central subgroups (Exercise 19).

*Witness.* $A_3$ in $S_3$ is complemented by $\langle (1\,2) \rangle$. It is not a direct factor: if $S_3$ were the internal direct product of $A_3$ and a subgroup $K$, then $S_3 \cong C_3 \times C_2$ would be abelian, which it is not. Equivalently, none of the three complements is normal, since they are conjugate to one another.

*Where the argument fails.* From $G = N \rtimes H$ one wants the coordinate $nh \mapsto n$ to be a homomorphism; it is one exactly when every element of $H$ commutes with every element of $N$ (Exercise 18). By [[grp.products.retraction-gives-direct-factor]] what is needed is a retraction onto $N$, and $S_3$ has none onto $A_3$.

<!-- unit: kind=false-statement id=grp.products.false-centre-has-complement check=attacked,script -->
**False statement.** *The centre of a group has a complement.*

*Why it is tempting.* The centre is normal and abelian and commutes with everything, and for $D_6$ it does have a complement (Exercise 2): $D_6 \cong C_2 \times S_3$.

*Witness.* $Q_8$, with centre $\lbrace \pm 1 \rbrace$. A complement would have order $4$, but $-1$ is the only element of order $2$, so it lies in every non-trivial subgroup. The same happens in $SL_2(\mathbb{F}_3)$, whose centre is $\lbrace \pm I \rbrace$: $-I$ is its only element of order $2$, a complement of the centre would have order $12$, and and every group of even order contains an element of order $2$ (Cauchy's theorem, [[grp.actions.cauchy]]). In general: if $G$ has exactly one element $z$ of order $2$, $z$ is central, and when $|G| / |Z(G)|$ is even no complement of $Z(G)$ can exist.

*Where the argument fails.* "The centre commutes with everything, so $G = Z(G) \times G/Z(G)$" assumes that $G/Z(G)$ can be found as a subgroup of $G$. That is the whole question of this lesson, and [[tech.rule-out-a-complement-by-element-orders]] answers it in the negative here.

<!-- unit: kind=false-statement id=grp.products.false-retraction-without-normality check=attacked,script -->
**False statement.** *If a subgroup $N \le G$ admits a retraction $r : G \to N$, then $N$ is a direct factor of $G$.*

*Why it is tempting.* It is [[grp.products.retraction-gives-direct-factor]] with the hypothesis that $N$ is normal dropped, and no step of Proof A seems to use that hypothesis until the last line.

*Witness.* $G = S_3$ and $N = \langle (1\,2) \rangle$. The map $r$ sending even permutations to $e$ and odd ones to $(1\,2)$ is the sign homomorphism followed by the isomorphism $\lbrace \pm 1 \rbrace \to N$, so it is a homomorphism, and $r((1\,2)) = (1\,2)$. But $N$ is not normal, since $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3)$, so it is not a direct factor.

*Where the argument fails.* Proof A still shows that $K = \ker r = A_3$ is normal, $N \cap K = \lbrace e \rbrace$ and $NK = G$. What it then has is $G = K \rtimes N$, an internal semidirect product with the normal factor $K$ ([[grp.products.semidirect-by-retraction]]). The last step, "both factors are normal", needs $N \trianglelefteq G$.

## Exercises

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each of the groups $A_4$ and $Q_8$, list the proper non-trivial normal subgroups, all complements of each, and their conjugacy classes.

<details>
<summary>Solution</summary>

**Answer.** $A_4$: only $V_4$ is a proper non-trivial normal subgroup; it has four complements, the subgroups of order $3$, all conjugate. $Q_8$: every subgroup is normal; the proper non-trivial ones are $\lbrace \pm 1 \rbrace$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$, and none has a complement.

*$A_4$.* The normal subgroups of $A_4$ are $\lbrace e \rbrace$, $V_4$ and $A_4$ ([[grp.zoo.a4]]). A complement of $V_4$ has order $3$, and every subgroup of order $3$ meets $V_4$ only in $e$, so by [[grp.products.semidirect-finite-criterion]] the complements are exactly the subgroups of order $3$. There are eight $3$-cycles in $A_4$, two in each subgroup of order $3$, so there are four such subgroups, one for each fixed point: $\langle (1\,2\,3) \rangle$ fixes $4$, and so on. For $v \in V_4$, $v \langle (1\,2\,3) \rangle v^{-1}$ is generated by a $3$-cycle fixing $v(4)$, and $v(4)$ runs over all four points as $v$ runs over $V_4$. So the four complements are conjugate.

*$Q_8$.* The subgroups of $Q_8$ are $\lbrace 1 \rbrace$, $\lbrace \pm 1 \rbrace$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ and $Q_8$, and all are normal: the three of order $4$ have index $2$, and $\lbrace \pm 1 \rbrace$ is the centre ([[grp.zoo.q8]]). Every non-trivial element $x$ has order $2$ or $4$, so $x$ or $x^2$ has order $2$, and the only element of order $2$ is $-1$. So every non-trivial subgroup contains $-1$. A complement of a proper non-trivial subgroup would itself be non-trivial, so it would contain $-1$, which already lies in the subgroup. No complement exists.

**Techniques.** [[tech.rule-out-a-complement-by-element-orders]].

**Where else.** The same argument rules out complements in [[grp.products.false-centre-has-complement]] and in the dicyclic group of Exercise 2; the opposite situation, where element orders force a complement, is [[grp.products.semidirect-finite-criterion]] applied to $A_4$.

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** (a) For $D_6$, of order $12$, list the proper non-trivial normal subgroups; for each, find all complements and sort them into conjugacy classes.

(b) Do the same for the dicyclic group $\mathrm{Dic}_3 = \langle a, b \rangle$ of order $12$, in which $a$ has order $6$, $b^2 = a^3$ and $b a b^{-1} = a^{-1}$; its elements are $a^i b^j$ with $0 \le i < 6$, $0 \le j \le 1$.

<details>
<summary>Solution</summary>

**Answer.** (a)

| Normal subgroup | Complements | Classes |
|---|---|---|
| $\langle r^3 \rangle$, the centre | $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$, both normal | two classes of one |
| $\langle r^2 \rangle$ | $\lbrace e, r^3, r^i s, r^{i+3} s \rbrace$ for $i = 0, 1, 2$ | one class of three |
| $\langle r \rangle$ | $\langle r^i s \rangle$ for $i = 0, \dots, 5$ | two classes of three, by the parity of $i$ |
| $\langle r^2, s \rangle$ | $\langle r^3 \rangle$; $\langle rs \rangle$, $\langle r^3 s \rangle$, $\langle r^5 s \rangle$ | one class of one, one of three |
| $\langle r^2, rs \rangle$ | $\langle r^3 \rangle$; $\langle s \rangle$, $\langle r^2 s \rangle$, $\langle r^4 s \rangle$ | one class of one, one of three |

(b) The proper non-trivial normal subgroups are $\langle a^3 \rangle$, $\langle a^2 \rangle$ and $\langle a \rangle$. Only $\langle a^2 \rangle$ is complemented: by $\langle b \rangle$, $\langle ab \rangle$, $\langle a^2 b \rangle$, all conjugate.

(a) *The normal subgroups.* The conjugacy classes of $D_6$ are $\lbrace e \rbrace$, $\lbrace r^3 \rbrace$, $\lbrace r, r^5 \rbrace$, $\lbrace r^2, r^4 \rbrace$, $\lbrace s, r^2 s, r^4 s \rbrace$ and $\lbrace rs, r^3 s, r^5 s \rbrace$, since $r r^i s r^{-1} = r^{i+2} s$ and $s r^i s^{-1} = r^{-i}$. A normal subgroup is a union of classes containing $e$, of order dividing $12$. Order $2$: $\langle r^3 \rangle$. Order $3$: $\langle r^2 \rangle$. Order $4$: a subgroup of order $4$ contains no element of order $3$ or $6$, so no $r^{\pm 1}$, $r^{\pm 2}$; the remaining classes have sizes $1$ ($\lbrace r^3 \rbrace$) and $3$, and the only unions of size $4$ are $\lbrace e \rbrace$ with a class of three reflections, which is not closed, since a product of two different reflections is a non-trivial rotation. Order $6$: $\langle r \rangle$, $\langle r^2, s \rangle = \lbrace e, r^2, r^4, s, r^2 s, r^4 s \rbrace$ and $\langle r^2, rs \rangle$; any union of order $6$ containing a class of reflections must contain $r^2$ and $r^4$, their products, and that leaves no room for $r^{\pm 1}$ or $r^3$.

*$\langle r^3 \rangle$.* A complement has order $6$, hence index $2$, hence is normal, so it is one of the three subgroups of order $6$; $\langle r \rangle$ contains $r^3$, the other two do not. Both complements are normal, so each is its own class, and $D_6$ is the internal direct product of its centre and a copy of $S_3$ in two ways.

*$\langle r^2 \rangle$.* A complement has order $4$. $D_6$ has no element of order $4$, so a subgroup of order $4$ is $\lbrace e, x, y, xy \rbrace$ with $x, y$ commuting involutions. Its three involutions $x$, $y$, $xy$ are rotations or reflections, and the only rotation of order $2$ is $r^3$, so at least two of them are reflections. Two reflections $r^i s$, $r^j s$ commute exactly when $r^{i-j} = r^{j-i}$, that is $j = i + 3$, and their product is then $r^3$, which commutes with everything. So the subgroups of order $4$ are $\lbrace e, r^3, r^i s, r^{i+3} s \rbrace$, $i = 0, 1, 2$, and each misses $\langle r^2 \rangle$. Conjugation by $r$ sends the one with index $i$ to the one with index $i + 2$, which runs through all three.

*$\langle r \rangle$.* By Exercise 6 with $n = 6$: six complements, in two classes of three.

*$\langle r^2, s \rangle$.* A complement is $\langle x \rangle$ with $x$ an involution outside the subgroup: $r^3$, $rs$, $r^3 s$, $r^5 s$. The first is central, so its own class; the other three form one conjugacy class of $D_6$. The case of $\langle r^2, rs \rangle$ is the same with $r^3$ and the reflections $s, r^2 s, r^4 s$.

(b) *Element orders.* $(a^i b)^2 = a^i (b a^i b^{-1}) b^2 = a^i a^{-i} a^3 = a^3$, so each $a^i b$ has order $4$, and the only element of order $2$ is $a^3$. The elements of order $3$ are $a^2$ and $a^4$.

*Normal subgroups.* $\langle a^3 \rangle$ and $\langle a^2 \rangle$ are the only subgroups of orders $2$ and $3$, so they are normal. A subgroup of order $6$ contains elements of orders $2$ and $3$ ([[grp.actions.cauchy]]), hence $a^3$ and $a^2$, hence $\langle a \rangle$, which has order $6$; so $\langle a \rangle$ is the only one, and it has index $2$. The subgroups of order $4$ are $\langle a^i b \rangle = \lbrace e, a^i b, a^3, a^{i+3} b \rbrace$, $i = 0, 1, 2$, and $a (a^i b) a^{-1} = a^{i+2} b$, so they are conjugate and not normal.

*Complements.* A complement of $\langle a^3 \rangle$ or of $\langle a \rangle$ would have even order, so it would contain $a^3$; none exists. The complements of $\langle a^2 \rangle$ are the subgroups of order $4$, which meet it only in $e$; they form one class. So $\mathrm{Dic}_3 = C_3 \rtimes C_4$, and it is not a semidirect product in any other way with $N$ proper and non-trivial.

**Techniques.** [[tech.rule-out-a-complement-by-element-orders]] in (b).

**Where else.** The complements of $\langle r \rangle$ are counted by crossed homomorphisms in Exercise 6. The groups of order $12$ and their decompositions are classified in [[grp.classification.order-12]]. That $D_6 \cong C_2 \times S_3$ was found in the first lesson of this cluster, [[grp.products.eg-s3-times-c2-is-d6]].

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** In each line a group $G$ is given with a normal subgroup $N$, and the quotient $G/N$ is named. Say whether $G$ splits over $N$, and if it does, whether $N$ is a direct factor.

(a) $N$ of order $2$ in $C_4$; $G/N \cong C_2$.
(b) $A_3$ in $S_3$; $G/N \cong C_2$.
(c) $N$ of order $2$ in $C_6$; $G/N \cong C_3$.
(d) $V_4$ in $A_4$; $G/N \cong C_3$.
(e) $\lbrace \pm 1 \rbrace$ in $Q_8$; $G/N \cong V_4$.
(f) $\langle r \rangle$ in $D_4$; $G/N \cong C_2$.
(g) $\langle i \rangle$ in $Q_8$; $G/N \cong C_2$.

<details>
<summary>Solution</summary>

**Answer.** Split: (b), (c), (d), (f). Of these only (c) is direct. Not split: (a), (e), (g).

(a) Not split: Case 1 of the pair. (b) Split by $\langle (1\,2) \rangle$; not direct, because $C_3 \times C_2$ is abelian and $S_3$ is not. (c) $C_6 = \lbrace 0, \dots, 5 \rbrace$ written additively, $N = \lbrace 0, 3 \rbrace$: the subgroup $\lbrace 0, 2, 4 \rbrace$ is a complement, and in an abelian group every complement is normal, so it is direct. (d) Split by $\langle (1\,2\,3) \rangle$ (Exercise 1); not direct, because $V_4 \times C_3$ is abelian and $A_4$ is not. (e) A complement would have order $4$ and contain $-1$ (Exercise 1): not split. (f) Split by $\langle s \rangle$; not direct, because $D_4$ is not abelian while $C_4 \times C_2$ is. (g) A complement would have order $2$, so it would be $\lbrace \pm 1 \rbrace$, which lies in $\langle i \rangle$: not split.

In (b), (d) and (f) the reason the extension is not direct is the same: $N$ and $G/N$ are abelian, so a direct product of them would be abelian. (e), (g) and the same argument for $\langle j \rangle$ and $\langle k \rangle$ (or Exercise 1, which treats all four) show that $Q_8$ is not a semidirect product with a proper non-trivial normal factor at all, while (f) has the same $N$ and the same quotient as (g) and does split.

**Techniques.** [[tech.rule-out-a-complement-by-element-orders]].

**Where else.** That $Q_8$ admits no such decomposition is [[grp.products.false-nonsimple-groups-split]]. Lines (f) and (g) together show that $N$ and $G/N$ do not determine whether an extension splits, a theme of [[grp.extensions.extension]].

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** The group $S_4$ permutes the three ways of splitting the set with elements $1, 2, 3, 4$ into two pairs,

$$P_1 = \lbrace\lbrace 1, 2 \rbrace, \lbrace 3, 4 \rbrace\rbrace, \quad P_2 = \lbrace\lbrace 1, 3 \rbrace, \lbrace 2, 4 \rbrace\rbrace, \quad P_3 = \lbrace\lbrace 1, 4 \rbrace, \lbrace 2, 3 \rbrace\rbrace ,$$

and this gives a surjective homomorphism $\pi$ from $S_4$ onto the group $S_3$ of permutations of $\lbrace P_1, P_2, P_3 \rbrace$, with kernel $V_4$. Write down a homomorphism $s : S_3 \to S_4$ with $\pi \circ s$ the identity whose image fixes the point $4$, say what $s$ does to the permutation exchanging $P_1$ and $P_3$, and find how many homomorphisms $s$ with $\pi \circ s$ the identity there are in all.

<details>
<summary>Solution</summary>

**Answer.** Label each pairing by the point that $4$ is paired with in it: $P_1$ by $3$, $P_2$ by $2$, $P_3$ by $1$. Then $s$ sends a permutation of the pairings to the permutation of $1, 2, 3$ that it induces on these labels, extended by fixing $4$. The permutation exchanging $P_1$ and $P_3$ goes to $(1\,3)$. There are exactly four such homomorphisms.

By [[grp.products.split-iff-section]] the homomorphisms $s$ with $\pi \circ s = \mathrm{id}$ correspond to the complements of $\ker \pi = V_4$, and $s$ is the inverse of $\pi$ restricted to the complement. The complements are the four point stabilisers ([[grp.products.eg-complements-of-klein-in-s4]]), so there are four sections. Take the complement $\mathrm{Stab}(4)$.

If $\sigma$ fixes $4$, then $\sigma$ sends the pairing in which $4$ is paired with $i$ to the pairing in which $\sigma(4) = 4$ is paired with $\sigma(i)$. So in the labels above, $\pi(\sigma)$ acts on the labels $1, 2, 3$ exactly as $\sigma$ acts on the points $1, 2, 3$. The inverse of $\pi|_{\mathrm{Stab}(4)}$ therefore sends a permutation of the pairings to the permutation of the labels it induces, fixing $4$. Exchanging $P_1$ (label $3$) and $P_3$ (label $1$) while fixing $P_2$ (label $2$) is the permutation $(1\,3)$ of the labels, so $s$ sends it to $(1\,3)$. Check: $(1\,3)$ sends $P_1$ to $\lbrace\lbrace 3, 2 \rbrace, \lbrace 1, 4 \rbrace\rbrace = P_3$ and fixes $P_2$.

The other three sections are obtained by conjugating this one by the elements of $V_4$, since their images are the conjugates $v\,\mathrm{Stab}(4)\,v^{-1}$. They send the same permutation of the pairings to other elements: the section with image $\mathrm{Stab}(2)$ also sends it to $(1\,3)$, and those with images $\mathrm{Stab}(1)$ and $\mathrm{Stab}(3)$ send it to $(2\,4)$. So without the condition that the image fix $4$, both $(1\,3)$ and $(2\,4)$ are correct answers, each for the sections named.

**Techniques.** [[tech.split-with-a-section]].

**Where else.** The same homomorphism $S_4 \to S_3$ shows that $V_4$ is normal ([[tech.show-normal-as-a-kernel]]) and is used to compute $\operatorname{Aut}(V_4)$; the split $S_4 = V_4 \rtimes S_3$ is one of the examples of [[lesson.grp.products.internal-semidirect-product]]. Lifting generators of a quotient to build a section is also how [[grp.products.infinite-cyclic-quotient-splits]] is proved.

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** List every subgroup $K$ of $S_4$ that contains $V_4$. For each, give one complement of $V_4$ in $K$, the number of complements and the number of conjugacy classes of complements in $K$.

<details>
<summary>Solution</summary>

**Answer.**

| $K$ | Order | One complement | Complements | Classes in $K$ |
|---|---|---|---|---|
| $V_4$ | $4$ | $\lbrace e \rbrace$ | $1$ | $1$ |
| $\langle (1\,2\,3\,4), (1\,3) \rangle$ | $8$ | $\langle (1\,3) \rangle$ | $2$ | $1$ |
| $\langle (1\,2\,4\,3), (1\,4) \rangle$ | $8$ | $\langle (1\,4) \rangle$ | $2$ | $1$ |
| $\langle (1\,3\,2\,4), (1\,2) \rangle$ | $8$ | $\langle (1\,2) \rangle$ | $2$ | $1$ |
| $A_4$ | $12$ | $\langle (1\,2\,3) \rangle$ | $4$ | $1$ |
| $S_4$ | $24$ | $\mathrm{Stab}(4)$ | $4$ | $1$ |

*The list.* The subgroups of $S_4$ containing $V_4$ correspond to the subgroups of $S_4 / V_4 \cong S_3$ ([[grp.homs.correspondence]]): the trivial one, three of order $2$, one of order $3$ and the whole group. So there are six, of orders $4$, $8$, $8$, $8$, $12$, $24$. The three of order $8$ are $V_4$ together with $V_4 t$ for a transposition $t$, and each contains the two transpositions $t$ and $t'$ with $t t' \in V_4$ and two $4$-cycles; the one of order $12$ is $A_4$.

*One complement.* Since $\mathrm{Stab}(4)$ complements $V_4$ in $S_4$, part 1 of [[grp.products.complements-in-intermediate-and-quotient]] says that $K \cap \mathrm{Stab}(4)$ complements $V_4$ in $K$. For $K = \langle (1\,2\,3\,4), (1\,3) \rangle$ the elements fixing $4$ are $e$ and $(1\,3)$; for $A_4$ they are $e$, $(1\,2\,3)$, $(1\,3\,2)$. The same intersection works for the other two subgroups of order $8$: it gives $\langle (2\,3) \rangle$ in $\langle (1\,2\,4\,3), (1\,4) \rangle$ and $\langle (1\,2) \rangle$ in $\langle (1\,3\,2\,4), (1\,2) \rangle$. The table lists $\langle (1\,4) \rangle$ for the first of these, the other complement, generated by the other transposition in that subgroup; any complement is a correct entry.

*All complements.* In a subgroup $K$ of order $8$, a complement has order $2$ and is generated by an involution outside $V_4$. The elements of $K$ outside $V_4$ are two transpositions and two $4$-cycles, so there are two complements, $\langle t \rangle$ and $\langle t' \rangle$. In $\langle (1\,2\,3\,4), (1\,3) \rangle$ they are $\langle (1\,3) \rangle$ and $\langle (2\,4) \rangle$, and $(1\,2\,3\,4)(1\,3)(1\,2\,3\,4)^{-1} = (2\,4)$, so they are conjugate in $K$. For $A_4$ see Exercise 1, and for $S_4$ the example [[grp.products.eg-complements-of-klein-in-s4]].

**Techniques.** [[tech.apply-dedekind-modular-law]].

**Where else.** The bijection between subgroups above $N$ and subgroups of a complement is part 1 of [[grp.products.semidirect-intermediate-subgroups]]; the same Dedekind step proves [[grp.cosets.dedekind-intermediate]].

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.06 form=compute marking=rule level=2 check=attacked -->
**Exercise 6.** Let $n \ge 3$, and let $N = \langle r \rangle$ in $D_n$. Find all complements of $N$, and the number and sizes of their conjugacy classes, for $n$ odd and for $n$ even.

<details>
<summary>Solution</summary>

**Answer.** There are $n$ complements, $\langle r^i s \rangle$ for $0 \le i < n$. For $n$ odd they form one conjugacy class. For $n$ even they form two classes of $n/2$: the $\langle r^i s \rangle$ with $i$ even, and those with $i$ odd.

*The complements.* $D_n / N$ has order $2$ and is generated by $sN$. By [[grp.products.split-iff-section]] the complements are the images of homomorphic sections, and a homomorphism from a group of order $2$ is fixed by the image of its generator, which may be any element $x$ with $x^2 = e$ ([[grp.homs.homs-from-cyclic]]). For a section, $x$ must lie in the coset $sN = \lbrace r^i s \rbrace$. Every $r^i s$ satisfies $(r^i s)^2 = r^i (s r^i s^{-1}) s^2 = r^i r^{-i} = e$. So there are $n$ sections and $n$ complements $\langle r^i s \rangle$.

In the language of crossed homomorphisms, with $H = \langle s \rangle$ and $\varphi_s(r^i) = r^{-i}$: a crossed homomorphism $d$ is fixed by $d(s) = r^i$, subject to $d(s)\varphi_s(d(s)) = d(s^2) = e$, that is $r^i r^{-i} = e$, which always holds. So $Z^1(H, N)$ has $n$ elements, and $H_d = \langle r^i s \rangle$.

*Classes.* $N$ is abelian, so part 4 of [[grp.products.complements-and-crossed-homomorphisms]] applies. The principal crossed homomorphisms have $\delta_{r^j}(s) = r^j \varphi_s(r^j)^{-1} = r^{2j}$, so $B^1(H, N)$ corresponds to the subgroup $\langle r^2 \rangle$ of $N$. If $n$ is odd, $2$ is invertible modulo $n$ and $\langle r^2 \rangle = N$: one class of $n$. If $n$ is even, $\langle r^2 \rangle$ is the set of even powers, of order $n/2$: two classes of $n/2$, according to the parity of $i$, since $H_d$ and $H_{d'}$ are conjugate exactly when $d'(s) d(s)^{-1}$ is an even power of $r$.

For the regular $n$-gon: when $n$ is odd every axis of reflection passes through a vertex and the midpoint of the opposite side, and all reflections are conjugate; when $n$ is even there are axes through two vertices and axes through two midpoints, and the two kinds are not conjugate.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]], [[tech.split-with-a-section]].

**Where else.** The same count with $C_n$ replaced by any abelian group inverted by an element of order $2$ gives Exercise 20 and [[grp.products.eg-infinite-dihedral-complements]]. For $n$ odd the single class is an instance of [[grp.solvable.schur-zassenhaus]], since $n$ and $2$ are coprime; for $n$ even that theorem says nothing, and indeed there are two classes.

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** For $n = 6$, $7$ and $8$, find the number of complements of $A_n$ in $S_n$ and the number of their conjugacy classes.

<details>
<summary>Solution</summary>

**Answer.** $n = 6$: $30$ complements in $2$ classes. $n = 7$: $126$ in $2$ classes. $n = 8$: $448$ in $2$ classes.

By [[grp.products.eg-complements-of-an-in-sn]] the complements are the subgroups $\langle \tau \rangle$ with $\tau$ an odd involution, one for each $\tau$, and two are conjugate exactly when the involutions have the same cycle type ([[grp.permutations.conjugacy-is-cycle-type]]). An odd involution is a product of $k$ disjoint transpositions with $k$ odd and $2k \le n$. For $6 \le n \le 9$ that allows $k = 1$ and $k = 3$, so two classes. The number with $k$ transpositions is $n! / (2^k\, k!\, (n - 2k)!)$: choose the $2k$ points, then pair them up.

- $n = 6$: $15$ transpositions and $720 / (8 \cdot 6 \cdot 1) = 15$ products of three; total $30$.
- $n = 7$: $21$ and $5040 / (8 \cdot 6 \cdot 1) = 105$; total $126$.
- $n = 8$: $28$ and $40320 / (8 \cdot 6 \cdot 2) = 420$; total $448$.

In each case all complements are isomorphic to $C_2$, yet they fall into two classes, so being conjugate is a strictly finer relation than being isomorphic here.

**Techniques.** None from the registry. The answer is read off from the description of the complements in the example and the count of permutations of a given cycle type.

**Where else.** The two classes for $n = 6$ are exchanged by an automorphism of $S_6$ that is not inner ([[grp.permutations.aut-of-sn]]); for $n = 7, 8$ the classes have different sizes, so no automorphism exchanges them.

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.08 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 8.** True or false? Give a proof or a witness for each.

(a) Let $M \le N$ be normal subgroups of $G$. If $N$ has a complement in $G$ and $M$ has a complement in $N$, then $M$ has a complement in $G$.
(b) Let $N \le K$ be normal subgroups of $G$, with $N \ne \lbrace e \rbrace$ and $K \ne G$. If $N$ has a complement in $G$, then so does $K$.
(c) If $N \trianglelefteq G$ and $G/N$ is infinite cyclic, then $G$ is isomorphic to $N \times \mathbb{Z}$.

<details>
<summary>Solution</summary>

**Answer.** All three are false.

(a) *Witness:* $G = D_4$, $N = \lbrace e, r^2, s, r^2 s \rbrace$ and $M = \langle r^2 \rangle$. Both are normal ($N$ has index $2$, $M$ is the centre). $N$ is complemented in $D_4$ by $\langle rs \rangle$, since $rs \notin N$ and $|N| \cdot 2 = 8$. $M$ is complemented in $N$ by $\langle s \rangle$. But $M$ has no complement in $D_4$: it would have order $4$, and every subgroup of order $4$ contains $r^2$ ([[grp.products.false-complement-passes-to-smaller-normal]]). The natural candidate, the product of $\langle s \rangle$ and $\langle rs \rangle$, is $\lbrace e, s, rs, s \cdot rs \rbrace = \lbrace e, s, rs, r^3 \rbrace$ (using $s r s = r^{-1}$), which is not a subgroup since $(r^3)^2 = r^2$ is missing.

(b) *Witness:* $G = C_4 \times C_2$, written additively, $N = \lbrace 0 \rbrace \times C_2$ and $K = \lbrace (0,0), (2,0), (0,1), (2,1) \rbrace$. Then $N$ is complemented by $C_4 \times \lbrace 0 \rbrace$. A complement of $K$ has order $2$, but the three elements of order $2$, namely $(2, 0)$, $(0, 1)$, $(2, 1)$, all lie in $K$. With the conditions $N \ne \lbrace e \rbrace$ and $K \ne G$ no group of order below $8$ is a witness; the script checks the groups of order at most $7$. Without the condition on $N$, $C_4$ with $N = \lbrace e \rbrace$ is a witness.

(c) *Witness:* let $G = \mathbb{Z}/3 \rtimes_\varphi \mathbb{Z}$ with $\varphi_k(x) = (-1)^k x$ ([[grp.products.semidirect-product]]), so $(x, k)(y, l) = (x + (-1)^k y,\ k + l)$, and $N = \mathbb{Z}/3 \times \lbrace 0 \rbrace$. The projection to the second coordinate is a surjective homomorphism onto $\mathbb{Z}$ with kernel $N$, so $G/N \cong \mathbb{Z}$. But $(1, 0)(0, 1) = (1, 1)$ and $(0, 1)(1, 0) = (2, 1)$, so $G$ is not abelian, while $N \times \mathbb{Z}$ is. What is true is $G \cong N \rtimes \mathbb{Z}$ ([[grp.products.infinite-cyclic-quotient-splits]]): the quotient decides that the extension splits, not that it is direct.

**Techniques.** [[tech.search-the-small-groups-first]], [[tech.rule-out-a-complement-by-element-orders]].

**Where else.** Part (a) is the reason complements in a chain of normal subgroups cannot simply be multiplied; when they can, the result is [[grp.products.semidirect-iterated]]. Part (c) contrasts with [[grp.products.semidirect-direct-iff-trivial-action]].

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.09 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 9.** (a) Find a group $G$ of the smallest possible order with a normal subgroup $N$ whose complements fall into exactly two conjugacy classes of different sizes. Show that no smaller group will do.

(b) Find a group $G$ of the smallest possible order with a normal subgroup $N$ and a complement $H$ of $N$ such that $H \cong N$ but $H$ is not normal. Show that no smaller group will do.

<details>
<summary>Solution</summary>

**Answer.** (a) Order $12$: $D_6$ with $N = \langle r^2, s \rangle$, a copy of $S_3$; its complements form the classes $\lbrace \langle r^3 \rangle \rbrace$ and $\lbrace \langle rs \rangle, \langle r^3 s \rangle, \langle r^5 s \rangle \rbrace$. (b) Order $16$: $C_4 \rtimes_{-1} C_4$, with $N$ the first factor and $H$ the second.

(a) *The example* is Exercise 2(a). *No smaller group.* In an abelian group each conjugacy class of subgroups has one member, so all classes have the same size. The non-abelian groups of order below $12$ are $S_3$, $D_4$, $Q_8$ and $D_5$ ([[grp.classification.order-up-to-7]], [[grp.classification.order-8]], [[grp.classification.order-2p]]). In each, the normal subgroups and their complements are: $S_3$: $A_3$ with one class of three. $D_4$: $\langle r \rangle$ with two classes of two; $\lbrace e, r^2, s, r^2 s \rbrace$ with complements $\langle rs \rangle$, $\langle r^3 s \rangle$, conjugate by $r$, one class; $\lbrace e, r^2, rs, r^3 s \rbrace$ likewise; the centre with none. $Q_8$: no complements (Exercise 1). $D_5$: $\langle r \rangle$ with one class of five (Exercise 6). In all of these, and for the trivial subgroup and the whole group, which have one complement each, the classes of complements all have the same size.

(b) *The example.* In $G = C_4 \rtimes_{-1} C_4$, of order $16$, the subgroups $\widehat{N}$ and $\widehat{H}$ are both cyclic of order $4$, $\widehat{H}$ is a complement of $\widehat{N}$ ([[grp.products.semidirect-structure]]), and $\widehat{H}$ is not normal because the action is not trivial ([[grp.products.semidirect-direct-iff-trivial-action]]). *No smaller group.* If $H \cong N$ is a complement then $|G| = |N|\,|H| = |N|^2$. For $|N| = 1, 2, 3$ this is $1$, $4$ or $9$, and a group of order $1$ or $p^2$ is abelian ([[grp.pgroups.order-p-squared]]), so every subgroup is normal. The next square is $16$.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** Small groups as witnesses also settle [[grp.products.false-complements-conjugate]] and Exercise 8. Part (b) contrasts with $S_3 \times S_3$, where the diagonal subgroup is a non-normal complement of $S_3 \times 1$ isomorphic to it, at order $36$.

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.10 form=prove marking=judged level=1 check=attacked -->
**Exercise 10.** (a) Show that any two non-zero subgroups of the additive group $\mathbb{Q}$ have a non-zero element in common, and deduce that the only subgroups of $\mathbb{Q}$ with a complement are $\lbrace 0 \rbrace$ and $\mathbb{Q}$.
(b) Let $p$ be prime and $k \ge 1$. Show that the only subgroups of $C_{p^k}$ with a complement are the trivial subgroup and the whole group.

<details>
<summary>Solution</summary>

(a) Let $A, B$ be non-zero subgroups, and pick non-zero $x = a/b \in A$ and $y = c/d \in B$ with $a, b, c, d$ integers, all non-zero. Then $ac = (bc)\, x \in A$ and $ac = (ad)\, y \in B$, and $ac \ne 0$. Now let $A$ have a complement $B$. Then $A \cap B = \lbrace 0 \rbrace$, so one of $A$, $B$ is $\lbrace 0 \rbrace$. If $A = \lbrace 0 \rbrace$ we are done; if $B = \lbrace 0 \rbrace$ then $A = A + B = \mathbb{Q}$.

(b) A cyclic group of order $p^k$ has exactly one subgroup of each order dividing $p^k$ ([[grp.foundations.subgroups-of-cyclic]]). A non-trivial subgroup has order $p^j$ with $j \ge 1$, and itself contains a subgroup of order $p$, which must be the unique one, $P$. So any two non-trivial subgroups contain $P$, so they have more than the identity in common, and the argument of (a) applies. $\blacksquare$

The same holds for $\mathbb{Z}$, by [[grp.products.eg-integers-do-not-split]]. A group in which any two non-trivial subgroups have more than the identity in common has no proper non-trivial complemented subgroup at all; $Q_8$ is another such group.

**Techniques.** [[tech.rule-out-a-complement-by-element-orders]] in (b), where every subgroup of order $p$ is the same one; none from the registry in (a), which shows directly that two subgroups meet.

**Where else.** [[grp.pgroups.unique-subgroup-of-order-p]] describes the finite $p$-groups with a unique subgroup of order $p$: the cyclic and the generalised quaternion groups, none of which has a proper non-trivial complemented subgroup. [[grp.products.eg-integers-indecomposable]] is the weaker statement that $\mathbb{Z}$ is not a direct product.

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.11 form=true-false marking=rule level=3 check=attacked,script -->
**Exercise 11.** True or false? *If $N \trianglelefteq G$ and $G/N$ is isomorphic to $\mathbb{Z} \times \mathbb{Z}$, then $N$ has a complement in $G$.*

<details>
<summary>Solution</summary>

**Answer.** False.

*Witness.* Let $G$ be the group of integer matrices

$$M(a, b, c) = \begin{pmatrix} 1 & a & c \\ 0 & 1 & b \\ 0 & 0 & 1 \end{pmatrix}, \qquad a, b, c \in \mathbb{Z},$$

under multiplication. Multiplying out gives $M(a, b, c)\, M(a', b', c') = M(a + a',\ b + b',\ c + c' + a b')$. So $\theta : M(a, b, c) \mapsto (a, b)$ is a surjective homomorphism onto $\mathbb{Z} \times \mathbb{Z}$, and its kernel $N = \lbrace M(0, 0, c) \rbrace$ is normal with $G/N \cong \mathbb{Z} \times \mathbb{Z}$.

Suppose $K$ were a complement. Then $K \cong G/N$ is abelian ([[grp.products.complements-are-isomorphic]]). $K$ contains an element of each coset of $N$, so it contains some $x = M(1, 0, c)$ and some $y = M(0, 1, c')$. But

$$xy = M(1, 1, c + c' + 1), \qquad yx = M(1, 1, c + c'),$$

so $xy \ne yx$, a contradiction.

*Why the argument for $\mathbb{Z}$ does not carry over.* To split $G \to \mathbb{Z} \times \mathbb{Z}$ one would send the two basis elements $(1, 0)$ and $(0, 1)$ to preimages $x$ and $y$; this defines a homomorphism only if $x$ and $y$ commute. Changing $x$ or $y$ by an element of $N$ does not change the commutator $x y x^{-1} y^{-1} = M(0, 0, 1)$, since $N$ is central here, so no choice of preimages succeeds. For a free group of rank $2$ in place of $\mathbb{Z} \times \mathbb{Z}$ there is no relation to satisfy, and every extension splits ([[grp.extensions.free-quotient-splits]]).

**Techniques.** [[tech.choose-a-section-and-measure-its-failure]].

**Where else.** The commutator of lifts that cannot be removed is the commutator pairing of a central extension, [[grp.extensions.commutator-pairing]]; the same group with entries in $\mathbb{F}_p$ is the Heisenberg group [[grp.zoo.heisenberg-p]], where the same computation shows that the centre has no complement.

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $H$ be a complement of $N$ in $G$, with $N$ finite. Prove that the number of conjugates of $H$ in $G$ is $[N : C_N(H)]$, where $C_N(H) = \lbrace n \in N : nh = hn \text{ for all } h \in H \rbrace$. Deduce that it is $|N|$ divided by the number of elements of $N$ fixed by every $\varphi_h : n \mapsto hnh^{-1}$, $h \in H$.

<details>
<summary>Solution</summary>

By [[grp.products.complements-are-isomorphic]], part 3, the conjugates of $H$ in $G$ are the subgroups $nHn^{-1}$ with $n \in N$. Let $N$ act on the set of these conjugates by conjugation. The orbit of $H$ is the whole set, and the stabiliser of $H$ is $N \cap N_G(H) = \lbrace n \in N : nHn^{-1} = H \rbrace$. By [[grp.actions.orbit-stabiliser]] the number of conjugates is the index of this stabiliser in $N$.

*The stabiliser is $C_N(H)$.* If $n$ commutes with every element of $H$ then $nHn^{-1} = H$. Conversely let $nHn^{-1} = H$ and $h \in H$, and look at $c = n h n^{-1} h^{-1}$. Read as $(n h n^{-1})\, h^{-1}$ it is a product of two elements of $H$, so $c \in H$. Read as $n\, (h n^{-1} h^{-1})$ it is a product of two elements of $N$, since $N$ is normal, so $c \in N$. Hence $c \in N \cap H = \lbrace e \rbrace$, and $nh = hn$.

So $H$ has $[N : C_N(H)]$ conjugates. An element $n \in N$ lies in $C_N(H)$ exactly when $\varphi_h(n) = hnh^{-1} = n$ for all $h \in H$, that is, when it is a fixed point of the action; so the number is $|N|$ divided by the number of fixed points, whether or not $N$ is abelian. For abelian $N$ this agrees with part 4 of [[grp.products.complements-and-crossed-homomorphisms]]. $\blacksquare$

**Techniques.** [[tech.act-by-conjugation-on-subgroups]].

**Where else.** The step "normalising and meeting only in $e$ forces commuting" is the argument of [[grp.products.normal-trivial-intersection-commute]]. It is used in the example of $GL_2(\mathbb{F}_3)$ above, and counting conjugates as the index of a normaliser is the first step of [[grp.sylow.counting]].

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.13 form=prove marking=judged level=2 check=attacked -->
**Exercise 13.** Let $p$ be prime. (a) Show that every subgroup of order $p$ of $C_p \times C_p$ has exactly $p$ complements. (b) Show that every subgroup of a finite group $E$ in which every non-identity element has order $p$ and any two elements commute has a complement.

<details>
<summary>Solution</summary>

Such a group, written additively, is a vector space over $\mathbb{F}_p$, and its subgroups are its subspaces ([[grp.pgroups.elementary-abelian]]).

(a) $C_p \times C_p$ is a vector space of dimension $2$, and a subgroup $L$ of order $p$ is a line. A complement $K$ has order $p$ and meets $L$ only in $0$, so it is a line different from $L$; conversely, for any line $K \ne L$, $L \cap K = 0$ and $|L| \cdot |K| = p^2$, so $K$ is a complement. Each line has $p - 1$ non-zero vectors and any two lines share only $0$, so there are $(p^2 - 1)/(p - 1) = p + 1$ lines, and $p$ of them differ from $L$.

(b) Let $L \le E$, a subspace. Choose a basis of $L$ and extend it to a basis of $E$. Let $K$ be the span of the added vectors. Every vector of $E$ is a combination of the basis, so $E = L + K$; and a vector in $L \cap K$ is a combination of the basis of $L$ and also of the added vectors, so by linear independence it is $0$. So $K$ is a complement of $L$, and since $E$ is abelian, $E = L \oplus K$. $\blacksquare$

More is true: a subspace of dimension $k$ in a space of dimension $n$ has exactly $p^{k(n-k)}$ complements. For instance in $C_2 \times C_2 \times C_2$ every subgroup of order $2$ or $4$ has exactly $4$ complements.

**Techniques.** [[tech.do-linear-algebra-over-fp]].

**Where else.** The same choice of a complementary subspace, made so that it is invariant under a group action, is Maschke's theorem ([[grp.extensions.maschke]]); Exercise 14 builds on (b).

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $G$ be a finite abelian group. Prove that every subgroup of $G$ has a complement if and only if no element of $G$ has order $p^2$ for any prime $p$, that is, if and only if the exponent of $G$ is a product of distinct primes.

<details>
<summary>Solution</summary>

*Only if.* Suppose $x \in G$ has order $p^2$, and let $M = \langle x^p \rangle$, of order $p$. Suppose $M$ had a complement $K$. Then $G = MK$, so $x = mk$ with $m \in M$, $k \in K$, and since $G$ is abelian, $x^p = m^p k^p = k^p$, because $m^p = e$. So $x^p \in M \cap K = \lbrace e \rbrace$, contradicting that $x^p$ has order $p$.

*If.* Write $G = G_{p_1} \times \dots \times G_{p_r}$, where $G_p$ is the set of elements of order a power of $p$ ([[grp.abelian.primary-decomposition]]). By hypothesis every non-identity element of $G_p$ has order $p$, so each $G_p$ is a vector space over $\mathbb{F}_p$. Let $L \le G$ and put $L_p = L \cap G_p$. Every $g \in L$ is $\prod_p g_p$ with $g_p \in G_p$, and each $g_p$ is a power of $g$: if $g_p$ has order $p^a$ and the other components have order prime to $p$, an integer $u$ with $u \equiv 1$ modulo $p^a$ and $u \equiv 0$ modulo the orders of the other components ([[grp.products.crt-congruences]]) gives $g^u = g_p$. So $g_p \in L_p$, and $L = \prod_p L_p$. By Exercise 13(b), each $L_p$ has a complement $K_p$ in $G_p$. Put $K = \prod_p K_p$. Then $LK \supseteq L_p K_p = G_p$ for every $p$, so $LK = G$. If $g \in L \cap K$, its component $g_p$ lies in $L_p$ (by what was shown) and in $K_p$ (likewise, for $K$), so $g_p \in L_p \cap K_p = \lbrace e \rbrace$ for each $p$, and $g = e$. So $K$ is a complement of $L$. $\blacksquare$

So these are exactly the finite abelian groups that are direct products of elementary abelian groups for distinct primes, such as $C_6$, $C_2 \times C_2 \times C_3$ or $C_{30}$, while $C_4$, $C_2 \times C_4$ and $C_9$ fail.

**Techniques.** [[tech.argue-one-prime-at-a-time]], [[tech.do-linear-algebra-over-fp]].

**Where else.** The step "$x^p$ would lie in the complement" is the abelian form of [[tech.rule-out-a-complement-by-element-orders]], as in Exercise 10(b). For a subgroup $L$ that need not be normal, call a subgroup $K$ a complement of $L$ when $LK = G$ and $L \cap K = \lbrace e \rbrace$; this extends [[grp.products.complement]], which asks $L$ to be normal. Groups, abelian or not, in which every subgroup has a complement in this wider sense are called complemented groups. Elementary abelian Sylow subgroups do not suffice for a non-abelian group: in $A_4$ a subgroup of order $2$, which is not normal, would need a complement in this sense, of order $6$, and $A_4$ has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]).

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.15 form=prove marking=judged level=2 check=attacked -->
**Exercise 15.** Let $G$ be a finite group and $N \trianglelefteq G$ such that $G/N$ is cyclic of order $m$ with $\gcd(m, |N|) = 1$. Prove that $N$ has a complement in $G$. Deduce that a normal subgroup of prime index $p$ whose order is not divisible by $p$ has a complement.

<details>
<summary>Solution</summary>

Choose $x \in G$ with $xN$ a generator of $G/N$, and let $a$ be the order of $x$. Since $x^a = e$, $(xN)^a = N$, so the order $m$ of $xN$ divides $a$; write $a = mb$. The element $x^m$ lies in $N$, because $(xN)^m = N$, and it has order $b$, because $(x^m)^j = e$ exactly when $a = mb$ divides $mj$. So $b$ divides $|N|$ by Lagrange's theorem ([[grp.cosets.lagrange]]), and $\gcd(b, m) = 1$.

Put $y = x^b$. Its order is $a / \gcd(a, b) = mb / b = m$ ([[grp.foundations.order-of-power]]), and $yN = (xN)^b$ generates $G/N$ because $\gcd(b, m) = 1$. If $y^k \in N$ then $(yN)^k = N$, so $m$ divides $k$ and $y^k = e$; so $\langle y \rangle \cap N = \lbrace e \rbrace$. Finally $|\langle y \rangle| \cdot |N| = m |N| = |G|$, so $\langle y \rangle$ is a complement ([[grp.products.semidirect-finite-criterion]]).

For the second statement: a group of prime order $p$ is cyclic, and $\gcd(p, |N|) = 1$ when $p$ does not divide $|N|$. $\blacksquare$

*Example.* In $C_{12}$, written additively, with $N = \langle 4 \rangle$ of order $3$: $x = 1$ has order $12$, $xN$ has order $4$, $b = 3$, and $y = 3$ generates the complement $\langle 3 \rangle$ of order $4$.

The prime index case can also be done with an element of order $p$: by Cauchy's theorem ([[grp.actions.cauchy]]) $G$ has one, and it cannot lie in $N$, so it generates a complement.

**Techniques.** [[tech.recognise-a-product-from-inside]].

**Where else.** This is the case of a cyclic quotient of [[grp.solvable.schur-zassenhaus]]. Without the coprimality the statement fails, as $C_4$ shows ([[grp.products.false-cyclic-quotient-splits]]); and for an infinite cyclic quotient no coprimality is needed ([[grp.products.infinite-cyclic-quotient-splits]]).

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.16 form=compute marking=rule level=2 check=attacked -->
**Exercise 16.** Let $D = \lbrace m / 2^j : m \in \mathbb{Z},\ j \ge 0 \rbrace$, the dyadic rationals, and let $G$ be the group of maps $f_{k, b} : D \to D$, $x \mapsto 2^k x + b$, with $k \in \mathbb{Z}$ and $b \in D$, under composition. Let $N = \lbrace f_{0, b} : b \in D \rbrace$ be the translations.

(a) Show that $N$ is normal and $G/N \cong \mathbb{Z}$.
(b) Find a complement of $N$, and the action of it on $N$ by conjugation.
(c) Find all complements of $N$ and the number of conjugacy classes.

<details>
<summary>Solution</summary>

**Answer.** (b) $\langle f_{1, 0} \rangle$, the maps $x \mapsto 2^k x$; conjugation by $f_{1,0}$ sends the translation by $b$ to the translation by $2b$, so $G \cong D \rtimes \mathbb{Z}$ with $1 \in \mathbb{Z}$ acting by doubling. (c) The complements are $\langle f_{1, b} \rangle$, one for each $b \in D$, and they form a single conjugacy class.

(a) Composition gives $f_{k, b} \circ f_{l, c} = f_{k + l,\ 2^k c + b}$, so $\lambda : f_{k, b} \mapsto k$ is a homomorphism $G \to \mathbb{Z}$. It is surjective, and its kernel is $N$. So $N$ is normal, being a kernel, and $G/N \cong \mathbb{Z}$ ([[grp.homs.first-isomorphism]]).

(b) $\lambda(f_{1, 0}) = 1$ generates $\mathbb{Z}$, so $\langle f_{1, 0} \rangle$ is a complement by [[grp.products.infinite-cyclic-quotient-splits]]. And $f_{1, 0} \circ f_{0, b} \circ f_{1, 0}^{-1}$ sends $x$ to $2(x/2 + b) = x + 2b$.

(c) By the same theorem, the complements are the subgroups $\langle y \rangle$ with $\lambda(y) = \pm 1$. Replacing $y$ by $y^{-1}$ if needed, $y = f_{1, b}$ for some $b \in D$. A complement maps isomorphically onto $\mathbb{Z}$ under $\lambda$, so it contains exactly one element with $\lambda = 1$; hence different $b$ give different complements. Conjugating by a translation: $f_{0, c} \circ f_{1, 0} \circ f_{0, -c}$ sends $x$ to $2(x - c) + c = 2x - c$, that is, it is $f_{1, -c}$. Taking $c = -b$ shows that $\langle f_{1, b} \rangle$ is conjugate to $\langle f_{1, 0} \rangle$. So there is one class.

Geometrically, $f_{1, b}$ fixes exactly the point $-b$, and $\langle f_{1, b} \rangle$ is the set of maps $x \mapsto 2^k (x + b) - b$, the scalings centred at $-b$; the translations move the centre anywhere in $D$. In the language of crossed homomorphisms, a crossed homomorphism from $\mathbb{Z}$ is fixed by its value on $1$, which may be anything, and the principal ones have values $c - 2c = -c$, also anything; so $Z^1 = B^1$.

**Techniques.** [[tech.show-normal-as-a-kernel]].

**Where else.** The same group is the Baumslag–Solitar group with one relation $t a t^{-1} = a^2$, a standard example in [[grp.free.presentation]]; the single class here is not forced by the quotient being infinite cyclic. In $G = \mathbb{Z} \times C_2$ with $N = \lbrace 0 \rbrace \times C_2$, so that $G/N \cong \mathbb{Z}$, the subgroups $\langle (1, 0) \rangle$ and $\langle (1, 1) \rangle$ are both complements of $N$, by [[grp.products.infinite-cyclic-quotient-splits]], and they are different subgroups of an abelian group, so they are not conjugate. (In [[grp.products.eg-infinite-dihedral-complements]] there are also two classes, but there the infinite cyclic group is the normal subgroup and the quotient has order $2$.)

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.17 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 17.** Here is the proof that, for $N \trianglelefteq G$ with a complement $H$ and a map $d : H \to N$, the set $H_d = \lbrace d(h) h : h \in H \rbrace$ is closed under multiplication exactly when $d(hk) = d(h)\, \varphi_h(d(k))$ for all $h, k \in H$, where $\varphi_h(n) = hnh^{-1}$. One step is missing. Supply it, with its reason.

> 1. Let $h, k \in H$. Then $(d(h) h)(d(k) k) = d(h)\, (h\, d(k)\, h^{-1})\, hk = d(h)\, \varphi_h(d(k)) \cdot hk$, where $d(h)\, \varphi_h(d(k)) \in N$ and $hk \in H$.
> 2. ...
> 3. So the product of any two elements of $H_d$ lies in $H_d$ if and only if $d(hk) = d(h)\, \varphi_h(d(k))$ for all $h, k \in H$.

<details>
<summary>Solution</summary>

**The missing step.** *The element $d(h)\, \varphi_h(d(k)) \cdot hk$ lies in $H_d$ if and only if $d(hk) = d(h)\, \varphi_h(d(k))$.*

*Reason.* If $d(hk) = d(h)\varphi_h(d(k))$, the element equals $d(hk)\, hk$, which is in $H_d$. Conversely, suppose it lies in $H_d$, so that $d(h)\varphi_h(d(k)) \cdot hk = d(l)\, l$ for some $l \in H$. Both sides are written as an element of $N$ times an element of $H$, and since $N \cap H = \lbrace e \rbrace$, such a factorisation is unique ([[grp.products.semidirect-unique-factorisation]]): from $m h' = m' h''$ follows $m'^{-1} m = h'' h'^{-1} \in N \cap H$. Hence $l = hk$ and $d(l) = d(h)\varphi_h(d(k))$, that is $d(hk) = d(h)\varphi_h(d(k))$.

Without the step, step 3 would only follow in one direction: the product would visibly lie in $H_d$ when the identity holds, but nothing would rule out its being $d(l)\, l$ for some other $l$.

**Techniques.** [[tech.choose-a-section-and-measure-its-failure]].

**Where else.** This is the computation in Proof A of [[grp.products.complements-and-crossed-homomorphisms]]; the same use of unique factorisation identifies the multiplication of [[grp.products.internal-semidirect-product]].

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.18 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 18.** The following argument claims to show that if $N \trianglelefteq G$ has a complement $H$, then $G \cong N \times H$. Exactly one step is wrong. Which, and why?

> 1. Every $g \in G$ is $nh$ for exactly one pair $(n, h) \in N \times H$.
> 2. So the maps $\rho : G \to N$, $\rho(nh) = n$, and $\pi_H : G \to H$, $\pi_H(nh) = h$, are well defined.
> 3. $\pi_H$ is a homomorphism with kernel $N$.
> 4. $\rho$ is a homomorphism, since $\rho(nh \cdot n'h') = \rho(nn' \cdot hh') = nn' = \rho(nh)\,\rho(n'h')$.
> 5. So $g \mapsto (\rho(g), \pi_H(g))$ is a homomorphism $G \to N \times H$, and by step 1 it is a bijection; hence $G \cong N \times H$.

<details>
<summary>Solution</summary>

**Answer.** Step 4.

The product $nh \cdot n'h'$ is not $nn' \cdot hh'$: moving $h$ past $n'$ changes $n'$ into $hn'h^{-1}$, so

$$nh \cdot n'h' = n\, (h n' h^{-1})\, hh', \qquad \rho(nh \cdot n'h') = n\, \varphi_h(n') .$$

This equals $nn'$ for all choices exactly when $\varphi_h$ is the identity for every $h \in H$. A witness: in $S_3$ with $N = A_3$, $H = \langle (2\,3) \rangle$ and $r = (1\,2\,3)$, $\rho(r (2\,3)) = r$, but $(r (2\,3))^2 = e$, so $\rho$ would send the product to $e \ne r^2 = \rho(r(2\,3))\,\rho(r(2\,3))$.

Steps 1, 2 and 3 are correct ([[grp.products.semidirect-unique-factorisation]]), and step 5 would be correct if step 4 were. The map $\rho$, built from the given complement $H$, is a homomorphism only when $H$ is normal, that is, when $N$ is a direct factor with direct complement $H$; it is then the retraction that [[grp.products.retraction-gives-direct-factor]] asks for. That $N$ is a direct factor is not enough: in $S_3 \times S_3$ with $N = S_3 \times 1$ and $H$ the diagonal subgroup, $N$ is a direct factor, but $H$ does not commute with $N$ and $\rho$ is not a homomorphism.

**Techniques.** None from the registry. The flaw is found by multiplying two elements in the form $nh$ and comparing.

**Where else.** The same flaw underlies [[grp.products.false-complemented-is-direct-factor]]; the correct multiplication rule is the content of [[grp.products.internal-semidirect-product]].

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.19 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 19.** Let $N$ be a subgroup of the centre $Z(G)$ and let $H$ be a complement of $N$ in $G$. The lines below, put in the right order, prove that $H$ is normal and that $G$ is the internal direct product of $N$ and $H$. Two lines do not belong. Give the order.

- A. Let $g \in G$. Since $NH = G$, write $g = nh$ with $n \in N$ and $h \in H$.
- B. Since $n$ is central, $n\, (h k h^{-1})\, n^{-1} = h k h^{-1}$, and this lies in $H$.
- C. For every $k \in H$, $g k g^{-1} = n\, (h k h^{-1})\, n^{-1}$.
- D. Hence $g H g^{-1} \subseteq H$ for every $g \in G$, so $H$ is normal in $G$.
- E. Since $h$ is central, $h k h^{-1} = k$.
- F. $N$ is normal, being contained in the centre, and $H$ is normal by the line before; with $NH = G$ and $N \cap H = \lbrace e \rbrace$, $G$ is the internal direct product of $N$ and $H$.
- G. Since $H \cong G/N$ and $G/N$ is abelian, $H$ is abelian.

<details>
<summary>Solution</summary>

**Answer.** A, C, B, D, F. Lines E and G do not belong.

A introduces $n$ and $h$; C expresses conjugation by $g$ through them; B removes $n$ because it is central; D concludes that $H$ is normal; F combines this with the normality of $N$. Line E is false in general: $h$ is an element of $H$, which need not be central. Line G is false in general: $G/N$ need not be abelian (for $G = C_2 \times S_3$ and $N = C_2 \times 1$, $G/N \cong S_3$).

So a central subgroup with a complement is a direct factor; in particular in an abelian group every complemented subgroup is a direct factor.

**Techniques.** [[tech.recognise-a-product-from-inside]].

**Where else.** Contrast [[grp.products.false-complemented-is-direct-factor]], where $N$ is not central. The same conclusion, from a different hypothesis, is [[grp.products.retraction-gives-direct-factor]]; and [[grp.extensions.central-coprime-is-direct]] supplies the complement when the orders are coprime.

</details>

<!-- unit: kind=exercise id=x.grp.products.complements-and-splitting.20 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 20.** Let $N$ be a finite abelian group, $\alpha$ an automorphism of $N$ with $\alpha^2 = \mathrm{id}$, and $G = N \rtimes C_2$ with the generator of $C_2$ acting as $\alpha$.

(a) For $N = C_4$ and $N = V_4$, and every possible $\alpha$, count the complements of $N$ in $G$ and their conjugacy classes. Tabulate.
(b) Guess formulas, in terms of $\alpha$, for the number of complements and the number of classes.
(c) Test your guess on $N = C_8$, with $\alpha$ multiplication by $t = 1, 3, 5, 7$.
(d) Prove it.

<details>
<summary>Solution</summary>

Write $N$ additively and $C_2 = \lbrace e, s \rbrace$.

(a) and (c). The automorphisms of order dividing $2$ are: for $C_4$, multiplication by $1$ or $3$; for $V_4$, the identity and the three swaps of two non-identity elements, which fix the third (the involutions of $\operatorname{Aut}(V_4) \cong S_3$; all three give isomorphic groups and the same counts); for $C_8$, multiplication by $1$, $3$, $5$ or $7$. Counting complements by listing the subgroups of order $2$ that miss $N$ (the script does this) gives:

| $N$ | $\alpha$ | $G$ | Complements | Classes |
|---|---|---|---|---|
| $C_4$ | $x \mapsto x$ | $C_4 \times C_2$ | $2$ | $2$ |
| $C_4$ | $x \mapsto 3x$ | $D_4$ | $4$ | $2$ |
| $V_4$ | identity | $C_2 \times C_2 \times C_2$ | $4$ | $4$ |
| $V_4$ | a swap | $D_4$ | $2$ | $1$ |
| $C_8$ | $x \mapsto x$ | $C_8 \times C_2$ | $2$ | $2$ |
| $C_8$ | $x \mapsto 3x$ | order $16$ | $4$ | $1$ |
| $C_8$ | $x \mapsto 5x$ | order $16$ | $2$ | $1$ |
| $C_8$ | $x \mapsto 7x$ | $D_8$ | $8$ | $2$ |

(b) A complement is $\langle (x, s) \rangle$ for an element $(x, s)$ of order $2$, and $(x, s)^2 = (x + \alpha(x), e)$. So the guess: the number of complements is the number of $x \in N$ with $x + \alpha(x) = 0$, and the number of classes is that number divided by the size of $\lbrace y - \alpha(y) : y \in N \rbrace$. For $C_8$ with $t = 3$: $4x = 0$ has $4$ solutions, and $\lbrace y - 3y \rbrace = \lbrace -2y \rbrace$ has $4$ elements, so $1$ class, as in the table. With $t = 5$: $6x = 0$ has $2$ solutions, $\lbrace -4y \rbrace$ has $2$ elements, $1$ class. With $t = 7$: all $8$ elements satisfy $8x = 0$, $\lbrace -6y \rbrace$ has $4$ elements, $2$ classes. With $t = 1$: $2x = 0$ has $2$ solutions and $\lbrace 0 \rbrace$ has one element, $2$ classes.

(d) By [[grp.products.complements-and-crossed-homomorphisms]], the complements correspond to the crossed homomorphisms $d : C_2 \to N$. Such a $d$ has $d(e) = 0$ and is fixed by $x = d(s)$; the only condition that is not automatic is the one for the pair $(s, s)$: $0 = d(s^2) = d(s) + \alpha(d(s))$. So $Z^1$ is in bijection with $\lbrace x : x + \alpha(x) = 0 \rbrace$, the kernel of $1 + \alpha$. The principal ones are $\delta_y(s) = y - \alpha(y)$, the image of $1 - \alpha$. By part 4 of the theorem, classes correspond to the quotient $\ker(1 + \alpha) / \operatorname{im}(1 - \alpha)$. $\blacksquare$

*What else a reader might find.* The trivial action gives the most classes, each of size one, because $B^1 = 0$: the complements are then the graphs of the homomorphisms $C_2 \to N$. The same group can be written in two ways with different counts: $D_4$ is $C_4 \rtimes C_2$ with four complements of $C_4$ and $V_4 \rtimes C_2$ with two complements of $V_4$; the number belongs to the pair $(G, N)$, not to $G$. Replacing $C_2$ by a cyclic group of order $m$ generated by $t$, the same argument gives $\ker(1 + \alpha + \dots + \alpha^{m-1}) / \operatorname{im}(1 - \alpha)$ ([[grp.extensions.h1-of-cyclic]]). When $|N|$ is odd, $1 + \alpha$ and $1 - \alpha$ split $N$ into the parts where $\alpha$ is $1$ and $-1$, the quotient is trivial, and there is always one class, as [[grp.solvable.schur-zassenhaus]] predicts.

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** Exercise 6 is the case $N = C_n$, $\alpha = -1$. The first cohomology of a cyclic group is computed in general in [[grp.extensions.h1-of-cyclic]].

</details>

## Techniques in this lesson

**[[tech.split-with-a-section]]: show that a surjection splits by building a homomorphism back.** The theorem [[grp.products.split-iff-section]] turns finding a complement into finding a homomorphic section. Used in Proof A of [[grp.products.infinite-cyclic-quotient-splits]] (lift a generator of an infinite cyclic quotient), in Exercise 4 (the section of $S_4 \to S_3$) and in Exercise 6 (sections of $D_n \to C_2$). Where else: [[grp.extensions.free-quotient-splits]]; [[grp.products.semidirect-by-retraction]], where the section becomes an idempotent endomorphism.

**[[tech.choose-a-section-and-measure-its-failure]]: pick representatives and record how far they are from a homomorphism.** Used in Proof B of [[grp.products.complements-and-crossed-homomorphisms]], where measuring every section against the one given by $H$ produces the crossed rule; in Exercise 17 (the same computation, with the uniqueness step to supply); and in Exercise 11, where the commutator of two lifts measures the failure and does not change when the lifts do. Where else: factor sets, [[grp.extensions.factor-set]]; the transfer, [[grp.extensions.transfer]].

**[[tech.recognise-a-product-from-inside]]: a normal subgroup and a subgroup meeting it only in $e$ and filling the group give a semidirect product, direct if both are normal.** Used in both proofs of [[grp.products.retraction-gives-direct-factor]], in Exercise 15 (a cyclic subgroup of the right order missing $N$) and in Exercise 19 (a complement of a central subgroup is normal). Where else: [[grp.products.internal-direct-product]]; [[grp.products.internal-semidirect-product]].

**[[tech.apply-dedekind-modular-law]]: intersect a factorisation with a subgroup containing one factor.** Used in the proof of [[grp.products.complements-in-intermediate-and-quotient]] and in Exercise 5. Where else: [[grp.products.semidirect-intermediate-subgroups]]; [[grp.cosets.dedekind-intermediate]].

**[[tech.show-normal-as-a-kernel]]: exhibit a subgroup as the kernel of a homomorphism.** Used in Proof A of [[grp.products.retraction-gives-direct-factor]] (the kernel of a retraction), in the witness to [[grp.products.false-retraction-without-normality]] (whose kernel $A_3$ is the other factor), in [[grp.products.eg-infinite-dihedral-complements]] and in Exercise 16 (the translations). Where else: [[grp.homs.kernel-normal]]; the alternating group as the kernel of the sign, [[grp.permutations.alternating-group]].

**[[tech.rule-out-a-complement-by-element-orders]]: the elements a complement would need already lie in $N$.** Used in the pair (Case 1), in [[grp.products.false-cyclic-quotient-splits]] and [[grp.products.false-centre-has-complement]], and in Exercises 1, 2(b), 3, 8 and 10(b). Where else: [[grp.products.false-nonsimple-groups-split]]; the quaternion groups in [[grp.zoo.q8]].

**[[tech.map-into-a-product-by-components]]: a homomorphism into a product is a pair of homomorphisms.** Used in Proof B of [[grp.products.retraction-gives-direct-factor]], with the retraction and the quotient map as the two components. Where else: [[grp.products.product-universal-property]]; [[grp.products.crt]].

**[[tech.extend-from-a-free-basis]]: a homomorphism out of a free group may send the basis anywhere.** Used in Proof A of [[grp.products.infinite-cyclic-quotient-splits]], with the free group of rank $1$. Exercise 11 shows its limit: out of the free abelian group $\mathbb{Z} \times \mathbb{Z}$ the images must commute, which fails in a non-abelian target. Where else: [[grp.extensions.free-quotient-splits]]; [[grp.free.free-group]].

**[[tech.pin-down-a-map-by-generator-images]]: a homomorphism is fixed by the images of generators, and a generator of finite order has few possible images.** Used in Exercise 6, where a section of $D_n \to C_2$ is fixed by the image of $sN$, an element of order dividing $2$ in the coset $sN$. Where else: [[grp.homs.homs-from-cyclic]]; [[grp.homs.aut-of-cyclic]].

**[[tech.act-by-conjugation-on-subgroups]]: count conjugates of a subgroup as the index of its normaliser.** Used in Exercise 12 and, through it, in [[grp.products.eg-quaternion-in-sl2-and-gl2-f3]]. Where else: [[grp.sylow.counting]]; [[grp.actions.orbit-stabiliser]].

**[[tech.do-linear-algebra-over-fp]]: an elementary abelian group is a vector space.** Used in Exercises 13 and 14 (extend a basis of a subspace to one of the whole space). Where else: [[grp.pgroups.elementary-abelian]]; [[grp.products.aut-of-elementary-abelian]].

**[[tech.argue-one-prime-at-a-time]]: split a finite abelian group into primary parts.** Used in Exercise 14. Where else: [[grp.abelian.primary-decomposition]]; [[grp.products.crt-prime-powers]].

**[[tech.search-the-small-groups-first]].** Used in Exercises 8 and 9 and for the minimality claims of [[grp.products.false-complements-conjugate]] and [[grp.products.false-complement-passes-to-smaller-normal]]. Where else: [[grp.zoo.counterexamples]].

**[[tech.tabulate-and-guess]].** Used in Exercise 20. Where else: the counts of complements of $A_n$ in Exercise 7 invite the same treatment.

**[[tech.drop-a-hypothesis]]: remove a hypothesis and look for a witness.** Used in [[grp.products.false-cyclic-quotient-splits]] (drop "infinite") and [[grp.products.false-retraction-without-normality]] (drop "normal"); [[grp.products.false-subgroups-of-semidirect-split]] drops "$N \le K$" from part 1 of [[grp.products.complements-in-intermediate-and-quotient]]. Where else: [[grp.products.false-one-normal-suffices]].

Exercises 7 and 18 use none of these techniques, and Exercise 10(a) uses none; each says so in its solution, with what it uses in its place.

## Connections

- **What the lesson uses.** The internal semidirect product and its unique factorisation ([[grp.products.internal-semidirect-product]], [[grp.products.semidirect-unique-factorisation]]), from which the description of complements as transversals that are subgroups comes; the retraction criterion of that lesson ([[grp.products.semidirect-by-retraction]]), in Proof B on sections; Dedekind's law ([[grp.cosets.dedekind-law]]) for subgroups and quotients; and homomorphisms out of cyclic groups ([[grp.homs.homs-from-cyclic]]) for infinite cyclic quotients.
- **Equivalent forms.** Complements, homomorphic sections of $G \to G/N$ and idempotent endomorphisms with kernel $N$ are one notion in three forms ([[grp.products.split-iff-section]], [[grp.products.semidirect-by-retraction]]). Normal complements, retractions onto $N$ and direct factors are another ([[grp.products.retraction-gives-direct-factor]]; the same statement for extensions is [[grp.extensions.retraction-gives-direct-product]]). The theorem on crossed homomorphisms is, word for word, the statement that complements are classified by derivations and their classes by the first cohomology group, [[grp.extensions.complements-and-h1]].
- **What generalises it.** The Schur–Zassenhaus theorem ([[grp.solvable.schur-zassenhaus]]) guarantees a complement, and conjugacy of all complements, when $|N|$ and $[G:N]$ are coprime; Exercise 15 is its cyclic case and Exercise 6 for $n$ odd illustrates the conjugacy. The theorem on infinite cyclic quotients is the rank-one case of [[grp.extensions.free-quotient-splits]]. A split extension is a special extension ([[grp.extensions.extension]]); factor sets ([[grp.extensions.factor-set]]) measure non-split extensions as crossed homomorphisms measure complements.
- **What uses it.** The next lessons classify semidirect products: when two of them are isomorphic ([[grp.products.semidirect-isomorphism-criterion]]) the answer depends on which complements are conjugate, and the holomorph ([[grp.products.holomorph]]) and the wreath product ([[grp.products.wreath-product]]) are built as split extensions. Burnside's normal complement theorem ([[grp.extensions.burnside-normal-complement]]) finds, for a Sylow subgroup $P$, a normal subgroup $K$ with $G = K \rtimes P$, that is, a retraction of $G$ onto the subgroup $P$, which is not normal, as in [[grp.products.false-retraction-without-normality]].
- **What it is easily confused with.** A subgroup isomorphic to $G/N$ need not be a complement (Case 1 of the pair). Complements are isomorphic but need not be conjugate ([[grp.products.false-complements-conjugate]]). A complemented normal subgroup need not be a direct factor ([[grp.products.false-complemented-is-direct-factor]]), and a retraction onto a non-normal subgroup gives only a semidirect product ([[grp.products.false-retraction-without-normality]]). Being complemented passes up and to quotients, not down ([[grp.products.false-complement-passes-to-smaller-normal]]). A retraction onto the normal subgroup $N$ makes $N$ a direct factor, while an idempotent endomorphism with kernel $N$, a retraction onto the complement, gives only $G = N \rtimes H$ ([[grp.products.semidirect-by-retraction]]).
- No connection was looked for outside group theory, beyond the remark that Exercise 13 is the existence of complementary subspaces in linear algebra.

## Check record

**Attack.** One round so far. In round 1 an attacker read the whole lesson, re-derived the proofs and solutions, and checked the concrete claims by brute force over all subgroups (including every minimality claim, over all groups of order at most $7$ and over $D_4$ and $C_4 \times C_2$). Every unit is therefore marked `attacked`. It raised fifteen objections: one error, one gap, three unclear points and ten nits. All fifteen were accepted and fixed; none is open and no unit is disputed.

*Round 1.*

1. x.grp.products.complements-and-splitting.16, **error.** The Where else cited the infinite dihedral group as an infinite cyclic quotient that splits with more than one class, but there the infinite cyclic group is the normal subgroup and the quotient has order $2$. Fixed: the witness is now $\mathbb{Z} \times C_2$ over $\lbrace 0 \rbrace \times C_2$, with the two non-conjugate complements $\langle (1, 0) \rangle$ and $\langle (1, 1) \rangle$, and the infinite dihedral group is mentioned with its roles stated correctly.
2. grp.products.eg-quaternion-in-sl2-and-gl2-f3, **gap.** The example counted eight complements and showed that the class of $H$ has four, but did not show that the other four form one class. Fixed: added that $C_Q(H') = \lbrace \pm I \rbrace$, so by Exercise 12 the class of $H'$ has four members, disjoint from the class of $H$; the script now asserts $C_Q(H')$ and the size of the class of $H'$.
3. x.grp.products.complements-and-splitting.04, unclear. The answer to "what $s$ does to the swap of $P_1$ and $P_3$" depended on the section chosen, and the solution gave only $(1\,3)$. Fixed: the question now asks for the section whose image fixes $4$, and the solution says that the sections with images $\mathrm{Stab}(2)$, $\mathrm{Stab}(4)$ give $(1\,3)$ and those with images $\mathrm{Stab}(1)$, $\mathrm{Stab}(3)$ give $(2\,4)$; the script asserts all four.
4. x.grp.products.complements-and-splitting.05, unclear. The solution implied that $K \cap \mathrm{Stab}(4)$ fails for two of the subgroups of order $8$; it does not. Fixed: the solution now gives $\langle (2\,3) \rangle$ and $\langle (1\,2) \rangle$ from the same intersection and says why the table's entry $\langle (1\,4) \rangle$ is also correct; the script asserts both intersections.
5. x.grp.products.complements-and-splitting.14, unclear. The remark on complemented groups and on $A_4$ used "complement" for non-normal subgroups, which the definition does not cover. Fixed: the remark now defines a complement of an arbitrary subgroup and says that it extends [[grp.products.complement]].
6. x.grp.products.complements-and-splitting.12, nit. The statement assumed $N$ abelian for a deduction that the solution proves without it. Fixed: the hypothesis is removed from the statement, and the action $\varphi_h$ is named there.
7. x.grp.products.complements-and-splitting.18, nit. The solution said $\rho$ exists only when $N$ is a direct factor; it is a homomorphism exactly when the given $H$ is normal, and $N$ being a direct factor is not sufficient. Fixed, with the witness $S_3 \times S_3$ over $S_3 \times 1$ with $H$ the diagonal, which the script now checks.
8. grp.products.eg-infinite-dihedral-complements and front matter, nit. The zoo unit for $D_\infty$ was cited but not assumed, and the assumes reason for external semidirect products named this example, which does not use one. Fixed: [[grp.zoo.infinite-dihedral]] added to `assumes`; the example removed from that reason.
9. Front matter, assumes [[grp.classification.order-up-to-7]], nit. The reason named the wrong minimality claims and omitted Exercise 9(a). Fixed: it now names the false statement on smaller normal subgroups, Exercise 8(b) and Exercise 9(a).
10. Cauchy's theorem, nit. It was used in Exercises 2(b) and 15 and in grp.products.false-centre-has-complement without being assumed. Fixed: [[grp.actions.cauchy]] added to `assumes` and cited at each use; [[grp.cosets.lagrange]], used by name in Exercise 15, was added as well.
11. x.grp.products.complements-and-splitting.03, nit. The closing remark drew a conclusion about all of $Q_8$ from line (g), which treats only $\langle i \rangle$. Fixed: it now adds the same argument for $\langle j \rangle$ and $\langle k \rangle$ and points to Exercise 1; the script asserts those two cases.
12. x.grp.products.complements-and-splitting.02, nit. Part (a) did not say why a subgroup of order $4$ contains two reflections. Fixed: added that $r^3$ is the only rotation of order $2$, so at least two of the three involutions are reflections; the script asserts it.
13. grp.products.retraction-gives-direct-factor.proof-map-into-the-product, nit. The Uses line omitted the definitions of a retraction and of a direct factor. Fixed: [[grp.products.complement]] and [[grp.products.direct-factor]] added.
14. Front-matter connection from grp.products.complements-in-intermediate-and-quotient, nit. `equivalent-to` was inaccurate, since part 2 is not in the cited theorem. Fixed: the relation is now `uses`, with the reason saying which parts are cited.
15. grp.products.false-centre-has-complement, nit. The aside that $SL_2(\mathbb{F}_3)$ has no subgroup of order $12$ was stated without a reason and is not needed. Fixed: the aside is dropped (and its assertion removed from the script).

**Script.** `checks/complements_and_splitting.py` lists all subgroups of each finite group it uses and asserts the concrete claims of: the pair (both cases); the examples on $A_n$ in $S_n$ for $n = 3, 4, 5$, on $V_4$ in $S_4$, on $D_4$ (including the cycles of the four reflections and the crossed homomorphisms), and on $Q_8$ in $SL_2(\mathbb{F}_3)$ and $GL_2(\mathbb{F}_3)$ (the matrices, the element orders, the four and eight complements, the two classes, $C_Q(H)$ and $C_Q(H')$, the normaliser of order $12$ and the two complements through each subgroup of order $3$); the witnesses to all six false statements, including the minimality claims, by checking every group of order at most $7$ (cyclic groups, $V_4$, $S_3$); and the answers to Exercises 1, 2, 3, 4 (all four sections), 5, 7, 8, 9, 11 (by a symbolic computation with sympy), 18 (including the witness in $S_3 \times S_3$) and 20. These units are marked `script`.

It also asserts instances only, which do not earn the mark: the theorems on sections, on isomorphic complements, on crossed homomorphisms (including the brute-force list of crossed homomorphisms for $D_4$ and $S_4$), on retractions and on subgroups and quotients; the conjugation formulas of the example on the infinite dihedral group for $|k|, |m| \le 6$; Exercise 6 for $3 \le n \le 12$; Exercise 10 for $C_4$, $C_8$, $C_9$, $C_{25}$, $C_{27}$ and two pairs of rationals; Exercise 12 on three groups; Exercise 13 for $p = 2, 3, 5, 7$ and on $C_2^3$; Exercise 14 on fifteen abelian groups; Exercise 15 on three groups, including the example in $C_{12}$; Exercise 16 for a few values of $b$ and $c$, and the two complements in $\mathbb{Z} \times C_2$ on a finite window; and Exercise 19 on $D_6$. Exercise 17 and the unit on $n\mathbb{Z}$ in $\mathbb{Z}$ have nothing finite to compute beyond what is stated; the theorem on infinite cyclic quotients has nothing finite to compute.
