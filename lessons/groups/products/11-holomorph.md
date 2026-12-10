---
id: lesson.grp.products.holomorph
title: The holomorph
cluster: grp.products
state: draft
assumes:
  - id: grp.products.semidirect-product
    reason: The holomorph is defined as the semidirect product of G by Aut(G) for the identity map of Aut(G); the product rule for pairs is used throughout.
  - id: grp.products.semidirect-product-is-a-group
    reason: The definition quotes the identity, the inverse and the order of a semidirect product.
  - id: grp.products.semidirect-structure
    reason: The definition and the proof on automorphisms becoming inner use the two factors inside the product and the conjugation formula of part 5.
  - id: grp.products.semidirect-universal-property
    reason: Proof A of the normaliser theorem obtains the homomorphism from the holomorph to Sym(G) from the two homomorphisms on the factors and condition (*).
  - id: grp.products.semidirect-centre
    reason: Proof A of the theorem on the centre of the holomorph reads off the three conditions for a pair to be central.
  - id: grp.products.semidirect-direct-iff-trivial-action
    reason: Exercise 7(d) decides when the copy of Aut(G) is normal in the holomorph.
  - id: grp.products.semidirect-decomposition
    reason: The normaliser of the translations is written as an internal semidirect product L x| Aut(G), in the sense defined there.
  - id: grp.products.internal-semidirect-product
    reason: The recognition theorem identifies the internal product L x| Aut(G) with the external holomorph, and names the subgroups C_8 x| C_2 in Exercise 17.
  - id: grp.products.semidirect-intermediate-subgroups
    reason: Exercise 17 lists the subgroups of Hol(C_8) that contain the translations from the subgroups of Aut(C_8).
  - id: grp.products.semidirect-unique-factorisation
    reason: The proof on left and right translations uses the projection of N = L x| Aut(G) onto Aut(G), a homomorphism with kernel L.
  - id: grp.products.direct-factor-quotient
    reason: Proof B on complete groups uses that the quotient by one direct factor is isomorphic to the other.
  - id: grp.products.internal-direct-product
    reason: Both proofs on complete groups recognise an internal direct product from two normal subgroups with trivial intersection.
  - id: grp.products.dihedral-as-semidirect
    reason: The holomorphs of C_3, C_4 and C_6 and of the integers are named as dihedral groups through the product C_n x| C_2 with the inverting action.
  - id: grp.products.affine-group
    reason: The holomorph of C_p is Aff(F_p) and that of C_p^n is AGL_n(F_p), the groups of maps defined there, with their composition rule.
  - id: grp.products.aut-of-elementary-abelian
    reason: The theorem on elementary abelian groups uses that the automorphisms of C_p^n are the invertible linear maps and that there are (p^n - 1)(p^n - p)...(p^n - p^(n-1)) of them.
  - id: grp.products.aut-of-coprime-product
    reason: Exercise 7(b) uses that an automorphism of a product of finite groups of coprime orders acts factor by factor.
  - id: grp.permutations.regular-representation
    reason: The left and right translations lambda(g) and rho(g) are defined there; the whole lesson is written with them.
  - id: grp.permutations.cayley
    reason: Lambda is an injective homomorphism, so the group L of left translations is a copy of G inside Sym(G).
  - id: grp.permutations.regular-representations-centralise
    reason: That left and right translations commute, and that inversion conjugates one family into the other, are quoted from there; its part 2 is proved again here in two ways.
  - id: grp.homs.automorphism-group
    reason: Aut(G) is a group under composition; it is the acting group of the holomorph.
  - id: grp.homs.inner-automorphisms
    reason: Inn(G) is a normal subgroup of Aut(G), and g -> c_g is a homomorphism from G onto it with kernel Z(G); used in the theorem on left and right translations and for complete groups.
  - id: grp.homs.aut-of-cyclic
    reason: The automorphisms of Z/n are the multiplications by units; this gives the holomorph of a cyclic group.
  - id: grp.homs.characteristic-subgroup
    reason: Part 2 of the theorem on automorphisms becoming inner is about characteristic subgroups as defined there.
  - id: grp.homs.characteristic-implies-normal
    reason: The proof of that part uses that a characteristic subgroup is normal.
  - id: grp.homs.n-over-c
    reason: Proof B of the normaliser theorem lets the normaliser of L act on L by conjugation, with kernel the centraliser.
  - id: grp.homs.first-isomorphism
    reason: The quotients (G x G)/(diagonal of the centre) and N(L)/LR are identified by it.
  - id: grp.homs.centre-characteristic
    reason: Exercises 8 and 9 use that the centre is carried to itself by every automorphism.
  - id: grp.cosets.normaliser
    reason: The main theorem computes a normaliser in Sym(G).
  - id: grp.cosets.centraliser
    reason: The second theorem computes a centraliser in Sym(G).
  - id: grp.cosets.conjugates-of-subgroup-count
    reason: Part 4 of the theorem on regular subgroups and Exercise 12 count the conjugates of a subgroup as the index of its normaliser.
  - id: grp.actions.orbit-stabiliser
    reason: Exercises 9 and 12 compute orders as orbit size times stabiliser order.
  - id: grp.actions.regular-action
    reason: The theorem on regular subgroups is about groups of permutations acting regularly, as defined there.
  - id: grp.actions.stabilisers-conjugate
    reason: Exercise 20 uses that the stabilisers of two points of one orbit are conjugate.
  - id: grp.actions.cauchy
    reason: The solution of Exercise 9 uses that a finite group has an element of order p for each prime p dividing its order.
  - id: grp.pgroups.centre-nontrivial
    reason: The solution of Exercise 9 uses that a non-trivial finite p-group has non-trivial centre.
  - id: grp.zoo.dn-automorphisms
    reason: The witness on isomorphic holomorphs and Exercise 19 use the list of automorphisms of a dihedral group.
  - id: grp.zoo.dicn
    reason: The dicyclic groups, in the witness on isomorphic holomorphs and in Exercise 19, are defined there.
  - id: grp.zoo.dicn-uniqueness
    reason: The same witness recognises a group of order 4m generated by a of order 2m and b with b^2 = a^m and b a b^-1 = a^-1 as the dicyclic group.
  - id: grp.zoo.z-automorphisms
    reason: The example on the integers uses that the only automorphisms of Z are the identity and negation.
  - id: grp.zoo.infinite-dihedral
    reason: The holomorph of Z is identified with the infinite dihedral group, taken there as the maps x -> x + k and x -> -x + k of Z.
  - id: grp.zoo.d4-automorphisms
    reason: The examples and Exercises 6 and 8 use that D_4 has eight automorphisms, four of them inner.
  - id: grp.zoo.q8-automorphisms
    reason: The examples and Exercise 6 use that Q_8 has 24 automorphisms.
  - id: grp.zoo.a4-automorphisms
    reason: The false statement on dropping completeness uses that A_4 has 24 automorphisms, 12 of them inner.
  - id: grp.homs.aut-of-s3
    reason: S_3 has trivial centre and only inner automorphisms; it is the standing example of a complete group.
  - id: grp.solvable.closure-properties
    reason: Exercise 14 uses that subgroups and quotients of solvable groups are solvable, and that a group with a solvable normal subgroup and solvable quotient is solvable.
  - id: grp.zoo.psl2-f7-classes-and-simplicity
    reason: Exercise 14 uses that GL_3(F_2), of order 168, is simple; the identification with PSL_2(F_7) is grp.linear.psl2-f7-is-gl3-f2.
techniques: [tech.act-on-itself-by-translation, tech.left-and-right-translations-commute, tech.frattini-argument, tech.act-on-normal-subgroup-by-automorphisms, tech.realise-inside-a-concrete-group, tech.transport-structure-along-an-isomorphism, tech.compare-sizes-to-force-equality, tech.recognise-a-product-from-inside, tech.check-on-generators, tech.interpret-the-fixed-points, tech.let-the-group-act, tech.act-by-conjugation-on-subgroups, tech.pass-through-a-characteristic-subgroup, tech.distinguish-by-an-invariant, tech.do-linear-algebra-over-fp, tech.identify-a-quotient-by-a-surjection, tech.count-elements-by-order, tech.assemble-from-normal-subgroup-and-quotient, tech.trap-a-commutator-in-two-normal-subgroups, tech.search-the-small-groups-first, tech.tabulate-and-guess]
connections:
  - from: grp.products.holomorph
    rel: specialises
    to: grp.products.semidirect-product
    reason: The holomorph is the semidirect product of G by Aut(G) for the identity homomorphism Aut(G) -> Aut(G).
  - from: grp.products.holomorph-as-normaliser
    rel: uses
    to: grp.permutations.cayley
    reason: The holomorph is the normaliser in Sym(G) of the image of the Cayley embedding.
  - from: grp.products.centraliser-of-regular-representation
    rel: equivalent-to
    to: grp.permutations.regular-representations-centralise
    reason: Part 1 here is part 2 there, the centraliser of the left translations is the group of right translations; this lesson adds the intersection and a second proof.
  - from: grp.products.holomorph-of-cyclic
    rel: generalises
    to: grp.products.affine-group
    reason: For n prime the maps x -> ax + b of Z/n are the affine group of the field F_p; for composite n the ring Z/n is not a field and the holomorph is the correct generalisation.
  - from: grp.products.holomorph-of-cyclic
    rel: illuminates
    to: grp.zoo.f20
    reason: The Frobenius group of order 20 is the holomorph of C_5, and it is the normaliser of a 5-cycle in S_5.
  - from: grp.products.holomorph-of-elementary-abelian
    rel: specialises
    to: grp.products.holomorph
    reason: AGL_n(F_p) is the holomorph of C_p^n, because the automorphisms of C_p^n are the invertible linear maps.
  - from: grp.products.automorphisms-become-inner
    rel: illuminates
    to: grp.homs.characteristic-subgroup
    reason: A subgroup is characteristic in G exactly when its copy is normal in Hol(G), so characteristic is normality seen from a larger group.
  - from: grp.products.holomorph-of-complete-group
    rel: uses
    to: grp.permutations.complete-group
    reason: The hypothesis is that G is complete, as defined there; S_n for n other than 2 and 6 supplies the examples.
  - from: grp.products.holomorph-of-complete-group
    rel: specialises
    to: grp.series.complete-normal-subgroup-is-a-direct-factor
    reason: Proof B applies to the copy of G in Hol(G) the argument that a complete normal subgroup is a direct factor with its centraliser as the other factor.
  - from: grp.products.normaliser-of-regular-subgroup
    rel: generalises
    to: grp.products.holomorph-as-normaliser
    reason: Any regular subgroup R of Sym(X) becomes the group of left translations of R once X is identified with R, so its normaliser is a copy of Hol(R).
  - from: grp.products.normaliser-of-regular-subgroup
    rel: uses
    to: grp.actions.regular-is-the-group-itself
    reason: The identification of X with R through a base point is the statement that a regular action is the action of the group on itself.
  - from: grp.products.false-isomorphic-holomorphs
    rel: uses
    to: grp.zoo.dic3
    reason: The witness is the pair D_6 and the dicyclic group of order 12.
  - from: grp.products.holomorph-of-elementary-abelian
    rel: contrasts-with
    to: grp.linear.false-affine-line-is-holomorph-for-prime-powers
    reason: For q = p^n with n > 1 the affine group of the line F_q is a proper subgroup of the holomorph AGL_n(F_p) of the additive group of F_q.
checks:
  scripts: [checks/holomorph.py]
  attack: {date: 2026-12-10, objections: 3, open: 0, note: "Mathematical audit and independent SageMath checks of regular normalisers and the dicyclic twist."}
---

# The holomorph

Every group $G$ sits inside the group $\mathrm{Sym}(G)$ of all permutations of its own elements, as the left translations $x \mapsto gx$. The automorphisms of $G$ are permutations of the same set. This lesson puts the two kinds of permutation together and asks what group they generate, and how it sits inside $\mathrm{Sym}(G)$.

**Conventions.** $\mathrm{Sym}(X)$ is the group of all permutations of a set $X$, and maps are composed from right to left: $\sigma\tau$ is "first $\tau$, then $\sigma$". For a group $G$ and $g \in G$, the *left translation* $\lambda(g)$ and the *right translation* $\rho(g)$ are the permutations $\lambda(g)(x) = gx$ and $\rho(g)(x) = x g^{-1}$ of $G$, as in [[grp.permutations.regular-representation]]; both $\lambda$ and $\rho$ are injective homomorphisms $G \to \mathrm{Sym}(G)$ ([[grp.permutations.cayley]]). Throughout,

$$L = \lambda(G), \qquad R = \rho(G), \qquad c_g : x \mapsto g x g^{-1}, \qquad \operatorname{Inn}(G) = \lbrace c_g : g \in G \rbrace .$$

An automorphism of $G$ is in particular a permutation of the set $G$, so $\operatorname{Aut}(G)$ is a subgroup of $\mathrm{Sym}(G)$; it fixes the point $e$. A group with identity written $0$ and operation $+$ is treated in the same way, with translations $x \mapsto x + b$.

## Two cases first

<!-- unit: kind=pair id=grp.products.pair-affine-maps-of-z5-and-of-the-four-group check=attacked,script -->
**Translations together with automorphisms, twice.**

*Case 1: the group $\mathbb{Z}/5$.* The translations of $\mathbb{Z}/5$ are the five maps $t_b : x \mapsto x + b$. Its automorphisms are the four maps $m_a : x \mapsto ax$ with $a = 1, 2, 3, 4$ ([[grp.homs.aut-of-cyclic]]). Composing a translation with an automorphism gives the twenty maps

$$f_{a,b} = t_b\, m_a : x \mapsto ax + b ,$$

which were met in the last lesson ([[grp.products.pair-pentagon-and-affine-maps-of-z5]]). They are closed under composition, since $f_{a,b}\, f_{c,d} = f_{ac,\ ad + b}$. Conjugating a translation by an automorphism gives a translation: $m_a\, t_b\, m_a^{-1}$ sends $x$ to $a(a^{-1}x + b) = x + ab$, so

$$m_a\, t_b\, m_a^{-1} = t_{ab} = t_{m_a(b)} .$$

A map $f_{a,b}$ fixes the point $0$ exactly when $b = 0$, that is, when it is an automorphism. There are $5! = 120$ permutations of $\mathbb{Z}/5$, so most permutations are not of this form.

*Case 2: the four-group.* Let $V = \lbrace (0,0), (1,0), (0,1), (1,1) \rbrace$ with addition of coordinates modulo $2$; it is a copy of $V_4$. The translations are the four maps $t_w : v \mapsto v + w$. An automorphism of $V$ fixes $(0,0)$ and permutes the three other vectors. Conversely every permutation of the three non-zero vectors, extended by $(0,0) \mapsto (0,0)$, is an automorphism: the sum of two different non-zero vectors is the third one, the sum of a vector with itself is $(0,0)$, and a permutation of the three respects both rules. So $V$ has six automorphisms. Each is $v \mapsto Mv$ for one of the six invertible $2 \times 2$ matrices $M$ over $\mathbb{F}_2$, whose columns are the images of $(1,0)$ and $(0,1)$. Composing gives the maps

$$f_{M,w} = t_w\, M : v \mapsto Mv + w ,$$

one for each of the $6 \cdot 4 = 24$ pairs $(M, w)$. Different pairs give different maps, since $w$ is the image of $(0,0)$ and then $M$ is $v \mapsto f_{M,w}(v) - w$. They compose by $f_{M,w}\, f_{M',w'} = f_{MM',\ Mw' + w}$, and $M\, t_w\, M^{-1} = t_{Mw}$, since $M(M^{-1}v + w) = v + Mw$. For example, with $M = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$ and $w = (1,0)$:

$$(0,0) \mapsto (1,0), \qquad (1,0) \mapsto (0,1) + (1,0) = (1,1), \qquad (1,1) \mapsto (1,0) + (1,0) = (0,0), \qquad (0,1) \mapsto (1,1) + (1,0) = (0,1) ,$$

a $3$-cycle on the points of $V$ that fixes $(0,1)$. A set of four points has only $4! = 24$ permutations. So here every permutation of $V$ is a translation after an automorphism.

**Prompt.** In each case: by what rule do two of the maps compose, when each is recorded as a pair (translation part, automorphism part)? Which of the maps fix the zero element? What does conjugation by an automorphism do to a translation? Which features of $\mathbb{Z}/5$ and of $V$ were used, and what differs between the two cases?

<details>
<summary>What the two cases share</summary>

Record $t_b\, a$ as the pair $(b, a)$, with $b$ in the group and $a$ an automorphism of it. In both cases

$$(b, a)(b', a') = \bigl(b + a(b'),\ a a'\bigr) :$$

the second translation part is twisted by the first automorphism before it is added. This is the multiplication of a semidirect product ([[grp.products.semidirect-product]]) in which the acting group is the *whole* automorphism group, acting on the group in the way automorphisms do. In both cases the translations form a normal subgroup, because an automorphism $a$ conjugates the translation by $b$ into the translation by $a(b)$; the maps that fix the zero element are exactly the automorphisms; and the two subgroups meet only in the identity map.

Nothing was used about $\mathbb{Z}/5$ or $V$ except that they are groups and that their automorphisms are known. So the same construction can be made for any group $G$: it is the holomorph, [[grp.products.holomorph]], and [[grp.products.holomorph-as-normaliser]] shows that it always consists of the permutations of $G$ that conjugate translations into translations.

What differs is how much of the symmetric group is obtained: $20$ of the $120$ permutations of $\mathbb{Z}/5$, but all $24$ permutations of $V$. The second happens only for four groups ([[grp.products.eg-holomorph-is-everything]]).

</details>

## Statements

<!-- unit: kind=definition id=grp.products.holomorph check=attacked -->
**Definition (holomorph).** Let $G$ be a group. The *holomorph* of $G$ is the semidirect product

$$\operatorname{Hol}(G) = G \rtimes_{\mathrm{id}} \operatorname{Aut}(G)$$

of [[grp.products.semidirect-product]], formed with the identity homomorphism $\operatorname{Aut}(G) \to \operatorname{Aut}(G)$: the group $\operatorname{Aut}(G)$ acts on $G$ as it does by definition. Its elements are the pairs $(g, a)$ with $g \in G$ and $a \in \operatorname{Aut}(G)$, and

$$(g, a)(h, b) = \bigl(g\, a(h),\ ab\bigr), \qquad (g, a)^{-1} = \bigl(a^{-1}(g^{-1}),\ a^{-1}\bigr), \qquad \text{identity } (e, \mathrm{id}) ,$$

by [[grp.products.semidirect-product-is-a-group]]. If $G$ is finite, $|\operatorname{Hol}(G)| = |G| \cdot |\operatorname{Aut}(G)|$. By [[grp.products.semidirect-structure]], $\widehat{G} = \lbrace (g, \mathrm{id}) : g \in G \rbrace$ is a normal subgroup isomorphic to $G$, $\widehat{A} = \lbrace (e, a) : a \in \operatorname{Aut}(G) \rbrace$ is a subgroup isomorphic to $\operatorname{Aut}(G)$ which is a complement of $\widehat{G}$, and $\operatorname{Hol}(G)/\widehat{G} \cong \operatorname{Aut}(G)$.

For a subgroup $B \le \operatorname{Aut}(G)$, the pairs $(g, a)$ with $a \in B$ form the subgroup $G \rtimes B$ of $\operatorname{Hol}(G)$, a *relative holomorph*. Every semidirect product $G \rtimes_\varphi H$ with $\varphi$ injective is isomorphic to one of these, with $B = \varphi(H)$, through $(g, h) \mapsto (g, \varphi_h)$.

<!-- unit: kind=theorem id=grp.products.holomorph-as-normaliser check=attacked -->
**Theorem (the holomorph is the normaliser of the translations).** Let $G$ be a group, $L = \lambda(G)$ and $R = \rho(G)$.

1. For $a \in \operatorname{Aut}(G)$ and $g \in G$,

$$a\, \lambda(g)\, a^{-1} = \lambda\bigl(a(g)\bigr), \qquad a\, \rho(g)\, a^{-1} = \rho\bigl(a(g)\bigr) .$$

2. The map

$$\Theta : \operatorname{Hol}(G) \to \mathrm{Sym}(G), \qquad \Theta(g, a) = \lambda(g)\, a, \quad\text{that is,}\quad \Theta(g, a) : x \mapsto g\, a(x),$$

is an injective homomorphism. So $(g, a) \cdot x = g\, a(x)$ is a faithful action of $\operatorname{Hol}(G)$ on the set $G$. It is transitive, and the stabiliser of the point $e$ is $\widehat{A}$.

3. The image of $\Theta$ is the normaliser of $L$ in $\mathrm{Sym}(G)$, and this normaliser is an internal semidirect product:

$$N_{\mathrm{Sym}(G)}(L) = L \rtimes \operatorname{Aut}(G) .$$

In particular the permutations in $N_{\mathrm{Sym}(G)}(L)$ that fix $e$ are exactly the automorphisms of $G$.

4. The same group is the normaliser of the right translations: $N_{\mathrm{Sym}(G)}(R) = N_{\mathrm{Sym}(G)}(L) = R \rtimes \operatorname{Aut}(G)$.

So $\operatorname{Hol}(G)$ can be defined without mentioning automorphisms, as the normaliser of the left translations in $\mathrm{Sym}(G)$. Below, "the holomorph inside $\mathrm{Sym}(G)$" means the subgroup $L\operatorname{Aut}(G) = \Theta(\operatorname{Hol}(G))$.

<!-- unit: kind=theorem id=grp.products.centraliser-of-regular-representation check=attacked -->
**Theorem (the centraliser of the translations).** Let $G$ be a group, $L = \lambda(G)$ and $R = \rho(G)$.

1. The centraliser of $L$ in $\mathrm{Sym}(G)$ is $R$, and the centraliser of $R$ is $L$.
2. $L \cap R = \lambda(Z(G)) = \rho(Z(G))$: the translations by central elements. So $L = R$ if and only if $G$ is abelian, and $L \cap R$ is trivial if and only if $Z(G)$ is.
3. For every $g \in G$,

$$\rho(g) = \lambda(g^{-1})\, c_g, \qquad \lambda(g) = \rho(g^{-1})\, c_g, \qquad c_g = \lambda(g)\,\rho(g) .$$

So $R$ lies in the holomorph inside $\mathrm{Sym}(G)$, with $\rho(g) = \Theta(g^{-1}, c_g)$, and $\Theta^{-1}(R) = \lbrace (g^{-1}, c_g) : g \in G \rbrace$ is the centraliser of $\widehat{G}$ in $\operatorname{Hol}(G)$.

Part 1 is also part 2 and part 3 of [[grp.permutations.regular-representations-centralise]]. It is proved again here because the holomorph needs it, and because there is a second proof that applies to every transitive group of permutations.

<!-- unit: kind=theorem id=grp.products.left-and-right-translations check=attacked -->
**Theorem (the group generated by all translations).** Let $G$ be a group. The map

$$\Psi : G \times G \to \mathrm{Sym}(G), \qquad \Psi(g, h) = \lambda(g)\,\rho(h), \quad\text{that is,}\quad \Psi(g, h) : x \mapsto g\, x\, h^{-1},$$

is a homomorphism with kernel $\Delta_Z = \lbrace (z, z) : z \in Z(G) \rbrace$ and image $LR$. Hence $LR$ is a subgroup of $\mathrm{Sym}(G)$ and

$$LR \cong (G \times G)/\Delta_Z .$$

Moreover $LR = L \rtimes \operatorname{Inn}(G) = R \rtimes \operatorname{Inn}(G)$; it is a normal subgroup of the holomorph $N_{\mathrm{Sym}(G)}(L)$, and

$$N_{\mathrm{Sym}(G)}(L)/LR \cong \operatorname{Aut}(G)/\operatorname{Inn}(G) .$$

If $G$ is finite, $|LR| = |G|^2/|Z(G)|$.

<!-- unit: kind=theorem id=grp.products.holomorph-of-cyclic check=attacked -->
**Theorem (the holomorph of a cyclic group).** Let $n \ge 1$.

1. Inside $\mathrm{Sym}(\mathbb{Z}/n)$, the holomorph of $\mathbb{Z}/n$ is the group of maps

$$f_{a,b} : x \mapsto ax + b, \qquad a \in (\mathbb{Z}/n)^\times,\ b \in \mathbb{Z}/n ,$$

with $f_{a,b}\, f_{c,d} = f_{ac,\ ad + b}$. The isomorphism $\Theta$ sends the pair $(b, m_a)$, where $m_a$ is multiplication by $a$, to $f_{a,b}$. So $|\operatorname{Hol}(C_n)| = n\,\varphi(n)$, where $\varphi(n)$ is the number of units modulo $n$.

2. If $n = p$ is prime, $\operatorname{Hol}(C_p)$ is the affine group $\operatorname{Aff}(\mathbb{F}_p)$ of [[grp.products.affine-group]], of order $p(p-1)$.

3. Let $c = (1\ 2\ \dots\ n) \in S_n$. Label the point $i$ by the residue of $i$ modulo $n$. Then the normaliser of $\langle c \rangle$ in $S_n$ is the group of the maps $x \mapsto ax + b$ on the labels. It has order $n\,\varphi(n)$, and it is isomorphic to $\operatorname{Hol}(C_n)$.

For composite $n$ the ring $\mathbb{Z}/n$ is not a field, and the statements about fixed points and conjugacy classes of $\operatorname{Aff}(F)$ in [[grp.products.affine-group-classes]] do not carry over ([[grp.products.false-affine-fixed-point-over-rings]]).

<!-- unit: kind=theorem id=grp.products.automorphisms-become-inner check=attacked -->
**Theorem (in the holomorph every automorphism is a conjugation).** Let $G$ be a group.

1. For $a \in \operatorname{Aut}(G)$ and $g \in G$,

$$(e, a)\,(g, \mathrm{id})\,(e, a)^{-1} = \bigl(a(g),\ \mathrm{id}\bigr) .$$

So, when $G$ is identified with $\widehat{G}$ by $g \mapsto (g, \mathrm{id})$, every automorphism of $G$ is the restriction to $\widehat{G}$ of an inner automorphism of $\operatorname{Hol}(G)$.

2. A subgroup $K \le G$ is characteristic in $G$ if and only if $\widehat{K} = \lbrace (k, \mathrm{id}) : k \in K \rbrace$ is normal in $\operatorname{Hol}(G)$.

3. For $g, h \in G$: the elements $(g, \mathrm{id})$ and $(h, \mathrm{id})$ are conjugate in $\operatorname{Hol}(G)$ if and only if $h = a(g)$ for some $a \in \operatorname{Aut}(G)$. So the conjugacy classes of $\operatorname{Hol}(G)$ that lie in $\widehat{G}$ are the orbits of $\operatorname{Aut}(G)$ on $G$.

Compare [[grp.homs.characteristic-implies-normal]]: a subgroup is normal in $G$ when the inner automorphisms of $G$ preserve it, and characteristic when all automorphisms do. Part 2 says that the second notion is the first one, applied in a larger group.

<!-- unit: kind=theorem id=grp.products.centre-of-holomorph check=attacked -->
**Theorem (the centre of the holomorph).** Let $G$ be a group and let

$$F = \lbrace g \in G : a(g) = g \text{ for every } a \in \operatorname{Aut}(G) \rbrace .$$

Then $F$ is a subgroup of $Z(G)$, and

$$Z\bigl(\operatorname{Hol}(G)\bigr) = \lbrace (g, \mathrm{id}) : g \in F \rbrace .$$

In particular the centre of $\operatorname{Hol}(G)$ is trivial exactly when no element of $G$ other than $e$ is fixed by every automorphism. This holds whenever $Z(G)$ is trivial, but it can fail ([[grp.products.false-holomorph-centreless]]).

<!-- unit: kind=theorem id=grp.products.holomorph-of-complete-group check=attacked -->
**Theorem (the holomorph of a complete group).** Let $G$ be a *complete* group ([[grp.permutations.complete-group]]): $Z(G) = \lbrace e \rbrace$ and every automorphism of $G$ is inner. Then:

1. the holomorph inside $\mathrm{Sym}(G)$ is the internal direct product $L \times R$, and $\Psi : G \times G \to N_{\mathrm{Sym}(G)}(L)$, $(g, h) \mapsto \lambda(g)\rho(h)$, is an isomorphism;
2. the map $G \times G \to \operatorname{Hol}(G)$, $(g, h) \mapsto (g h^{-1},\ c_h)$, is an isomorphism.

So $\operatorname{Hol}(G) \cong G \times G$. Both hypotheses are used: the trivial centre makes the maps injective, and the absence of outer automorphisms makes them surjective. Neither can be dropped ([[grp.products.false-holomorph-is-g-times-g]]). No finiteness is assumed.

<!-- unit: kind=theorem id=grp.products.holomorph-of-elementary-abelian check=attacked -->
**Theorem (the holomorph of an elementary abelian group).** Let $p$ be a prime, $n \ge 1$, and $V = \mathbb{F}_p^n$ with addition, a copy of $C_p^n$. Inside $\mathrm{Sym}(V)$ the holomorph of $V$ is the affine group

$$AGL_n(\mathbb{F}_p) = \lbrace v \mapsto Mv + w : M \in GL_n(\mathbb{F}_p),\ w \in V \rbrace$$

of [[grp.products.affine-group]]. So $\operatorname{Hol}(C_p^n) \cong AGL_n(\mathbb{F}_p)$, of order

$$p^n\,(p^n - 1)(p^n - p) \cdots (p^n - p^{n-1}) .$$

For $n = 1$ this is part 2 of [[grp.products.holomorph-of-cyclic]]. For a field $\mathbb{F}_q$ with $q = p^n$ and $n > 1$, the affine group $\operatorname{Aff}(\mathbb{F}_q)$ of the line, of order $q(q-1)$, is a proper subgroup of the holomorph of the additive group of $\mathbb{F}_q$: the multiplications by elements of $\mathbb{F}_q^\times$ are only $q - 1$ of the automorphisms ([[grp.linear.false-affine-line-is-holomorph-for-prime-powers]]).

<!-- unit: kind=theorem id=grp.products.normaliser-of-regular-subgroup check=attacked -->
**Theorem (the normaliser of a regular subgroup).** Let $X$ be a non-empty set and let $T \le \mathrm{Sym}(X)$ be *regular* ([[grp.actions.regular-action]]): for all $x, y \in X$ there is exactly one $t \in T$ with $t(x) = y$. Fix a point $x_0 \in X$ and let $\beta : T \to X$, $\beta(t) = t(x_0)$, a bijection.

1. The map $\sigma \mapsto \beta^{-1} \sigma \beta$ is an isomorphism $\mathrm{Sym}(X) \to \mathrm{Sym}(T)$ that carries each $t \in T$ to the left translation $\lambda(t)$ of the group $T$, and so carries $T$ onto $\lambda(T)$.
2. Hence $N_{\mathrm{Sym}(X)}(T) \cong \operatorname{Hol}(T)$; the permutations in this normaliser that fix $x_0$ form a complement of $T$ in it, isomorphic to $\operatorname{Aut}(T)$; and $C_{\mathrm{Sym}(X)}(T) \cong T$.
3. Two regular subgroups of $\mathrm{Sym}(X)$ are conjugate in $\mathrm{Sym}(X)$ if and only if they are isomorphic as groups.
4. If $|X| = n$ is finite, then $|N_{S_n}(T)| = n \cdot |\operatorname{Aut}(T)|$, and the number of regular subgroups of $S_n$ isomorphic to $T$ is

$$\frac{n!}{n \cdot |\operatorname{Aut}(T)|} = \frac{(n-1)!}{|\operatorname{Aut}(T)|} .$$

Regularity is needed in parts 2 and 3: subgroups of $S_n$ that are isomorphic but not regular need not be conjugate, and their normalisers need not be holomorphs ([[grp.products.false-normaliser-of-any-copy-is-the-holomorph]], [[grp.permutations.false-isomorphic-subgroups-of-sn-are-conjugate]]).

## Proofs

<!-- unit: kind=proof id=grp.products.holomorph-as-normaliser.proof-fix-the-identity-then-read-off of=grp.products.holomorph-as-normaliser check=attacked -->
**Proof A of the normaliser theorem: move $e$ back, then read off an automorphism.**

*Idea.* A permutation that normalises $L$ can be corrected by a translation so that it fixes $e$. A normalising permutation $\tau$ that fixes $e$ satisfies $\tau\lambda(g)\tau^{-1} = \lambda(\tau(g))$, and evaluating the two sides at a point shows that $\tau$ respects products.

*Part 1.* For $x \in G$: $a\lambda(g)a^{-1}(x) = a\bigl(g\, a^{-1}(x)\bigr) = a(g)\, x$, because $a$ is a homomorphism; this is $\lambda(a(g))(x)$. In the same way $a\rho(g)a^{-1}(x) = a\bigl(a^{-1}(x)\, g^{-1}\bigr) = x\, a(g)^{-1} = \rho(a(g))(x)$.

*Part 2.* Apply [[grp.products.semidirect-universal-property]] to the homomorphisms $\lambda : G \to \mathrm{Sym}(G)$ ([[grp.permutations.cayley]]) and the inclusion $\operatorname{Aut}(G) \to \mathrm{Sym}(G)$. Its condition $(\ast)$ reads $\lambda(a(g)) = a\,\lambda(g)\,a^{-1}$, which is part 1. So $\Theta(g, a) = \lambda(g)\, a$ is a homomorphism. If $\Theta(g, a)$ is the identity map, then evaluating at $e$ gives $g\, a(e) = g = e$, and then $a = \Theta(e, a)$ is the identity. So the kernel of $\Theta$ is trivial and $\Theta$ is injective. The action is transitive because $\Theta(g, \mathrm{id})$ carries $e$ to $g$. And $\Theta(g, a)(e) = g\, a(e) = g$, so $(g, a)$ fixes $e$ exactly when $g = e$: the stabiliser of $e$ is $\widehat{A}$.

*Part 3.* The image of $\Theta$ is the set $L \operatorname{Aut}(G)$ of all $\lambda(g)\, a$; it is a subgroup, being the image of a homomorphism. It lies in $N = N_{\mathrm{Sym}(G)}(L)$: $L \le N$, and each $a \in \operatorname{Aut}(G)$ satisfies $aLa^{-1} \subseteq L$ by part 1, and so does $a^{-1}$, whence $aLa^{-1} = L$.

Conversely let $\sigma \in N$. Put $g_0 = \sigma(e)$ and $\tau = \lambda(g_0)^{-1}\sigma$. Then $\tau \in N$, and $\tau(e) = g_0^{-1} g_0 = e$. This correction by an element of the transitive subgroup $L$ is the move [[tech.frattini-argument]]. Let $g \in G$. Since $\tau$ normalises $L$, there is $g' \in G$ with $\tau\lambda(g)\tau^{-1} = \lambda(g')$, that is,

$$\tau\,\lambda(g) = \lambda(g')\,\tau .$$

Evaluate both sides at $e$: the left side gives $\tau(g)$ and the right side gives $g'\,\tau(e) = g'$. So $g' = \tau(g)$, and the equation becomes $\tau\,\lambda(g) = \lambda(\tau(g))\,\tau$. Evaluate both sides at an arbitrary $h \in G$:

$$\tau(gh) = \tau(g)\,\tau(h) .$$

So $\tau$ is a bijection of $G$ that respects products, an automorphism of $G$. Hence $\sigma = \lambda(g_0)\,\tau \in L\operatorname{Aut}(G)$, and $N = L\operatorname{Aut}(G)$.

For the semidirect product: $L$ is normal in its normaliser $N$; $LA = N$ with $A = \operatorname{Aut}(G)$ was just shown; and $L \cap A$ is trivial, because every automorphism fixes $e$ while $\lambda(g)(e) = g$. So $N = L \rtimes A$ in the sense of [[grp.products.semidirect-decomposition]]. An element $\lambda(g)\,a$ fixes $e$ exactly when $g = e$, so the elements of $N$ fixing $e$ are the automorphisms.

*Part 4.* Let $\iota : x \mapsto x^{-1}$, a permutation of $G$ with $\iota^{-1} = \iota$. By [[grp.permutations.regular-representations-centralise]], $\iota\lambda(g)\iota^{-1} = \rho(g)$, so $\iota L \iota^{-1} = R$, and therefore $N_{\mathrm{Sym}(G)}(R) = \iota N \iota^{-1}$. For $a \in A$ and $x \in G$, $\iota a \iota^{-1}(x) = a(x^{-1})^{-1} = a(x)$, so $\iota$ commutes with every automorphism. Hence

$$N_{\mathrm{Sym}(G)}(R) = \iota\, L A\, \iota^{-1} = (\iota L \iota^{-1})(\iota A \iota^{-1}) = RA .$$

Now $\lambda(g^{-1})\,c_g$ sends $x$ to $g^{-1} g x g^{-1} = x g^{-1}$, so $\rho(g) = \lambda(g^{-1})\,c_g \in LA$; and $\rho(g^{-1})\,c_g$ sends $x$ to $g x g^{-1} g = gx$, so $\lambda(g) = \rho(g^{-1})\,c_g \in RA$. As $LA$ and $RA$ are groups containing $A$, this gives $RA \subseteq LA$ and $LA \subseteq RA$. So $N_{\mathrm{Sym}(G)}(R) = RA = LA = N$. Finally $R$ is normal in its normaliser and $R \cap A$ is trivial, because $\rho(g)(e) = g^{-1}$; so $N = R \rtimes A$. $\blacksquare$

*Uses.* [[grp.products.semidirect-universal-property]], [[grp.permutations.cayley]], [[grp.permutations.regular-representations-centralise]] (the conjugation by $\iota$ only), [[grp.homs.injective-iff-trivial-kernel]], [[grp.cosets.normaliser]], [[grp.products.semidirect-decomposition]].

*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.holomorph-as-normaliser.proof-conjugation-action-with-kernel-the-centraliser of=grp.products.holomorph-as-normaliser check=attacked -->
**Proof B of part 3: let the normaliser act on $L$ by conjugation.**

*Idea.* The normaliser $N$ of $L$ acts on $L$ by conjugation, with kernel the centraliser of $L$, which is $R$. The automorphisms of $G$ already produce every automorphism of $L$ in this way. So every element of $N$ is an automorphism of $G$ times a right translation.

*Proof.* Parts 1 and 2 are proved as in Proof A, and so is the inclusion $LA \subseteq N$, where $A = \operatorname{Aut}(G)$. Let $\sigma \in N$. By [[grp.homs.n-over-c]], conjugation by $\sigma$ is an automorphism $\gamma_\sigma$ of $L$, and $\sigma \mapsto \gamma_\sigma$ is a homomorphism $N \to \operatorname{Aut}(L)$ whose kernel is the centraliser of $L$ in $N$. Since $\lambda : G \to L$ is an isomorphism, $a = \lambda^{-1} \gamma_\sigma \lambda$ is an automorphism of $G$, and by its definition

$$\sigma\,\lambda(g)\,\sigma^{-1} = \lambda\bigl(a(g)\bigr) \qquad\text{for all } g \in G .$$

By part 1 the permutation $a \in A \subseteq N$ conjugates $\lambda(g)$ to the same element $\lambda(a(g))$. So $a^{-1}\sigma$ commutes with every element of $L$. By part 1 of [[grp.products.centraliser-of-regular-representation]], $a^{-1}\sigma = \rho(h)$ for some $h \in G$. By part 3 of the same theorem and part 1 of this one,

$$\sigma = a\,\rho(h) = a\,\lambda(h^{-1})\,c_h = \lambda\bigl(a(h^{-1})\bigr)\; a\, c_h \in LA .$$

So $N \subseteq LA$, and $N = LA$. The rest of part 3 follows as in Proof A. $\blacksquare$

*Uses.* [[grp.homs.n-over-c]], parts 1 and 3 of [[grp.products.centraliser-of-regular-representation]] (neither of whose proofs uses the present theorem), [[grp.permutations.cayley]].

*Packaging.* Direct.

**Comparing the two proofs.** Proof A uses nothing beyond the definitions: it corrects by a translation and then reads the multiplicativity of $\tau$ off one equation, evaluated twice. It shows where the automorphism comes from: it is the normalising permutation itself, once it fixes $e$. Proof B is the general description of a normaliser, $N/C$ embeds in the automorphism group of the subgroup ([[tech.act-on-normal-subgroup-by-automorphisms]]), with the two ends computed: the centraliser is $R$ and the image is everything. It explains the shape of the answer, $|N| = |R| \cdot |\operatorname{Aut}(L)|$ for finite $G$, and it is the proof that adapts to other subgroups of $\mathrm{Sym}(G)$, where the centraliser and the induced automorphisms are found separately. It needs the centraliser theorem first; Proof A does not.

<!-- unit: kind=proof id=grp.products.centraliser-of-regular-representation.proof-determined-by-image-of-identity of=grp.products.centraliser-of-regular-representation check=attacked -->
**Proof A of the centraliser theorem: such a map is determined by the image of $e$.**

*Idea.* If $\sigma$ commutes with every left translation then $\sigma(g) = \sigma(\lambda(g)e) = \lambda(g)\sigma(e) = g\,\sigma(e)$: $\sigma$ is right multiplication by $\sigma(e)$.

*Part 1.* For $g, h, x \in G$, $\lambda(g)\rho(h)(x) = g x h^{-1} = \rho(h)\lambda(g)(x)$ by associativity. So $R$ lies in the centraliser of $L$, and $L$ in the centraliser of $R$. Let $\sigma \in \mathrm{Sym}(G)$ commute with every $\lambda(g)$, and put $k = \sigma(e)$. For every $g \in G$,

$$\sigma(g) = \sigma\bigl(\lambda(g)(e)\bigr) = \lambda(g)\bigl(\sigma(e)\bigr) = g k .$$

So $\sigma = \rho(k^{-1}) \in R$. Similarly, if $\sigma$ commutes with every $\rho(h)$, then $\sigma(h^{-1}) = \sigma(\rho(h)(e)) = \rho(h)(\sigma(e)) = k h^{-1}$ for every $h$; as $h^{-1}$ runs through all of $G$, $\sigma = \lambda(k) \in L$.

*Part 2.* Suppose $\lambda(g) = \rho(h)$. Evaluating at $e$ gives $g = h^{-1}$. Then $gx = xg$ for all $x$, so $g \in Z(G)$. Conversely, for $z \in Z(G)$, $\lambda(z)(x) = zx = xz = \rho(z^{-1})(x)$. So $L \cap R = \lambda(Z(G))$, and this equals $\rho(Z(G))$ because $Z(G)$ is closed under inverses. If $G$ is abelian, $L = \lambda(Z(G)) = L \cap R$ and likewise $R = L \cap R$, so $L = R$. If $L = R$, then $L = L \cap R = \lambda(Z(G))$, and since $\lambda$ is injective, $G = Z(G)$. Finally $\lambda(Z(G))$ is trivial exactly when $Z(G)$ is, again because $\lambda$ is injective.

*Part 3.* The first two identities were computed in part 4 of Proof A of [[grp.products.holomorph-as-normaliser]]: $\lambda(g^{-1})c_g$ is $x \mapsto g^{-1}gxg^{-1} = xg^{-1}$, and $\rho(g^{-1})c_g$ is $x \mapsto gxg^{-1}g = gx$. The third: $\lambda(g)\rho(g)$ is $x \mapsto gxg^{-1}$. So $\rho(g) = \lambda(g^{-1})\,c_g = \Theta(g^{-1}, c_g)$. Since $\Theta$ is an injective homomorphism with $\Theta(\widehat{G}) = L$, an element $u \in \operatorname{Hol}(G)$ commutes with every element of $\widehat{G}$ exactly when $\Theta(u)$ commutes with every element of $L$, that is, by part 1, exactly when $\Theta(u) \in R$. So the centraliser of $\widehat{G}$ is $\Theta^{-1}(R) = \lbrace (g^{-1}, c_g) : g \in G \rbrace$. $\blacksquare$

*Uses.* [[grp.permutations.regular-representation]], [[grp.cosets.centraliser]], [[grp.cosets.centre]], part 2 of [[grp.products.holomorph-as-normaliser]] (for part 3 only).

*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.centraliser-of-regular-representation.proof-centraliser-of-transitive-is-semiregular of=grp.products.centraliser-of-regular-representation check=attacked -->
**Proof B of part 1: a permutation that commutes with a transitive group and fixes a point is the identity.**

*Idea.* If $\sigma$ commutes with a transitive group $T$ and fixes one point, it fixes every point, because the fixed point can be carried anywhere by $T$. So an element of the centraliser is known once its value at one point is known, and the right translations already realise every possible value at $e$.

*Lemma.* Let $T \le \mathrm{Sym}(X)$ be transitive and let $\sigma \in \mathrm{Sym}(X)$ commute with every element of $T$. If $\sigma(x) = x$ for some $x \in X$, then $\sigma$ is the identity. Indeed, any $y \in X$ is $t(x)$ for some $t \in T$, and then $\sigma(y) = \sigma(t(x)) = t(\sigma(x)) = t(x) = y$.

*Proof of part 1.* $L$ is transitive on $G$: $\lambda(hg^{-1})$ carries $g$ to $h$. The elements of $R$ commute with those of $L$, by associativity as in Proof A. Let $\sigma$ commute with every element of $L$ and put $k = \sigma(e)$. The right translation $\rho(k^{-1})$ also sends $e$ to $k$. So $\rho(k^{-1})^{-1}\sigma$ commutes with every element of $L$ and fixes $e$. By the lemma it is the identity, so $\sigma = \rho(k^{-1}) \in R$.

For the centraliser of $R$, exchange the roles: $R$ is transitive, since $\rho(h^{-1}g)$ carries $g$ to $h$, and $\lambda(k)$ sends $e$ to $k$; so a permutation $\sigma$ commuting with $R$ equals $\lambda(\sigma(e))$. $\blacksquare$

When $G$ is finite the last step can be replaced by a count. By the lemma, two elements of the centraliser that agree at $e$ are equal, so the centraliser has at most $|G|$ elements; it contains the $|G|$ elements of $R$; hence it is $R$. The argument above avoids the count and so covers infinite groups.

*Uses.* [[grp.permutations.regular-representation]], [[grp.cosets.centraliser]].

*Packaging.* Direct; a lemma about transitive groups, then one application on each side.

**Comparing the two proofs.** Both rest on the same fact, that commuting with a transitive group leaves a permutation only one free value, so they are close relatives. Proof A uses it as a formula: it computes $\sigma(g)$ outright and never mentions transitivity. Proof B isolates the lemma, which is true for every transitive group $T$, and then needs to know in advance a supply of commuting permutations, here $R$. The lemma is what generalises: the centraliser in $\mathrm{Sym}(X)$ of any transitive group acts freely on $X$, so evaluation at a base point gives an injection into $X$. If $X$ is finite, equality of orders holds exactly when every value at the base point occurs. For a regular group this gives part 2 of [[grp.products.normaliser-of-regular-subgroup]]; for the action of a group on the cosets of a subgroup $H$ the commuting permutations are the equivariant bijections of the cluster on actions ([[grp.actions.equivariant-map]]), and they form a group isomorphic to $N_G(H)/H$. Indeed, if an equivariant bijection sends $H$ to $kH$, the two points have the same stabiliser, so $kHk^{-1}=H$. Conversely $kH\mapsto (xH\mapsto xk^{-1}H)$ gives the isomorphism.

<!-- unit: kind=proof id=grp.products.left-and-right-translations.proof-evaluate-at-the-identity of=grp.products.left-and-right-translations check=attacked -->
**Proof of the theorem on left and right translations.**

*Idea.* Left and right translations commute, so multiplying a left one by a right one is a homomorphism out of $G \times G$; its kernel is found by evaluating at $e$. Conjugation by $g$ is the product $\lambda(g)\rho(g)$, and that is why $\operatorname{Inn}(G)$ appears.

*$\Psi$ is a homomorphism.* For $g, h, g', h' \in G$, using that $\rho(h)$ commutes with $\lambda(g')$ ([[grp.permutations.regular-representations-centralise]], part 1) and that $\lambda$ and $\rho$ are homomorphisms,

$$\Psi(g, h)\,\Psi(g', h') = \lambda(g)\rho(h)\lambda(g')\rho(h') = \lambda(g)\lambda(g')\rho(h)\rho(h') = \lambda(gg')\rho(hh') = \Psi(gg', hh') .$$

*Kernel.* $(g, h) \in \ker\Psi$ means $g x h^{-1} = x$ for all $x \in G$. With $x = e$ this gives $g = h$; then $gx = xg$ for all $x$, so $g \in Z(G)$. Conversely $(z, z)$ with $z$ central is in the kernel. The image of $\Psi$ is the set $LR$, which is therefore a subgroup, and $LR \cong (G \times G)/\Delta_Z$ by [[grp.homs.first-isomorphism]]. If $G$ is finite, $|LR| = |G|^2/|Z(G)|$.

*$LR = L\operatorname{Inn}(G)$.* By part 3 of [[grp.products.centraliser-of-regular-representation]], $c_h = \lambda(h)\rho(h)$. Hence $\lambda(g)\rho(h) = \lambda(gh^{-1})\,\lambda(h)\rho(h) = \lambda(gh^{-1})\,c_h$, and conversely $\lambda(g)\,c_h = \lambda(gh)\rho(h)$. So $LR = L\operatorname{Inn}(G)$ as sets. In the same way $\lambda(g)\rho(h) = \rho(hg^{-1})\,\rho(g)\lambda(g) = \rho(hg^{-1})\,c_g$, so $LR = R\operatorname{Inn}(G)$. Now $L$ and $R$ are normal in $N = N_{\mathrm{Sym}(G)}(L)$ by parts 3 and 4 of [[grp.products.holomorph-as-normaliser]], and each meets $\operatorname{Aut}(G)$, hence $\operatorname{Inn}(G)$, only in the identity. So $LR = L \rtimes \operatorname{Inn}(G) = R \rtimes \operatorname{Inn}(G)$.

*Normality and the quotient.* By the same theorem every element of $N$ is $\lambda(g)\,a$ for exactly one pair $(g, a)$, and $\lambda(g)\,a \mapsto a$ is a surjective homomorphism $N \to \operatorname{Aut}(G)$ with kernel $L$ ([[grp.products.semidirect-unique-factorisation]], part 3). Follow it by the quotient map $\operatorname{Aut}(G) \to \operatorname{Aut}(G)/\operatorname{Inn}(G)$, which exists because $\operatorname{Inn}(G)$ is normal in $\operatorname{Aut}(G)$ ([[grp.homs.inner-automorphisms]]). The composite is surjective, and $\lambda(g)\,a$ lies in its kernel exactly when $a \in \operatorname{Inn}(G)$, that is, when $\lambda(g)\,a \in L\operatorname{Inn}(G) = LR$. So $LR$ is normal in $N$ and $N/LR \cong \operatorname{Aut}(G)/\operatorname{Inn}(G)$ by [[grp.homs.first-isomorphism]]. $\blacksquare$

*Uses.* [[grp.permutations.regular-representations-centralise]], [[grp.products.centraliser-of-regular-representation]], [[grp.products.holomorph-as-normaliser]], [[grp.products.semidirect-unique-factorisation]], [[grp.homs.inner-automorphisms]], [[grp.homs.first-isomorphism]].

*Packaging.* Direct. The move is [[tech.left-and-right-translations-commute]].

<!-- unit: kind=proof id=grp.products.holomorph-of-cyclic.proof-automorphisms-are-multiplications of=grp.products.holomorph-of-cyclic check=attacked -->
**Proof of the theorem on cyclic groups.**

*Idea.* The automorphisms of $\mathbb{Z}/n$ are the multiplications by units, and the translations are the maps $x \mapsto x + b$; put them together by the normaliser theorem.

*Part 1.* By [[grp.homs.aut-of-cyclic]], $\operatorname{Aut}(\mathbb{Z}/n) = \lbrace m_a : a \in (\mathbb{Z}/n)^\times \rbrace$ with $m_a(x) = ax$, and different units give different maps. The left translation by $b$ is $t_b : x \mapsto b + x$. So $\Theta(b, m_a) = t_b\, m_a$ is $x \mapsto ax + b$, which is $f_{a,b}$. By part 2 of [[grp.products.holomorph-as-normaliser]], $\Theta$ is an injective homomorphism, so the maps $f_{a,b}$ form a group isomorphic to $\operatorname{Hol}(\mathbb{Z}/n)$ with $n\,\varphi(n)$ elements, and by part 3 it is the holomorph inside $\mathrm{Sym}(\mathbb{Z}/n)$. The product rule of the holomorph, $(b, m_a)(d, m_c) = (b + ad,\ m_{ac})$, becomes $f_{a,b}\,f_{c,d} = f_{ac,\ ad+b}$.

*Part 2.* If $n = p$ is prime, every non-zero residue is a unit and $\mathbb{Z}/p$ is the field $\mathbb{F}_p$, so the maps $f_{a,b}$ are exactly the elements of $\operatorname{Aff}(\mathbb{F}_p)$.

*Part 3.* The labelling is a bijection from $\lbrace 1, \dots, n \rbrace$ to $\mathbb{Z}/n$, and it carries $S_n$ isomorphically onto $\mathrm{Sym}(\mathbb{Z}/n)$. The cycle $c$ sends $i$ to $i + 1$ for $i < n$ and $n$ to $1$; on labels this is $x \mapsto x + 1$, the translation $t_1$. So $\langle c \rangle$ is carried onto $\lbrace t_b \rbrace = \lambda(\mathbb{Z}/n)$, and the normaliser of $\langle c \rangle$ onto the normaliser of $\lambda(\mathbb{Z}/n)$, which by part 3 of [[grp.products.holomorph-as-normaliser]] and part 1 above is the group of the maps $f_{a,b}$. $\blacksquare$

*Uses.* [[grp.homs.aut-of-cyclic]], [[grp.products.holomorph-as-normaliser]], [[grp.products.affine-group]].

*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.automorphisms-become-inner.proof-conjugate-by-one-a of=grp.products.automorphisms-become-inner check=attacked -->
**Proof of the theorem on automorphisms becoming inner.**

*Idea.* In a semidirect product, conjugation by an element of the complement acts on the normal factor as the twist. In the holomorph the twist by $a$ is $a$ itself.

*The conjugation formula.* Let $(x, b) \in \operatorname{Hol}(G)$ and $g \in G$. Then $(x, b)(g, \mathrm{id}) = (x\, b(g),\ b)$ and $(x, b)^{-1} = (b^{-1}(x^{-1}),\ b^{-1})$, so

$$(x, b)\,(g, \mathrm{id})\,(x, b)^{-1} = \bigl(x\, b(g)\; b(b^{-1}(x^{-1})),\ b b^{-1}\bigr) = \bigl(x\, b(g)\, x^{-1},\ \mathrm{id}\bigr) = \bigl((c_x b)(g),\ \mathrm{id}\bigr) . \qquad (1)$$

*Part 1* is the case $x = e$, $b = a$ of $(1)$; it is also part 5 of [[grp.products.semidirect-structure]]. The map $g \mapsto (g, \mathrm{id})$ is an isomorphism $G \to \widehat{G}$, and under it conjugation by $(e, a)$, restricted to the normal subgroup $\widehat{G}$, is $a$.

*Part 2.* Suppose $K$ is characteristic. Then $b(k) \in K$ for $k \in K$ and $b \in \operatorname{Aut}(G)$, and $K$ is normal in $G$ ([[grp.homs.characteristic-implies-normal]]), so $x\, b(k)\, x^{-1} \in K$. By $(1)$ every conjugate of an element of $\widehat{K}$ lies in $\widehat{K}$, so $\widehat{K}$ is normal. Conversely suppose $\widehat{K}$ is normal. Taking $x = e$ in $(1)$ gives $b(k) \in K$ for all $k \in K$ and all $b \in \operatorname{Aut}(G)$, so $b(K) \subseteq K$; applying this to $b^{-1}$ gives $K \subseteq b(K)$. So $b(K) = K$ for every automorphism $b$, and $K$ is characteristic ([[grp.homs.characteristic-subgroup]]).

*Part 3.* By $(1)$ the conjugates of $(g, \mathrm{id})$ are the elements $((c_x b)(g), \mathrm{id})$. As $x$ runs through $G$ and $b$ through $\operatorname{Aut}(G)$, the automorphism $c_x b$ runs through all of $\operatorname{Aut}(G)$: it is an automorphism, and every $a$ is $c_e\, a$. So the class of $(g, \mathrm{id})$ is $\lbrace (a(g), \mathrm{id}) : a \in \operatorname{Aut}(G) \rbrace$. $\blacksquare$

*Uses.* [[grp.products.holomorph]], [[grp.products.semidirect-structure]], [[grp.homs.characteristic-subgroup]], [[grp.homs.characteristic-implies-normal]].

*Packaging.* Direct. In part 2 normality could also be tested only on $\widehat{G}$ and $\widehat{A}$, which together generate the holomorph ([[tech.check-on-generators]]): normalised by $\widehat{G}$ says $K$ is normal in $G$, normalised by $\widehat{A}$ says $K$ is carried to itself by every automorphism.

<!-- unit: kind=proof id=grp.products.centre-of-holomorph.proof-read-off-the-three-conditions of=grp.products.centre-of-holomorph check=attacked -->
**Proof A of the theorem on the centre: the three conditions for a central pair.**

*Idea.* The centre of any semidirect product is described by three conditions; in the holomorph the second says "fixed by every automorphism" and forces the rest.

*$F$ is a central subgroup.* If $a(g) = g$ and $a(h) = h$ then $a(gh^{-1}) = gh^{-1}$, and $a(e) = e$, so $F$ is a subgroup. If $g \in F$ then in particular $c_x(g) = g$ for every $x \in G$, which says that $g$ commutes with every $x$. So $F \le Z(G)$.

*The centre.* By [[grp.products.semidirect-centre]], applied with $N = G$, $H = \operatorname{Aut}(G)$ and $\varphi$ the identity, the pair $(g, a)$ is central in $\operatorname{Hol}(G)$ if and only if (1) $a \in Z(\operatorname{Aut}(G))$; (2) $b(g) = g$ for every $b \in \operatorname{Aut}(G)$; (3) $a(m) = g^{-1} m g$ for every $m \in G$. Suppose all three hold. Condition (2) says $g \in F$, so $g$ is central in $G$, and then (3) says $a(m) = m$ for all $m$: $a = \mathrm{id}$. Conversely, if $g \in F$ and $a = \mathrm{id}$, then (1) holds, (2) is the definition of $F$, and (3) holds because $g$ is central. $\blacksquare$

*Uses.* [[grp.products.semidirect-centre]], [[grp.cosets.centre]].

*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.centre-of-holomorph.proof-central-means-in-the-centraliser-of-the-translations of=grp.products.centre-of-holomorph check=attacked -->
**Proof B of the theorem on the centre: a central element centralises $L$.**

*Idea.* Work inside $\mathrm{Sym}(G)$. A central element of the normaliser $N$ of $L$ commutes with $L$, so it is a right translation; commuting with the automorphisms as well pins down which.

*Proof.* Since $\Theta$ is an isomorphism from $\operatorname{Hol}(G)$ onto $N = L\operatorname{Aut}(G)$, it is enough to find $Z(N)$. Let $\sigma \in Z(N)$. Then $\sigma$ commutes with every element of $L$, so $\sigma = \rho(h)$ for some $h \in G$ ([[grp.products.centraliser-of-regular-representation]], part 1). For each $a \in \operatorname{Aut}(G)$, $\rho(h) = a\rho(h)a^{-1} = \rho(a(h))$ by part 1 of [[grp.products.holomorph-as-normaliser]], and $\rho$ is injective, so $a(h) = h$. So $h \in F$. As in Proof A, $F$ is a subgroup of $Z(G)$; hence $\rho(h) = \lambda(h^{-1})$ and $h^{-1} \in F$. So $\sigma = \lambda(g)$ with $g = h^{-1} \in F$, which is $\Theta(g, \mathrm{id})$.

Conversely let $g \in F$. Then $\lambda(g)$ commutes with every $\lambda(x)$, because $g$ is central, and with every automorphism $a$, because $a\lambda(g)a^{-1} = \lambda(a(g)) = \lambda(g)$. Every element of $N$ is a product of a translation and an automorphism, so $\lambda(g) \in Z(N)$. $\blacksquare$

*Uses.* [[grp.products.holomorph-as-normaliser]], [[grp.products.centraliser-of-regular-representation]].

*Packaging.* Direct.

**Comparing the two proofs.** Proof A is an application of the general formula for the centre of a semidirect product and works entirely with pairs. Proof B does not use that formula; it uses the two theorems of this lesson about $\mathrm{Sym}(G)$ and the move [[tech.interpret-the-fixed-points]]: commuting with a subgroup is being fixed under conjugation by it. Proof B shows why the centre lies in $\widehat{G}$ (it must centralise the translations, and what centralises them is a translation), which in Proof A comes out of condition (3) without explanation.

<!-- unit: kind=proof id=grp.products.holomorph-of-complete-group.proof-left-times-right of=grp.products.holomorph-of-complete-group check=attacked -->
**Proof A of the theorem on complete groups: left translations times right translations.**

*Idea.* In general $LR = L \rtimes \operatorname{Inn}(G)$ is the image of $G \times G$ with kernel the diagonal of the centre. If every automorphism is inner, $LR$ is the whole holomorph; if the centre is trivial, the kernel is trivial.

*Part 1.* By [[grp.products.holomorph-as-normaliser]], $N = N_{\mathrm{Sym}(G)}(L) = L\operatorname{Aut}(G)$. Since $\operatorname{Aut}(G) = \operatorname{Inn}(G)$, this is $L\operatorname{Inn}(G)$, which equals $LR$ by [[grp.products.left-and-right-translations]]. By the same theorem $\Psi : G \times G \to LR = N$ is a surjective homomorphism with kernel $\lbrace (z, z) : z \in Z(G) \rbrace$, which is trivial because $Z(G)$ is. So $\Psi$ is an isomorphism. It carries $G \times \lbrace e \rbrace$ onto $L$ and $\lbrace e \rbrace \times G$ onto $R$, so $N$ is the internal direct product of $L$ and $R$ ([[grp.products.internal-direct-product]], part 2).

*Part 2.* For $g, h, x \in G$, $\Theta(gh^{-1}, c_h)(x) = gh^{-1}\, h x h^{-1} = g x h^{-1} = \Psi(g, h)(x)$. So the map $(g, h) \mapsto (gh^{-1}, c_h)$ is $\Theta^{-1} \circ \Psi$, the composite of the isomorphism $\Psi : G \times G \to N$ with the inverse of the isomorphism $\Theta : \operatorname{Hol}(G) \to N$. $\blacksquare$

For a finite complete group the surjectivity can be had by counting instead: $LR$ has $|G|^2/|Z(G)| = |G|^2$ elements, and $N$ has $|G| \cdot |\operatorname{Aut}(G)| = |G| \cdot |G/Z(G)| = |G|^2$ elements, so the subgroup $LR$ is all of $N$.

*Uses.* [[grp.products.holomorph-as-normaliser]], [[grp.products.left-and-right-translations]], [[grp.products.internal-direct-product]].

*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.holomorph-of-complete-group.proof-a-complete-normal-subgroup-splits-off of=grp.products.holomorph-of-complete-group check=attacked -->
**Proof B: a complete normal subgroup is a direct factor.**

*Idea.* Whenever a complete group $M$ is a normal subgroup of a group $H$, conjugation by any $u \in H$ acts on $M$ as some element of $M$ does; dividing that element off leaves something that centralises $M$. So $H = M \times C_H(M)$. Apply this to $\widehat{G}$ inside $\operatorname{Hol}(G)$.

*Proof.* Let $H = \operatorname{Hol}(G)$, $M = \widehat{G}$ and $C = C_H(M)$. The subgroup $M$ is normal in $H$ and isomorphic to $G$, so it has trivial centre and only inner automorphisms.

*$M \cap C$ is trivial:* an element of $M$ that commutes with all of $M$ lies in $Z(M)$.

*$C$ is normal in $H$:* if $u \in H$, $w \in C$ and $m \in M$, then $u^{-1} m u \in M$, so $w$ commutes with it, and $(u w u^{-1})\, m\, (u w u^{-1})^{-1} = u\, w\, (u^{-1} m u)\, w^{-1} u^{-1} = m$.

*$MC = H$:* let $u \in H$. Conjugation by $u$ maps $M$ onto $M$ and is an automorphism of $M$. It is inner, so there is $n \in M$ with $u m u^{-1} = n m n^{-1}$ for all $m \in M$. Then $n^{-1}u$ commutes with every $m \in M$, so $n^{-1}u \in C$ and $u \in MC$.

So $H$ is the internal direct product of its normal subgroups $M$ and $C$, and $H \cong M \times C$ ([[grp.products.internal-direct-product]], part 1). Further, $C \cong H/M$ ([[grp.products.direct-factor-quotient]]), and $H/M \cong \operatorname{Aut}(G)$ by the definition of the holomorph. Finally $\operatorname{Aut}(G) = \operatorname{Inn}(G) \cong G/Z(G) = G$ ([[grp.homs.inner-automorphisms]]). So $\operatorname{Hol}(G) \cong G \times G$. $\blacksquare$

By part 3 of [[grp.products.centraliser-of-regular-representation]], $C = \Theta^{-1}(R)$: the second factor found here is the copy of the right translations, so this is the same decomposition as in Proof A.

*Uses.* [[grp.products.holomorph]], [[grp.products.internal-direct-product]], [[grp.products.direct-factor-quotient]], [[grp.homs.inner-automorphisms]], [[grp.homs.inner-automorphism]]. The general statement is [[grp.series.complete-normal-subgroup-is-a-direct-factor]], whose argument is repeated here in full.

*Packaging.* Direct.

**Comparing the two proofs.** Proof A is a computation with explicit permutations, and it gives more than the theorem: for every group it identifies $LR$, and it shows exactly what each hypothesis buys. Proof B never looks inside the holomorph. It uses only that $\operatorname{Hol}(G)$ contains a normal copy of $G$ with quotient $\operatorname{Aut}(G)$, and it applies word for word to any group that contains a complete group as a normal subgroup. The two ideas are different: in A the second factor is written down, in B it is found as a centraliser. The finite count mentioned after Proof A is a third packaging of A and not a new idea.

<!-- unit: kind=proof id=grp.products.holomorph-of-elementary-abelian.proof-automorphisms-are-linear of=grp.products.holomorph-of-elementary-abelian check=attacked -->
**Proof of the theorem on elementary abelian groups.**

*Idea.* An additive bijection of $\mathbb{F}_p^n$ is linear, so the automorphism group is $GL_n(\mathbb{F}_p)$ ([[tech.do-linear-algebra-over-fp]]); adding the translations gives the affine maps.

*Proof.* By [[grp.products.aut-of-elementary-abelian]], the automorphisms of the group $V$ are exactly the maps $v \mapsto Mv$ with $M \in GL_n(\mathbb{F}_p)$, and there are $(p^n - 1)(p^n - p)\cdots(p^n - p^{n-1})$ of them. The left translations of $V$ are the maps $t_w : v \mapsto w + v$. By part 3 of [[grp.products.holomorph-as-normaliser]], the holomorph inside $\mathrm{Sym}(V)$ is the set of all $t_w M$, that is, of all maps $v \mapsto Mv + w$. This is $AGL_n(\mathbb{F}_p)$ as defined in [[grp.products.affine-group]], and its order is $|V| \cdot |GL_n(\mathbb{F}_p)|$. $\blacksquare$

*Uses.* [[grp.products.aut-of-elementary-abelian]], [[grp.products.holomorph-as-normaliser]], [[grp.products.affine-group]].

*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.normaliser-of-regular-subgroup.proof-identify-the-points-with-the-group of=grp.products.normaliser-of-regular-subgroup check=attacked -->
**Proof of the theorem on regular subgroups.**

*Idea.* Name each point of $X$ by the one element of $T$ that carries the base point to it. Under this naming $T$ acts on itself by left multiplication, and everything known about $\lambda(T)$ inside $\mathrm{Sym}(T)$ can be carried back to $X$ ([[tech.transport-structure-along-an-isomorphism]]).

*Part 1.* $\beta$ is a bijection because, $T$ being regular, each $y \in X$ is $t(x_0)$ for exactly one $t \in T$. For any bijection $\beta : T \to X$, the map $\sigma \mapsto \beta^{-1}\sigma\beta$ is a bijection $\mathrm{Sym}(X) \to \mathrm{Sym}(T)$ with inverse $\sigma' \mapsto \beta\sigma'\beta^{-1}$, and it respects composition, since $(\beta^{-1}\sigma\beta)(\beta^{-1}\sigma'\beta) = \beta^{-1}\sigma\sigma'\beta$. For $t, s \in T$,

$$(\beta^{-1}\, t\, \beta)(s) = \beta^{-1}\bigl(t(s(x_0))\bigr) = \beta^{-1}\bigl((ts)(x_0)\bigr) = ts = \lambda(t)(s) .$$

So $\beta^{-1} t \beta = \lambda(t)$.

*Part 2.* An isomorphism of groups carries the normaliser and the centraliser of a subgroup onto those of its image. So $N_{\mathrm{Sym}(X)}(T)$ is carried onto $N_{\mathrm{Sym}(T)}(\lambda(T))$, which is isomorphic to $\operatorname{Hol}(T)$ and equals $\lambda(T) \rtimes \operatorname{Aut}(T)$ by [[grp.products.holomorph-as-normaliser]]. Since $\beta(e) = x_0$, a permutation $\sigma$ fixes $x_0$ exactly when $\beta^{-1}\sigma\beta$ fixes $e$; so the elements of the normaliser fixing $x_0$ correspond to $\operatorname{Aut}(T)$, a complement of $\lambda(T)$. The centraliser of $T$ is carried onto that of $\lambda(T)$, which is $\rho(T) \cong T$ by [[grp.products.centraliser-of-regular-representation]].

*Part 3.* Conjugate subgroups are isomorphic, since conjugation is an isomorphism. Conversely let $T_1, T_2 \le \mathrm{Sym}(X)$ be regular and $f : T_1 \to T_2$ an isomorphism. Let $\beta_i : T_i \to X$, $t \mapsto t(x_0)$, and put $\gamma = \beta_2 f \beta_1^{-1}$, a permutation of $X$. Write $\lambda_i$ for left translation in $T_i$. For $t \in T_1$ and $s \in T_2$, $f\lambda_1(t)f^{-1}(s) = f\bigl(t\, f^{-1}(s)\bigr) = f(t)\, s$, so $f\lambda_1(t)f^{-1} = \lambda_2(f(t))$. Using part 1 for $T_1$ and then for $T_2$,

$$\gamma\, t\, \gamma^{-1} = \beta_2 f\,(\beta_1^{-1} t \beta_1)\, f^{-1}\beta_2^{-1} = \beta_2\, f\lambda_1(t)f^{-1}\, \beta_2^{-1} = \beta_2\, \lambda_2(f(t))\, \beta_2^{-1} = f(t) .$$

So $\gamma T_1 \gamma^{-1} = f(T_1) = T_2$.

*Part 4.* By part 2, $|N_{S_n}(T)| = |\operatorname{Hol}(T)| = n \cdot |\operatorname{Aut}(T)|$, since $|T| = n$. A conjugate of a regular subgroup is regular and isomorphic to it, and by part 3 every regular subgroup isomorphic to $T$ is a conjugate of $T$. The number of conjugates of $T$ in $S_n$ is the index of its normaliser ([[grp.cosets.conjugates-of-subgroup-count]]), which is $n!/(n\,|\operatorname{Aut}(T)|)$. $\blacksquare$

*Uses.* [[grp.products.holomorph-as-normaliser]], [[grp.products.centraliser-of-regular-representation]], [[grp.actions.regular-action]], [[grp.cosets.conjugates-of-subgroup-count]]. The identification in part 1 is the planned [[grp.actions.regular-is-the-group-itself]].

*Packaging.* Direct, by transport of structure.

## Examples and false neighbours

<!-- unit: kind=example id=grp.products.eg-holomorphs-of-small-cyclic-groups check=attacked,script -->
**Example (the holomorphs of $C_2, \dots, C_8$).** By [[grp.products.holomorph-of-cyclic]], $\operatorname{Hol}(C_n)$ is the group of maps $x \mapsto ax + b$ of $\mathbb{Z}/n$ with $a$ a unit.

| $n$ | units modulo $n$ | order $n\varphi(n)$ | $\operatorname{Hol}(C_n)$ |
|---|---|---|---|
| $2$ | $1$ | $2$ | $C_2$ |
| $3$ | $1, 2$ | $6$ | $D_3 \cong S_3$, all permutations of three points |
| $4$ | $1, 3$ | $8$ | $D_4$ |
| $5$ | $1, 2, 3, 4$ | $20$ | $\operatorname{Aff}(\mathbb{F}_5)$, the Frobenius group of order $20$ ([[grp.zoo.f20]]) |
| $6$ | $1, 5$ | $12$ | $D_6 \cong S_3 \times C_2$ |
| $7$ | $1, \dots, 6$ | $42$ | $\operatorname{Aff}(\mathbb{F}_7)$ |
| $8$ | $1, 3, 5, 7$ | $32$ | $C_8 \rtimes (C_2 \times C_2)$ |

For $n = 3, 4, 6$ the only units are $\pm 1$, so $\operatorname{Hol}(C_n) = \mathbb{Z}/n \rtimes \lbrace \pm 1 \rbrace$ with $-1$ acting by inversion. That is $C_n \rtimes_{-1} C_2$, which is $D_n$ by [[grp.products.dihedral-as-semidirect]]. For $n = 4$ these are the eight symmetries of a square acting on its corners ([[grp.products.eg-affine-maps-of-z4]]). For $n = 6$, the centre is $\lbrace \mathrm{id}, t_3 \rbrace$, the maps $x \mapsto \pm x + b$ with $b$ even form a normal subgroup of order $6$ isomorphic to $S_3$ that meets the centre only in the identity, and so $\operatorname{Hol}(C_6) \cong S_3 \times C_2$, in agreement with $\operatorname{Hol}(C_3) \times \operatorname{Hol}(C_2)$ (Exercise 7(b)). For $n = 8$ the units form a four-group, not a cyclic group; Exercise 17 looks inside this holomorph. The numbers of elements of each order are the subject of Exercise 2.

<!-- unit: kind=example id=grp.products.eg-holomorph-of-the-integers check=attacked -->
**Example (the holomorph of $\mathbb{Z}$).** The only automorphisms of $\mathbb{Z}$ are the identity and $x \mapsto -x$ ([[grp.zoo.z-automorphisms]]). So, inside $\mathrm{Sym}(\mathbb{Z})$, the holomorph of $\mathbb{Z}$ is the group of maps $x \mapsto x + k$ and $x \mapsto -x + k$ with $k \in \mathbb{Z}$. This is the infinite dihedral group $D_\infty$ as it is taken in [[grp.zoo.infinite-dihedral]], and $\operatorname{Hol}(\mathbb{Z}) = \mathbb{Z} \rtimes_{-1} C_2$ is the decomposition of [[grp.products.dihedral-as-semidirect]]. By the normaliser theorem, a permutation $\sigma$ of $\mathbb{Z}$ such that $\sigma\, t\, \sigma^{-1}$ is a translation for every translation $t$ (and likewise for $\sigma^{-1}$) is one of these maps. The centre is trivial, since $0$ is the only integer fixed by negation ([[grp.products.centre-of-holomorph]]).

<!-- unit: kind=example id=grp.products.eg-holomorph-is-everything check=attacked,script -->
**Example (when the holomorph is the whole symmetric group).** Inside $\mathrm{Sym}(G)$ the holomorph is all of $\mathrm{Sym}(G)$ exactly when $G$ is trivial, $C_2$, $C_3$ or $V_4$.

For these four groups $|G| \cdot |\operatorname{Aut}(G)|$ is $1 \cdot 1$, $2 \cdot 1$, $3 \cdot 2$ and $4 \cdot 6$, which is $|G|!$ in each case, so the subgroup $L\operatorname{Aut}(G)$ of $\mathrm{Sym}(G)$ is everything. In particular $\operatorname{Hol}(V_4) \cong S_4$, as in Case 2 of the pair. This is the decomposition $S_4 = V \rtimes S_3$ of [[grp.products.sn-as-semidirect]] seen from $V$: the normal four-group acts regularly on the four points, so it plays the part of $L$, and the stabiliser of a point plays the part of $\operatorname{Aut}(V)$.

Conversely, suppose the holomorph is all of $\mathrm{Sym}(G)$. By part 3 of [[grp.products.holomorph-as-normaliser]], every permutation of $G$ that fixes $e$ is then an automorphism. Suppose $G$ has at least five elements (it may be infinite). Choose $a \ne e$, then $b \notin \lbrace e, a, a^{-1} \rbrace$, then $d \notin \lbrace e, a, b, ab \rbrace$. The product $ab$ is different from $e$, $a$ and $b$. The permutation that exchanges $ab$ and $d$ and fixes every other element fixes $e$, $a$ and $b$ but moves $ab$, so it is not a homomorphism. Hence $|G| \le 4$. Among the groups of order at most $4$ only $C_4$ remains, and $\operatorname{Hol}(C_4) = D_4$ has $8 < 24$ elements: the permutation of $\mathbb{Z}/4$ exchanging $1$ and $2$ fixes $0$ but carries an element of order $4$ to one of order $2$.

<!-- unit: kind=example id=grp.products.eg-holomorphs-of-small-nonabelian-groups check=attacked,script -->
**Example (some holomorphs of non-abelian groups).**

- $S_3$ has trivial centre and only inner automorphisms ([[grp.homs.aut-of-s3]]), so $\operatorname{Hol}(S_3) \cong S_3 \times S_3$, of order $36$, by [[grp.products.holomorph-of-complete-group]]. Inside $\mathrm{Sym}(S_3) \cong S_6$ it consists of the $36$ maps $x \mapsto g x h^{-1}$. It has $1$ element of order $1$, $15$ of order $2$, $8$ of order $3$ and $12$ of order $6$.
- $D_4$ has eight automorphisms ([[grp.zoo.d4-automorphisms]]), so $|\operatorname{Hol}(D_4)| = 64$. Four of the automorphisms are inner, so the subgroup $LR$ of all maps $x \mapsto gxh^{-1}$ has $64/2 = 32$ elements, and it has index $2$ in the holomorph.
- $Q_8$ has $24$ automorphisms ([[grp.zoo.q8-automorphisms]]), so $|\operatorname{Hol}(Q_8)| = 192$.
- For $n \ge 3$, $\operatorname{Aut}(D_n)$ is itself isomorphic to $\operatorname{Hol}(C_n)$ ([[grp.zoo.dn-automorphisms]]). So $|\operatorname{Hol}(D_n)| = 2n \cdot n\varphi(n)$: $36$ for $D_3$, $64$ for $D_4$, $144$ for $D_6$.
- $\operatorname{Hol}(C_2^3) = AGL_3(\mathbb{F}_2)$ has $8 \cdot 7 \cdot 6 \cdot 4 = 1344$ elements ([[grp.products.holomorph-of-elementary-abelian]]).

<!-- unit: kind=example id=grp.products.eg-normaliser-of-a-five-cycle check=attacked,script -->
**Example (the normaliser of a $5$-cycle).** Let $c = (1\ 2\ 3\ 4\ 5) \in S_5$. By part 3 of [[grp.products.holomorph-of-cyclic]], with the point $5$ labelled $0$, the normaliser of $\langle c \rangle$ in $S_5$ is the group of the twenty maps $x \mapsto ax + b$ of $\mathbb{Z}/5$, a copy of $\operatorname{Hol}(C_5)$. The map $x \mapsto 2x$ is the permutation $d = (1\ 2\ 4\ 3)$, and

$$d\, c\, d^{-1} = (d(1)\ d(2)\ d(3)\ d(4)\ d(5)) = (2\ 4\ 1\ 3\ 5) = c^2 ,$$

in agreement with $m_2\, t_1\, m_2^{-1} = t_2$. So $N_{S_5}(\langle c \rangle) = \langle c, d \rangle$, of order $20$. Consequently $\langle c \rangle$ has $120/20 = 6$ conjugates: the $24$ five-cycles of $S_5$ lie in six subgroups of order $5$, four in each. The same holds for every prime $p$: the normaliser in $S_p$ of the subgroup generated by a $p$-cycle is a copy of $\operatorname{Aff}(\mathbb{F}_p)$, as was found in another way in Exercise 19 of [[lesson.grp.products.semidirect-families]].

<!-- unit: kind=false-statement id=grp.products.false-isomorphic-holomorphs check=attacked,script -->
**False: "groups with isomorphic holomorphs are isomorphic."**

*Why it is tempting.* The holomorph is built from $G$ and contains a copy of $G$ as a normal subgroup with a very particular complement. It seems that $G$ could be recovered from $\operatorname{Hol}(G)$ as "the" regular normal subgroup.

*Witness.* The dihedral group $D_6 = \langle r, s \rangle$ of order $12$ and the dicyclic group $\mathrm{Dic}_3$ of order $12$ ([[grp.zoo.dic3]]). They are not isomorphic: $\mathrm{Dic}_3$ has elements of order $4$ and $D_6$ has none. Both holomorphs have order $144$, and they are isomorphic. Here is why. Work in $\mathrm{Sym}(D_6)$ with $L = \lambda(D_6)$ and $N = L\operatorname{Aut}(D_6)$, the holomorph of $D_6$, of order $12 \cdot 12$. Let $\alpha$ be the automorphism of $D_6$ with $\alpha(r) = r$ and $\alpha(s) = s r^3$; it is $\alpha_{1,3}$ in the notation of [[grp.zoo.dn-automorphisms]], and it commutes with every automorphism $\alpha_{a,b}$, because $\alpha_{1,3}\alpha_{a,b} = \alpha_{a,\,3+b}$ and $\alpha_{a,b}\alpha_{1,3} = \alpha_{a,\,b+3a}$, and $3a \equiv 3 \pmod 6$ for odd $a$. Put

$$\tau = \lambda(s)\,\alpha \in N .$$

Using $\alpha\lambda(g)\alpha^{-1} = \lambda(\alpha(g))$ and $\alpha^2 = \mathrm{id}$: $\tau^2 = \lambda(s)\lambda(\alpha(s))\alpha^2 = \lambda(s \cdot s r^3) = \lambda(r^3)$, and $\tau\lambda(r)\tau^{-1} = \lambda(s\,\alpha(r)\,s^{-1}) = \lambda(r^{-1})$. So $A = \lambda(r)$ has order $6$, $B = \tau$ has order $4$ and $BAB^{-1} = A^{-1}$. The set $T = \lbrace A^i, A^iB : 0 \le i < 6 \rbrace$ is closed under products by these relations, and its twelve elements send $e$ to the twelve different elements $r^i$ and $r^i s$ of $D_6$. So $T$ is a subgroup of order $12$ that is regular on $D_6$, and it is dicyclic of order $12$ by the definition in [[grp.zoo.dicn]]. It is normal in $N$: this is checked on generators in the solution of Exercise 19, and uses that $\langle r \rangle$ is characteristic in $D_6$ and that $\alpha$ commutes with every automorphism. So

$$N \le N_{\mathrm{Sym}(D_6)}(T) \cong \operatorname{Hol}(\mathrm{Dic}_3)$$

by [[grp.products.normaliser-of-regular-subgroup]]. Since $\mathrm{Dic}_3$ has $12$ automorphisms, the right side has $144$ elements, as $N$ has. So $N = N_{\mathrm{Sym}(D_6)}(T)$, and $\operatorname{Hol}(D_6) \cong \operatorname{Hol}(\mathrm{Dic}_3)$.

The check script confirms each step for this pair, including the count of automorphisms of $\mathrm{Dic}_3$, and confirms that no two non-isomorphic groups of order at most $11$ have isomorphic holomorphs: among those groups the orders of the holomorphs coincide only for $C_4 \times C_2$ and $D_4$ (both $64$), and those two holomorphs have different numbers of elements of order $4$ ($36$ and $20$). Exercise 19 proves the isomorphism for all the pairs $D_{2m}$, $\mathrm{Dic}_m$ with $m \ge 3$ without computing an automorphism group of a dicyclic group.

*Where the argument fails.* The holomorph does contain a regular normal subgroup isomorphic to $G$, namely $\widehat{G}$, but it may contain other regular normal subgroups, and they need not be isomorphic to $G$. Nothing in the group $\operatorname{Hol}(G)$ alone singles out $\widehat{G}$.

<!-- unit: kind=false-statement id=grp.products.false-regular-self-centralising check=attacked,script -->
**False: "the group of left translations is its own centraliser in $\mathrm{Sym}(G)$."**

*Why it is tempting.* It is true for every abelian group, in particular for the cyclic subgroup generated by an $n$-cycle in $S_n$, which is the first example anyone computes. And $L$ acts regularly, so its centraliser has "no room" to be larger than $L$.

*Witness.* $G = S_3$. The centraliser of $L$ in $\mathrm{Sym}(S_3)$ is $R$, the group of right translations, and $L \cap R = \lambda(Z(S_3))$ is trivial: no left translation other than the identity commutes with all left translations. For example $\lambda((1\,2))$ and $\lambda((1\,2\,3))$ do not commute, since $(1\,2)(1\,2\,3) \ne (1\,2\,3)(1\,2)$.

*Where the argument fails.* The count is right: the centraliser of a regular group has exactly as many elements as the group ([[grp.products.normaliser-of-regular-subgroup]], part 2). But "as many elements as $L$" does not mean "equal to $L$". The centraliser is $R$, and $R = L$ exactly when $G$ is abelian ([[grp.products.centraliser-of-regular-representation]], part 2). The slip in a computation is usually this: from $\sigma(g) = g\,\sigma(e)$ one concludes that $\sigma$ is the translation by $\sigma(e)$, without noticing that $\sigma(e)$ stands on the right (Exercise 11).

<!-- unit: kind=false-statement id=grp.products.false-holomorph-of-product check=attacked,script -->
**False: "the holomorph of $G \times H$ is $\operatorname{Hol}(G) \times \operatorname{Hol}(H)$."**

*Why it is tempting.* The translations of $G \times H$ are the pairs of translations, and a pair of automorphisms $(\alpha, \beta)$ is an automorphism of $G \times H$. So $\operatorname{Hol}(G) \times \operatorname{Hol}(H)$ does embed in $\operatorname{Hol}(G \times H)$.

*Witness.* $G = H = C_2$. Then $\operatorname{Hol}(C_2) \times \operatorname{Hol}(C_2)$ has order $2 \cdot 2 = 4$, while $\operatorname{Hol}(C_2 \times C_2) \cong S_4$ has order $24$. A second witness, in which the two factors are not isomorphic: $\operatorname{Hol}(S_3 \times C_2)$ has order $12 \cdot 12 = 144$, because $S_3 \times C_2 \cong D_6$ has $12$ automorphisms, while $\operatorname{Hol}(S_3) \times \operatorname{Hol}(C_2)$ has order $36 \cdot 2 = 72$.

*Where the argument fails.* The embedding is not onto, because $G \times H$ may have automorphisms that do not respect the factors ([[grp.products.false-aut-of-product]]): $C_2 \times C_2$ has six automorphisms, and only the identity is a pair. When $G$ and $H$ are finite of coprime orders, every automorphism is a pair ([[grp.products.aut-of-coprime-product]]) and the statement is true (Exercise 7(b)).

<!-- unit: kind=false-statement id=grp.products.false-holomorph-centreless check=attacked,script -->
**False: "the holomorph of a non-trivial group has trivial centre."**

*Why it is tempting.* A central element of the holomorph must commute with all translations and with all automorphisms. Automorphisms move elements around, and in the examples that come first ($S_3 = \operatorname{Hol}(C_3)$, $\operatorname{Aff}(\mathbb{F}_p)$ for odd $p$, $S_4 = \operatorname{Hol}(V_4)$) the centre is trivial.

*Witness.* $\operatorname{Hol}(C_2) = C_2$ is abelian. $\operatorname{Hol}(C_4) = D_4$ has centre of order $2$, generated by the translation $x \mapsto x + 2$.

*Where the argument fails.* By [[grp.products.centre-of-holomorph]] the centre consists of the translations by elements that every automorphism fixes, and such elements can exist: in $\mathbb{Z}/4$ the element $2$ is the only element of order $2$, so every automorphism fixes it. The same happens in every group with exactly one element of order $2$, such as $C_{2k}$, $Q_8$ and the dicyclic groups. For $C_n$ the centre of the holomorph is trivial exactly when $n$ is odd (Exercise 10).

<!-- unit: kind=false-statement id=grp.products.false-holomorph-is-g-times-g check=attacked,script -->
**False: "$\operatorname{Hol}(G) \cong G \times G$ as soon as $Z(G)$ is trivial"; "… as soon as every automorphism of $G$ is inner"; "… as soon as $|\operatorname{Aut}(G)| = |G|$."**

*Why it is tempting.* Each of the three conditions is part of what completeness gives, and the third makes the orders agree: $|\operatorname{Hol}(G)| = |G|^2$.

*Witnesses.* (a) Trivial centre alone: $A_4$ has trivial centre and $24$ automorphisms, of which $12$ are inner ([[grp.zoo.a4-automorphisms]]). So $|\operatorname{Hol}(A_4)| = 12 \cdot 24 = 288$, not $144$. (b) Only inner automorphisms: $C_2$ has only the identity automorphism, and $\operatorname{Hol}(C_2) = C_2$ has order $2$, not $4$. (c) Equal orders: $D_4$ has $8$ automorphisms, so $|\operatorname{Hol}(D_4)| = 64 = |D_4 \times D_4|$. But the centre of $\operatorname{Hol}(D_4)$ has order $2$, since the elements of $D_4$ fixed by all automorphisms are $e$ and $r^2$ ([[grp.products.centre-of-holomorph]]), while the centre of $D_4 \times D_4$ has order $4$ ([[grp.products.centre-of-product]]).

*Where the argument fails.* In Proof A of [[grp.products.holomorph-of-complete-group]], the map $\Psi : G \times G \to \mathrm{Sym}(G)$ always has kernel the diagonal of the centre and image $L \rtimes \operatorname{Inn}(G)$. In (a) the image is a proper subgroup of the holomorph, of index $2$. In (b) the kernel is not trivial. In (c) both fail, in ways that cancel in the count: the kernel has order $2$ and the image has index $2$.

<!-- unit: kind=false-statement id=grp.products.false-normaliser-of-any-copy-is-the-holomorph check=attacked,script -->
**False: "if a subgroup $T$ of $S_n$ is isomorphic to a group $G$ of order $n$, then $N_{S_n}(T) \cong \operatorname{Hol}(G)$."**

*Why it is tempting.* It is what [[grp.products.normaliser-of-regular-subgroup]] says, with one hypothesis left out; and for a cyclic group of order $n$ generated by an $n$-cycle it is true.

*Witness.* In $S_4$ let $T = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$, a four-group. A permutation normalises $T$ exactly when it carries the partition $\lbrace 1, 2 \rbrace, \lbrace 3, 4 \rbrace$ to itself, since $(1\,2)$ and $(3\,4)$ are the only transpositions in $T$. There are $8$ such permutations, forming a dihedral group generated by $(1\,3\,2\,4)$ and $(1\,2)$. But $\operatorname{Hol}(V_4) \cong S_4$ has order $24$. The regular four-group $\lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ does have normaliser $S_4$.

*Where the argument fails.* In part 1 of the theorem, the map $\beta : T \to X$, $t \mapsto t(x_0)$, must be a bijection. Here the orbit of the point $1$ under $T$ is only $\lbrace 1, 2 \rbrace$, and $(3\,4)$ fixes $1$: the points cannot be named by the elements of $T$.

## Exercises

<!-- unit: kind=exercise id=x.grp.products.holomorph.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $\operatorname{Hol}(\mathbb{Z}/7)$ write $(b, a)$ for the pair consisting of $b \in \mathbb{Z}/7$ and the automorphism "multiply by $a$", for a unit $a$ modulo $7$.

(a) Compute $(2, 3)(1, 5)$ and $(1, 5)(2, 3)$.
(b) Compute $(2, 3)^{-1}$.
(c) Compute $(2, 3)\,(1, 1)\,(2, 3)^{-1}$.
(d) Find the orders of $(4, 6)$, $(1, 2)$ and $(2, 3)$.
(e) Which permutation of $\mathbb{Z}/7$ is $\Theta(2, 3)$? Which point does it fix?

<details>
<summary>Solution</summary>

**Answer.** (a) $(5, 1)$ and $(4, 1)$. (b) $(4, 5)$. (c) $(3, 1)$. (d) $2$, $3$ and $6$. (e) $x \mapsto 3x + 2$; it fixes $6$.

The rule of [[grp.products.holomorph]] reads $(b, a)(d, c) = (b + ad,\ ac)$ here, because the automorphism $a$ applied to $d$ is $ad$.

(a) $(2, 3)(1, 5) = (2 + 3 \cdot 1,\ 15) = (5, 1)$ and $(1, 5)(2, 3) = (1 + 5 \cdot 2,\ 15) = (11, 1) = (4, 1)$. The two differ, so the group is not abelian.

(b) The inverse of $(b, a)$ is $(a^{-1}(-b),\ a^{-1})$. Since $3 \cdot 5 = 15 = 1$, $3^{-1} = 5$, and $(2, 3)^{-1} = (5 \cdot (-2),\ 5) = (-10, 5) = (4, 5)$. Check: $(2, 3)(4, 5) = (2 + 12,\ 15) = (0, 1)$.

(c) $(2, 3)(1, 1) = (2 + 3,\ 3) = (5, 3)$, and $(5, 3)(4, 5) = (5 + 12,\ 15) = (3, 1)$. This is $(3 \cdot 1,\ 1)$: conjugating the translation by $1$ by an element with automorphism part $3$ gives the translation by $3$, as part 1 of [[grp.products.automorphisms-become-inner]] and formula $(1)$ in its proof predict, since $\mathbb{Z}/7$ is abelian.

(d) $(4, 6)^2 = (4 + 24,\ 36) = (28, 1) = (0, 1)$, so the order is $2$. $(1, 2)^2 = (1 + 2,\ 4) = (3, 4)$ and $(1, 2)^3 = (3, 4)(1, 2) = (3 + 4,\ 8) = (0, 1)$, so the order is $3$. For $(2, 3)$: the second coordinate of the $k$-th power is $3^k$, and $3$ has order $6$ modulo $7$ (its powers are $3, 2, 6, 4, 5, 1$), so the order is a multiple of $6$. The first coordinate of the sixth power is $2(1 + 3 + 3^2 + 3^3 + 3^4 + 3^5) = 2 \cdot 364 = 728 = 7 \cdot 104$, which is $0$. So the order is $6$.

(e) $\Theta(b, a)$ is $x \mapsto ax + b$, so $\Theta(2, 3)$ is $x \mapsto 3x + 2$. It fixes $x$ when $2x = -2$, that is $x = -1 = 6$; indeed $3 \cdot 6 + 2 = 20 = 6$.

**Techniques.** None from the registry. Each item is evaluated by the product rule of the definition.

**Where else.** The same arithmetic with the coordinates in the other order is Exercise 2 of [[lesson.grp.products.semidirect-families]]; the general rule for powers is [[grp.products.semidirect-inverse-and-powers]].

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** For each of $n = 5$, $n = 6$ and $n = 8$, find the number of elements of each order in $\operatorname{Hol}(C_n)$.

<details>
<summary>Solution</summary>

**Answer.**

| $n$ | order $1$ | order $2$ | order $3$ | order $4$ | order $5$ | order $6$ | order $8$ |
|---|---|---|---|---|---|---|---|
| $5$ | $1$ | $5$ | | $10$ | $4$ | | |
| $6$ | $1$ | $7$ | $2$ | | | $2$ | |
| $8$ | $1$ | $15$ | | $8$ | | | $8$ |

Work with the maps $f_{a,b} : x \mapsto ax + b$ ([[grp.products.holomorph-of-cyclic]]). From $f_{a,b}f_{c,d} = f_{ac,\,ad+b}$,

$$f_{a,b}^{\,2} = f_{a^2,\ (a+1)b}, \qquad f_{a,b}^{\,k} = f_{a^k,\ (1 + a + \dots + a^{k-1})b} .$$

The maps with $a = 1$ are the translations $t_b$, and $t_b$ has the order of $b$ in $\mathbb{Z}/n$.

*$n = 5$.* Translations: one of order $1$, four of order $5$. For $a \ne 1$, $\mathbb{Z}/5$ being a field, $f_{a,b}$ has the order of $a$ ([[grp.products.affine-group-classes]], part 4): the five maps with $a = 4$ have order $2$, the ten with $a = 2$ or $3$ have order $4$.

*$n = 6$.* Translations: $b = 0$ has order $1$, $b = 3$ order $2$, $b = 2, 4$ order $3$, $b = 1, 5$ order $6$. For $a = 5 = -1$: $f^2 = f_{1,\,0}$, so all six maps have order $2$. Total of order $2$: $1 + 6 = 7$.

*$n = 8$.* Translations: orders $1$ ($b = 0$), $2$ ($b = 4$), $4$ ($b = 2, 6$), $8$ (the four odd $b$).

- $a = 7$: $f^2 = f_{49,\,8b} = f_{1,0}$. Eight maps of order $2$.
- $a = 3$: $f^2 = f_{9,\,4b} = t_{4b}$, which is the identity when $b$ is even and $t_4$, of order $2$, when $b$ is odd. Four maps of order $2$ and four of order $4$.
- $a = 5$: $f^2 = f_{25,\,6b} = t_{6b}$. For $b = 0, 4$ this is the identity: two maps of order $2$. For $b = 2, 6$ it is $t_4$: two maps of order $4$. For odd $b$, $6b$ is $2$ or $6$ modulo $8$, so $f^2$ has order $4$ and $f$ has order $8$: four maps.

Totals: order $2$: $1 + 8 + 4 + 2 = 15$; order $4$: $2 + 4 + 2 = 8$; order $8$: $4 + 4 = 8$; and $1 + 15 + 8 + 8 = 32$.

**Techniques.** [[tech.count-elements-by-order]], organised by the multiplier $a$.

**Where else.** The same sorting by multiplier gives the table in [[grp.products.pair-pentagon-and-affine-maps-of-z5]] and the order statistics on the data sheet [[grp.zoo.f20-data-sheet]]; counting elements of each order tells groups of order $16$ apart in Exercise 17.

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** (a) Find the orders of $\operatorname{Hol}(C_2^3)$, $\operatorname{Hol}(C_3^2)$ and $\operatorname{Hol}(C_5^2)$.

(b) For which primes $p$ and integers $n \ge 1$ is every permutation of the set $\mathbb{F}_p^n$ of the form $v \mapsto Mv + w$ with $M \in GL_n(\mathbb{F}_p)$?

(c) What fraction of the permutations of the eight vectors of $\mathbb{F}_2^3$ are of that form?

<details>
<summary>Solution</summary>

**Answer.** (a) $1344$, $432$ and $12000$. (b) Exactly for $p^n = 2$, $3$ and $4$. (c) One in thirty.

(a) By [[grp.products.holomorph-of-elementary-abelian]] the order is $p^n (p^n - 1)(p^n - p)\cdots(p^n - p^{n-1})$: $8 \cdot 7 \cdot 6 \cdot 4 = 1344$; $9 \cdot 8 \cdot 6 = 432$; $25 \cdot 24 \cdot 20 = 12000$.

(b) The maps $v \mapsto Mv + w$ form the holomorph of $V = \mathbb{F}_p^n$ inside $\mathrm{Sym}(V)$. By [[grp.products.eg-holomorph-is-everything]] the holomorph of a group is the whole symmetric group only for the trivial group, $C_2$, $C_3$ and $V_4$. Among the groups $C_p^n$ with $n \ge 1$ these are $C_2$, $C_3$ and $C_2^2$. A direct check: the orders $2 \cdot 1$, $3 \cdot 2$, $4 \cdot 3 \cdot 2$ equal $2!$, $3!$, $4!$, while for $p^n = 5$ the order is $20 < 120$.

(c) $8! = 40320$ and $40320 / 1344 = 30$.

**Techniques.** None from the registry. The orders are read off the theorem, and (b) quotes the example.

**Where else.** The order of $GL_n(\mathbb{F}_p)$ as a count of ordered bases is [[grp.products.aut-of-elementary-abelian]] and [[grp.linear.order-of-gl]]; $AGL_2(\mathbb{F}_2) \cong S_4$ is Exercise 10 of [[lesson.grp.products.semidirect-families]].

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** For $n = 4$, $5$ and $6$ let $c = (1\ 2\ \dots\ n) \in S_n$.

(a) Find the order of the normaliser of $\langle c \rangle$ in $S_n$.
(b) List the elements of the normaliser for $n = 4$ and for $n = 6$, and give two generators for $n = 5$.
(c) How many subgroups of $S_n$ are generated by an $n$-cycle?

<details>
<summary>Solution</summary>

**Answer.** (a) $8$, $20$, $12$. (c) $3$, $6$, $60$.

(b) For $n = 4$: $e$, $(1\,2\,3\,4)$, $(1\,3)(2\,4)$, $(1\,4\,3\,2)$, $(1\,3)$, $(2\,4)$, $(1\,2)(3\,4)$, $(1\,4)(2\,3)$.

For $n = 6$: $e$, $(1\,2\,3\,4\,5\,6)$, $(1\,3\,5)(2\,4\,6)$, $(1\,4)(2\,5)(3\,6)$, $(1\,5\,3)(2\,6\,4)$, $(1\,6\,5\,4\,3\,2)$, and $(1\,5)(2\,4)$, $(1\,6)(2\,5)(3\,4)$, $(2\,6)(3\,5)$, $(1\,2)(3\,6)(4\,5)$, $(1\,3)(4\,6)$, $(1\,4)(2\,3)(5\,6)$.

For $n = 5$: $c$ and $d = (1\,2\,4\,3)$.

By part 3 of [[grp.products.holomorph-of-cyclic]], with the point $i$ labelled by $i$ modulo $n$ (so $n$ is labelled $0$), the normaliser is the group of maps $x \mapsto ax + b$ with $a$ a unit, of order $n\varphi(n)$: $4 \cdot 2$, $5 \cdot 4$, $6 \cdot 2$.

For $n = 4$ and $n = 6$ the units are $\pm 1$. The maps $x \mapsto x + b$ are the powers of $c$. The maps $x \mapsto -x + b$: for $n = 4$, $b = 0$ gives $1 \leftrightarrow 3$ with $2$ and $4$ fixed, that is $(1\,3)$; $b = 1$ gives $4 \mapsto 1$, $1 \mapsto 4$, $2 \mapsto 3$, $3 \mapsto 2$, that is $(1\,4)(2\,3)$; $b = 2$ gives $(2\,4)$; $b = 3$ gives $(1\,2)(3\,4)$. For $n = 6$, $x \mapsto -x + b$ with $b = 0, 1, \dots, 5$ gives the six permutations listed after the powers of $c$, in that order; for instance $b = 3$ sends $1 \mapsto 2$, $2 \mapsto 1$, $3 \mapsto 6$ (label $0$), $6 \mapsto 3$, $4 \mapsto 5$, $5 \mapsto 4$.

For $n = 5$ the units are generated by $2$, and $x \mapsto 2x$ is $1 \mapsto 2 \mapsto 4 \mapsto 3 \mapsto 1$ with $5$ fixed; every map is $t_b m_a = c^b d^j$ ([[grp.products.eg-normaliser-of-a-five-cycle]]).

(c) The subgroups generated by an $n$-cycle are the conjugates of $\langle c \rangle$, since all $n$-cycles are conjugate in $S_n$. Their number is the index of the normaliser: $24/8 = 3$, $120/20 = 6$, $720/12 = 60$. As a check, there are $(n-1)!$ cycles of length $n$ and each such subgroup contains $\varphi(n)$ of them: $6/2$, $24/4$, $120/2$.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]] for (c); [[tech.realise-inside-a-concrete-group]], reading the normaliser as affine maps on labels, for (a) and (b).

**Where else.** The same count of conjugates gives the number of Sylow $p$-subgroups in [[grp.sylow.counting]]; the normaliser of a $p$-cycle in $S_p$ was found by two other routes in Exercise 19 of [[lesson.grp.products.semidirect-families]]; the general count is part 4 of [[grp.products.normaliser-of-regular-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** Number the elements of $S_3$ as $1 = e$, $2 = (1\,2\,3)$, $3 = (1\,3\,2)$, $4 = (1\,2)$, $5 = (1\,3)$, $6 = (2\,3)$. With this numbering, left multiplication by $(1\,2\,3)$ is the permutation $(1\,2\,3)(4\,5\,6)$ of the six numbers, and left multiplication by $(1\,2)$ is $(1\,4)(2\,6)(3\,5)$. Find all permutations in $S_6$ that commute with both.

<details>
<summary>Solution</summary>

**Answer.** Six permutations: $e$, $(1\,2\,3)(4\,6\,5)$, $(1\,3\,2)(4\,5\,6)$, $(1\,4)(2\,5)(3\,6)$, $(1\,5)(2\,6)(3\,4)$, $(1\,6)(2\,4)(3\,5)$.

The two given permutations are $\lambda((1\,2\,3))$ and $\lambda((1\,2))$, and $(1\,2\,3)$, $(1\,2)$ generate $S_3$, so the two generate $L = \lambda(S_3)$. A permutation commutes with both exactly when it commutes with every element of $L$. By part 1 of [[grp.products.centraliser-of-regular-representation]] the centraliser of $L$ is the group $R$ of the six right multiplications $x \mapsto xk$.

Right multiplication by $c = (1\,2\,3)$: $e \mapsto c$, $c \mapsto c^2$, $c^2 \mapsto e$, which is the cycle $(1\,2\,3)$ on the numbers; and $(1\,2)c = (2\,3)$, $(2\,3)c = (1\,3)$, $(1\,3)c = (1\,2)$ (permutations are composed from right to left), which is $4 \mapsto 6 \mapsto 5 \mapsto 4$. So it is $(1\,2\,3)(4\,6\,5)$, and right multiplication by $c^2$ is its inverse $(1\,3\,2)(4\,5\,6)$.

Right multiplication by $t = (1\,2)$: $e \mapsto t$, $c \mapsto ct = (1\,3)$, $c^2 \mapsto c^2 t = (2\,3)$, and back, since $t^2 = e$: $(1\,4)(2\,5)(3\,6)$. Multiplying by the two rotations of the numbers gives the remaining two: right multiplication by $(1\,3)$ is $(1\,5)(2\,6)(3\,4)$ and by $(2\,3)$ is $(1\,6)(2\,4)(3\,5)$.

None of the five non-identity answers is a left multiplication: for instance left multiplication by $c$ is $(1\,2\,3)(4\,5\,6)$, and right multiplication by $c$ is $(1\,2\,3)(4\,6\,5)$. This is $L \cap R = \lambda(Z(S_3)) = \lbrace e \rbrace$.

**Techniques.** [[tech.left-and-right-translations-commute]]; [[tech.check-on-generators]] to reduce "commutes with $L$" to the two given permutations.

**Where else.** The same computation for $Q_8$ inside $S_8$ is in [[grp.permutations.eg-cayley-quaternion]]; the centraliser of an arbitrary permutation is described through its cycles in [[grp.products.centraliser-as-wreath]].

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** For a finite group $G$ let $P(G)$ be the set of all permutations of $G$ of the form $x \mapsto g\,x\,h$ with $g, h \in G$. For each of $G = S_3$, $D_4$, $Q_8$, $A_4$ and $C_8$, find the number of elements of $P(G)$ and the index of $P(G)$ in the holomorph of $G$ inside $\mathrm{Sym}(G)$.

<details>
<summary>Solution</summary>

**Answer.**

| $G$ | $S_3$ | $D_4$ | $Q_8$ | $A_4$ | $C_8$ |
|---|---|---|---|---|---|
| number of elements of $P(G)$ | $36$ | $32$ | $32$ | $144$ | $8$ |
| index in the holomorph | $1$ | $2$ | $6$ | $2$ | $4$ |

$P(G)$ is the set $LR$ of [[grp.products.left-and-right-translations]], since $x \mapsto gxh$ is $\lambda(g)\rho(h^{-1})$. By that theorem it is a subgroup with $|G|^2/|Z(G)|$ elements, and its index in the holomorph is $|\operatorname{Aut}(G)|/|\operatorname{Inn}(G)|$, where $|\operatorname{Inn}(G)| = |G|/|Z(G)|$.

- $S_3$: centre trivial, $36$ elements; $\operatorname{Aut}(S_3) = \operatorname{Inn}(S_3)$, index $1$.
- $D_4$: centre of order $2$, $64/2 = 32$; eight automorphisms, four inner ([[grp.zoo.d4-automorphisms]]), index $2$.
- $Q_8$: centre of order $2$, $32$ elements; $24$ automorphisms, four inner ([[grp.zoo.q8-automorphisms]]), index $6$.
- $A_4$: centre trivial, $144$ elements; $24$ automorphisms, twelve inner ([[grp.zoo.a4-automorphisms]]), index $2$.
- $C_8$: abelian, so $Z = G$ and $P(G) = L$ has $64/8 = 8$ elements; four automorphisms, one inner, index $4$.

So $D_4$ and $Q_8$ each have $32$ two-sided translations, but holomorphs of different orders, $64$ and $192$. (The two groups of two-sided translations are $(D_4 \times D_4)/\Delta_Z$ and $(Q_8 \times Q_8)/\Delta_Z$, the central products that [[grp.products.d4-d4-is-q8-q8]] shows to be isomorphic; the check script confirms only that they have the same number of elements of each order.)

**Techniques.** [[tech.left-and-right-translations-commute]]: the two-sided translations are the image of $G \times G$, and the count is the order of that image.

**Where else.** The kernel of $G \times G \to LR$ is a diagonal subgroup in the sense of [[grp.products.diagonal-subgroup]]; the quotient $(G \times G)/\Delta_Z$ is a central product of $G$ with itself ([[grp.products.central-product]]); the quotient $\operatorname{Aut}(G)/\operatorname{Inn}(G)$ is [[grp.homs.outer-automorphism-group]].

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.07 form=true-false marking=rule level=2 check=attacked -->
**Exercise 7.** True or false? Give a proof or a witness.

(a) If $Z(G)$ is trivial, then every automorphism of $\operatorname{Hol}(G)$ is inner.
(b) If $G$ and $H$ are finite groups of coprime orders, then $\operatorname{Hol}(G \times H) \cong \operatorname{Hol}(G) \times \operatorname{Hol}(H)$.
(c) If $\operatorname{Hol}(G)$ is abelian, then $G$ has at most two elements.
(d) If the subgroup $\widehat{A} = \lbrace (e, a) \rbrace$ is normal in $\operatorname{Hol}(G)$, then $G$ has no automorphism other than the identity.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True. (d) True.

(a) Witness: $G = S_3$. By [[grp.products.holomorph-of-complete-group]], $\operatorname{Hol}(S_3) \cong S_3 \times S_3$. The map $(g, h) \mapsto (h, g)$ is an automorphism of $S_3 \times S_3$ that exchanges the two normal subgroups $S_3 \times \lbrace e \rbrace$ and $\lbrace e \rbrace \times S_3$. An inner automorphism carries every normal subgroup to itself. So this automorphism is not inner. (The centre of $S_3 \times S_3$ is trivial, so a trivial centre of the holomorph does not help either. Inside $\mathrm{Sym}(S_3)$ the exchange is conjugation by the inversion map, which exchanges $L$ and $R$.)

(b) By part 3 of [[grp.products.aut-of-coprime-product]], every automorphism of $G \times H$ is $\alpha \times \beta : (g, h) \mapsto (\alpha(g), \beta(h))$ for exactly one pair $\alpha \in \operatorname{Aut}(G)$, $\beta \in \operatorname{Aut}(H)$, and $(\alpha \times \beta)(\alpha' \times \beta') = \alpha\alpha' \times \beta\beta'$. Define

$$\Omega : \operatorname{Hol}(G) \times \operatorname{Hol}(H) \to \operatorname{Hol}(G \times H), \qquad \bigl((g, \alpha), (h, \beta)\bigr) \mapsto \bigl((g, h),\ \alpha \times \beta\bigr) .$$

It is a bijection, because every element of the target is $((g, h), \alpha \times \beta)$ for exactly one quadruple. It is a homomorphism: the product of $((g, \alpha), (h, \beta))$ and $((g', \alpha'), (h', \beta'))$ is $((g\alpha(g'), \alpha\alpha'), (h\beta(h'), \beta\beta'))$, which $\Omega$ sends to $((g\alpha(g'), h\beta(h')),\ \alpha\alpha' \times \beta\beta')$; and in $\operatorname{Hol}(G \times H)$,

$$\bigl((g, h), \alpha \times \beta\bigr)\bigl((g', h'), \alpha' \times \beta'\bigr) = \bigl((g, h)\,(\alpha(g'), \beta(h')),\ \alpha\alpha' \times \beta\beta'\bigr),$$

which is the same element. Without coprimality the statement is false ([[grp.products.false-holomorph-of-product]]).

(c) By [[grp.products.semidirect-abelian-iff]], $\operatorname{Hol}(G) = G \rtimes \operatorname{Aut}(G)$ is abelian only if $G$ is abelian and the action is trivial, which here means that every automorphism of $G$ is the identity map. Since $G$ is abelian, $x \mapsto x^{-1}$ is an automorphism ([[grp.homs.inversion-automorphism]]), so $x = x^{-1}$ for all $x$: every non-identity element has order $2$. Then $G$ is a vector space over $\mathbb{F}_2$ ([[grp.pgroups.elementary-abelian]]). If it had two different non-zero elements $u, v$, these would be linearly independent, and a basis containing them would give a linear bijection that exchanges $u$ and $v$ and fixes the other basis vectors, an automorphism other than the identity. (For an infinite group the basis exists by Zorn's lemma, [[grp.order.zorn]].) So $G$ has at most one non-zero element.

(d) By [[grp.products.semidirect-direct-iff-trivial-action]], the complement $\widehat{A}$ of $\widehat{G}$ is normal exactly when the action is trivial, that is, when $a(g) = g$ for all $a \in \operatorname{Aut}(G)$ and $g \in G$. That says every automorphism is the identity.

**Techniques.** [[tech.distinguish-by-an-invariant]] in (a), in the form "an inner automorphism preserves each normal subgroup"; [[tech.search-the-small-groups-first]] to find the witness. Parts (b) to (d) apply theorems of earlier lessons directly.

**Where else.** The exchange automorphism of $G \times G$ reappears as the top group of the wreath product $G \wr C_2$ ([[grp.products.wreath-product]]); the groups with no automorphism but the identity are found in the same way wherever $\operatorname{Aut}$ is discussed ([[grp.homs.automorphism-group]]); automorphisms of products that do not respect the factors are the subject of [[grp.products.endomorphisms-as-matrices]].

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** For a subgroup $K$ of a group $G$ write $\widehat{K}$ for the subgroup $\lbrace (k, \mathrm{id}) : k \in K \rbrace$ of $\operatorname{Hol}(G)$. For each of $G = V_4$, $G = \mathbb{Z}/4 \times \mathbb{Z}/2$ and $G = D_4$, list the subgroups $K$ of $G$ for which $\widehat{K}$ is a normal subgroup of $\operatorname{Hol}(G)$, and say how many subgroups $G$ has in all.

<details>
<summary>Solution</summary>

**Answer.** $V_4$: two of its five subgroups, the trivial subgroup and $V_4$. $\mathbb{Z}/4 \times \mathbb{Z}/2$: four of its eight subgroups, namely $\lbrace 0 \rbrace$, $\langle (2, 0) \rangle$, $\lbrace (0,0), (2,0), (0,1), (2,1) \rbrace$ and the whole group. $D_4$: four of its ten subgroups, namely $\lbrace e \rbrace$, $\langle r^2 \rangle$, $\langle r \rangle$ and $D_4$.

By part 2 of [[grp.products.automorphisms-become-inner]], $\widehat{K}$ is normal in the holomorph exactly when $K$ is characteristic in $G$. So the task is to find the characteristic subgroups.

*$V_4$.* Every permutation of the three non-identity elements is an automorphism (Case 2 of the pair), so the three subgroups of order $2$ are carried to one another. Only the trivial subgroup and $V_4$ are characteristic.

*$G = \mathbb{Z}/4 \times \mathbb{Z}/2$.* Its subgroups are: $\lbrace 0 \rbrace$; three of order $2$, generated by $(2,0)$, $(0,1)$, $(2,1)$; three of order $4$, namely $\langle (1,0) \rangle$, $\langle (1,1) \rangle$ and $E = \lbrace (0,0), (2,0), (0,1), (2,1) \rbrace$; and $G$. The subgroup $\langle (2,0) \rangle$ is the set of all doubles $2x$, and $E$ is the set of all $x$ with $2x = 0$; an automorphism $\theta$ carries doubles to doubles, and $2x = 0$ exactly when $2\theta(x) = 0$, so both are characteristic. The others are not: $(a, b) \mapsto (a,\ a + b)$ (with $a$ reduced modulo $2$ in the second place) is an automorphism carrying $\langle (1,0) \rangle$ to $\langle (1,1) \rangle$, and $(a, b) \mapsto (a + 2b,\ b)$ is an automorphism carrying $\langle (0,1) \rangle$ to $\langle (2,1) \rangle$. Both maps are additive, and each is its own inverse.

*$D_4$.* Its ten subgroups are: $\lbrace e \rbrace$; $\langle r^2 \rangle$; the four subgroups generated by a reflection; $\langle r \rangle$; the two four-groups $\lbrace e, r^2, s, sr^2 \rbrace$ and $\lbrace e, r^2, sr, sr^3 \rbrace$; and $D_4$ ([[grp.zoo.d4-subgroup-lattice]]). The centre $\langle r^2 \rangle$ is characteristic ([[grp.homs.centre-characteristic]]). $\langle r \rangle$ is characteristic because $r$ and $r^3$ are the only elements of order $4$. The automorphism $\alpha$ with $\alpha(r) = r$, $\alpha(s) = sr$ ([[grp.zoo.dn-automorphisms]], with $a = 1$, $b = 1$) cycles the four reflection subgroups and exchanges the two four-groups. So no subgroup generated by a reflection, and neither four-group, is characteristic.

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]], in its first half: a subgroup defined without choices (the doubles, the elements killed by $2$, the centre, the subgroup generated by all elements of order $4$) is characteristic. The others are excluded by exhibiting an automorphism.

**Where else.** [[grp.homs.false-normal-is-characteristic]] uses the same four-groups of $D_4$; [[grp.zoo.false-subgroups-of-abelian-groups-are-characteristic]]; the subgroups of doubles and of elements killed by $p$ are the characteristic subgroups used in [[grp.products.aut-of-coprime-product.proof-torsion-parts-are-characteristic]].

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.09 form=prove marking=judged level=3 check=attacked -->
**Exercise 9.** Let $G$ be a group with at least two elements, and let $\operatorname{Hol}(G)$ act on the set $G$ by $(g, a) \cdot x = g\,a(x)$.

(a) Prove that the following are equivalent: (i) for all $x \ne y$ and $x' \ne y'$ in $G$ there is $u \in \operatorname{Hol}(G)$ with $u \cdot x = x'$ and $u \cdot y = y'$; (ii) for all $g, g' \in G$ other than $e$ there is an automorphism $a$ of $G$ with $a(g) = g'$.
(b) Prove that if $G$ is finite and (ii) holds, then $G \cong C_p^n$ for a prime $p$ and some $n \ge 1$.
(c) Prove that every group $C_p^n$ satisfies (ii).
(d) Show by an example that (b) fails for infinite groups.

<details>
<summary>Solution</summary>

Write $N = \Theta(\operatorname{Hol}(G)) = L\operatorname{Aut}(G)$; the action is the action of the permutation group $N$ on $G$ ([[grp.products.holomorph-as-normaliser]]).

(a) (ii) $\Rightarrow$ (i). Let $x \ne y$ and $x' \ne y'$. Then $g = x^{-1}y$ and $g' = x'^{-1}y'$ are not $e$; choose $a \in \operatorname{Aut}(G)$ with $a(g) = g'$ and put $\sigma = \lambda(x')\,a\,\lambda(x^{-1}) \in N$. Then $\sigma(x) = x'\,a(e) = x'$ and $\sigma(y) = x'\,a(x^{-1}y) = x'g' = y'$.

(i) $\Rightarrow$ (ii). Let $g, g' \ne e$. By (i) there is $\sigma \in N$ with $\sigma(e) = e$ and $\sigma(g) = g'$. An element of $N$ that fixes $e$ is an automorphism of $G$, by part 3 of the normaliser theorem.

(b) Automorphisms preserve orders, so by (ii) all non-identity elements of $G$ have the same order. $G$ is finite with more than one element, so some prime $p$ divides $|G|$ and $G$ has an element of order $p$ ([[grp.actions.cauchy]]). Hence every non-identity element has order $p$. If another prime $q$ divided $|G|$ there would be an element of order $q$; so $|G|$ is a power of $p$. A non-trivial finite $p$-group has a non-trivial centre ([[grp.pgroups.centre-nontrivial]]); let $z \ne e$ be central. Every automorphism carries $Z(G)$ to itself ([[grp.homs.centre-characteristic]]), and by (ii) every $g \ne e$ is $a(z)$ for some automorphism $a$; so every element is central. Thus $G$ is abelian with $x^p = e$ for all $x$, an elementary abelian $p$-group, and $G \cong C_p^n$ ([[grp.pgroups.elementary-abelian]]).

Finiteness was used twice: for the element of prime order, and for the non-trivial centre.

(c) Write $C_p^n$ as $V = \mathbb{F}_p^n$, with $e_1 = (1, 0, \dots, 0)$. Let $v \in V$ be non-zero. Choose $v_1 = v$ and then, for $k = 2, \dots, n$ in turn, some $v_k \notin \langle v_1, \dots, v_{k-1} \rangle$; this is possible because that subgroup has at most $p^{k-1} < p^n$ elements. By part 3 of [[grp.products.aut-of-elementary-abelian]] there is an automorphism $\varphi$ of $V$ with $\varphi(e_1) = v$. In the same way there is an automorphism $\varphi'$ with $\varphi'(e_1) = v'$ for any other non-zero $v'$, and $\varphi'\varphi^{-1}$ carries $v$ to $v'$.

(d) $G = (\mathbb{Q}, +)$. For non-zero rationals $g, g'$, multiplication by $g'/g$ is an automorphism of $\mathbb{Q}$ carrying $g$ to $g'$. But $\mathbb{Q}$ is not $C_p^n$: it is infinite and its non-zero elements have infinite order.

**Techniques.** [[tech.let-the-group-act]] (two-point transitivity is read as transitivity of a point stabiliser on the remaining points); [[tech.pass-through-a-characteristic-subgroup]] (the centre) in (b).

**Where else.** The reduction of $2$-transitivity to a point stabiliser is [[grp.permutations.k-transitive-by-stabilisers]]; the affine groups are $2$-transitive by [[grp.linear.affine-two-transitive]]; the same argument, all non-identity elements conjugate under a larger group, shows that a minimal normal subgroup of a finite solvable group is elementary abelian ([[grp.solvable.minimal-normal-elementary-abelian]]) and is step 4 of Exercise 21 of [[lesson.grp.products.semidirect-families]].

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.10 form=compute marking=rule level=2 check=attacked -->
**Exercise 10.** For every $n \ge 1$, find the centre of the group of maps $x \mapsto ax + b$ of $\mathbb{Z}/n$ with $a$ a unit modulo $n$.

<details>
<summary>Solution</summary>

**Answer.** If $n$ is odd the centre is trivial. If $n$ is even the centre has two elements, the identity and the translation $x \mapsto x + n/2$.

The group is the holomorph of $\mathbb{Z}/n$ ([[grp.products.holomorph-of-cyclic]]). By [[grp.products.centre-of-holomorph]] its centre consists of the translations $t_g$ by the elements $g$ with $ag = g$ for every unit $a$.

Since $-1$ is a unit, such a $g$ satisfies $-g = g$, that is $2g = 0$. If $n$ is odd, $2$ is a unit modulo $n$ and $g = 0$. If $n$ is even, $2g = 0$ leaves $g = 0$ and $g = n/2$. The element $n/2$ is fixed by every unit: a unit $a$ modulo an even number is odd, so $(a - 1)\cdot n/2 = \frac{a-1}{2}\, n$ is a multiple of $n$.

For $n = 1$ the group is trivial. For $n = 2$ it has two elements and is its own centre; for $n = 4$ the centre of $D_4$ is found again.

**Techniques.** [[tech.interpret-the-fixed-points]]: central in the holomorph means fixed by every automorphism.

**Where else.** The centre of $D_n$, which is $\mathbb{Z}/n \rtimes \lbrace \pm 1 \rbrace$ inside this group, is found in the same way in [[grp.zoo.dn-centre]] and part 3 of [[grp.products.generalised-dihedral]]; the general statement is [[grp.products.semidirect-centre]].

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.11 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 11.** The following argument claims to show that, for every group $G$, a permutation of $G$ that commutes with all left translations is itself a left translation. For $G = S_3$ the conclusion is false. Exactly one step is wrong. Which one, and why?

1. Let $\sigma \in \mathrm{Sym}(G)$ commute with $\lambda(g)$ for every $g \in G$.
2. For every $g \in G$ we have $g = \lambda(g)(e)$, so $\sigma(g) = \sigma\bigl(\lambda(g)(e)\bigr) = \lambda(g)\bigl(\sigma(e)\bigr)$.
3. Put $k = \sigma(e)$. By step 2, $\sigma(g) = gk$ for every $g \in G$.
4. So $\sigma$ is the left translation $\lambda(k)$.
5. Hence the centraliser of $L = \lambda(G)$ in $\mathrm{Sym}(G)$ is contained in $L$.

<details>
<summary>Solution</summary>

**Answer.** Step 4.

Step 3 says $\sigma(g) = gk$: the element $k$ stands on the right of $g$. The left translation $\lambda(k)$ is $g \mapsto kg$. So $\sigma$ is right multiplication by $k$, which is $\rho(k^{-1})$, and it equals $\lambda(k)$ only when $gk = kg$ for all $g$, that is, when $k$ is central. In $S_3$, where the centre is trivial, no right multiplication by $k \ne e$ is a left translation.

Steps 1 to 3 are correct, and they are Proof A of part 1 of [[grp.products.centraliser-of-regular-representation]]: the centraliser of $L$ is $R$. Step 5 is a correct deduction from step 4. The corrected conclusion is that the centraliser of $L$ is $R$, which is contained in $L$ exactly when $G$ is abelian.

**Techniques.** None from the registry. The argument is read line by line, keeping track of the side on which each factor stands.

**Where else.** The false conclusion is [[grp.products.false-regular-self-centralising]]. The same confusion of sides is behind [[grp.permutations.false-right-multiplication-is-a-homomorphism]].

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.12 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 12.** A subgroup $T$ of $S_n$ is *regular* if for all points $i, j$ there is exactly one $t \in T$ with $t(i) = j$.

(a) How many regular subgroups does $S_4$ have? How many of them are cyclic?
(b) How many regular subgroups does $S_6$ have? How many of them are cyclic?

<details>
<summary>Solution</summary>

**Answer.** (a) Four: three cyclic, and one four-group. (b) Eighty: sixty cyclic, and twenty isomorphic to $S_3$.

A regular subgroup of $S_n$ has exactly $n$ elements, one for each image of the point $1$. Conversely every group $T$ of order $n$ occurs as a regular subgroup, namely as its group of left translations after numbering its elements ([[grp.permutations.cayley]]). By part 3 of [[grp.products.normaliser-of-regular-subgroup]] the regular subgroups isomorphic to a given $T$ form one conjugacy class of subgroups, and by part 4 their number is the index of the normaliser,

$$\frac{n!}{n \cdot |\operatorname{Aut}(T)|} = \frac{(n-1)!}{|\operatorname{Aut}(T)|} .$$

(a) The groups of order $4$ are $C_4$ and $V_4$, with $2$ and $6$ automorphisms. So there are $3!/2 = 3$ regular cyclic subgroups, the ones generated by the $4$-cycles, and $3!/6 = 1$ regular four-group, which is $\lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$.

(b) The groups of order $6$ are $C_6$ and $S_3$ ([[grp.classification.order-up-to-7]]), with $2$ and $6$ automorphisms ([[grp.homs.aut-of-cyclic]], [[grp.homs.aut-of-s3]]). So there are $5!/2 = 60$ regular cyclic subgroups, generated by the $6$-cycles, and $5!/6 = 20$ regular copies of $S_3$.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]]: the number of conjugates is the index of the normaliser, and the normaliser is a holomorph.

**Where else.** [[grp.sylow.counting]] counts Sylow subgroups in this way; [[grp.zoo.s4-subgroups]] lists the two kinds of four-group in $S_4$, of which only one is regular; a non-regular copy behaves differently ([[grp.products.false-normaliser-of-any-copy-is-the-holomorph]]).

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $n \ge 3$ be odd and let $H$ be the group of maps $f_{a,b} : x \mapsto ax + b$ of $\mathbb{Z}/n$ with $a$ a unit. Let $T$ be the subgroup of translations $t_b = f_{1,b}$.

(a) Prove that every automorphism of $H$ maps $T$ onto $T$.
(b) Prove that every automorphism of $H$ is inner.
(c) Deduce that $\operatorname{Hol}(C_n)$ is a complete group for odd $n \ge 3$; in particular $\operatorname{Aff}(\mathbb{F}_p)$ is complete for every odd prime $p$. Why does the conclusion fail for even $n$?

<details>
<summary>Solution</summary>

Two formulas are used throughout; both follow from $f_{a,b}f_{c,d} = f_{ac,\,ad+b}$:

$$f_{c,d}\; t_b\; f_{c,d}^{-1} = t_{cb}, \qquad t_{x_0}\, f_{a,0}\, t_{x_0}^{-1} = f_{a,\ (1-a)x_0} .$$

For the first, $f_{c,d}\,t_b\,f_{c,d}^{-1}$ sends $x$ to $c\bigl(c^{-1}(x - d) + b\bigr) + d = x + cb$. For the second, $x \mapsto a(x - x_0) + x_0 = ax + (1-a)x_0$.

(a) *$T$ is the derived subgroup of $H$.* The commutator $f_{a,0}\,t_b\,f_{a,0}^{-1}\,t_b^{-1}$ equals $t_{ab}\,t_{-b} = t_{(a-1)b}$. Since $n$ is odd, $2$ is a unit modulo $n$; with $a = 2$ the commutator is $t_b$. So every translation is a commutator. Conversely $f_{a,b} \mapsto a$ is a homomorphism from $H$ to the abelian group $(\mathbb{Z}/n)^\times$ with kernel $T$, so every commutator lies in $T$. Hence $T$ is the subgroup generated by the commutators. An automorphism carries commutators to commutators, so it maps $T$ onto $T$ ([[grp.solvable.derived-subgroup]]).

(b) Let $\theta \in \operatorname{Aut}(H)$. By (a), $\theta$ restricts to an automorphism of $T \cong \mathbb{Z}/n$, so there is a unit $u$ with $\theta(t_b) = t_{ub}$ for all $b$ ([[grp.homs.aut-of-cyclic]]). Conjugation by $f_{u,0}$ has the same effect on $T$, by the first formula. So $\theta_1 = (\text{conjugation by } f_{u,0})^{-1} \circ \theta$ is an automorphism of $H$ that fixes every translation.

Let $a$ be a unit and write $\theta_1(f_{a,0}) = f_{a',\beta}$. Apply $\theta_1$ to $f_{a,0}\,t_b\,f_{a,0}^{-1} = t_{ab}$: the right side is fixed, and the left side becomes $f_{a',\beta}\,t_b\,f_{a',\beta}^{-1} = t_{a'b}$. With $b = 1$ this gives $a' = a$. So there is a function $\beta$ on the units with

$$\theta_1(f_{a,0}) = f_{a,\ \beta(a)} .$$

Since $f_{a,0}f_{c,0} = f_{ac,0}$ and $\theta_1$ is a homomorphism, $f_{ac,\,\beta(ac)} = f_{a,\beta(a)}f_{c,\beta(c)} = f_{ac,\ a\beta(c) + \beta(a)}$, so

$$\beta(ac) = \beta(a) + a\,\beta(c) \qquad \text{for all units } a, c .$$

The left side is symmetric in $a$ and $c$, hence $\beta(a) + a\beta(c) = \beta(c) + c\beta(a)$, that is, $(1 - c)\beta(a) = (1 - a)\beta(c)$. Take $c = 2$: $-\beta(a) = (1 - a)\beta(2)$. With $x_0 = -\beta(2)$ this reads $\beta(a) = (1 - a)x_0$ for every unit $a$. By the second formula, $\theta_1(f_{a,0}) = t_{x_0}\,f_{a,0}\,t_{x_0}^{-1}$. Conjugation by $t_{x_0}$ also fixes every translation, because $T$ is abelian. So $\theta_1$ and conjugation by $t_{x_0}$ agree on $T$ and on every $f_{a,0}$; these generate $H$, since $f_{a,b} = t_b f_{a,0}$. Two homomorphisms that agree on a generating set are equal. Hence $\theta_1$ is conjugation by $t_{x_0}$, and $\theta$ is conjugation by $f_{u,0}\,t_{x_0}$.

(c) $H$ is the holomorph of $\mathbb{Z}/n$ inside $\mathrm{Sym}(\mathbb{Z}/n)$ ([[grp.products.holomorph-of-cyclic]]). Its centre is trivial for odd $n$ (Exercise 10), and by (b) all its automorphisms are inner. So it is complete. For $n = p$ an odd prime it is $\operatorname{Aff}(\mathbb{F}_p)$. For even $n$ the centre contains $t_{n/2} \ne \mathrm{id}$, so the group is not complete; the proof above also breaks at its first step, since $a - 1$ is then even for every unit $a$ and the commutators only give the translations $t_b$ with $b$ even.

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]] (the derived subgroup $T$); [[tech.act-on-normal-subgroup-by-automorphisms]] (an element is known modulo $T$ from how it conjugates $T$); [[tech.check-on-generators]] at the end.

**Where else.** The function $\beta$ is a crossed homomorphism, and the step "$\beta(a) = (1-a)x_0$" says that the two complements $\lbrace f_{a,0} \rbrace$ and $\theta_1(\lbrace f_{a,0} \rbrace)$ of $T$ are conjugate by a translation ([[grp.products.complements-and-crossed-homomorphisms]]). The automorphisms of $S_n$ are found by the same plan, first a characteristic piece and then a correction by an inner automorphism, in [[grp.permutations.aut-of-sn]]. The classes of $\operatorname{Aff}(F)$ are in [[grp.products.affine-group-classes]].

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.14 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 14.** Find a group $G$ of the smallest possible order such that $\operatorname{Hol}(G)$ is not solvable, and show that no group of smaller order will do.

<details>
<summary>Solution</summary>

**Answer.** $G = C_2^3$, of order $8$; $\operatorname{Hol}(G) = AGL_3(\mathbb{F}_2)$ has order $1344$.

$\operatorname{Hol}(G)$ has the normal subgroup $\widehat{G} \cong G$ with quotient isomorphic to $\operatorname{Aut}(G)$, and it contains a copy $\widehat{A}$ of $\operatorname{Aut}(G)$. Subgroups and quotients of solvable groups are solvable, and a group with a solvable normal subgroup and solvable quotient is solvable ([[grp.solvable.closure-properties]]). So $\operatorname{Hol}(G)$ is solvable if and only if both $G$ and $\operatorname{Aut}(G)$ are.

*Orders up to $7$.* The groups are the cyclic groups $C_1, \dots, C_7$, the four-group $V_4$ and $S_3$ ([[grp.classification.order-up-to-7]]). All are solvable: they are abelian, or $S_3$, which has the abelian normal subgroup $A_3$ with abelian quotient. Their automorphism groups are solvable too: $\operatorname{Aut}(C_n)$ is abelian ([[grp.homs.aut-of-cyclic]]), and $\operatorname{Aut}(V_4) \cong S_3 \cong \operatorname{Aut}(S_3)$ ([[grp.homs.aut-of-v4]], [[grp.homs.aut-of-s3]]). So every group of order at most $7$ has a solvable holomorph.

*Order $8$.* $\operatorname{Aut}(C_2^3) \cong GL_3(\mathbb{F}_2)$ ([[grp.products.aut-of-elementary-abelian]]), of order $7 \cdot 6 \cdot 4 = 168$. This group is simple and not abelian ([[grp.zoo.psl2-f7-classes-and-simplicity]], with the identification [[grp.linear.psl2-f7-is-gl3-f2]]), so it is not solvable. Hence $\operatorname{Hol}(C_2^3)$, which contains a copy of it, is not solvable.

$C_2^3$ is the only group of order $8$ with this property: the automorphism groups of $C_8$, $C_4 \times C_2$, $D_4$ and $Q_8$ are $V_4$, $D_4$, $D_4$ and $S_4$ ([[grp.products.eg-aut-of-c4-times-c2]], [[grp.zoo.d4-automorphisms]], [[grp.zoo.q8-automorphisms]]), all solvable.

**Techniques.** [[tech.search-the-small-groups-first]]; the reduction to $G$ and $\operatorname{Aut}(G)$ is [[tech.assemble-from-normal-subgroup-and-quotient]].

**Where else.** The smallest non-solvable group, $A_5$ of order $60$, is found by the same kind of search in [[grp.sylow.no-simple-below-60]]; the symmetric groups $S_n$ with $n \ge 5$ fail to be solvable for the same reason, a non-abelian simple subgroup ([[grp.solvable.sn-not-solvable]]).

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.15 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 15.** Let $G$ be a group, $L = \lambda(G)$, and let $\tau$ be a permutation of $G$ with $\tau L \tau^{-1} = L$ and $\tau(e) = e$. Here is a proof that $\tau$ is an automorphism of $G$, with one step left out. Supply the missing step, with its reason.

1. Let $g \in G$. Since $\tau\lambda(g)\tau^{-1} \in L$, there is $g' \in G$ with $\tau\,\lambda(g) = \lambda(g')\,\tau$.
2. (missing)
3. Hence $\tau\,\lambda(g) = \lambda(\tau(g))\,\tau$ for every $g \in G$.
4. Applying both sides of step 3 to an element $h \in G$ gives $\tau(gh) = \tau(g)\,\tau(h)$.
5. So $\tau$ is a bijective homomorphism from $G$ to $G$.

<details>
<summary>Solution</summary>

**Answer.** Step 2: *$g' = \tau(g)$.* Reason: apply both sides of the equation in step 1 to the element $e$. The left side gives $\tau(\lambda(g)(e)) = \tau(g)$. The right side gives $\lambda(g')(\tau(e)) = g'\,\tau(e) = g'$, because $\tau(e) = e$.

The hypothesis $\tau(e) = e$ is used exactly here. Without it the same evaluation gives $\tau(g) = g'\,\tau(e)$, and step 4 becomes $\tau(gh) = \tau(g)\,\tau(e)^{-1}\,\tau(h)$: if $\tau(e)\ne e$ then $\tau$ is not a homomorphism, but $\lambda(\tau(e))^{-1}\tau$ is, which is how the proof of [[grp.products.holomorph-as-normaliser]] begins.

**Techniques.** None from the registry. The step evaluates an equation between maps at a well-chosen point.

**Where else.** Evaluating at $e$ also finds the kernel of $\Psi$ in [[grp.products.left-and-right-translations]] and shows that $\lambda$ is injective in [[grp.permutations.cayley]].

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.16 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 16.** Let $X$ be a set, $T \le \mathrm{Sym}(X)$ a transitive subgroup, $C$ the centraliser of $T$ in $\mathrm{Sym}(X)$, and $x_0 \in X$. The lines below, put in the right order, prove that the map $C \to X$, $\sigma \mapsto \sigma(x_0)$, is injective. Two lines do not belong. Give the order.

- A. As $y$ was arbitrary, $\pi$ is the identity, and so $\sigma = \sigma'$.
- B. Hence $\pi(y) = \pi(t(x_0)) = t(\pi(x_0)) = t(x_0) = y$; the second equality holds because $\pi$ commutes with $t$.
- C. Let $\sigma, \sigma' \in C$ with $\sigma(x_0) = \sigma'(x_0)$, and put $\pi = \sigma'^{-1}\sigma$.
- D. Hence $\pi(y) = \pi(t(x_0)) = \pi(t)\,\pi(x_0) = y$, because $\pi$ is a homomorphism.
- E. Now let $y \in X$. Since $T$ is transitive, there is $t \in T$ with $t(x_0) = y$.
- F. Then $\pi \in C$, because $C$ is a subgroup, and $\pi(x_0) = x_0$.
- G. Since $\pi$ fixes $x_0$ and $T$ is abelian, $\pi$ commutes with every $t \in T$.

<details>
<summary>Solution</summary>

**Answer.** C, F, E, B, A. Lines D and G do not belong.

C names two elements of $C$ with the same value at $x_0$ and forms $\pi$. F records the two properties of $\pi$ that are needed. E takes an arbitrary point and uses transitivity to reach it from $x_0$. B computes $\pi(y)$, using $t$ from E and both properties from F. A concludes.

Line D is meaningless: $\pi$ is a permutation of the set $X$, which has no multiplication, so "$\pi(t)$" and "homomorphism" make no sense here. Line G assumes that $T$ is abelian, which is not given, and it is not needed: $\pi$ commutes with $T$ because $\pi \in C$, which is line F.

The statement proved is the lemma in Proof B of [[grp.products.centraliser-of-regular-representation]]. For finite $X$ it gives $|C| \le |X|$.

**Techniques.** [[tech.let-the-group-act]], in the form: a property that holds at one point of an orbit is carried to every point by the group.

**Where else.** The same transport along an orbit shows that stabilisers along an orbit are conjugate ([[grp.actions.stabilisers-conjugate]]) and that a faithful transitive abelian group is regular ([[grp.actions.abelian-faithful-transitive-is-regular]]).

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.17 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 17.** Let $H$ be the group of the $32$ maps $f_{a,b} : x \mapsto ax + b$ of $\mathbb{Z}/8$ with $a \in \lbrace 1, 3, 5, 7 \rbrace$, and $T$ its subgroup of translations.

(a) List the subgroups of $H$ that contain $T$.
(b) For each of the three subgroups of order $16$ found in (a), give the number of elements of each order, and write the subgroup as $C_8 \rtimes_t C_2$ for a suitable $t$. Are any two of the three isomorphic?
(c) Let $K$ be the subgroup generated by $f_{5,1}$ and $f_{3,0}$. Find $|K|$, decide whether $K$ contains $T$, and decide whether $K$ is isomorphic to one of the three subgroups of (b).

<details>
<summary>Solution</summary>

**Answer.** (a) Five: $T$; $K_3$, $K_5$, $K_7$, where $K_a = \lbrace f_{c,b} : c \in \lbrace 1, a \rbrace \rbrace$; and $H$.

(b)

| subgroup | order $1$ | order $2$ | order $4$ | order $8$ | as a product |
|---|---|---|---|---|---|
| $K_7$ | $1$ | $9$ | $2$ | $4$ | $C_8 \rtimes_{-1} C_2 = D_8$, dihedral |
| $K_3$ | $1$ | $5$ | $6$ | $4$ | $C_8 \rtimes_{3} C_2$, semidihedral |
| $K_5$ | $1$ | $3$ | $4$ | $8$ | $C_8 \rtimes_{5} C_2$, modular |

No two are isomorphic.

(c) $|K| = 16$; $K$ does not contain $T$; $K \cong D_8 \cong K_7$, although $K \ne K_7$.

(a) $H$ is the holomorph of $\mathbb{Z}/8$ inside $\mathrm{Sym}(\mathbb{Z}/8)$, so $H = T \rtimes M$ with $M = \lbrace f_{a,0} \rbrace \cong (\mathbb{Z}/8)^\times$. By part 1 of [[grp.products.semidirect-intermediate-subgroups]] the subgroups containing $T$ are the $T \rtimes B$ for the subgroups $B$ of $M$. The unit group $\lbrace 1, 3, 5, 7 \rbrace$ is a four-group ($3^2 = 5^2 = 7^2 = 1$), with five subgroups: the trivial one, $\lbrace 1, 3 \rbrace$, $\lbrace 1, 5 \rbrace$, $\lbrace 1, 7 \rbrace$ and the whole group.

(b) The orders were found in Exercise 2, sorted by multiplier. The translations contribute one element of order $1$, one of order $2$, two of order $4$, four of order $8$. The maps with $a = 7$: eight of order $2$. With $a = 3$: four of order $2$, four of order $4$. With $a = 5$: two of order $2$, two of order $4$, four of order $8$. Adding the translations to each gives the table. In $K_a$ the translation $t_1$ generates $T \cong C_8$, the map $f_{a,0}$ has order $2$, and $f_{a,0}\,t_1\,f_{a,0}^{-1} = t_a = t_1^{\,a}$; so $K_a = T \rtimes \langle f_{a,0} \rangle \cong C_8 \rtimes_a C_2$ ([[grp.products.internal-semidirect-product]]). For $a = 7 = -1$ this is $D_8$ ([[grp.products.dihedral-as-semidirect]]). The groups $C_8 \rtimes_3 C_2$ and $C_8 \rtimes_5 C_2$ are the semidihedral and the modular group of order $16$ ([[grp.pgroups.dihedral-quaternion-semidihedral]], [[grp.pgroups.modular-group]]). The three have $9$, $5$ and $3$ elements of order $2$, so no two are isomorphic.

(c) Put $A = f_{5,1}$ and $B = f_{3,0}$. $A$ has order $8$ (Exercise 2: $a = 5$ and $b$ odd), and $B$ has order $2$. Now $B A B^{-1}$ is $x \mapsto 3\bigl(5 \cdot 3^{-1}x + 1\bigr) = 5x + 3$, so $BAB^{-1} = f_{5,3}$; and $A^{-1} = f_{5^{-1},\,-5^{-1}} = f_{5,\,-5} = f_{5,3}$, since $5 \cdot 5 = 25 = 1$. So $BAB^{-1} = A^{-1}$. The powers of $A$ have multiplier $1$ or $5$, so $B \notin \langle A \rangle$. Hence $K = \langle A \rangle \rtimes \langle B \rangle$ has $16$ elements and is $C_8 \rtimes_{-1} C_2 \cong D_8$.

The elements of $K$ are $A^i$, with multiplier $5^i$, and $A^iB$, with multiplier $3 \cdot 5^i \in \lbrace 3, 7 \rbrace$. The ones with multiplier $1$ are the even powers of $A$, that is, the powers of $A^2 = f_{25,\,6} = t_6$: these are $t_0, t_2, t_4, t_6$. So $t_1 \notin K$, and $K$ does not contain $T$. In particular $K \ne K_7$, though both are dihedral of order $16$.

So the three subgroups of (b) are the subgroups of index $2$ that contain the translations; they are not the only subgroups of $H$ of the form (cyclic of order $8$) $\rtimes$ (order $2$). The check script finds seven subgroups of index $2$ in $H$, of which five have a cyclic normal subgroup of order $8$ with a complement of order $2$.

**Techniques.** [[tech.recognise-a-product-from-inside]] for each $K_a$ and for $K$; [[tech.distinguish-by-an-invariant]] (the number of elements of order $2$).

**Where else.** The four non-abelian groups of order $16$ with a cyclic subgroup of index $2$ are compared in [[grp.pgroups.eg-sd16-and-m16-are-not-on-the-list]]; products $C_n \rtimes_t C_m$ in general are [[grp.products.metacyclic-construction]]; isomorphic subgroups that are not equal, nor even conjugate, appear in [[grp.zoo.false-isomorphic-subgroups-are-conjugate]].

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.18 form=explore marking=judged level=3 check=attacked -->
**Exercise 18.** For a finite group $G$ let $N(G) = N_{\mathrm{Sym}(G)}(\lambda(G))$, the holomorph inside $\mathrm{Sym}(G)$, and let $M(G) = N_{\mathrm{Sym}(G)}(N(G))$ be the normaliser of the holomorph.

(a) Is the inversion map $\iota : x \mapsto x^{-1}$ in $M(G)$? Is it in $N(G)$?
(b) Find $|M(G)|$ for $G = C_4$, $V_4$ and $S_3$.
(c) Look for a description of the index $[M(G) : N(G)]$ in terms of subgroups of $N(G)$. State it, prove it, and test it on (b).

<details>
<summary>Solution</summary>

Write $N = N(G)$, $M = M(G)$, $L = \lambda(G)$, $R = \rho(G)$, $A = \operatorname{Aut}(G)$.

(a) $\iota \in M$ always, and $\iota \in N$ exactly when $G$ is abelian. Indeed $\iota L \iota^{-1} = R$ and $\iota a \iota^{-1} = a$ for $a \in A$ (part 4 of Proof A of [[grp.products.holomorph-as-normaliser]]), so $\iota N \iota^{-1} = RA = N$. And $\iota$ fixes $e$, so $\iota \in N$ exactly when $\iota$ is an automorphism, that is, when $(xy)^{-1} = x^{-1}y^{-1}$ for all $x, y$, which says $yx = xy$.

(b) *$C_4$.* $N$ is a dihedral group of order $8$ in $S_4$, of index $3$. A subgroup of $S_4$ properly containing $N$ has order $24$, and $N$ is not normal in $S_4$, because the normal subgroups of $S_4$ have orders $1, 4, 12, 24$ ([[grp.permutations.normal-subgroups-of-s4]]). So $M = N$ and $|M| = 8$.

*$V_4$.* $N = \mathrm{Sym}(V_4)$, so $M = N$ and $|M| = 24$.

*$S_3$.* $N = L \times R$ has order $36$ and $\iota \notin N$ by (a), so $|M| \ge 72$. That $|M| = 72$ follows from (c).

(c) **Claim.** $[M : N]$ is the number of subgroups $T$ of $N$ such that $T$ is regular on $G$, $T \cong G$, and $N_{\mathrm{Sym}(G)}(T) = N$.

*Proof.* Let $\mathcal{T}$ be the set of these subgroups; $L \in \mathcal{T}$. The group $M$ acts on $\mathcal{T}$ by conjugation: for $\sigma \in M$ and $T \in \mathcal{T}$, the subgroup $\sigma T \sigma^{-1}$ lies in $\sigma N \sigma^{-1} = N$, is regular and isomorphic to $G$, and its normaliser is $\sigma N \sigma^{-1} = N$. The action is transitive: if $T \in \mathcal{T}$, then $T$ and $L$ are isomorphic regular subgroups of $\mathrm{Sym}(G)$, so $T = \sigma L \sigma^{-1}$ for some $\sigma \in \mathrm{Sym}(G)$ by part 3 of [[grp.products.normaliser-of-regular-subgroup]]; then $N = N_{\mathrm{Sym}(G)}(T) = \sigma N \sigma^{-1}$, so $\sigma \in M$. The stabiliser of $L$ is $M \cap N_{\mathrm{Sym}(G)}(L) = M \cap N = N$. By [[grp.actions.orbit-stabiliser]], $|\mathcal{T}| = [M : N]$. $\blacksquare$

*Test on $S_3$.* Let $T \in \mathcal{T}$. Since $N_{\mathrm{Sym}(G)}(T) = N$, $T$ is a normal subgroup of $N = L \times R$, and $T \cong S_3$. Suppose $T \ne L$ and $T \ne R$. The subgroup $T \cap L$ is normal in $N$. If it were trivial then, for $t \in T$ and $l \in L$, the commutator $t l t^{-1} l^{-1}$ would lie in $T \cap L$ (both subgroups are normal) and so be $e$; then $T$ would centralise $L$, giving $T \le R$ and, by orders, $T = R$. So $T \cap L$ is not trivial, and in the same way $T \cap R$ is not trivial. Neither is all of $T$, since $T \le L$ or $T \le R$ would give equality by orders. A normal subgroup of $T \cong S_3$ that is neither trivial nor $T$ is the subgroup of order $3$. So $T \cap L = T \cap R$ has order $3$ and lies in $L \cap R$, which is trivial: a contradiction. Hence $\mathcal{T} \subseteq \lbrace L, R \rbrace$; and $R = \iota L \iota^{-1} \in \mathcal{T}$. The index is $2$, so $|M(S_3)| = 72$ and $M = N \rtimes \langle \iota \rangle$.

*Test on $C_4$ and $V_4$.* The index is $1$, so $L$ should be the only member of $\mathcal{T}$. For $V_4$ the only regular four-group in $S_4$ is $L$ (Exercise 12). For $C_4$, the dihedral group $N$ contains only one cyclic subgroup of order $4$.

*Further data.* The check script finds, by running through all permutations, the index $1$ for $C_6$, and the index $2$ for $C_8$, $C_4 \times C_2$, $D_4$ and $Q_8$. For $C_8$ the second member of $\mathcal{T}$ is generated by the $8$-cycle $f_{5,1}$ of Exercise 17, so an abelian group can have index greater than $1$ even though $\iota \in N$. One might next ask which regular subgroups of $N$ are *not* isomorphic to $G$: for $G = D_6$ there is a dicyclic one ([[grp.products.false-isomorphic-holomorphs]]), and it is normal in $N$.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]] for the claim; [[tech.tabulate-and-guess]] to arrive at it; [[tech.trap-a-commutator-in-two-normal-subgroups]] in the test on $S_3$.

**Where else.** Counting the conjugates of a subgroup under a larger normaliser is how the Sylow subgroups of a normal subgroup are handled in [[grp.sylow.frattini-argument]]; the commutator of two normal subgroups with trivial intersection is [[grp.products.normal-trivial-intersection-commute]]; the group $N \rtimes \langle \iota \rangle$ for $G = S_3$ is the wreath product $S_3 \wr C_2$ ([[grp.products.wreath-product]]).

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.19 form=prove marking=judged level=4 check=attacked -->
**Exercise 19.** For $m \ge 2$ let $D_{2m}$ be the dihedral group of order $4m$, generated by $r$ of order $2m$ and $s$ of order $2$ with $srs^{-1} = r^{-1}$, and let $\mathrm{Dic}_m$ be the dicyclic group of order $4m$, generated by $a$ of order $2m$ and $b$ of order $4$ with $bab^{-1} = a^{-1}$ and $b^2 = a^m$.

(a) Let $G$ be one of these two groups, $C$ its cyclic subgroup $\langle r \rangle$ or $\langle a \rangle$, $z$ the element of order $2$ in $C$, and define $\alpha : G \to G$ by $\alpha(x) = x$ for $x \in C$ and $\alpha(x) = xz$ for $x \notin C$. Prove that $\alpha$ is an automorphism of $G$ with $\alpha^2 = \mathrm{id}$. Prove that, if $C$ is characteristic in $G$, then $\alpha$ commutes with every automorphism of $G$.
(b) Prove that the holomorph of $D_{2m}$ inside $\mathrm{Sym}(D_{2m})$ has a regular normal subgroup that is dicyclic of order $4m$, for every $m \ge 2$; and that the holomorph of $\mathrm{Dic}_m$ has a regular normal subgroup that is dihedral of order $4m$, for every $m \ge 3$.
(c) Deduce that $\operatorname{Hol}(D_{2m}) \cong \operatorname{Hol}(\mathrm{Dic}_m)$ for every $m \ge 3$, although $D_{2m} \not\cong \mathrm{Dic}_m$. What happens for $m = 2$?

<details>
<summary>Solution</summary>

Facts used about the two groups: $C$ has index $2$, so it is normal with $G/C$ of order $2$; $z = r^m$ or $a^m$ is central in $G$ ([[grp.zoo.dn-centre]], [[grp.zoo.dicn-element-orders]]); every element $r^i s$ of $D_{2m}$ outside $C$ has order $2$, since $(r^i s)^2 = r^i\,(s r^i s^{-1}) = r^i r^{-i} = e$; and every element of $\mathrm{Dic}_m$ outside $C$ has order $4$ with square $z$ ([[grp.zoo.dicn-element-orders]]). Let $t$ be $s$ or $b$, so $G = C \cup Ct$, and let $c$ be $r$ or $a$.

(a) Let $\varepsilon : G \to \lbrace 0, 1 \rbrace$ be $0$ on $C$ and $1$ outside; it is the homomorphism $G \to G/C \cong \mathbb{Z}/2$. Then $\alpha(x) = x z^{\varepsilon(x)}$, and since $z$ is central,

$$\alpha(xy) = xy\, z^{\varepsilon(x) + \varepsilon(y)} = x z^{\varepsilon(x)}\; y z^{\varepsilon(y)} = \alpha(x)\alpha(y) .$$

As $z \in C$, $\varepsilon(\alpha(x)) = \varepsilon(x)$, so $\alpha(\alpha(x)) = x z^{2\varepsilon(x)} = x$. So $\alpha$ is a homomorphism that is its own inverse, an automorphism. Now let $C$ be characteristic and $\beta \in \operatorname{Aut}(G)$. Then $\beta(C) = C$, so $\varepsilon(\beta(x)) = \varepsilon(x)$; and $\beta(z)$ is an element of order $2$ in the cyclic group $C$, which has only one, so $\beta(z) = z$. Hence $\beta(\alpha(x)) = \beta(x)\, z^{\varepsilon(x)} = \alpha(\beta(x))$.

*When $C$ is characteristic.* In $D_{2m}$ with $m \ge 2$, $r$ has order $2m \ge 4$ and all elements outside $C$ have order $2$; so an automorphism sends $r$ into $C$, and therefore $C$ onto $C$. In $\mathrm{Dic}_m$ with $m \ge 3$, $a$ has order $2m \ge 6$ and all elements outside $C$ have order $4$; again $C$ is characteristic. (For $m = 2$, $\mathrm{Dic}_2 = Q_8$ and $\langle a \rangle$ is not characteristic.)

(b) Assume $C$ is characteristic. Work in $\mathrm{Sym}(G)$ with $L = \lambda(G)$ and $N = L\operatorname{Aut}(G)$, and put

$$A = \lambda(c), \qquad B = \lambda(t)\,\alpha, \qquad T = \lbrace A^i,\ A^iB : 0 \le i < 2m \rbrace .$$

*Relations.* By part 1 of [[grp.products.holomorph-as-normaliser]], $\alpha\lambda(g) = \lambda(\alpha(g))\alpha$. So $B^2 = \lambda(t)\lambda(\alpha(t))\alpha^2 = \lambda(t \cdot tz) = \lambda(t^2 z)$, and $BAB^{-1} = \lambda(t)\lambda(\alpha(c))\lambda(t)^{-1} = \lambda(tct^{-1}) = \lambda(c^{-1}) = A^{-1}$. If $G = D_{2m}$ then $t^2 = e$ and $B^2 = \lambda(z) = A^m$, which is not the identity, so $B$ has order $4$. If $G = \mathrm{Dic}_m$ then $t^2 = z$ and $B^2 = \lambda(z^2)$ is the identity, so $B$ has order $2$.

*$T$ is a regular subgroup.* From $BA = A^{-1}B$ and $B^2 \in \langle A \rangle$, the set $T$ is closed under products and inverses, so it is the subgroup generated by $A$ and $B$. Its elements send $e$ to $A^i(e) = c^i$ and $A^iB(e) = c^i\, t\, \alpha(e) = c^i t$. These are $4m$ different elements, all of $G = C \cup Ct$. So $T$ has exactly $4m$ elements and $u \mapsto u(e)$ is a bijection $T \to G$. A transitive group of permutations whose order equals the number of points is regular, by [[grp.actions.orbit-stabiliser]]: every stabiliser has order $4m/4m = 1$.

*The type of $T$.* If $G = D_{2m}$: $T$ has order $4m$ and is generated by $A$ of order $2m$ and $B$ with $B^2=A^m$ and $BAB^{-1} = A^{-1}$, so it is dicyclic of order $4m$ ([[grp.zoo.dicn]]). If $G = \mathrm{Dic}_m$: $\langle A \rangle$ has index $2$ in $T$, $B \notin \langle A \rangle$ has order $2$ and inverts $A$, so $T = \langle A \rangle \rtimes \langle B \rangle \cong C_{2m} \rtimes_{-1} C_2$, which is $D_{2m}$ ([[grp.products.dihedral-as-semidirect]]).

*$T$ is normal in $N$.* The normaliser of $T$ in $N$ is a subgroup, and $N$ is generated by the translations $\lambda(g)$ and the automorphisms $\beta$. So it is enough to show that each $\lambda(g)$ and each $\beta$ normalises $T$. For that it is enough that conjugation by each of them carries the generators $A$ and $B$ into $T$: then it carries $T$ into $T$, and since the same holds for $\lambda(g^{-1})$ and $\beta^{-1}$, it carries $T$ onto $T$.

- $\lambda(g)A\lambda(g)^{-1} = \lambda(gcg^{-1}) \in \lambda(C) = \langle A \rangle$, because $C$ is normal.
- $\beta A \beta^{-1} = \lambda(\beta(c)) \in \lambda(C)$, because $C$ is characteristic.
- $\lambda(g)B\lambda(g)^{-1} = \lambda(g)\lambda(t)\,\alpha\lambda(g^{-1}) = \lambda\bigl(g\,t\,\alpha(g^{-1})\bigr)\alpha = \lambda\bigl(g t g^{-1} z^{\varepsilon(g)}\bigr)\alpha$. Since $G/C$ is abelian, $gtg^{-1} \in Ct$; so $g t g^{-1} z^{\varepsilon(g)} = c't$ with $c' \in C$, and the result is $\lambda(c')\lambda(t)\alpha = \lambda(c')B \in T$.
- $\beta B \beta^{-1} = \lambda(\beta(t))\,\beta\alpha\beta^{-1} = \lambda(\beta(t))\,\alpha$ by (a). Since $\beta(t) \notin C$, $\beta(t) = c''t$ with $c'' \in C$, and the result is $\lambda(c'')B \in T$.

So $T$ is a regular normal subgroup of $N$, dicyclic if $G$ is dihedral and dihedral if $G$ is dicyclic. The case $G = D_{2m}$ needs $m \ge 2$ and the case $G = \mathrm{Dic}_m$ needs $m \ge 3$.

(c) Let $m \ge 3$. By (b) for $G = D_{2m}$, the holomorph $N$ of $D_{2m}$ lies in the normaliser of a regular dicyclic subgroup $T$ of $\mathrm{Sym}(G)$, and that normaliser is isomorphic to $\operatorname{Hol}(T) \cong \operatorname{Hol}(\mathrm{Dic}_m)$ by [[grp.products.normaliser-of-regular-subgroup]] (dicyclic groups of the same order are isomorphic, [[grp.zoo.dicn-uniqueness]]). So $\operatorname{Hol}(D_{2m})$ is isomorphic to a subgroup of $\operatorname{Hol}(\mathrm{Dic}_m)$. By (b) for $G = \mathrm{Dic}_m$, in the same way, $\operatorname{Hol}(\mathrm{Dic}_m)$ is isomorphic to a subgroup of $\operatorname{Hol}(D_{2m})$. Both groups are finite, so they have the same order, and an injective homomorphism between finite groups of the same order is an isomorphism. The groups themselves are not isomorphic: $\mathrm{Dic}_m$ has exactly one element of order $2$, and $D_{2m}$ has more than one.

For $m = 2$ the first half still holds: $\operatorname{Hol}(D_4)$, of order $64$, is isomorphic to a subgroup of $\operatorname{Hol}(Q_8)$, of order $192$. The second half fails, because $\langle a \rangle$ is not characteristic in $Q_8$, and the two holomorphs are not isomorphic.

**Techniques.** [[tech.compare-sizes-to-force-equality]] (two embeddings between finite groups, one in each direction); [[tech.check-on-generators]] for the normality of $T$; [[tech.transport-structure-along-an-isomorphism]] through the theorem on regular subgroups.

**Where else.** The case $m = 3$ is the witness in [[grp.products.false-isomorphic-holomorphs]]. Twisting by a central element along a homomorphism to $C_2$, as $\alpha$ does, is how central automorphisms of products are built in [[grp.products.central-automorphisms-of-product]]. The pair $D_4$, $Q_8$, alike in many invariants, is compared in [[grp.zoo.q8-versus-d4]].

</details>

<!-- unit: kind=exercise id=x.grp.products.holomorph.20 form=prove marking=judged level=2 check=attacked -->
**Exercise 20.** Let $G$ be a group, $F$ the set of elements of $G$ fixed by every automorphism, and $\widehat{A} = \lbrace (e, a) : a \in \operatorname{Aut}(G) \rbrace \le \operatorname{Hol}(G)$.

(a) Prove that the normaliser of $\widehat{A}$ in $\operatorname{Hol}(G)$ is $\lbrace (g, a) : g \in F \rbrace$, and that it is the internal direct product of $Z(\operatorname{Hol}(G))$ and $\widehat{A}$.
(b) For the action of $\operatorname{Hol}(G)$ on $G$, prove that two points $x, y \in G$ have the same stabiliser if and only if $x^{-1}y \in F$. If $G$ is finite, how many different point stabilisers are there?

<details>
<summary>Solution</summary>

(a) Let $(g, a) \in \operatorname{Hol}(G)$. Since $(g, a) = (g, \mathrm{id})(e, a)$ and $(e, a) \in \widehat{A}$, the element $(g, a)$ normalises $\widehat{A}$ exactly when $(g, \mathrm{id})$ does. For $b \in \operatorname{Aut}(G)$,

$$(g, \mathrm{id})\,(e, b)\,(g, \mathrm{id})^{-1} = (g, b)\,(g^{-1}, \mathrm{id}) = \bigl(g\, b(g^{-1}),\ b\bigr) .$$

This lies in $\widehat{A}$ exactly when $g\,b(g^{-1}) = e$, that is, $b(g) = g$. So if $(g, \mathrm{id})$ normalises $\widehat{A}$ then $g \in F$. Conversely, if $g \in F$ then $(g, \mathrm{id})$ is central in $\operatorname{Hol}(G)$ by [[grp.products.centre-of-holomorph]], and a central element normalises every subgroup. So the normaliser is $\lbrace (g, a) : g \in F \rbrace = \widehat{F}\widehat{A}$, where $\widehat{F} = Z(\operatorname{Hol}(G))$. The subgroups $\widehat{F}$ and $\widehat{A}$ are both normal in $\widehat{F}\widehat{A}$ (the first is central, the second is normal in its normaliser), and they meet only in the identity, since $\widehat{G} \cap \widehat{A}$ is trivial. So $\widehat{F}\widehat{A}$ is their internal direct product ([[grp.products.internal-direct-product]]).

(b) The stabiliser of $e$ is $\widehat{A}$ (part 2 of [[grp.products.holomorph-as-normaliser]]), and $(x, \mathrm{id})$ carries $e$ to $x$. By [[grp.actions.stabilisers-conjugate]] the stabiliser of $x$ is $(x, \mathrm{id})\,\widehat{A}\,(x, \mathrm{id})^{-1}$. So $x$ and $y$ have the same stabiliser exactly when $(x, \mathrm{id})^{-1}(y, \mathrm{id}) = (x^{-1}y, \mathrm{id})$ normalises $\widehat{A}$, which by (a) means $x^{-1}y \in F$.

So the points with the same stabiliser as $x$ form the coset $xF$, and for finite $G$ the number of different point stabilisers is $[G : F]$. In particular $\widehat{A}$ is its own normaliser, and all $|G|$ point stabilisers are different, exactly when $F$ is trivial, that is, when $\operatorname{Hol}(G)$ has trivial centre.

**Techniques.** [[tech.interpret-the-fixed-points]]: normalising $\widehat{A}$ is translated into being fixed by every automorphism.

**Where else.** Stabilisers along an orbit are conjugate in [[grp.actions.stabilisers-conjugate]]; a point stabiliser that is its own normaliser is the situation of [[grp.sylow.normaliser-self-normalising]]; in $S_4 = \operatorname{Hol}(V_4)$ the four point stabilisers are the four subgroups isomorphic to $S_3$ ([[grp.zoo.s4-subgroups-of-order-6]]).

</details>

## Techniques in this lesson

**[[tech.act-on-itself-by-translation]]: let the group act on its own elements by left multiplication, so that it becomes a group of permutations of itself.** The whole lesson takes place inside $\mathrm{Sym}(G)$, with $G$ present as $L = \lambda(G)$. Where else: [[grp.permutations.cayley]]; [[grp.permutations.order-twice-odd]], where the sign of a translation is used; [[grp.cosets.lagrange]], where the orbits of a subgroup of $L$ are its cosets.

**[[tech.left-and-right-translations-commute]]: a group acts on itself from the left and from the right, the two actions commute, and each is the centraliser of the other; so $G \times G$ acts on $G$ by $x \mapsto gxh^{-1}$, and conjugation is the diagonal.** Used in [[grp.products.centraliser-of-regular-representation]], in the proof of [[grp.products.left-and-right-translations]], in Proof A of [[grp.products.holomorph-of-complete-group]], and in Exercises 5 and 6. Where else: [[grp.permutations.regular-representations-centralise]]; [[grp.cosets.double-coset]], where the same two-sided action of $H \times K$ on $G$ has the double cosets as orbits; [[grp.products.central-product]], of which $(G \times G)/\Delta_Z$ is an instance. This technique is not yet in the registry; it is proposed in the cluster's `proposals.yaml`.

**[[tech.frattini-argument]]: when a subgroup carries a point to every point, correct any element by an element of that subgroup so that it fixes the point.** Used in Proof A of [[grp.products.holomorph-as-normaliser]] ($N = L \cdot N_e$, and $N_e$ turns out to be $\operatorname{Aut}(G)$), in Proof B of [[grp.products.centraliser-of-regular-representation]] (correct by a right translation), and in Exercise 9(a), where a translation moves the first point to $e$. Where else: [[grp.sylow.frattini-argument]]; [[grp.actions.transitive-subgroup-factorisation]]; Proof B of [[grp.products.point-stabiliser-normal-complement]].

**[[tech.act-on-normal-subgroup-by-automorphisms]]: let a normaliser act on its subgroup by conjugation; the kernel is the centraliser, and the image is limited by the automorphism group.** Used in Proof B of [[grp.products.holomorph-as-normaliser]], in Proof B of [[grp.products.holomorph-of-complete-group]] and in Exercise 13(b). Where else: [[grp.homs.n-over-c]]; [[grp.products.unique-nontrivial-action-of-prime]]; Exercise 19 of [[lesson.grp.products.semidirect-families]].

**[[tech.realise-inside-a-concrete-group]]: model a group as permutations or as affine maps, and compute there.** Used in the pair, in [[grp.products.holomorph-of-cyclic]] and [[grp.products.holomorph-of-elementary-abelian]], where the abstract pairs $(g, a)$ become maps $x \mapsto ax + b$ and $v \mapsto Mv + w$, and in Exercises 2, 4, 13 and 17. Where else: [[grp.products.affine-group]]; [[grp.zoo.dn-vertex-labelling]]; [[grp.products.order-pq-inside-affine-group]].

**[[tech.transport-structure-along-an-isomorphism]]: carry a statement across a bijection or an isomorphism instead of proving it again.** Used in [[grp.products.normaliser-of-regular-subgroup]] (from $\mathrm{Sym}(T)$ to $\mathrm{Sym}(X)$), in part 4 of Proof A of [[grp.products.holomorph-as-normaliser]] (from $L$ to $R$ by inversion), in part 3 of [[grp.products.holomorph-of-cyclic]], and in Exercise 19(c). Where else: Proof B of [[grp.permutations.regular-representations-centralise]]; [[grp.products.semidirect-relabel-factors]]; [[grp.cosets.conjugation-preserves-structure]].

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion, or injectivity, between finite sets of the same size and let the count finish.** Used in the pair (24 affine maps among 24 permutations), in [[grp.products.false-isomorphic-holomorphs]] (a subgroup of order $144$ in a group of order $144$), in the finite remarks after Proof B of the centraliser theorem and Proof A on complete groups, and in Exercise 19(c). Where else: [[grp.products.semidirect-finite-criterion]]; [[grp.products.crt]]; Proof B of [[grp.products.dihedral-as-semidirect]].

**[[tech.recognise-a-product-from-inside]]: a normal subgroup and a subgroup with trivial intersection and full product give a semidirect product, direct when both are normal.** Used in part 3 of [[grp.products.holomorph-as-normaliser]] ($N = L \rtimes \operatorname{Aut}(G)$), in [[grp.products.left-and-right-translations]], in both proofs of [[grp.products.holomorph-of-complete-group]], and in Exercises 17 and 20. Where else: [[grp.products.internal-semidirect-product]]; [[grp.products.internal-direct-product]]; [[grp.sylow.order-pq]].

**[[tech.check-on-generators]]: a property such as "normalises $T$" or "agrees with another homomorphism" need only be checked on generators.** Used in the remark after the proof of [[grp.products.automorphisms-become-inner]], and in Exercises 5, 13(b) and 19(b). Where else: [[grp.products.semidirect-centre.proof-test-on-two-kinds-of-generator]]; [[grp.homs.determined-on-generators]]; [[grp.cosets.normality-on-generators]].

**[[tech.interpret-the-fixed-points]]: translate "fixed" into the language of the group: fixed under conjugation by a subgroup means commuting with it, or normalised by it.** Used in Proof B of [[grp.products.centre-of-holomorph]] and in Exercises 10 and 20. Where else: [[grp.actions.fixed-point-congruence]]; [[grp.pgroups.centre-nontrivial]].

**[[tech.let-the-group-act]]: find a set for the group to act on, and read the question off orbits and stabilisers.** Used in part 2 of [[grp.products.holomorph-as-normaliser]] (the holomorph acts on $G$ with point stabiliser $\operatorname{Aut}(G)$), in the lemma of Proof B of the centraliser theorem, and in Exercises 9, 16 and 20. Where else: [[grp.actions.orbit-stabiliser]]; [[grp.actions.coset-action]].

**[[tech.act-by-conjugation-on-subgroups]]: a subgroup has as many conjugates as the index of its normaliser.** Used in part 4 of [[grp.products.normaliser-of-regular-subgroup]], in [[grp.products.eg-normaliser-of-a-five-cycle]], and in Exercises 4(c), 12 and 18(c). Where else: [[grp.sylow.counting]]; [[grp.cosets.conjugates-of-subgroup-count]].

**[[tech.pass-through-a-characteristic-subgroup]]: a subgroup defined without choices is carried to itself by every automorphism.** Used in Exercises 8, 9(b) and 13(a), and in Exercise 19(a) for the cyclic subgroup of index $2$. Part 2 of [[grp.products.automorphisms-become-inner]] explains the second half of the move: characteristic in $G$ means normal in $\operatorname{Hol}(G)$, so it passes to any group in which $G$ is normal. Where else: [[grp.homs.characteristic-in-normal]]; [[grp.pgroups.normal-meets-centre]].

**[[tech.distinguish-by-an-invariant]]: show two groups are not isomorphic by computing something an isomorphism preserves.** Used in [[grp.products.false-isomorphic-holomorphs]] (elements of order $4$; and for the two holomorphs of order $64$), in [[grp.products.false-holomorph-is-g-times-g]] (the order of the centre), and in Exercises 7(a) and 17(b). Where else: [[grp.homs.isomorphism-invariants]]; [[grp.classification.order-12-five-distinct]].

**[[tech.do-linear-algebra-over-fp]]: treat an elementary abelian $p$-group as a vector space over $\mathbb{F}_p$.** Used in the pair, in [[grp.products.holomorph-of-elementary-abelian]] and in Exercises 3, 7(c) and 9(c). Where else: [[grp.products.aut-of-elementary-abelian]]; [[grp.pgroups.elementary-abelian]]; [[grp.pgroups.burnside-basis]].

**[[tech.identify-a-quotient-by-a-surjection]]: to identify a quotient, build a surjection with the right kernel.** Used in the proof of [[grp.products.left-and-right-translations]], twice: for $(G \times G)/\Delta_Z \cong LR$ and for $N/LR \cong \operatorname{Aut}(G)/\operatorname{Inn}(G)$. Where else: [[grp.homs.first-isomorphism]]; [[grp.homs.inner-automorphisms]], where $G/Z(G) \cong \operatorname{Inn}(G)$ is found in this way.

**[[tech.count-elements-by-order]]: sort the elements of a finite group by their order.** Used in Exercise 2 and, through it, in Exercise 17. Where else: [[grp.products.order-in-product]]; [[grp.zoo.eg-order-statistics-of-order-12]].

**[[tech.assemble-from-normal-subgroup-and-quotient]]: deduce a property of a group from the same property of a normal subgroup and of the quotient.** Used in Exercise 14, for solvability of $\operatorname{Hol}(G)$ from $G$ and $\operatorname{Aut}(G)$. Where else: [[grp.solvable.closure-properties]]; [[grp.homs.extension-closed-class]].

**[[tech.trap-a-commutator-in-two-normal-subgroups]]: a commutator of elements of two normal subgroups lies in both.** Used in Exercise 18, in the test on $S_3$. Where else: [[grp.products.normal-trivial-intersection-commute]]; [[grp.cosets.disjoint-normals-commute]].

**[[tech.search-the-small-groups-first]] and [[tech.tabulate-and-guess]]: test a statement on the standard small groups; compute a run of cases and look for the pattern.** Used for the witnesses of the false statements, in Exercises 7(a) and 14, and in Exercise 18. Where else: [[grp.zoo.counterexamples]]; [[grp.products.count-semidirect-products]].

## Connections

*Inside the cluster.* The holomorph is a semidirect product ([[grp.products.semidirect-product]]) in which the acting group is as large as it can be: every semidirect product $G \rtimes_\varphi H$ with $\varphi$ injective is a subgroup $G \rtimes \varphi(H)$ of $\operatorname{Hol}(G)$. The affine groups of the previous lesson are holomorphs: $\operatorname{Aff}(\mathbb{F}_p) = \operatorname{Hol}(C_p)$ and $AGL_n(\mathbb{F}_p) = \operatorname{Hol}(C_p^n)$ ([[grp.products.affine-group]]). The dihedral groups $D_3$, $D_4$, $D_6$ and $D_\infty$ are the holomorphs of $C_3$, $C_4$, $C_6$ and $\mathbb{Z}$, and every $D_n$ with $n \ge 3$ is the relative holomorph $C_n \rtimes \lbrace \pm 1 \rbrace$ ([[grp.products.dihedral-as-semidirect]]). The decomposition $S_4 = V \rtimes S_3$ is $\operatorname{Hol}(V_4)$ ([[grp.products.sn-as-semidirect]]). For complete groups the holomorph is a direct product, $G \times G$; in general the two-sided translations form $(G \times G)/\Delta_Z$, a central product of $G$ with itself ([[grp.products.central-product]]). When two injective homomorphisms $\varphi, \psi : H \to \operatorname{Aut}(G)$ have images that are conjugate in $\operatorname{Aut}(G)$, say $\psi(H) = a\,\varphi(H)\,a^{-1}$, the relative holomorphs $G \rtimes \varphi(H)$ and $G \rtimes \psi(H)$ are conjugate by $(e, a)$ inside the holomorph, so the two semidirect products are isomorphic; this is the idea behind [[grp.products.semidirect-isomorphism-criterion]].

*What the results use.* Cayley's theorem and the two regular representations ([[grp.permutations.cayley]], [[grp.permutations.regular-representation]]) supply the ambient group $\mathrm{Sym}(G)$. Part 1 of the centraliser theorem here is the same statement as parts 2 and 3 of [[grp.permutations.regular-representations-centralise]]. Proof B of the normaliser theorem is an instance of [[grp.homs.n-over-c]]. The identification of the automorphism groups uses [[grp.homs.aut-of-cyclic]] and [[grp.products.aut-of-elementary-abelian]]. The theorem on complete groups uses the notion defined in [[grp.permutations.complete-group]], and its Proof B is the argument of [[grp.series.complete-normal-subgroup-is-a-direct-factor]]. The theorem on regular subgroups rests on the identification of a regular action with the group itself, planned as [[grp.actions.regular-is-the-group-itself]].

*What they illuminate.* A subgroup is characteristic in $G$ exactly when it is normal in $\operatorname{Hol}(G)$; so the notion of [[grp.homs.characteristic-subgroup]] is normality in the largest group that acts on $G$ by automorphisms and contains it. The Frobenius group of order $20$ ([[grp.zoo.f20]]) is $\operatorname{Hol}(C_5)$ and is the normaliser of a $5$-cycle in $S_5$. The automorphism group of $D_n$ is $\operatorname{Hol}(C_n)$ ([[grp.zoo.dn-automorphisms]]). The planned theorem on a regular normal subgroup of a permutation group ([[grp.permutations.regular-normal-subgroup]]) says that such a group lies in the holomorph of that subgroup, which is part 2 of [[grp.products.normaliser-of-regular-subgroup]] read from the other side.

*What uses them.* The mixed sheet and the lesson on wreath products meet the holomorph again: $M(S_3) = \operatorname{Hol}(S_3) \rtimes \langle \iota \rangle$ of Exercise 18 is $S_3 \wr C_2$ ([[grp.products.wreath-product]]). Outside the cluster, the holomorph is the group in which a stability argument for automorphisms is carried out in [[grp.nilpotent.stability-group-nilpotent.proof-three-subgroups-in-the-holomorph]].

*Easily confused.* $\operatorname{Hol}(G)$ is not $G \times \operatorname{Aut}(G)$: the copy of $\operatorname{Aut}(G)$ is normal only when it is trivial (Exercise 7(d)). The centraliser of the left translations is the group of right translations, not the left translations themselves, unless $G$ is abelian. The holomorph of a product is not the product of the holomorphs unless the orders are coprime. For a prime power $q = p^n$ with $n > 1$, the holomorph of the additive group of $\mathbb{F}_q$ is $AGL_n(\mathbb{F}_p)$, not $\operatorname{Aff}(\mathbb{F}_q)$ ([[grp.linear.false-affine-line-is-holomorph-for-prime-powers]]). And the holomorph does not determine the group: $D_6$ and the dicyclic group of order $12$ have isomorphic holomorphs.

## Check record

**Mathematical audit, 10 December 2026.** Re-derived the normaliser and centraliser formulas, reviewed the statements and exercise solutions, and ran the existing Python check and the independent SageMath check. The writer's own doubts are in `notes/11-holomorph.writer.md`.

**Script.** `checks/holomorph.py` (plain Python, standard library only; about twenty seconds) builds each group as a multiplication table, finds all its automorphisms from the images of generators, forms the holomorph as a set of permutations $x \mapsto g\,a(x)$, and asserts the following.

Units marked `script`, all of whose concrete claims it asserts:

- the pair: the composition and conjugation rules on $\mathbb{Z}/5$, the $24$ maps of the four-group, the worked $3$-cycle, and that in both cases the maps fixing the zero element are the automorphisms;
- [[grp.products.eg-holomorphs-of-small-cyclic-groups]]: the orders, the dihedral relation for $n = 3, 4, 6$, the centre and the normal subgroup of order $6$ of $\operatorname{Hol}(C_6)$;
- [[grp.products.eg-holomorph-is-everything]] for the $19$ groups of order at most $11$ (the general argument for groups with at least five elements is in the text and is not asserted);
- [[grp.products.eg-holomorphs-of-small-nonabelian-groups]]: the orders $36$, $64$, $192$, $144$, $1344$ and the element orders of $\operatorname{Hol}(S_3)$;
- [[grp.products.eg-normaliser-of-a-five-cycle]], and the normaliser of an $n$-cycle for $n = 2, \dots, 8$ by running through $S_n$;
- [[grp.products.false-isomorphic-holomorphs]]: $\alpha$, $\tau$, the relations, that $T$ is regular, dicyclic by its relations and normal in the holomorph of $D_6$; that $\mathrm{Dic}_3$ has $12$ automorphisms; that the holomorph of $\mathrm{Dic}_3$, carried to $D_6$ along the bijection $u \mapsto u(e)$, is equal as a set of permutations to the holomorph of $D_6$; and the claim about orders at most $11$ (the holomorph orders coincide only for $C_4 \times C_2$ and $D_4$, whose holomorphs have $36$ and $20$ elements of order $4$);
- the witnesses of [[grp.products.false-regular-self-centralising]], [[grp.products.false-holomorph-of-product]], [[grp.products.false-holomorph-centreless]], [[grp.products.false-holomorph-is-g-times-g]] and [[grp.products.false-normaliser-of-any-copy-is-the-holomorph]];
- the answers to Exercises 1, 2, 3, 4, 5, 6, 8, 12, 14 (for all groups of order at most $8$) and 17, and the step faulted in Exercise 11 (on $S_3$).

Some of these units also contain a general sentence that the script does not assert in general, each argued in the text: that the normaliser of a $p$-cycle in $S_p$ is a copy of $\operatorname{Aff}(\mathbb{F}_p)$ for every prime $p$, in [[grp.products.eg-normaliser-of-a-five-cycle]] (asserted for $p = 2, 3, 5, 7$); the formula $|\operatorname{Hol}(D_n)| = 2n \cdot n\varphi(n)$ in [[grp.products.eg-holomorphs-of-small-nonabelian-groups]] (asserted for $n = 3, 4, 6$); the remark on groups with exactly one element of order $2$ in [[grp.products.false-holomorph-centreless]] (asserted for $C_n$ with $n \le 40$, $Q_8$ and $\mathrm{Dic}_3$); the truth for coprime orders in [[grp.products.false-holomorph-of-product]] (orders only, for five pairs of cyclic groups); part (b) of Exercise 3, which quotes [[grp.products.eg-holomorph-is-everything]]; and the remark on central products at the end of Exercise 6 (element orders only).

Instances only, which do not earn the mark `script` because the unit's claim is general:

- [[grp.products.holomorph]] and parts 1, 2 and 4 of [[grp.products.holomorph-as-normaliser]] for the $19$ groups of order at most $11$; part 3, by running through all of $\mathrm{Sym}(G)$, for the $14$ groups of order at most $8$;
- [[grp.products.centraliser-of-regular-representation]] for order at most $8$; [[grp.products.left-and-right-translations]] for order at most $11$;
- [[grp.products.holomorph-of-cyclic]] for $n \le 12$; [[grp.products.automorphisms-become-inner]], part 2, for the groups of order at most $9$ except $C_2^3$; [[grp.products.centre-of-holomorph]] for the same groups and for $C_n$ with $n \le 40$;
- [[grp.products.holomorph-of-complete-group]] for $S_3$ only; [[grp.products.holomorph-of-elementary-abelian]] for $C_2^2$, $C_2^3$, $C_3^2$; [[grp.products.normaliser-of-regular-subgroup]], part 4, for the regular subgroups of $S_4$ and $S_6$;
- Exercise 7(a) on $S_3$; Exercise 9(a) to (c) for the groups of order at most $11$; Exercise 10 for $n \le 40$; Exercise 13 for $n = 3, 5, 7, 9, 15$; the orders in Exercise 18(b) and under "Further data", by running through $\mathrm{Sym}(G)$ for eight groups of order at most $8$, and that the conjugates of $L$ under $M(G)$ number $[M(G) : N(G)]$ for those groups; Exercise 19 for $m = 3, 4, 5$ in both directions; Exercise 20 for the groups of order at most $11$ except $C_2^3$. These exercises have no `script` mark.

Not touched by the script: [[grp.products.eg-holomorph-of-the-integers]]; the infinite cases of every theorem; Exercise 7(b), (c), (d); Exercise 9(d); Exercises 15 and 16, which restate proofs; the proof in Exercise 18(c).

**Departures from the plan.**

- Three statements are added: [[grp.products.left-and-right-translations]] (an exercise theme in the plan, made a theorem because the theorem on complete groups rests on it), [[grp.products.centre-of-holomorph]] (the plan asked only for the centre of $\operatorname{Hol}(C_n)$) and [[grp.products.normaliser-of-regular-subgroup]] (needed for the plan's own example on $n$-cycles, theme on regular subgroups of $S_4$, and witness on isomorphic holomorphs).
- [[grp.products.holomorph-as-normaliser]] gains parts 1, 2 and 4; [[grp.products.centraliser-of-regular-representation]] gains part 3; [[grp.products.automorphisms-become-inner]] gains part 3; [[grp.products.holomorph-of-cyclic]] gains part 3.
- The plan's proof of the theorem on complete groups compares orders, which covers finite groups only. Proof A here needs no count and the theorem is stated for all groups; the count is kept as a remark. The same holds for the plan's second proof of the centraliser theorem.
- Proofs added: a second proof of the normaliser theorem, two proofs for the centre, a second proof for complete groups, and proofs for the added statements.
- The plan's theme that $\operatorname{Hol}(C_8)$ contains $D_8$, the semidihedral and the modular group "as its three subgroups $C_8 \rtimes C_2$" is false as worded: there are five subgroups of that shape. Exercise 17 states it for the three subgroups of index $2$ that contain the translations, and exhibits a fourth.
- False statements added: [[grp.products.false-holomorph-is-g-times-g]] and [[grp.products.false-normaliser-of-any-copy-is-the-holomorph]]; a second witness is added to [[grp.products.false-holomorph-of-product]].
- Exercise themes moved or reshaped: the identification of $\operatorname{Hol}(C_n)$ for $n \le 8$ is an example, with the element orders in Exercise 2; the list of the $36$ permutations of $\operatorname{Hol}(S_3)$ is described in an example and not set as an exercise; "$\operatorname{Hol}(G)$ determines $G$" is a false-statement unit and Exercise 19, not a part of Exercise 7; the theme on $\operatorname{Hol}(C_p)$ is proved for all odd $n$ in Exercise 13 and does not use the classes of the affine group.
- Exercises 11, 16, 19 and 20 are not among the plan's themes.
- [[tech.rewrite-to-a-normal-form]] is in the plan but is not tagged: no proof or solution here makes that move.

**Objections resolved.** Restricted the centraliser counting criterion to finite sets and derived the coset centraliser formula. Supplied the defining square relation in the dicyclic identification and clarified the hypothesis in Exercise 15.
