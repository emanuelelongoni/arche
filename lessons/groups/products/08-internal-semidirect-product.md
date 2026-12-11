---
id: lesson.grp.products.internal-semidirect-product
title: Recognising a semidirect product inside a group
cluster: grp.products
state: draft
assumes:
  - id: grp.products.semidirect-product
    reason: The main theorem identifies G with the external product N ⋊_φ H for the conjugation action φ, and several examples and exercises name groups of the form C_n ⋊_t C_m.
  - id: grp.products.semidirect-product-is-a-group
    reason: Proof A of the main theorem uses that N ⋊_φ H is a group, so that a bijective homomorphism onto G is an isomorphism.
  - id: grp.products.semidirect-structure
    reason: Part 3 of the main theorem (the converse) carries the five parts of the structure theorem across an isomorphism.
  - id: grp.products.semidirect-universal-property
    reason: Proof B of the main theorem obtains the multiplication map from the universal property of N ⋊_φ H.
  - id: grp.products.direct-factor
    reason: The definition compares the internal semidirect product with the internal direct product, and Exercises 3, 8 and 9 ask when a decomposition is direct.
  - id: grp.products.internal-direct-product
    reason: The Connections section and the front-matter connection identify the case in which the complement is also normal with the internal direct product; the solution of Exercise 4 passes by it from the internal direct product of N and <x> to C_q x C_p.
  - id: grp.products.unique-representation-iff-trivial-intersection
    reason: Proofs A and B of the unique factorisation theorem and Proof B of the finite criterion use that the product set NH has unique representation exactly when N cap H is trivial.
  - id: grp.products.normal-trivial-intersection-commute
    reason: The solution of Exercise 9 uses that two normal subgroups meeting only in e commute elementwise.
  - id: grp.cosets.normal-subgroup
    reason: Every statement assumes that N is normal; the proofs use gNg^-1 = N, and that left and right cosets of N agree.
  - id: grp.cosets.quotient-group
    reason: The unique factorisation theorem identifies H with G/N, and the theorem on intermediate subgroups works in G/M.
  - id: grp.cosets.lagrange
    reason: The finite criterion uses that the order of N cap H divides |N| and |H|; several solutions use orders of subgroups and elements.
  - id: grp.cosets.product-formula
    reason: Proof A of the finite criterion uses |NH| = |N||H| / |N cap H|; the false statement on trivial intersection counts the product set <i><j> in Q_8 by it; the solution of Exercise 20(a) gets Q<x> = SL_2(F_3) from it before normality of Q is known.
  - id: grp.cosets.dedekind-law
    reason: The proof of the theorem on intermediate subgroups and the solution of Exercise 15(c) intersect the factorisation G = NH with a subgroup.
  - id: grp.cosets.index-two-normal
    reason: The example of D_4, the false statement on trivial intersection, the solutions of Exercises 5 and 8, and step 1 of Exercise 14 find normal subgroups of index 2 by it.
  - id: grp.homs.conjugation-automorphism
    reason: Part 1 of the main theorem uses that conjugation by h is an automorphism and that h maps to it homomorphically.
  - id: grp.homs.kernel-normal
    reason: The proof of the retraction criterion shows that the kernel of an idempotent endomorphism is normal.
  - id: grp.homs.first-isomorphism
    reason: Proof B of the unique factorisation theorem identifies G/N with H through the projection.
  - id: grp.homs.second-isomorphism
    reason: Proof A of the unique factorisation theorem reads H/(H cap N) ≅ HN/N; the theorem on intermediate subgroups uses that NL is a subgroup and that HM/M ≅ H/(H cap M); the proof of the theorem on iterated products uses part 1, that NA is a subgroup when N is normal.
  - id: grp.homs.aut-of-cyclic
    reason: The solution of Exercise 4 uses that Aut(C_q) has order q - 1.
  - id: grp.homs.aut-of-v4
    reason: The example of S_4 uses that Aut(V_4) has six elements.
  - id: grp.permutations.alternating-group
    reason: The pair, the example of S_n and the S_4 exercises use that A_n is a normal subgroup of index 2 consisting of the even permutations.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: The example of S_4 (and of A_4 inside it), the false statement on exact factorisations ((1 2)(1 2 3 4)(1 2)) and the solution of Exercise 18(c) conjugate a permutation by relabelling the entries of its cycles.
  - id: grp.actions.cauchy
    reason: The solutions of Exercises 9(c) and 20(b) use that a finite group whose order is divisible by a prime p has an element of order p.
  - id: grp.sylow.existence
    reason: The solution of Exercise 19 takes a Sylow 2-subgroup and a Sylow 3-subgroup of a group of order 12, and the solution of Exercise 7(d) a Sylow subgroup whose order is the index of N.
  - id: grp.sylow.conjugacy
    reason: The solution of Exercise 10(d) uses that the Sylow 2-subgroups of a finite group are conjugate, and the solution of Exercise 19(b) that a Sylow subgroup is normal exactly when it is the only one of its order.
  - id: grp.sylow.order-12
    reason: The solution of Exercise 19 quotes that a group of order 12 has a normal Sylow 2-subgroup or a normal Sylow 3-subgroup.
  - id: grp.linear.sl-normal-in-gl
    reason: The example of GL_n and Exercise 9 use that SL_n(F) is the kernel of the determinant.
  - id: grp.linear.centraliser-of-elementary-matrices
    reason: The solution of Exercise 9(b) uses that a matrix commuting with every elementary matrix is scalar.
  - id: grp.linear.unitriangular-normal-in-triangular
    reason: The example of triangular matrices and Exercise 10 use the upper triangular group B_n(F), its unitriangular subgroup and its diagonal subgroup.
  - id: grp.linear.affine-group
    reason: The example of affine maps is the case n = 1 of the affine group.
  - id: grp.linear.odd-orthogonal-groups-split
    reason: The example of O(n) quotes from this unit, which computes the centre of O(n) as well as proving the splitting, only that the centre of O(n) is {I, -I}; from that fact the example rederives the splitting for odd n.
  - id: grp.linear.euclidean-group-decomposition
    reason: The solution of Exercise 11 compares its decomposition f = t_a s with the one proved there.
  - id: grp.zoo.dn
    reason: The example of D_4 and Exercises 5, 6, 8 and 15 use the rotations and reflections of the dihedral groups and the rule s r s^-1 = r^-1.
  - id: grp.zoo.dn-centre
    reason: The solution of Exercise 8(c) uses that the centre of D_m for even m >= 4 is {e, r^(m/2)}.
  - id: grp.zoo.q8-subgroup-lattice
    reason: The non-examples, the false statements on Q_8 and Exercises 5, 14 and 17 use the six subgroups of Q_8, all non-trivial ones containing -1.
  - id: grp.zoo.s4-subgroups-of-order-6
    reason: The solution of Exercise 5 uses that the subgroups of order 6 of S_4 are the four point stabilisers.
  - id: grp.zoo.a4-normal-subgroups
    reason: The solution of Exercise 5 uses that the normal subgroups of A_4 are {e}, V_4 and A_4.
  - id: grp.zoo.s4
    reason: The example of S_4, the false statement on exact factorisations and the solution of Exercise 5 use the normal subgroups 1, V_4, A_4, S_4 of S_4.
  - id: grp.zoo.sl2-f3
    reason: Exercise 20 works in SL_2(F_3), of order 24.
  - id: grp.zoo.dic3
    reason: Exercise 19 names the dicyclic group of order 12 and describes it as C_3 by C_4 with a generator of C_4 inverting C_3.
  - id: grp.zoo.smallest-nonabelian-group
    reason: The false statement on non-simple groups uses that S_3 is the only non-abelian group of order less than 8, to show Q_8 is a smallest non-abelian witness.
  - id: grp.products.crt
    reason: The solution of Exercise 4 uses that C_q x C_p is cyclic for distinct primes p and q.
  - id: grp.products.centre-of-product
    reason: The closing remark of Exercise 8 uses that the centre of D_n x C_2 is Z(D_n) x C_2.
techniques: [tech.recognise-a-product-from-inside, tech.rewrite-to-a-normal-form, tech.compare-sizes-to-force-equality, tech.apply-dedekind-modular-law, tech.slide-across-the-diamond, tech.identify-a-quotient-by-a-surjection, tech.trap-a-commutator-in-two-normal-subgroups, tech.rule-out-a-complement-by-element-orders, tech.conjugate-by-relabelling, tech.transport-structure-along-an-isomorphism, tech.drop-a-hypothesis]
connections:
  - from: grp.products.internal-direct-product
    rel: specialises
    to: grp.products.internal-semidirect-product
    reason: An internal semidirect product N ⋊ H in which the complement H is also normal is the internal direct product of N and H, and then the conjugation action is trivial (Exercise 3).
  - from: grp.products.internal-semidirect-product
    rel: uses
    to: grp.products.semidirect-structure
    reason: The converse half of the theorem carries the structure theorem for N ⋊_φ H across an isomorphism onto G.
  - from: grp.products.semidirect-intermediate-subgroups
    rel: equivalent-to
    to: grp.products.complements-in-intermediate-and-quotient
    reason: Both say that a complement H of N gives the complement K cap H of N in any K containing N, and the complement HM/M of N/M in G/M; one is phrased with semidirect products, the other with complements.
  - from: grp.products.semidirect-by-retraction
    rel: contrasts-with
    to: grp.products.retraction-gives-direct-factor
    reason: An idempotent endomorphism whose image is the complement H and whose kernel is N gives only G = N ⋊ H; a homomorphism onto N that is the identity on N gives a normal complement, so a direct product.
  - from: grp.products.false-trivial-intersection-not-needed
    rel: contrasts-with
    to: grp.products.false-normal-and-product-suffice
    reason: Both drop the hypothesis of trivial intersection, one from the semidirect and one from the direct recognition theorem, with the same witness (Q_8 = <i><j>), and they fail differently. Here the multiplication map from N x|_phi H is still a surjective homomorphism and only injectivity is lost, so G is a quotient of N x|_phi H; there the map from H x K is not even a homomorphism, because two normal subgroups that meet in more than the identity need not commute.
  - from: grp.products.semidirect-finite-criterion
    rel: same-idea-as
    to: grp.products.coprime-normal-subgroups
    reason: Both reach NH = G from |N||H| = |G| and a trivial intersection, by the product formula.
  - from: grp.products.eg-s4-over-klein
    rel: illuminates
    to: grp.products.holomorph
    reason: The point stabiliser S_3 acts on V_4 through an isomorphism onto Aut(V_4), so S_4 is isomorphic to V_4 ⋊ Aut(V_4), the holomorph of V_4.
checks:
  scripts: [checks/internal_semidirect_product.py]
  attack: {date: 2026-12-05, objections: 27, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 24 changed units, the units with an error or gap in round 1, and the assumes list"}
---

# Recognising a semidirect product inside a group

Throughout, $G$ is a group with identity $e$. For a group $N$ and a homomorphism $\varphi : H \to \operatorname{Aut}(N)$, the external semidirect product $N \rtimes_\varphi H$ is the set of pairs $(n, h)$ with the product $(n_1, h_1)(n_2, h_2) = (n_1\, \varphi_{h_1}(n_2),\ h_1 h_2)$, where $\varphi_h$ is the automorphism $\varphi(h)$ ([[grp.products.semidirect-product]]). Inside it, $\widehat{N} = \lbrace (n, e) \rbrace$ is normal and $\widehat{H} = \lbrace (e, h) \rbrace$ is a subgroup ([[grp.products.semidirect-structure]]). For integers $n, m, t$ with $t$ a unit modulo $n$ and $t^m \equiv 1 \pmod n$, $C_n \rtimes_t C_m$ is $\mathbb{Z}/n \rtimes \mathbb{Z}/m$ with $(x, j)(y, k) = (x + t^j y,\ j + k)$. Permutations compose right to left. This lesson asks the reverse question: given a group, how do we see that it is a semidirect product?

## Two cases first

<!-- unit: kind=pair id=grp.products.pair-s3-and-c6-conjugation check=attacked,script -->
**Two groups of order $6$, each written as (element of order dividing $3$) times (element of order dividing $2$).**

*Case 1: the cyclic group of order $6$.* Let $C_6 = \langle g \rangle$, $N = \langle g^2 \rangle = \lbrace e, g^2, g^4 \rbrace$ and $H = \langle g^3 \rangle = \lbrace e, g^3 \rbrace$. The six products $nh$ with $n \in N$, $h \in H$ are

$$e,\quad g^2,\quad g^4,\quad g^3,\quad g^2 g^3 = g^5,\quad g^4 g^3 = g,$$

so every element of $C_6$ is $nh$ for exactly one pair. To multiply two elements written this way, $(n h)(m k)$, move $h$ past $m$; since $C_6$ is abelian, $hm = mh$ and

$$(nh)(mk) = (nm)(hk) .$$

*Case 2: the symmetric group $S_3$.* Let $c = (1\,2\,3)$, $t = (1\,2)$, $N = A_3 = \lbrace e, c, c^2 \rbrace$ and $H = \lbrace e, t \rbrace$. The six products $c^i t^j$ are

$$e,\quad c,\quad c^2,\quad t,\quad ct = (1\,3),\quad c^2 t = (2\,3),$$

so again every element is $nh$ for exactly one pair. Now $t$ does not commute with $c$: conjugating, $t c t^{-1} = (1\,2)(1\,2\,3)(1\,2) = (1\,3\,2) = c^{-1}$. So moving $t^j$ past $c^k$ turns $c^k$ into $c^{(-1)^j k}$, that is, $t^j c^k = c^{(-1)^j k} t^j$, and

$$(c^i t^j)(c^k t^l) = c^i\, (t^j c^k t^{-j})\, t^{j+l} = c^{\,i + (-1)^j k}\, t^{\,j + l} .$$

For instance $(ct)(c^2 t) = c^{1 - 2} t^2 = c^{-1} = c^2$, and indeed $(1\,3)(2\,3) = (1\,3\,2)$.

**Prompt.** In both cases $N$ is normal, $H$ is a subgroup, and every element is $nh$ in exactly one way. Write the product $(nh)(mk)$ again in the form $n'h'$, for any $n, m \in N$ and $h, k \in H$. What does $n'$ depend on, besides $n$ and $m$? Compare the two rules with the multiplication of $C_3 \times C_2$ and of $C_3 \rtimes_{-1} C_2$.

<details>
<summary>What the two cases share</summary>

In both cases

$$(nh)(mk) = n\, (h m h^{-1})\, h k ,$$

because $h^{-1} h = e$ may be inserted after $m$. The element $h m h^{-1}$ lies in $N$ because $N$ is normal, so $n' = n \cdot hmh^{-1}$ and $h' = hk$. The only thing the rule needs to know, beyond the multiplications of $N$ and of $H$, is how each $h$ acts on $N$ by conjugation. In Case 1 that action is trivial and the rule is the componentwise rule of $C_3 \times C_2$. In Case 2 the element $t$ acts on $N$ by inversion, and writing $c^i t^j$ as the pair $(i, j)$ the rule becomes $(i, j)(k, l) = (i + (-1)^j k,\ j + l)$, which is the multiplication of $C_3 \rtimes_{-1} C_2$ ([[grp.products.semidirect-product]]).

The lesson on internal direct products asked of the same two groups whether the map $(n, h) \mapsto nh$ is a homomorphism from the direct product $N \times H$; in Case 2 it is not. This lesson shows that it is always a homomorphism, and indeed an isomorphism, from the semidirect product $N \rtimes_\varphi H$ in which $\varphi_h$ is conjugation by $h$, as soon as $N$ is normal, $NH = G$ and $N \cap H = \lbrace e \rbrace$.

</details>

## Statements

<!-- unit: kind=definition id=grp.products.semidirect-decomposition check=attacked -->
**Definition (internal semidirect product; conjugation action).** Let $N \trianglelefteq G$ and $H \le G$. The group $G$ is the *internal semidirect product of $N$ by $H$*, written $G = N \rtimes H$, if

1. $NH = G$, and
2. $N \cap H = \lbrace e \rbrace$.

Then $H$ is called a *complement* of $N$ in $G$. Complements are studied for their own sake in a later lesson ([[grp.products.complement]]); here the word only names $H$. The *conjugation action* of $H$ on $N$ is the map $\varphi : H \to \operatorname{Aut}(N)$ with

$$\varphi_h(n) = h\, n\, h^{-1} \qquad (h \in H,\ n \in N) .$$

Only $N$ is required to be normal; the factor written on the left is the normal one. If $H$ is normal as well, $G$ is the internal direct product of $N$ and $H$ ([[grp.products.direct-factor]]). The same symbol $\rtimes$ is used for the external product; the main theorem below shows that the two uses agree.

<!-- unit: kind=theorem id=grp.products.internal-semidirect-product check=attacked -->
**Theorem (recognising a semidirect product).** Let $N \trianglelefteq G$ and $H \le G$ with $G = N \rtimes H$.

1. For each $h \in H$ the map $\varphi_h : n \mapsto h n h^{-1}$ is an automorphism of $N$, and $\varphi : H \to \operatorname{Aut}(N)$, $h \mapsto \varphi_h$, is a homomorphism.
2. The *multiplication map*

$$\mu : N \rtimes_\varphi H \to G, \qquad \mu(n, h) = nh ,$$

is an isomorphism of groups. It carries $\widehat{N}$ onto $N$ and $\widehat{H}$ onto $H$.

3. Conversely, let $N_0$ and $H_0$ be groups, $\psi : H_0 \to \operatorname{Aut}(N_0)$ a homomorphism and $\theta : N_0 \rtimes_\psi H_0 \to G$ an isomorphism. Then $N = \theta(\widehat{N_0})$ and $H = \theta(\widehat{H_0})$ satisfy $N \trianglelefteq G$ and $G = N \rtimes H$; the maps $n \mapsto \theta(n, e)$ and $h \mapsto \theta(e, h)$ are isomorphisms $N_0 \to N$ and $H_0 \to H$; and under them $\psi$ becomes the conjugation action:

$$\theta\bigl(\psi_h(n), e\bigr) = \theta(e, h)\, \theta(n, e)\, \theta(e, h)^{-1} .$$

So $G$ is isomorphic to some semidirect product of a copy of $N_0$ by a copy of $H_0$ exactly when $G$ has a normal subgroup isomorphic to $N_0$ with a complement isomorphic to $H_0$.

<!-- unit: kind=theorem id=grp.products.semidirect-relabel-factors check=attacked -->
**Theorem (relabelling the factors).** Let $N$, $H$, $N_0$, $H_0$ be groups, $\varphi : H \to \operatorname{Aut}(N)$ a homomorphism, and $\alpha : N \to N_0$ and $\beta : H \to H_0$ isomorphisms. Define $\psi : H_0 \to \operatorname{Aut}(N_0)$ by

$$\psi_{\beta(h)} = \alpha \circ \varphi_h \circ \alpha^{-1} \qquad (h \in H) .$$

Then $\psi$ is a homomorphism, and $(n, h) \mapsto \bigl(\alpha(n), \beta(h)\bigr)$ is an isomorphism $N \rtimes_\varphi H \to N_0 \rtimes_\psi H_0$.

So when this lesson writes $G \cong N_0 \rtimes_\psi H_0$ for groups $N_0$, $H_0$ named abstractly ($C_q$, $C_2$, $V_4$, $\operatorname{Aut}(V_4)$, …), it means: $G = N \rtimes H$ for subgroups $N$ and $H$ of $G$; the recognition theorem gives $G \cong N \rtimes_\varphi H$ for the conjugation action $\varphi$; and $\psi$ is $\varphi$ carried along chosen isomorphisms $\alpha : N \to N_0$ and $\beta : H \to H_0$ by this theorem. The case $N_0 = N$, $H_0 = H$, in which $\alpha$ and $\beta$ are automorphisms, is the starting point of [[grp.products.semidirect-isomorphism-criterion]].

<!-- unit: kind=theorem id=grp.products.semidirect-unique-factorisation check=attacked -->
**Theorem (unique factorisation; the complement is a copy of the quotient).** Let $G = N \rtimes H$.

1. Every $g \in G$ is $nh$ for exactly one pair $(n, h) \in N \times H$. It is also $h n'$ for exactly one pair, and then $n' = h^{-1} n h$.
2. Every coset of $N$ (left and right cosets of $N$ agree) contains exactly one element of $H$. So $H$ is a set of coset representatives, a *transversal*, of $N$ in $G$.
3. The map $h \mapsto hN$ is an isomorphism $H \to G/N$, and the map $\pi : G \to H$, $\pi(nh) = h$, is a surjective homomorphism with kernel $N$ that is the identity on $H$. In particular all complements of $N$ are isomorphic to $G/N$, and so to each other.

The other coordinate, $nh \mapsto n$, is in general not a homomorphism. In Case 2 of the pair it sends $ct$ to $c$, while $(ct)(ct) = c\, c^{-1} t^2 = e$ is sent to $e \ne c^2$.

<!-- unit: kind=theorem id=grp.products.semidirect-finite-criterion check=attacked -->
**Theorem (the finite criterion).** Let $G$ be finite, $N \trianglelefteq G$ and $H \le G$. Of the three conditions

- (a) $N \cap H = \lbrace e \rbrace$,
- (b) $NH = G$,
- (c) $|N| \cdot |H| = |G|$,

any two imply the third, and then $G = N \rtimes H$. If $|N|$ and $|H|$ are coprime, (a) holds; so a normal subgroup $N$ and a subgroup $H$ of coprime orders with $|N| \cdot |H| = |G|$ give $G = N \rtimes H$.

The normality of $N$ is not used in deriving the third condition from the other two; it is needed only for the conclusion $G = N \rtimes H$.

<!-- unit: kind=theorem id=grp.products.semidirect-by-retraction check=attacked -->
**Theorem (the retraction criterion).** Let $N$ and $H$ be subgroups of $G$. Then $N \trianglelefteq G$ and $G = N \rtimes H$ if and only if there is an endomorphism $r : G \to G$ with

$$r \circ r = r, \qquad \ker r = N, \qquad r(G) = H .$$

Such an $r$, when it exists, is unique: $r(nh) = h$. So the idempotent endomorphisms of $G$ correspond one to one to the pairs $(N, H)$ with $G = N \rtimes H$; the identity map corresponds to $(\lbrace e \rbrace, G)$ and the trivial endomorphism to $(G, \lbrace e \rbrace)$.

<!-- unit: kind=theorem id=grp.products.semidirect-intermediate-subgroups check=attacked -->
**Theorem (subgroups above $N$, and quotients by subgroups of $N$).** Let $G = N \rtimes H$.

1. If $N \le K \le G$, then $K = N \rtimes (K \cap H)$. The maps $K \mapsto K \cap H$ and $L \mapsto NL$ are inverse bijections between the subgroups $K$ with $N \le K \le G$ and the subgroups $L$ of $H$, and $K$ is normal in $G$ exactly when $K \cap H$ is normal in $H$.
2. If $M \trianglelefteq G$ and $M \le N$, then $N/M \trianglelefteq G/M$ and

$$G/M = (N/M) \rtimes (HM/M), \qquad\text{and } h \mapsto hM \text{ is an isomorphism } H \to HM/M .$$

So this complement $HM/M$ of $N/M$ is a copy of $H$, though not $H$ itself, since it is a subgroup of $G/M$; $N/M$ may have other complements (Exercise 6).

<!-- unit: kind=theorem id=grp.products.semidirect-iterated check=attacked -->
**Theorem (iterated semidirect products).**

1. If $G = N \rtimes H$ and $H = A \rtimes B$ (so $A \trianglelefteq H$, $AB = H$, $A \cap B = \lbrace e \rbrace$), then $NA \trianglelefteq G$, $NA = N \rtimes A$, and

$$G = (NA) \rtimes B = (N \rtimes A) \rtimes B .$$

Every element of $G$ is $nab$ with $n \in N$, $a \in A$, $b \in B$ for exactly one triple.

2. Let $\lbrace e \rbrace = G_0 \le G_1 \le \dots \le G_k = G$ be subgroups with $G_{i-1} \trianglelefteq G_i$ and $G_i = G_{i-1} \rtimes H_i$ for $i = 1, \dots, k$. Then every $g \in G$ is $h_1 h_2 \cdots h_k$ with $h_i \in H_i$ for exactly one tuple, and if $G$ is finite, $|G| = |H_1| \cdots |H_k|$.

In part 2 the subgroups $G_i$ need not be normal in $G$, only in the next one.

## Proofs

<!-- unit: kind=proof id=grp.products.internal-semidirect-product.proof-move-h-past-n of=grp.products.internal-semidirect-product check=attacked -->
**Proof A of the recognition theorem: move $h$ past $m$.**

*Idea.* In $G$, carrying $h$ from the left of $m$ to its right costs a conjugation: $hm = (hmh^{-1})h$. So $(nh)(mk) = (n\, \varphi_h(m))(hk)$, which is the twisted rule of $N \rtimes_\varphi H$.

*Part 1.* Let $h \in H$. Since $N$ is normal, $h n h^{-1} \in N$ for every $n \in N$, so $\varphi_h$ maps $N$ to $N$. It is a homomorphism: $\varphi_h(nm) = h n m h^{-1} = (h n h^{-1})(h m h^{-1})$. It has inverse $\varphi_{h^{-1}}$, since $h^{-1}(h n h^{-1})h = n$ and $h(h^{-1} n h)h^{-1} = n$. So $\varphi_h \in \operatorname{Aut}(N)$. For $h, k \in H$ and $n \in N$, $\varphi_{hk}(n) = hk\, n\, k^{-1} h^{-1} = \varphi_h(\varphi_k(n))$, so $\varphi$ is a homomorphism. This is the restriction to $H$ and to $N$ of the homomorphism from $G$ to $\operatorname{Aut}$ given by conjugation ([[grp.homs.conjugation-automorphism]]). Hence $N \rtimes_\varphi H$ is defined, and it is a group ([[grp.products.semidirect-product-is-a-group]]).

*Part 2: $\mu$ is a homomorphism.* For $n, m \in N$ and $h, k \in H$,

$$\mu\bigl((n, h)(m, k)\bigr) = \mu\bigl(n\, \varphi_h(m),\ hk\bigr) = n\, h m h^{-1}\, h k = n h\, m k = \mu(n, h)\, \mu(m, k) .$$

*$\mu$ is surjective,* because its image is the product set $NH$, which is $G$.

*$\mu$ is injective.* If $\mu(n, h) = e$ then $n = h^{-1}$, an element of $N \cap H = \lbrace e \rbrace$; so $n = h = e$. A homomorphism with trivial kernel is injective.

So $\mu$ is an isomorphism. It sends $(n, e)$ to $n$ and $(e, h)$ to $h$, so it carries $\widehat{N}$ onto $N$ and $\widehat{H}$ onto $H$.

*Part 3.* By [[grp.products.semidirect-structure]], inside $N_0 \rtimes_\psi H_0$ the subgroup $\widehat{N_0}$ is normal, $\widehat{H_0}$ is a subgroup, every element is $(n, e)(e, h)$, $\widehat{N_0} \cap \widehat{H_0}$ is trivial, $n \mapsto (n, e)$ and $h \mapsto (e, h)$ are injective homomorphisms, and $(e, h)(n, e)(e, h)^{-1} = (\psi_h(n), e)$. An isomorphism $\theta$ preserves each of these: the image of a normal subgroup under a surjective homomorphism is normal, the image of a product set of subgroups is the product set of their images, $\theta$ is injective so the images still meet only in $e$, and composing an injective homomorphism with $\theta$ leaves it injective. Applying $\theta$ to the last identity gives the displayed formula. $\blacksquare$

*Uses.* [[grp.cosets.normal-subgroup]], [[grp.homs.conjugation-automorphism]], [[grp.products.semidirect-product]], [[grp.products.semidirect-product-is-a-group]], and for part 3 [[grp.products.semidirect-structure]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.internal-semidirect-product.proof-by-universal-property of=grp.products.internal-semidirect-product check=attacked -->
**Proof B of part 2: the two inclusions induce $\mu$.**

*Idea.* A homomorphism out of $N \rtimes_\varphi H$ is the same as a pair of homomorphisms out of $N$ and out of $H$ that satisfy one compatibility condition. The inclusions of $N$ and $H$ in $G$ satisfy it because $\varphi$ is conjugation in $G$.

Part 1 is proved as in Proof A. Let $\alpha : N \to G$ and $\beta : H \to G$ be the inclusions. The condition of [[grp.products.semidirect-universal-property]] is

$$\alpha\bigl(\varphi_h(n)\bigr) = \beta(h)\, \alpha(n)\, \beta(h)^{-1} \qquad (n \in N,\ h \in H),$$

and both sides equal $h n h^{-1}$, by the definition of $\varphi$. So there is exactly one homomorphism $\theta : N \rtimes_\varphi H \to G$ with $\theta(n, e) = n$ and $\theta(e, h) = h$, namely $\theta(n, h) = \alpha(n) \beta(h) = nh$; that is, $\theta = \mu$. Its image is $NH = G$. Its kernel consists of the pairs $(n, h)$ with $nh = e$, so $n = h^{-1} \in N \cap H = \lbrace e \rbrace$, and the kernel is trivial. So $\mu$ is an isomorphism. $\blacksquare$

*Uses.* [[grp.products.semidirect-universal-property]], and for part 1, as in Proof A, [[grp.cosets.normal-subgroup]], [[grp.homs.conjugation-automorphism]] and [[grp.products.semidirect-product-is-a-group]].
*Packaging.* Direct.

**Comparing the two proofs.** Both rest on the identity $hm = (hmh^{-1})h$: Proof A uses it in the open, and Proof B uses it inside the proof of the universal property, where the homomorphism $(n, h) \mapsto \alpha(n)\beta(h)$ is checked by the same computation. By the standard of this library they are one idea in two packagings. What Proof B adds is a view of the general situation: for any homomorphisms $\alpha : N_0 \to G$ and $\beta : H_0 \to G$ that satisfy the condition, the induced map has image $\alpha(N_0)\beta(H_0)$, and it is injective exactly when $\alpha$ and $\beta$ are injective and their images meet only in $e$. Proof A shows where the normality of $N$ enters: only in part 1, to make $\varphi_h$ a map from $N$ to $N$. In part 2 the homomorphism property and surjectivity need no hypothesis beyond $NH = G$, and injectivity needs only $N \cap H = \lbrace e \rbrace$; the false statement [[grp.products.false-trivial-intersection-not-needed]] shows what is left when that is dropped.

<!-- unit: kind=proof id=grp.products.semidirect-relabel-factors.proof-carry-the-twisted-rule of=grp.products.semidirect-relabel-factors check=attacked -->
**Proof of the relabelling theorem: carry the twisted rule across.**

*Idea.* Renaming the elements of $N$ by $\alpha$ and of $H$ by $\beta$, and renaming the action to match, leaves the multiplication rule of the semidirect product unchanged.

Since $\beta$ is a bijection, every element of $H_0$ is $\beta(h)$ for exactly one $h \in H$, so $\psi$ is well defined. Each $\psi_{\beta(h)}$ is a composite of the isomorphisms $\alpha^{-1} : N_0 \to N$, $\varphi_h : N \to N$ and $\alpha : N \to N_0$, so it is an automorphism of $N_0$. For $h, k \in H$, since $\beta$ and $\varphi$ are homomorphisms,

$$\psi_{\beta(h)\beta(k)} = \psi_{\beta(hk)} = \alpha\, \varphi_h \varphi_k\, \alpha^{-1} = (\alpha\, \varphi_h\, \alpha^{-1})(\alpha\, \varphi_k\, \alpha^{-1}) = \psi_{\beta(h)}\, \psi_{\beta(k)} ,$$

so $\psi$ is a homomorphism and $N_0 \rtimes_\psi H_0$ is a group ([[grp.products.semidirect-product-is-a-group]]). Let $\theta(n, h) = \bigl(\alpha(n), \beta(h)\bigr)$. It is a bijection, because $\alpha$ and $\beta$ are. For $n, m \in N$ and $h, k \in H$, by the twisted rule of [[grp.products.semidirect-product]],

$$\theta\bigl((n, h)(m, k)\bigr) = \theta\bigl(n\, \varphi_h(m),\ hk\bigr) = \bigl(\alpha(n)\, \alpha(\varphi_h(m)),\ \beta(h)\beta(k)\bigr),$$

$$\theta(n, h)\, \theta(m, k) = \bigl(\alpha(n)\, \psi_{\beta(h)}(\alpha(m)),\ \beta(h)\beta(k)\bigr) = \bigl(\alpha(n)\, \alpha(\varphi_h(m)),\ \beta(h)\beta(k)\bigr) .$$

So $\theta$ is a bijective homomorphism, and its inverse is then a homomorphism too; $\theta$ is an isomorphism. $\blacksquare$

*Uses.* [[grp.products.semidirect-product]], [[grp.products.semidirect-product-is-a-group]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.semidirect-unique-factorisation.proof-second-isomorphism of=grp.products.semidirect-unique-factorisation check=attacked -->
**Proof A of unique factorisation: the second isomorphism theorem.**

*Idea.* For a subgroup $H$ and a normal subgroup $N$, the second isomorphism theorem gives $H/(H \cap N) \cong HN/N$; here the left side is $H$ and the right side is $G/N$.

*Part 1.* Every $g$ is some $nh$, because $NH = G$. The product set $NH$ has unique representation because $N \cap H = \lbrace e \rbrace$ ([[grp.products.unique-representation-iff-trivial-intersection]]), so the pair is unique. For the other order: $nh = h(h^{-1} n h)$ with $h^{-1} n h \in N$ by normality, so every element is some $h n'$; and the product set $HN$ has unique representation by the same proposition applied to the pair $H, N$.

*Part 3, first map.* Since $N \trianglelefteq G$ and $H \le G$, the second isomorphism theorem ([[grp.homs.second-isomorphism]]) says that $h(H \cap N) \mapsto hN$ is an isomorphism $H/(H \cap N) \to HN/N$. Here $H \cap N = \lbrace e \rbrace$, so $H/(H \cap N)$ is $H$ with $h$ in place of the coset $h\lbrace e \rbrace$, and $HN = NH = G$ (for normal $N$ the two product sets agree, by part 1 of that theorem). So $h \mapsto hN$ is an isomorphism $H \to G/N$.

*Part 2.* A coset $gN$ contains $h \in H$ exactly when $hN = gN$. The map $h \mapsto hN$ is surjective, so some $h$ has $hN = gN$, and it is injective, so only one does. Left and right cosets of a normal subgroup agree.

*Part 3, the projection.* Let $\iota : H \to G/N$ be the isomorphism just found and $q : G \to G/N$ the quotient map ([[grp.cosets.quotient-group]]). Then $\iota^{-1} \circ q$ is a homomorphism $G \to H$, and it sends $nh$ to $\iota^{-1}(nhN) = \iota^{-1}(hN) = h$, since $nhN = hN$ for normal $N$. So it is $\pi$. Its kernel is the kernel of $q$, which is $N$, and $\pi(h) = h$ for $h \in H$. Any complement $H'$ of $N$ satisfies the same hypotheses, so $H' \cong G/N \cong H$. $\blacksquare$

*Uses.* [[grp.products.unique-representation-iff-trivial-intersection]], [[grp.homs.second-isomorphism]], [[grp.cosets.quotient-group]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.semidirect-unique-factorisation.proof-project-onto-h of=grp.products.semidirect-unique-factorisation check=attacked -->
**Proof B of part 3: build the projection first.**

*Idea.* Define $\pi(nh) = h$ using unique factorisation; the twisted rule shows it is a homomorphism, and the first isomorphism theorem turns it into $G/N \cong H$.

Part 1 is proved as in Proof A, and it makes $\pi(nh) = h$ a well-defined map $G \to H$. It is a homomorphism: by the computation of Proof A of the recognition theorem, $(nh)(mk) = (n\, h m h^{-1})(hk)$ with $n\, hmh^{-1} \in N$ and $hk \in H$, so $\pi\bigl((nh)(mk)\bigr) = hk = \pi(nh)\pi(mk)$. It is surjective, since $\pi(h) = h$. Its kernel consists of the $nh$ with $h = e$, which is $N$. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $nhN \mapsto h$ is an isomorphism $G/N \to H$. Its inverse sends $h$ to $hN$, so $h \mapsto hN$ is an isomorphism $H \to G/N$. Part 2 follows from part 3 as in Proof A. $\blacksquare$

*Uses.* [[grp.products.unique-representation-iff-trivial-intersection]], [[grp.cosets.normal-subgroup]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct.

**Comparing the two proofs.** They are two ideas. Proof A starts from the subgroup $H$ and slides it across to the quotient ([[tech.slide-across-the-diamond]]); the projection $\pi$ comes last, as a composite. Proof B starts from the surjection $\pi$, which unique factorisation makes available, and reads the quotient off its kernel ([[tech.identify-a-quotient-by-a-surjection]]). Proof A uses no computation in $G$ beyond normality; Proof B needs the twisted rule to see that $\pi$ is a homomorphism, but in exchange it shows directly why the other coordinate $nh \mapsto n$ is not one: the $N$-coordinate of a product is $n \cdot hmh^{-1}$, not $nm$. Proof A generalises without change to any subgroup $H$ and normal $N$: it always identifies $H/(H \cap N)$ with the image of $H$ in $G/N$.

<!-- unit: kind=proof id=grp.products.semidirect-finite-criterion.proof-count-the-product-set of=grp.products.semidirect-finite-criterion check=attacked -->
**Proof A of the finite criterion: count the product set.**

*Idea.* The product formula $|NH| = |N|\,|H| / |N \cap H|$ ties the three conditions together.

By the product formula ([[grp.cosets.product-formula]]), $|NH| \cdot |N \cap H| = |N| \cdot |H|$.

- (a) and (c) give $|NH| = |N|\,|H| = |G|$. The set $NH$ lies in $G$ and has as many elements, so $NH = G$, which is (b).
- (b) and (c) give $|G| \cdot |N \cap H| = |G|$, so $|N \cap H| = 1$, which is (a).
- (a) and (b) give $|G| = |NH| = |N|\,|H|$, which is (c).

When (a) and (b) hold and $N$ is normal, $G = N \rtimes H$ by definition. If $|N|$ and $|H|$ are coprime, the order of the subgroup $N \cap H$ divides both by Lagrange's theorem ([[grp.cosets.lagrange]]), so it is $1$. $\blacksquare$

*Uses.* [[grp.cosets.product-formula]], [[grp.cosets.lagrange]].
*Packaging.* Direct; three cases.

<!-- unit: kind=proof id=grp.products.semidirect-finite-criterion.proof-injective-multiplication-map of=grp.products.semidirect-finite-criterion check=attacked -->
**Proof B: a map between two sets of the same size.**

*Idea.* The multiplication map $N \times H \to G$ of sets is injective exactly when (a) holds and surjective exactly when (b) holds; (c) says that its source and target have the same size.

Let $m : N \times H \to G$ be the map of sets $m(n, h) = nh$. Its image is $NH$, so $m$ is surjective exactly when (b) holds. It is injective exactly when $NH$ has unique representation, which holds exactly when (a) holds ([[grp.products.unique-representation-iff-trivial-intersection]]). Condition (c) says $|N \times H| = |G|$.

- If (a) and (c) hold, $m$ is an injective map between finite sets of the same size, so it is surjective, which is (b).
- If (b) and (c) hold, $m$ is a surjective map between finite sets of the same size, so it is injective, which is (a).
- If (a) and (b) hold, $m$ is a bijection, so $|N|\,|H| = |G|$, which is (c).

The coprime case is as in Proof A. $\blacksquare$

*Uses.* [[grp.products.unique-representation-iff-trivial-intersection]], and for the coprime case [[grp.cosets.lagrange]].
*Packaging.* Direct; three cases.

**Comparing the two proofs.** Both compare sizes to turn a one-sided statement into an equality ([[tech.compare-sizes-to-force-equality]]); they differ in what they count. Proof A counts the product set by the product formula, which is the general statement about $|NH|$ for any two finite subgroups. Proof B never counts $NH$: it uses only that an injective, or surjective, map between finite sets of equal size is bijective, together with the unique representation lemma. Proof B is closer to the main theorem, where the same map $m$ turns out to be an isomorphism $\mu$.

<!-- unit: kind=proof id=grp.products.semidirect-by-retraction.proof-kernel-and-image of=grp.products.semidirect-by-retraction check=attacked -->
**Proof of the retraction criterion.**

*Idea.* An idempotent endomorphism is the identity on its image, so it splits every $g$ as $\bigl(g\, r(g)^{-1}\bigr) \cdot r(g)$, a piece in the kernel times a piece in the image.

*If $G = N \rtimes H$.* Let $\pi : G \to H$ be the projection of [[grp.products.semidirect-unique-factorisation]], part 3, and let $r$ be $\pi$ followed by the inclusion of $H$ in $G$, so $r(nh) = h$. It is an endomorphism of $G$ with kernel $N$ and image $H$, and $r(r(nh)) = r(h) = h = r(nh)$.

*Conversely,* let $r$ be an endomorphism with $r \circ r = r$, kernel $N$ and image $H$. The kernel of a homomorphism is normal ([[grp.homs.kernel-normal]]), so $N \trianglelefteq G$, and the image $H$ is a subgroup. For $x \in H$, say $x = r(y)$, we have $r(x) = r(r(y)) = r(y) = x$; so $r$ is the identity on $H$. If $x \in N \cap H$ then $x = r(x) = e$, so $N \cap H = \lbrace e \rbrace$. For $g \in G$, $r(g) \in H$, so $r(r(g)) = r(g)$ and

$$r\bigl(g\, r(g)^{-1}\bigr) = r(g)\, r\bigl(r(g)\bigr)^{-1} = r(g)\, r(g)^{-1} = e .$$

So $g\, r(g)^{-1} \in N$ and $g = \bigl(g\, r(g)^{-1}\bigr)\, r(g) \in NH$. Hence $G = N \rtimes H$.

*Uniqueness.* If $r$ has kernel $N$ and image $H$ and is idempotent, then $r$ is the identity on $H$, as shown, so $r(nh) = r(n) r(h) = e \cdot h = h$. So $r$ is determined by the pair $(N, H)$, and different pairs give different $r$, since the pair is $(\ker r, r(G))$. $\blacksquare$

*Uses.* [[grp.products.semidirect-unique-factorisation]], [[grp.homs.kernel-normal]].
*Packaging.* Two directions, each direct.

<!-- unit: kind=proof id=grp.products.semidirect-intermediate-subgroups.proof-dedekind-law of=grp.products.semidirect-intermediate-subgroups check=attacked -->
**Proof of the theorem on intermediate subgroups and quotients: Dedekind's law.**

*Idea.* Intersect the factorisation $G = NH$ with $K$: since $N$ lies in $K$, Dedekind's law gives $K = N(K \cap H)$.

Dedekind's law ([[grp.cosets.dedekind-law]]) says that for subgroups $X, Y, Z$ with $X \le Z$,

$$X(Y \cap Z) = XY \cap Z \qquad\text{and}\qquad (Y \cap Z)X = YX \cap Z .$$

*Part 1, the decomposition.* Let $N \le K \le G$. Since $N \trianglelefteq G$ and $N \le K$, $N \trianglelefteq K$. The subgroup $K \cap H$ of $K$ meets $N$ in a subset of $N \cap H = \lbrace e \rbrace$. With $X = N$, $Y = H$, $Z = K$, the first form of the law gives $N(H \cap K) = NH \cap K = G \cap K = K$. So $K = N \rtimes (K \cap H)$.

*Part 1, the bijection.* For a subgroup $L$ of $H$, $NL$ is a subgroup because $N$ is normal ([[grp.homs.second-isomorphism]], part 1), and it contains $N$. With $X = L$, $Y = N$, $Z = H$ (so $X \le Z$), the second form gives $(N \cap H) L = NL \cap H$; the left side is $L$. So $L \mapsto NL \mapsto NL \cap H$ returns $L$, and $K \mapsto K \cap H \mapsto N(K \cap H)$ returns $K$ by the decomposition just proved.

*Part 1, normality.* If $K \trianglelefteq G$ then for $h \in H$, $h(K \cap H)h^{-1} \subseteq K \cap H$, so $K \cap H \trianglelefteq H$. Conversely let $L \trianglelefteq H$. Every element of $G$ is $nh$, and conjugation by $nh$ is conjugation by $h$ followed by conjugation by $n$, so it suffices to conjugate an element $ml$ of $NL$ ($m \in N$, $l \in L$) by each kind. For $h \in H$: $h\, ml\, h^{-1} = (h m h^{-1})(h l h^{-1}) \in NL$. For $n \in N$: $n\, m l\, n^{-1} = n\, m\, (l n^{-1} l^{-1})\, l$, and $l n^{-1} l^{-1} \in N$, so this lies in $NL$. So $NL \trianglelefteq G$.

*Part 2.* Let $M \trianglelefteq G$ with $M \le N$. Conjugating a coset $nM$ by $gM$ gives $gng^{-1}M$, with $gng^{-1} \in N$, so $N/M \trianglelefteq G/M$. The product set $HM$ is a subgroup containing $M$, because $M$ is normal, and $HM/M$ is a subgroup of $G/M$. Their product is $NHM/M = G/M$, since $NH = G$. A coset $xM$ lies in both $N/M$ and $HM/M$ exactly when $x \in N$ and $x \in HM$ (both contain $M$), so the intersection is $(N \cap HM)/M$. With $X = M$, $Y = H$, $Z = N$ (so $X \le Z$), the second form of the law gives $(H \cap N) M = HM \cap N$; the left side is $M$. So $(N/M) \cap (HM/M)$ is trivial and $G/M = (N/M) \rtimes (HM/M)$. Finally, by the second isomorphism theorem $HM/M \cong H/(H \cap M)$ through $h(H \cap M) \mapsto hM$, and $H \cap M \subseteq H \cap N = \lbrace e \rbrace$, so $h \mapsto hM$ is an isomorphism $H \to HM/M$. $\blacksquare$

*Uses.* [[grp.cosets.dedekind-law]], [[grp.homs.second-isomorphism]], [[grp.cosets.normal-subgroup]], [[grp.cosets.quotient-group]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.semidirect-iterated.proof-check-the-three-conditions of=grp.products.semidirect-iterated check=attacked -->
**Proof of the theorem on iterated products.**

*Idea.* Check normality, product and intersection for $NA$ and $B$; each reduces to the same three facts for $N, H$ and for $A, B$. For a chain, induct.

*Part 1.* $NA$ is a subgroup, because $N$ is normal ([[grp.homs.second-isomorphism]], part 1). It is normal in $G$: every element of $G$ is $nh$, and for $m \in N$, $a \in A$,

$$h\, ma\, h^{-1} = (h m h^{-1})(h a h^{-1}) \in NA, \qquad n\, ma\, n^{-1} = n\, m\, (a n^{-1} a^{-1})\, a \in NA,$$

using $hmh^{-1} \in N$, $hah^{-1} \in A$ (as $A \trianglelefteq H$) and $a n^{-1} a^{-1} \in N$. Inside $NA$, $N$ is normal, $N \cdot A = NA$ and $N \cap A \subseteq N \cap H = \lbrace e \rbrace$, so $NA = N \rtimes A$. Next, $(NA)B = N(AB) = NH = G$. If $x \in NA \cap B$, write $x = na = b$; then $n = b a^{-1} \in N \cap H = \lbrace e \rbrace$, so $b = a \in A \cap B = \lbrace e \rbrace$. So $G = (NA) \rtimes B$. By [[grp.products.semidirect-unique-factorisation]], every $g$ is $xb$ with $x \in NA$, $b \in B$ in one way, and then $x = na$ in one way.

*Part 2,* by induction on $k$. If $k = 1$ then $G = \lbrace e \rbrace \rtimes H_1$, so $G = H_1$ and $g = h_1$. If $k > 1$, then $G = G_{k-1} \rtimes H_k$, so $g = x h_k$ for exactly one pair with $x \in G_{k-1}$ and $h_k \in H_k$ ([[grp.products.semidirect-unique-factorisation]]). The chain $G_0 \le \dots \le G_{k-1}$ satisfies the hypotheses for $G_{k-1}$, so by induction $x = h_1 \cdots h_{k-1}$ for exactly one tuple. So $(h_1, \dots, h_k) \mapsto h_1 \cdots h_k$ is a bijection $H_1 \times \dots \times H_k \to G$, which gives the count. $\blacksquare$

*Uses.* [[grp.homs.second-isomorphism]], [[grp.products.semidirect-unique-factorisation]].
*Packaging.* Direct for part 1; induction on the length $k$ of the chain for part 2.

## Examples and false neighbours

<!-- unit: kind=example id=grp.products.eg-sn-by-a-transposition check=attacked -->
**Example (the symmetric groups).** For $n \ge 2$, $A_n$ is normal in $S_n$, of index $2$ ([[grp.permutations.alternating-group]]), and $T = \langle (1\,2) \rangle$ has order $2$ and meets $A_n$ only in $e$, because $(1\,2)$ is odd. Since $|A_n| \cdot |T| = (n!/2) \cdot 2 = n!$, the finite criterion gives

$$S_n = A_n \rtimes \langle (1\,2) \rangle .$$

For $n = 2$ this is $S_2 = \lbrace e \rbrace \rtimes S_2$. For $n \ge 3$ both factors are proper and the decomposition is not direct: $(1\,3)(1\,2)(1\,3) = (2\,3) \notin T$, so $T$ is not normal, and conjugation by $(1\,2)$ moves $(1\,2\,3)$ to $(1\,3\,2)$, so the action is not trivial. By the recognition theorem $S_n \cong A_n \rtimes_\varphi T$ for the conjugation action $\varphi$; relabelling $T$ as $C_2$ ([[grp.products.semidirect-relabel-factors]], with $\alpha$ the identity of $A_n$), $S_n \cong A_n \rtimes C_2$ with the generator of $C_2$ acting on $A_n$ as conjugation by $(1\,2)$. Any transposition serves as well as $(1\,2)$; this family is taken further in [[grp.products.sn-as-semidirect]].

<!-- unit: kind=example id=grp.products.eg-s4-over-klein check=attacked,script -->
**Example ($S_4$ and $A_4$ over the Klein group).** In $S_4$ let $y_j$, for $j = 1, 2, 3$, be the product of two disjoint transpositions that pairs $4$ with $j$:

$$y_1 = (1\,4)(2\,3), \qquad y_2 = (1\,3)(2\,4), \qquad y_3 = (1\,2)(3\,4),$$

and let $V = \lbrace e, y_1, y_2, y_3 \rbrace$, a normal subgroup isomorphic to $V_4$ ([[grp.zoo.s4]]). Let $P \cong S_3$ be the stabiliser of the point $4$. Each $y_j$ moves $4$, so $V \cap P = \lbrace e \rbrace$, and $|V| \cdot |P| = 4 \cdot 6 = 24$, so

$$S_4 = V \rtimes P .$$

*The action.* For $\sigma \in P$, the conjugate $\sigma y_j \sigma^{-1}$ is obtained by applying $\sigma$ to the entries of the cycles of $y_j$ ([[grp.permutations.conjugacy-is-cycle-type]]), so it pairs $\sigma(4) = 4$ with $\sigma(j)$:

$$\varphi_\sigma(y_j) = y_{\sigma(j)} .$$

So $P$ permutes the three involutions of $V$ exactly as it permutes the labels $1, 2, 3$. Only $e$ fixes all three labels, so $\varphi$ is injective; and $\operatorname{Aut}(V_4)$ has six elements ([[grp.homs.aut-of-v4]]), so $\varphi : P \to \operatorname{Aut}(V)$ is an isomorphism. By the recognition theorem $S_4 \cong V \rtimes_\varphi P$. Relabelling $P$ by $\beta = \varphi$ and keeping $\alpha$ the identity of $V$ ([[grp.products.semidirect-relabel-factors]]) turns the action into $\psi_{\varphi_\sigma} = \varphi_\sigma$: each automorphism of $V$ acts as itself. Thus $S_4 \cong V_4 \rtimes \operatorname{Aut}(V_4)$ with the natural action, the holomorph of $V_4$ ([[grp.products.holomorph]]).

*Inside $A_4$.* Since $V \le A_4 \le S_4$, the theorem on intermediate subgroups gives $A_4 = V \rtimes (A_4 \cap P)$, and $A_4 \cap P$ is the group of even permutations of $1, 2, 3$, namely $\langle c \rangle$ with $c = (1\,2\,3)$. By the rule above, $c$ cycles $y_1 \mapsto y_2 \mapsto y_3 \mapsto y_1$. So, relabelling $\langle c \rangle$ as $C_3$ by the same theorem, $A_4 \cong V_4 \rtimes C_3$ with the generator of $C_3$ cycling the three involutions.

<!-- unit: kind=example id=grp.products.eg-d4-two-ways check=attacked,script -->
**Example (one group, two non-isomorphic normal factors, one complement).** Let $D_4$ be the symmetry group of a square with corners $1, 2, 3, 4$ in order, $r = (1\,2\,3\,4)$ and $s = (2\,4)$, so that $s r s^{-1} = r^{-1}$ ([[grp.zoo.dn]]). Then

$$rs = (1\,2)(3\,4), \qquad r^2 = (1\,3)(2\,4), \qquad r^2 s = (1\,3), \qquad r^3 s = (1\,4)(2\,3).$$

- $R = \langle r \rangle \cong C_4$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]), and $s \notin R$. So $D_4 = R \rtimes \langle s \rangle$, with $s$ acting on $R$ by inversion. Relabelling by $\alpha(r^k) = k \in \mathbb{Z}/4$ and $\beta(s) = 1 \in \mathbb{Z}/2$ ([[grp.products.semidirect-relabel-factors]]) carries inversion to $x \mapsto -x$: $D_4 \cong C_4 \rtimes_{-1} C_2$.
- $V = \lbrace e, r^2, rs, r^3 s \rbrace = \lbrace e, (1\,3)(2\,4), (1\,2)(3\,4), (1\,4)(2\,3) \rbrace \cong V_4$ also has index $2$, so it is normal, and $s \notin V$. So $D_4 = V \rtimes \langle s \rangle$ as well. Here $s$ fixes $(1\,3)(2\,4)$ and swaps $(1\,2)(3\,4)$ with $(1\,4)(2\,3)$.

So the same group, with the same complement $\langle s \rangle$, is $C_4 \rtimes C_2$ and $V_4 \rtimes C_2$. A semidirect decomposition is a choice of a pair of subgroups, not a property of the group. Exercise 5 finds all eight decompositions of $D_4$.

<!-- unit: kind=example id=grp.products.eg-gl-by-diagonal check=attacked -->
**Example (general and special linear groups).** Let $F$ be a field and $n \ge 1$. $SL_n(F)$ is the kernel of the determinant, so it is normal in $GL_n(F)$ ([[grp.linear.sl-normal-in-gl]]). Let $D$ be the set of diagonal matrices $d_a = \operatorname{diag}(a, 1, \dots, 1)$ with $a \in F^\ast$; it is a subgroup isomorphic to $F^\ast$, since $d_a d_b = d_{ab}$. As $\det d_a = a$, $D \cap SL_n(F) = \lbrace I \rbrace$; and every $A \in GL_n(F)$ is $(A\, d_{\det A}^{-1})\, d_{\det A}$ with $\det(A\, d_{\det A}^{-1}) = 1$. So

$$GL_n(F) = SL_n(F) \rtimes D \cong SL_n(F) \rtimes F^\ast ,$$

the second by relabelling $D$ as $F^\ast$ through $d_a \mapsto a$ ([[grp.products.semidirect-relabel-factors]]).

The action of $d_a$ on $X \in SL_n(F)$ is $d_a X d_a^{-1}$: the first row of $X$ is multiplied by $a$ and then the first column by $a^{-1}$, so the corner entry is unchanged. Whether $SL_n(F)$ has some other complement that is normal is settled in Exercise 9.

<!-- unit: kind=example id=grp.products.eg-triangular-by-diagonal check=attacked -->
**Example (triangular matrices, by a retraction).** Let $B$ be the group of invertible upper triangular $n \times n$ matrices over a field $F$, $U$ the subgroup of those with every diagonal entry $1$, and $T$ the subgroup of invertible diagonal matrices ([[grp.linear.unitriangular-normal-in-triangular]]). The diagonal of a product of two upper triangular matrices is the product of their diagonals, so the map $r : B \to B$ that replaces every entry above the diagonal by $0$ is an endomorphism. It is idempotent, its image is $T$ and its kernel is $U$. By the retraction criterion, $B = U \rtimes T$. For $n = 2$, writing $u_b$ for the matrix with rows $(1, b)$ and $(0, 1)$,

$$\operatorname{diag}(a, d)\; u_b\; \operatorname{diag}(a, d)^{-1} = u_{a b d^{-1}} ,$$

so $T \cong F^\ast \times F^\ast$ acts on $U \cong (F, +)$ by multiplication by $a d^{-1}$.

<!-- unit: kind=example id=grp.products.eg-affine-maps check=attacked -->
**Example (affine maps of a line).** Let $F$ be a field and $\operatorname{Aff}(F)$ the group of maps $f_{a,b} : x \mapsto ax + b$ of $F$ with $a \ne 0$, under composition ([[grp.linear.affine-group]]). Since $f_{a,b} \circ f_{c,d}(x) = a(cx + d) + b = ac\,x + (ad + b)$, the map $f_{a,b} \mapsto f_{a,0}$ is an idempotent endomorphism. Its kernel is the group $N$ of translations $x \mapsto x + b$, isomorphic to $(F, +)$, and its image is the group $H$ of multiplications $x \mapsto ax$, isomorphic to $F^\ast$. By the retraction criterion ([[grp.products.semidirect-by-retraction]]), $\operatorname{Aff}(F) = N \rtimes H$, and $f_{a,0} \circ f_{1,b} \circ f_{a,0}^{-1}$ is $x \mapsto a(a^{-1}x + b) = x + ab$: the multiplications act on the translations by multiplication. Relabelling $N$ as $F$ by $f_{1,b} \mapsto b$ and $H$ as $F^\ast$ by $f_{a,0} \mapsto a$ ([[grp.products.semidirect-relabel-factors]]), $\operatorname{Aff}(F) \cong F \rtimes F^\ast$ with $F^\ast$ acting on $F$ by multiplication; this family is [[grp.products.affine-group]].

<!-- unit: kind=example id=grp.products.eg-orthogonal-by-a-reflection check=attacked -->
**Example (orthogonal groups).** For $n \ge 1$, $SO(n)$ is the kernel of $\det : O(n) \to \lbrace 1, -1 \rbrace$, so it is normal of index $2$. The reflection $\rho = \operatorname{diag}(-1, 1, \dots, 1)$ has order $2$ and determinant $-1$, so $\langle \rho \rangle \cap SO(n) = \lbrace I \rbrace$; and every $A$ of determinant $-1$ is $(A\rho)\rho$ with $A\rho \in SO(n)$. So $O(n) = SO(n) \rtimes \langle \rho \rangle$.

*Is it direct?* For $n \ge 2$ the complement $\langle \rho \rangle$ is not normal: conjugating $\rho$ by the quarter turn in the plane of the first two coordinates gives $\operatorname{diag}(1, -1, 1, \dots, 1) \ne \rho$. But $SO(n)$ may have another complement that is normal. A normal subgroup of order $2$ is central, because conjugation must fix its one element other than the identity, and the centre of $O(n)$ is $\lbrace I, -I \rbrace$ ([[grp.linear.odd-orthogonal-groups-split]]). Since $\det(-I) = (-1)^n$, the subgroup $\lbrace I, -I \rbrace$ meets $SO(n)$ only in the identity exactly when $n$ is odd. So $SO(n)$ has a normal complement, and $O(n) = SO(n) \times \lbrace I, -I \rbrace$ internally, exactly when $n$ is odd.

<!-- unit: kind=example id=grp.products.eg-no-decomposition check=attacked,script -->
**Non-examples ($C_4$, $C_9$, $Q_8$).** A group whose non-trivial subgroups all meet each other in more than $e$ has no decomposition $N \rtimes H$ with $N$ and $H$ both different from $\lbrace e \rbrace$.

- The subgroups of $C_4 = \lbrace 0, 1, 2, 3 \rbrace$ are $\lbrace 0 \rbrace$, $\lbrace 0, 2 \rbrace$ and $C_4$; those of $C_9$ are $\lbrace 0 \rbrace$, $\lbrace 0, 3, 6 \rbrace$ and $C_9$. In each, the non-trivial subgroups form a chain.
- $Q_8$ has six subgroups: $\lbrace 1 \rbrace$, $\lbrace \pm 1 \rbrace$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ and $Q_8$ ([[grp.zoo.q8-subgroup-lattice]]). Every one other than $\lbrace 1 \rbrace$ contains $-1$.

So none of these groups is a semidirect product of two non-trivial subgroups, although each has proper non-trivial normal subgroups. Exercise 20 gives a group that is a semidirect product over one of its normal subgroups (its quaternion subgroup) but has another normal subgroup, its centre, with no complement.

<!-- unit: kind=false-statement id=grp.products.false-quotient-lifts-to-subgroup check=attacked,script -->
**False: "every normal subgroup has a complement", that is, "if $N \trianglelefteq G$ then $G$ has a subgroup $H \cong G/N$ with $G = N \rtimes H$."**

*Why it is tempting.* The quotient $G/N$ is built from $G$, and a complement, when there is one, is a copy of $G/N$ inside $G$ ([[grp.products.semidirect-unique-factorisation]]). One can always choose one element from each coset of $N$.

*Witness.* $G = C_4 = \lbrace 0, 1, 2, 3 \rbrace$ and $N = \lbrace 0, 2 \rbrace$. Then $G/N$ has order $2$, but the only subgroup of $C_4$ of order $2$ is $N$ itself, which cannot be a complement of $N$. No smaller witness exists: a group with a normal subgroup other than $\lbrace e \rbrace$ and $G$ has order at least $4$, since a group of prime order has no other subgroups.

*Where the argument fails.* A choice of one element in each coset, such as $\lbrace 0, 1 \rbrace$, need not be closed under multiplication: $1 + 1 = 2 \notin \lbrace 0, 1 \rbrace$. A complement is a transversal that happens to be a subgroup, and the hypothesis $N \trianglelefteq G$ does not supply one. Exercise 7 tests four natural extra hypotheses.

<!-- unit: kind=false-statement id=grp.products.false-trivial-intersection-not-needed check=attacked,script -->
**False: "if $N \trianglelefteq G$, $H \le G$ and $NH = G$, then $G \cong N \rtimes_\varphi H$ for the conjugation action" (the hypothesis $N \cap H = \lbrace e \rbrace$ dropped).**

*Why it is tempting.* Proof A of the recognition theorem shows that $\mu(n, h) = nh$ is a surjective homomorphism without using $N \cap H = \lbrace e \rbrace$, and normality is what makes the action exist.

*Witness.* In $Q_8$ let $N = \langle i \rangle$, which has index $2$ and so is normal, and $H = \langle j \rangle$. By the product formula $|NH| = 4 \cdot 4 / |N \cap H| = 16/2 = 8$, so $NH = Q_8$. But $N \rtimes_\varphi H$ has $16$ elements, so it is not isomorphic to $Q_8$.

*Where the argument fails.* At injectivity of $\mu$: $\mu(i^2, 1) = -1 = \mu(1, j^2)$. What survives is that $\mu$ is a surjective homomorphism whose kernel is the set of pairs $(x^{-1}, x)$ with $x \in N \cap H$; so $G$ is a quotient of $N \rtimes_\varphi H$ by a copy of $N \cap H$, here of order $2$.

<!-- unit: kind=false-statement id=grp.products.false-nonsimple-groups-split check=attacked -->
**False: "a group with a normal subgroup other than $\lbrace e \rbrace$ and itself is a semidirect product of two subgroups other than $\lbrace e \rbrace$."**

*Why it is tempting.* A normal subgroup is half of a semidirect decomposition, and in the first examples ($S_n$, $D_n$, $A_4$) the other half is easy to find.

*Witness.* $C_4$, with normal subgroup $\lbrace 0, 2 \rbrace$; it is a smallest witness, because a group with a normal subgroup other than $\lbrace e \rbrace$ and itself has order at least $4$. More generally, the subgroups of a cyclic group of order $p^k$, $p$ prime, form a chain (there is one of each order $p^i$, and each contains the smaller ones), so for $k \ge 2$ any two non-trivial subgroups share the subgroup of order $p$. Among non-abelian groups, $Q_8$ is a smallest witness: every non-trivial subgroup contains $-1$; and the only non-abelian group of order less than $8$ is $S_3$ ([[grp.zoo.smallest-nonabelian-group]]), which is $A_3 \rtimes \langle (1\,2) \rangle$.

*Where the argument fails.* Normality of $N$ is one of three conditions. The other two ask for a subgroup that fills out $G$ together with $N$ and meets $N$ only in the identity, and nothing about $N$ alone guarantees one.

<!-- unit: kind=false-statement id=grp.products.false-subgroups-of-semidirect-split check=attacked,script -->
**False: "if $G = N \rtimes H$, every subgroup $K$ of $G$ is $(K \cap N) \rtimes (K \cap H)$."**

*Why it is tempting.* It holds for every $K$ containing $N$ (the theorem on intermediate subgroups), and for $K$ containing $H$ (Exercise 15).

*Witness.* $S_3 = A_3 \rtimes \langle (1\,2) \rangle$ and $K = \langle (1\,3) \rangle$. Then $K \cap A_3 = \lbrace e \rbrace$ and $K \cap \langle (1\,2) \rangle = \lbrace e \rbrace$, so $(K \cap N)(K \cap H) = \lbrace e \rbrace \ne K$.

*Where the argument fails.* Dedekind's law needs one factor of $G = NH$ to lie inside $K$. A subgroup in general position, like $\langle (1\,3) \rangle$, contains neither; its elements are products $nh$ whose factors $n$ and $h$ lie outside $K$: $(1\,3) = (1\,2\,3)(1\,2)$.

<!-- unit: kind=false-statement id=grp.products.false-exact-factorisation-is-semidirect check=attacked,script -->
**False: "if $H, K \le G$ with $HK = G$ and $H \cap K = \lbrace e \rbrace$, then $G$ is a semidirect product of one of them by the other" (the normality hypothesis dropped).**

*Why it is tempting.* Every element is then $hk$ in exactly one way, as in a semidirect product, and the sizes match.

*Witness.* In $S_4$ let $C = \langle (1\,2\,3\,4) \rangle$ and let $P$ be the stabiliser of $4$. The powers of $(1\,2\,3\,4)$ other than $e$ send $4$ to $1$, $2$ and $3$, so $C \cap P = \lbrace e \rbrace$, and $|C| \cdot |P| = 24$, so $CP = S_4$. Neither is normal: $(1\,2)(1\,2\,3\,4)(1\,2) = (2\,1\,3\,4) \notin C$, and the conjugates of $P$ are the other point stabilisers. Worse, $S_4$ is not isomorphic to any $C_4 \rtimes S_3$ or $S_3 \rtimes C_4$: by part 3 of the recognition theorem such an isomorphism would give a normal subgroup isomorphic to $C_4$, or one of order $6$, while the normal subgroups of $S_4$ are $\lbrace e \rbrace$, $V_4$, $A_4$ and $S_4$ ([[grp.zoo.s4]]).

*Where the argument fails.* To rewrite $(hk)(h'k')$ as $h''k''$ one must move $k$ past $h'$, and $k h' k^{-1}$ need not lie in $H$. Without normality there is no action, and the factorisation records only a bijection of sets $H \times K \to G$.

## Exercises

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $A_4$ let $V = \lbrace e, y_1, y_2, y_3 \rbrace$ with $y_1 = (1\,4)(2\,3)$, $y_2 = (1\,3)(2\,4)$, $y_3 = (1\,2)(3\,4)$, and let $c = (1\,2\,3)$, so that $A_4 = V \rtimes \langle c \rangle$ and $c y_1 c^{-1} = y_2$, $c y_2 c^{-1} = y_3$, $c y_3 c^{-1} = y_1$.

(a) Write $(1\,2\,4)$ and $(1\,3\,4)$ in the form $v c^k$ with $v \in V$ and $k \in \lbrace 0, 1, 2 \rbrace$.
(b) Using only (a), the action of $c$ on $V$ and the multiplication of $V$, find $(1\,2\,4)(1\,3\,4)$ in the form $v c^k$. Check the answer by multiplying the permutations.

<details>
<summary>Solution</summary>

**Answer.** (a) $(1\,2\,4) = y_1 c^2$ and $(1\,3\,4) = y_1 c$. (b) $(1\,2\,4)(1\,3\,4) = y_2 = (1\,3)(2\,4)$, with $k = 0$.

(a) For $g \in A_4$ the exponent $k$ is the one for which $g c^{-k} \in V$, by unique factorisation. For $g = (1\,2\,4)$ try $k = 2$: $g c^{-2} = g c = (1\,2\,4)(1\,2\,3)$ sends $1 \mapsto 2 \mapsto 4$, $4 \mapsto 4 \mapsto 1$, $2 \mapsto 3 \mapsto 3$, $3 \mapsto 1 \mapsto 2$, so it is $(1\,4)(2\,3) = y_1$. So $(1\,2\,4) = y_1 c^2$. For $g = (1\,3\,4)$ try $k = 1$: $g c^{-1} = (1\,3\,4)(1\,3\,2)$ sends $1 \mapsto 3 \mapsto 4$, $4 \mapsto 4 \mapsto 1$, $2 \mapsto 1 \mapsto 3$, $3 \mapsto 2 \mapsto 2$, so it is $(1\,4)(2\,3) = y_1$. So $(1\,3\,4) = y_1 c$.

(b) Moving $c^2$ past $y_1$ costs a conjugation:

$$(y_1 c^2)(y_1 c) = y_1\, (c^2 y_1 c^{-2})\, c^3 = y_1\, y_3 = y_2 ,$$

since $c^2$ sends $y_1 \mapsto y_2 \mapsto y_3$, $c^3 = e$, and the product of two different involutions of $V$ is the third. Check: $(1\,2\,4)(1\,3\,4)$ sends $1 \mapsto 3 \mapsto 3$, $3 \mapsto 4 \mapsto 1$, $2 \mapsto 2 \mapsto 4$, $4 \mapsto 1 \mapsto 2$, which is $(1\,3)(2\,4) = y_2$.

**Techniques.** [[tech.rewrite-to-a-normal-form]]: both elements are pushed into the shape $v c^k$ and multiplied by the rule for that shape.

**Where else.** The same normal form $r^i s^j$ organises the dihedral groups ([[grp.zoo.dn-normal-form]]) and $C_n \rtimes_t C_m$ in general ([[grp.products.metacyclic-construction]]).

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.02 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 2.** Here is the proof that the multiplication map is a homomorphism, with one step missing. Let $N \trianglelefteq G$, $H \le G$, and $\varphi_h(m) = hmh^{-1}$.

1. Let $n, m \in N$ and $h, k \in H$. In $N \rtimes_\varphi H$, $(n, h)(m, k) = (n\, \varphi_h(m),\ hk)$.
2. So $\mu\bigl((n, h)(m, k)\bigr) = n\, \varphi_h(m)\, hk = n\, (h m h^{-1})\, h k$.
3. (missing)
4. Hence $\mu\bigl((n, h)(m, k)\bigr) = \mu(n, h)\, \mu(m, k)$.

Supply step 3. Then say at which step, if any, the hypothesis $N \trianglelefteq G$ is used, and what for.

<details>
<summary>Solution</summary>

**Step 3.** By associativity, $n\,(h m h^{-1})\,h k = n h m\,(h^{-1} h)\,k = n h m k = (nh)(mk)$, and $(nh)(mk) = \mu(n, h)\,\mu(m, k)$.

**Normality.** None of steps 2 to 4 uses it: the identity $(h m h^{-1}) h = hm$ holds in any group. Normality is used before step 1, to make sense of it: $\varphi_h$ must map $N$ to $N$ for $\varphi_h(m)$ to be a first coordinate of $N \rtimes_\varphi H$, and $\varphi_h(m) = hmh^{-1}$ lies in $N$ because $N$ is normal.

**Techniques.** None from the registry. The step is an application of associativity and $h^{-1} h = e$.

**Where else.** The same cancellation is the computation in Proof A of [[grp.products.internal-semidirect-product]] and in the proof of [[grp.products.semidirect-universal-property]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.03 form=prove marking=judged level=1 check=attacked -->
**Exercise 3.** Let $G = N \rtimes H$ with conjugation action $\varphi$. Prove that the following are equivalent: (i) $H \trianglelefteq G$; (ii) $hn = nh$ for all $h \in H$, $n \in N$; (iii) $\varphi_h$ is the identity of $N$ for every $h \in H$; (iv) $G$ is the internal direct product of $N$ and $H$.

<details>
<summary>Solution</summary>

*(i) implies (ii).* Let $h \in H$, $n \in N$ and $x = h n h^{-1} n^{-1}$. Bracketing as $(h n h^{-1}) n^{-1}$ shows $x \in N$, since $N$ is normal. Bracketing as $h (n h^{-1} n^{-1})$ shows $x \in H$, since $H$ is normal. So $x \in N \cap H = \lbrace e \rbrace$ and $hn = nh$.

*(ii) and (iii) are the same statement,* since $\varphi_h(n) = n$ means $hnh^{-1} = n$, that is $hn = nh$.

*(ii) implies (i).* Every element of $G$ is $nh$ with $n \in N$, $h \in H$. For $x \in H$, $(nh)\, x\, (nh)^{-1} = n\, (h x h^{-1})\, n^{-1} = h x h^{-1} \in H$, because $hxh^{-1} \in H$ commutes with $n$ by (ii).

*(i) and (iv) are the same statement,* since the internal direct product asks for both subgroups normal, product $G$ and trivial intersection ([[grp.products.direct-factor]]), and the last two hold already.

Through the isomorphism $\mu$ of [[grp.products.internal-semidirect-product]] this is the theorem [[grp.products.semidirect-direct-iff-trivial-action]] for external products.

**Techniques.** [[tech.trap-a-commutator-in-two-normal-subgroups]], in (i) implies (ii).

**Where else.** The same commutator argument proves [[grp.products.normal-trivial-intersection-commute]] and is used in [[grp.products.coprime-normal-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.04 form=prove marking=judged level=1 check=attacked -->
**Exercise 4.** Let $p < q$ be primes and $G$ a group of order $pq$ with a normal subgroup $N$ of order $q$. You may use that $G$ has an element $x$ of order $p$. Show that $G = N \rtimes \langle x \rangle$, so that $G \cong C_q \rtimes_\psi C_p$ for some homomorphism $\psi : C_p \to \operatorname{Aut}(C_q)$. Show further that if $p$ does not divide $q - 1$, then $G$ is cyclic.

<details>
<summary>Solution</summary>

$\langle x \rangle$ has order $p$, and the orders $q$ and $p$ are coprime with product $|G|$, so the finite criterion [[grp.products.semidirect-finite-criterion]] gives $G = N \rtimes \langle x \rangle$. By [[grp.products.internal-semidirect-product]], $G \cong N \rtimes_\varphi \langle x \rangle$ for the conjugation action $\varphi$. Groups of prime order are cyclic, so there are isomorphisms $\alpha : N \to C_q$ and $\beta : \langle x \rangle \to C_p$, and relabelling along them ([[grp.products.semidirect-relabel-factors]]) gives $G \cong C_q \rtimes_\psi C_p$ with $\psi_{\beta(h)} = \alpha\, \varphi_h\, \alpha^{-1}$.

The image of $\varphi$ is a subgroup of $\operatorname{Aut}(N) \cong \operatorname{Aut}(C_q)$, which has order $q - 1$ ([[grp.homs.aut-of-cyclic]]). It is also a quotient of $C_p$, so its order is $1$ or $p$. If $p$ does not divide $q - 1$, Lagrange's theorem leaves only $1$: the action is trivial. Then $x$ commutes with $N$, so by Exercise 3 $G$ is the internal direct product of $N$ and $\langle x \rangle$, and $G \cong C_q \times C_p \cong C_{pq}$ because $p$ and $q$ are coprime ([[grp.products.crt]]).

**Techniques.** [[tech.recognise-a-product-from-inside]].

**Where else.** The classification of groups of order $pq$ ([[grp.sylow.order-pq]]) supplies $N$ by Sylow's theorems and the element $x$ by Cauchy's theorem; the non-abelian case is built in [[grp.products.nonabelian-group-of-order-pq]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** For each of the groups $S_3$, $D_4$, $Q_8$, $A_4$ and $S_4$: list the normal subgroups $N$, other than $\lbrace e \rbrace$ and the whole group, that have a complement; give the number of complements of each; and give the total number of pairs $(N, H)$ with $G = N \rtimes H$ and neither $N$ nor $H$ equal to $\lbrace e \rbrace$. In $D_4$ use $r = (1\,2\,3\,4)$ and $s = (2\,4)$.

<details>
<summary>Solution</summary>

**Answer.**

- $S_3$: $A_3$, with $3$ complements. Total $3$.
- $D_4$: $\langle r \rangle$ with $4$ complements; $\lbrace e, r^2, rs, r^3 s \rbrace$ with $2$; $\lbrace e, r^2, s, r^2 s \rbrace$ with $2$. Total $8$.
- $Q_8$: none. Total $0$.
- $A_4$: $V_4$, with $4$ complements. Total $4$.
- $S_4$: $V_4$ with $4$ complements; $A_4$ with $6$. Total $10$.

By the finite criterion, a complement of $N$ is a subgroup of order $|G|/|N|$ meeting $N$ only in $e$.

*$S_3$.* The proper non-trivial normal subgroup is $A_3$. Its complements are the subgroups of order $2$, all outside $A_3$: those generated by $(1\,2)$, $(1\,3)$, $(2\,3)$.

*$D_4$.* The normal subgroups other than $\lbrace e \rbrace$ and $D_4$ are the centre $\langle r^2 \rangle$ and the three subgroups of order $4$ (each of index $2$, so normal by [[grp.cosets.index-two-normal]]). The four subgroups generated by reflections are not normal, since $r s r^{-1} = r^2 s$ and $r (rs) r^{-1} = r^3 s$ (computed in Exercise 6(b)). Every subgroup of order $4$ contains $r^2$: it is $\langle r \rangle$ or one of the two Klein subgroups listed. So $\langle r^2 \rangle$ has no complement. A complement of a subgroup of order $4$ is a subgroup of order $2$ outside it. The elements of order $2$ are $r^2, s, rs, r^2 s, r^3 s$. Outside $\langle r \rangle$: the four reflections. Outside $\lbrace e, r^2, rs, r^3 s \rbrace$: $s$ and $r^2 s$. Outside $\lbrace e, r^2, s, r^2 s \rbrace$: $rs$ and $r^3 s$.

*$Q_8$.* No decomposition, as in [[grp.products.eg-no-decomposition]].

*$A_4$.* Its normal subgroups are $\lbrace e \rbrace$, $V_4$ and $A_4$ ([[grp.zoo.a4-normal-subgroups]]). The complements of $V_4$ are the subgroups of order $3$, each of which meets $V_4$ only in the identity by Lagrange's theorem; the eight $3$-cycles lie two in each, so there are $4$.

*$S_4$.* Its normal subgroups are $\lbrace e \rbrace$, $V_4$, $A_4$, $S_4$ ([[grp.zoo.s4]]). The complements of $V_4$ are subgroups of order $6$; these are the four point stabilisers ([[grp.zoo.s4-subgroups-of-order-6]]), and each meets $V_4$ only in the identity because every element of $V_4$ other than $e$ moves every point. The complements of $A_4$ are the subgroups of order $2$ generated by an odd permutation of order $2$; the odd permutations of order $2$ in $S_4$ are the six transpositions.

**Techniques.** [[tech.recognise-a-product-from-inside]]; and [[tech.rule-out-a-complement-by-element-orders]] for the centre of $D_4$ and for $Q_8$.

**Where else.** The idempotent endomorphisms of these groups are counted from the same list in Exercise 17. The order-12 groups are sorted in Exercise 19.

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.06 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 6.** (a) Let $N \trianglelefteq G$. Show that any two complements of $N$ are isomorphic, and that if $H$ is a complement then so is $gHg^{-1}$ for every $g \in G$.
(b) Sort the complements of $A_3$ in $S_3$, and the complements of $\langle r \rangle$ in $D_4$, into conjugacy classes.
(c) In $V_4 = \lbrace e, a, b, ab \rbrace$, find the complements of $\langle a \rangle$ and decide whether they are conjugate.

<details>
<summary>Solution</summary>

**Answer.** (b) $S_3$: one class of $3$. $D_4$: two classes, $\lbrace \langle s \rangle, \langle r^2 s \rangle \rbrace$ and $\lbrace \langle rs \rangle, \langle r^3 s \rangle \rbrace$. (c) $\langle b \rangle$ and $\langle ab \rangle$; not conjugate.

(a) Each complement is isomorphic to $G/N$ by [[grp.products.semidirect-unique-factorisation]], part 3, so any two are isomorphic. Let $H$ be a complement and $g \in G$. Conjugation by $g$ is an automorphism of $G$ that maps $N$ onto $gNg^{-1} = N$. It carries $NH$ onto $N \cdot gHg^{-1}$ and $N \cap H$ onto $N \cap gHg^{-1}$, because a bijective homomorphism respects products of subsets and intersections. So $N \cdot gHg^{-1} = G$ and $N \cap gHg^{-1} = \lbrace e \rbrace$.

(b) In $S_3$ the three transpositions are conjugate, so their three subgroups form one class. In $D_4$, $r s r^{-1} = r^2 s$ and $r (rs) r^{-1} = r^3 s$, using $s r^{-1} = r s$; and the conjugacy class of $s$ is $\lbrace s, r^2 s \rbrace$, that of $rs$ is $\lbrace rs, r^3 s \rbrace$ ([[grp.zoo.dn]]). So no conjugate of $\langle s \rangle$ is $\langle rs \rangle$.

(c) The complements are the subgroups of order $2$ other than $\langle a \rangle$: $\langle b \rangle$ and $\langle ab \rangle$. Conjugation in an abelian group is trivial, so each is its own only conjugate. So complements are always isomorphic, but need not be conjugate, even in an abelian group.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]], in (a): conjugation by $g$ carries the three defining conditions of a complement to themselves.

**Where else.** Conjugacy of complements is the subject of [[grp.products.complements-are-isomorphic]], and in the coprime case of [[grp.solvable.schur-zassenhaus]]; Exercise 21 proves it when $N$ is abelian of order coprime to its index. Part (c) shows that the coprimality cannot simply be dropped there.

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.07 form=true-false marking=rule level=2 check=attacked -->
**Exercise 7.** True or false? Give a proof or a witness for each. Throughout, $N \trianglelefteq G$.

(a) If $G/N$ is cyclic, then $N$ has a complement in $G$.
(b) If $N$ has prime index in $G$, then $N$ has a complement in $G$.
(c) If $G/N$ is infinite cyclic, then $N$ has a complement in $G$.
(d) If $G$ is finite and $|N|$ is coprime to $[G : N]$, then $N$ has a complement in $G$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True. (d) True, by a theorem proved in a later lesson.

(a) $G = C_4$ and $N = \lbrace 0, 2 \rbrace$: the quotient is cyclic of order $2$, and the only subgroup of order $2$ is $N$ itself ([[grp.products.false-quotient-lifts-to-subgroup]]). An infinite witness: $G = \mathbb{Z}$ and $N = 2\mathbb{Z}$; a complement would be a subgroup of order $2$, and $\mathbb{Z}$ has no element of finite order other than $0$.

(b) $G = Q_8$ and $N = \langle i \rangle$, of index $2$. A complement would be a subgroup of order $2$ not contained in $N$. The only element of order $2$ in $Q_8$ is $-1$, which lies in $N$; the four elements outside $N$, $\pm j$ and $\pm k$, have order $4$.

(c) Let $gN$ generate $G/N$ and $H = \langle g \rangle$. If $g^k \in N$ then $(gN)^k = N$, so $k = 0$ because $gN$ has infinite order; so $H \cap N = \lbrace e \rbrace$. For $x \in G$, $xN = (gN)^k = g^k N$ for some $k$, so $x \in g^k N \subseteq HN$. So $H$ is a complement.

(d) This is the existence half of the Schur–Zassenhaus theorem ([[grp.solvable.schur-zassenhaus]]), which is proved in a later lesson with the Sylow theorems and is not assumed here; that proof itself uses the recognition theorem of this lesson. The finite criterion reduces it to finding a subgroup: since $|N|$ and $[G:N]$ are coprime, any subgroup $H$ of order $[G:N]$ meets $N$ only in the identity by Lagrange's theorem, and $|N| \cdot |H| = |G|$, so $H$ is a complement. So $N$ has a complement exactly when $G$ has a subgroup of order $[G:N]$, and the content of the theorem is that such a subgroup always exists. One case is within reach here: if $[G:N] = \ell^b$ is a power of a prime $\ell$, then $\ell$ does not divide $|N|$, so $\ell^b$ is the largest power of $\ell$ dividing $|G|$, and a Sylow $\ell$-subgroup ([[grp.sylow.existence]]) has order $[G:N]$. This includes every group of order $pq$ with $p, q$ distinct primes, in both orders of the factors; Exercise 4 is the case $|N| = q > p$.

**Techniques.** [[tech.rule-out-a-complement-by-element-orders]], in (a) and (b).

**Where else.** Statements (a) and (b) are [[grp.products.false-cyclic-quotient-splits]]; (c) is [[grp.products.infinite-cyclic-quotient-splits]]; Exercise 20 rules out a complement by the same count of involutions as (b).

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** For $m \ge 2$ let $D_m$ be the dihedral group of order $2m$, generated by a rotation $\rho$ of order $m$ and a reflection $\sigma$ with $\sigma \rho \sigma^{-1} = \rho^{-1}$.

(a) Show that $D_m = \langle \rho \rangle \rtimes \langle \sigma \rangle$ and identify the action.
(b) Let $n \ge 2$ and work in $D_{2n}$, with $\rho$ of order $2n$. Show that $E = \langle \rho^2, \sigma \rangle$ is a normal subgroup isomorphic to $D_n$ and that $D_{2n} = E \rtimes \langle \rho \sigma \rangle$.
(c) Show that $E$ has a normal complement in $D_{2n}$ if and only if $n$ is odd.

<details>
<summary>Solution</summary>

(a) $\langle \rho \rangle$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]); $\sigma$ has order $2$ and is not a rotation, so $\langle \sigma \rangle \cap \langle \rho \rangle = \lbrace e \rbrace$; and $m \cdot 2 = |D_m|$. The finite criterion gives $D_m = \langle \rho \rangle \rtimes \langle \sigma \rangle$. The action is $\varphi_\sigma(\rho^k) = \sigma \rho^k \sigma^{-1} = \rho^{-k}$: inversion. Relabelling by $\rho^k \mapsto k \in \mathbb{Z}/m$ and $\sigma \mapsto 1 \in \mathbb{Z}/2$ ([[grp.products.semidirect-relabel-factors]]) carries inversion to $x \mapsto -x$, so $D_m \cong C_m \rtimes_{-1} C_2$.

(b) The element $\rho^2$ has order $n$ and $\sigma \rho^2 \sigma^{-1} = \rho^{-2}$, so the elements $\rho^{2i}$ and $\rho^{2i}\sigma$ ($0 \le i < n$) form a subgroup $E$ of order $2n$, and $E \cong D_n$, since it is generated by an element of order $n$ and an element of order $2$ outside $\langle \rho^2 \rangle$ that inverts it ([[grp.zoo.dn]]). It has index $2$, so it is normal. The element $\rho\sigma$ has order $2$, since $(\rho\sigma)^2 = \rho\, (\sigma \rho \sigma^{-1}) = \rho \rho^{-1} = e$, and it is not in $E$. It is not a rotation, since $\rho\sigma = \rho^{l}$ would make $\sigma = \rho^{l-1}$ a rotation, which it is not; and $\rho\sigma = \rho^{2i}\sigma$ would give $\rho = \rho^{2i}$, so $2n$ would divide the odd number $2i - 1$. So $E \cap \langle \rho\sigma \rangle = \lbrace e \rbrace$ and $|E| \cdot 2 = 4n$; the finite criterion gives $D_{2n} = E \rtimes \langle \rho\sigma \rangle$.

(c) A normal complement $K$ of $E$ has order $2$, say $K = \lbrace e, z \rbrace$. For every $g$, $gzg^{-1} \in K$ and $gzg^{-1} \ne e$, so $gzg^{-1} = z$: $z$ is central. The centre of $D_{2n}$, for $2n \ge 4$ even, is $\lbrace e, \rho^n \rbrace$ ([[grp.zoo.dn-centre]]), so $z = \rho^n$. Now $\rho^n \in E$ exactly when $n$ is even, as the rotations in $E$ are the even powers of $\rho$. So for $n$ even there is no normal complement. For $n$ odd, $K = \langle \rho^n \rangle$ is central, so normal, it meets $E$ only in the identity, and $|E| \cdot |K| = 4n$; by the finite criterion and Exercise 3, $D_{2n}$ is the internal direct product of $E$ and $K$.

For $n$ even, $D_{2n}$ is not even isomorphic to $D_n \times C_2$: its centre has order $2$, while the centre of $D_n \times C_2$ is $Z(D_n) \times C_2$ ([[grp.products.centre-of-product]]), of order $4$ for even $n \ge 4$; and for $n = 2$, $D_2 \times C_2$ is abelian while $D_4$ is not.

**Techniques.** [[tech.recognise-a-product-from-inside]] in (a) and (b).

**Where else.** [[grp.products.dihedral-as-semidirect]] and [[grp.products.false-d2n-is-dn-times-c2]]; the same search for a normal complement among central elements decides the orthogonal groups in [[grp.products.eg-orthogonal-by-a-reflection]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.09 form=prove marking=judged level=3 check=attacked -->
**Exercise 9.** Let $F$ be a field and $n \ge 2$.

(a) Recall that $GL_n(F) = SL_n(F) \rtimes D$ with $D = \lbrace \operatorname{diag}(a, 1, \dots, 1) : a \in F^\ast \rbrace$. Show that $D$ is not normal when $F$ has more than two elements.
(b) Prove that $SL_n(F)$ has a normal complement in $GL_n(F)$ if and only if the map $a \mapsto a^n$ is a bijection from $F^\ast$ to itself, and that the complement is then the group of non-zero scalar matrices.
(c) Decide the question of (b) for $GL_2(\mathbb{F}_3)$, $GL_3(\mathbb{F}_3)$, $GL_3(\mathbb{R})$, $GL_2(\mathbb{C})$, and for $GL_n(\mathbb{F}_q)$ in general.

<details>
<summary>Solution</summary>

**Answer.** (c) No, yes, yes, no; for $\mathbb{F}_q$, exactly when $\gcd(n, q - 1) = 1$.

(a) Let $a \ne 1$ in $F^\ast$, $d = \operatorname{diag}(a, 1, \dots, 1)$, and let $x$ be the elementary matrix with $1$ in position $(1, 2)$ and otherwise the identity. Then $x d x^{-1}$ has $(1, 2)$ entry $1 - a \ne 0$, so it is not diagonal and not in $D$.

(b) *Suppose $K$ is a normal complement.* $K$ and $SL_n(F)$ are normal and meet only in $I$, so they commute elementwise ([[grp.products.normal-trivial-intersection-commute]]). Every elementary matrix lies in $SL_n(F)$, so every element of $K$ commutes with every elementary matrix and is therefore scalar ([[grp.linear.centraliser-of-elementary-matrices]]). Write $K = \lbrace aI : a \in A \rbrace$ for a subgroup $A$ of $F^\ast$. By [[grp.products.semidirect-unique-factorisation]] the map $K \to GL_n(F)/SL_n(F)$ is an isomorphism, and the determinant identifies the quotient with $F^\ast$ ([[grp.linear.sl-normal-in-gl]]). Since $\det(aI) = a^n$, the map $a \mapsto a^n$ is a bijection $A \to F^\ast$. So every element of $F^\ast$ is an $n$-th power. If $b \in F^\ast$ has $b^n = 1$, write $b = a^n$ with $a \in A$; then $a^n \in A$ and $(a^n)^n = b^n = 1 = 1^n$, so by injectivity on $A$, $a^n = 1$, that is $b = 1$. So $a \mapsto a^n$ is injective on $F^\ast$ as well, and with the surjectivity it is a bijection of $F^\ast$. Finally $A = F^\ast$: for $b \in F^\ast$ there is $a \in A$ with $a^n = b^n$, because $a \mapsto a^n$ maps $A$ onto $F^\ast$, and injectivity on $F^\ast$ gives $b = a \in A$. So $K = \lbrace aI : a \in F^\ast \rbrace$ is the group of non-zero scalar matrices.

*Conversely,* suppose $a \mapsto a^n$ is a bijection of $F^\ast$, and let $Z$ be the group of non-zero scalar matrices. $Z$ is central, so normal. $aI \in SL_n(F)$ means $a^n = 1$, so $a = 1$: $Z \cap SL_n(F) = \lbrace I \rbrace$. For $A \in GL_n(F)$ choose $c$ with $c^n = \det A$; then $A = (c^{-1}A)(cI)$ with $\det(c^{-1}A) = 1$. So $Z$ is a normal complement, and $GL_n(F)$ is the internal direct product of $SL_n(F)$ and $Z$.

(c) Over $\mathbb{F}_3$, $\mathbb{R}$ and $\mathbb{C}$, $(-1)^2 = 1^2$, so squaring is not injective, and $GL_2(\mathbb{F}_3)$ and $GL_2(\mathbb{C})$ have no normal complement of $SL_2$. On $\mathbb{F}_3^\ast = \lbrace 1, 2 \rbrace$, $a^3 = a$, a bijection; on $\mathbb{R}^\ast$, $a \mapsto a^3$ is strictly increasing and takes every non-zero real value. So $GL_3(\mathbb{F}_3)$ and $GL_3(\mathbb{R})$ are the internal direct products of $SL_3$ with the scalars. For $\mathbb{F}_q$, the group $\mathbb{F}_q^\ast$ is finite of order $q - 1$, so $a \mapsto a^n$ is a bijection exactly when it is injective, exactly when no $b \ne 1$ has $b^n = 1$. If a prime $p$ divides $\gcd(n, q - 1)$, Cauchy's theorem ([[grp.actions.cauchy]]) gives $b$ of order $p$, and $b^n = 1$. If $b \ne 1$ has $b^n = 1$, its order is greater than $1$ and divides both $n$ and $q - 1$. So the condition is $\gcd(n, q - 1) = 1$.

**Techniques.** [[tech.trap-a-commutator-in-two-normal-subgroups]], through the lemma that normal subgroups meeting only in the identity commute; [[tech.identify-a-quotient-by-a-surjection]], in reading $GL_n/SL_n$ through the determinant.

**Where else.** [[grp.linear.false-gl-is-sl-times-scalars]]; the orthogonal case [[grp.products.eg-orthogonal-by-a-reflection]], where a normal complement of order $2$ must also be central; Exercise 8(c).

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.10 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 10.** Let $B$ be the group of invertible upper triangular $2 \times 2$ matrices over $\mathbb{F}_5$, $U$ its subgroup of matrices $u_b$ with rows $(1, b)$, $(0, 1)$, and $T$ its subgroup of diagonal matrices.

(a) Find $|B|$, and show $B = U \rtimes T$ with $U \cong C_5$ and $T \cong C_4 \times C_4$.
(b) Find $\operatorname{diag}(a, d)\, u_b\, \operatorname{diag}(a, d)^{-1}$.
(c) Find the kernel of the conjugation action of $T$ on $U$.
(d) How many complements has $U$ in $B$? Is any of them normal?

<details>
<summary>Solution</summary>

**Answer.** (a) $|B| = 80$. (b) $u_{abd^{-1}}$. (c) The four scalar matrices. (d) Five, none normal.

(a) A matrix in $B$ has rows $(a, b)$ and $(0, d)$ with $a, d \ne 0$: $4 \cdot 5 \cdot 4 = 80$ choices. The map sending such a matrix to $\operatorname{diag}(a, d)$ is an idempotent endomorphism with kernel $U$ and image $T$ ([[grp.products.eg-triangular-by-diagonal]]), so $B = U \rtimes T$ by the retraction criterion. $u_b u_{b'} = u_{b + b'}$, so $U \cong (\mathbb{F}_5, +) \cong C_5$; and $T \cong \mathbb{F}_5^\ast \times \mathbb{F}_5^\ast$, where $\mathbb{F}_5^\ast$ is cyclic of order $4$, generated by $2$.

(b) $\operatorname{diag}(a, d)\, u_b$ has rows $(a, ab)$, $(0, d)$, and multiplying on the right by $\operatorname{diag}(a^{-1}, d^{-1})$ gives rows $(1, ab d^{-1})$, $(0, 1)$.

(c) $\operatorname{diag}(a, d)$ acts as the identity when $ab d^{-1} = b$ for all $b$, that is $a = d$: the four scalar matrices.

(d) A complement has order $80/5 = 16$, the largest power of $2$ dividing $80$, so it is a Sylow $2$-subgroup; conversely every subgroup of order $16$ meets $U$ only in the identity by Lagrange's theorem and is a complement. The Sylow $2$-subgroups are all conjugate ([[grp.sylow.conjugacy]]), so their number is $[B : N_B(T)]$. For $t = \operatorname{diag}(a, d)$, $u_b t u_b^{-1}$ has rows $(a, b(d - a))$, $(0, d)$, which is in $T$ for every $t$ only if $b = 0$. Every element of $B$ is $u_b t'$ with $t' \in T$, and $t'$ normalises $T$, so $u_b t'$ normalises $T$ exactly when $u_b$ does, exactly when $b = 0$. So $N_B(T) = T$ and there are $80/16 = 5$ complements. They are distinct and conjugate, so none is normal.

**Techniques.** [[tech.recognise-a-product-from-inside]], through the retraction in (a).

**Where else.** The same decomposition for every $n$ and every field is [[grp.linear.unitriangular-normal-in-triangular]]; the affine group of $\mathbb{F}_5$ is the quotient of $B$ by its scalars ([[grp.products.eg-affine-maps]]).

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $E$ be the group of isometries of the plane $\mathbb{R}^2$, $\mathrm{Tr}$ the subgroup of translations $t_a : x \mapsto x + a$, and $O$ the subgroup of isometries fixing the origin. Take as known that every element of $O$ is a linear map, that a linear map of $\mathbb{R}^2$ is an isometry exactly when it is orthogonal (so $O = O(2)$), and that every isometry is a bijection whose inverse is an isometry. Show that $E = \mathrm{Tr} \rtimes O$, describe the action of $O$ on $\mathrm{Tr}$, and show that the group $E^+$ of isometries whose linear part has determinant $1$ is $\mathrm{Tr} \rtimes SO(2)$.

<details>
<summary>Solution</summary>

*Product.* Let $f \in E$ and $a = f(0)$. Then $s = t_{-a} \circ f$ is an isometry with $s(0) = f(0) - a = 0$, so $s \in O$, and $f = t_a s$. So $E = \mathrm{Tr}\, O$.

*Intersection.* A translation fixing the origin is $t_0$, the identity.

*Normality and the action.* For $s \in O$, linear, and $b \in \mathbb{R}^2$: $s t_b s^{-1}(x) = s(s^{-1}(x) + b) = x + s(b)$, so $s t_b s^{-1} = t_{s(b)}$. For $f = t_a s$, $f t_b f^{-1} = t_a\, t_{s(b)}\, t_{-a} = t_{s(b)}$, since translations commute. So $\mathrm{Tr}$ is normal and $E = \mathrm{Tr} \rtimes O$. Under the isomorphism $b \mapsto t_b$ from $(\mathbb{R}^2, +)$ to $\mathrm{Tr}$, the action of $s$ is $b \mapsto s(b)$: $O$ acts on the translations through its linear action on vectors. Since $O = O(2)$, relabelling $\mathrm{Tr}$ as $\mathbb{R}^2$ by $t_b \mapsto b$ ([[grp.products.semidirect-relabel-factors]]) gives $E \cong \mathbb{R}^2 \rtimes O(2)$ with the natural action.

*Orientation-preserving isometries.* The linear part $s$ of $f = t_a s$ is unique ([[grp.products.semidirect-unique-factorisation]]), and $E^+$ consists of the $t_a s$ with $\det s = 1$, so $\mathrm{Tr} \le E^+$ and $E^+ \cap O = SO(2)$. The map $t_a s \mapsto \det s$ is the projection to $O$ followed by $\det$, a homomorphism, so $E^+$, its kernel, is a subgroup. By the theorem on intermediate subgroups, $E^+ = \mathrm{Tr} \rtimes (E^+ \cap O) = \mathrm{Tr} \rtimes SO(2)$.

The first two paragraphs reprove the decomposition $f = t_a s$ of [[grp.linear.euclidean-group-decomposition]].

**Techniques.** [[tech.recognise-a-product-from-inside]].

**Where else.** [[grp.products.euclidean-group]] does the same in $\mathbb{R}^n$; the affine group [[grp.linear.affine-group]] is the same construction with $GL_n$ in place of $O(n)$.

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.12 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 12.** Write $S_4 = V \rtimes P$ as in [[grp.products.eg-s4-over-klein]], with $P$ the stabiliser of $4$.

(a) List the subgroups $K$ with $V \le K \le S_4$, giving for each its order and $K \cap P$.
(b) Which of them are normal in $S_4$?
(c) Do the same for the subgroups $K$ with $A_3 \le K \le S_3$, where $S_3 = A_3 \rtimes \langle (1\,2) \rangle$.

<details>
<summary>Solution</summary>

**Answer.** (a) Six: $V$ (order $4$, $K \cap P = \lbrace e \rbrace$); $V\langle (1\,2) \rangle$, $V\langle (1\,3) \rangle$, $V\langle (2\,3) \rangle$ (order $8$, $K \cap P$ the subgroup generated by that transposition); $A_4$ (order $12$, $K \cap P = \langle (1\,2\,3) \rangle$); $S_4$ (order $24$, $K \cap P = P$). (b) $V$, $A_4$ and $S_4$. (c) $A_3$ and $S_3$, both normal.

By [[grp.products.semidirect-intermediate-subgroups]], $K \mapsto K \cap P$ is a bijection onto the subgroups of $P \cong S_3$, with inverse $L \mapsto VL$, and $K = V \rtimes (K \cap P)$, so $|K| = 4 |K \cap P|$. The subgroups of $S_3$ are $\lbrace e \rbrace$, the three of order $2$ generated by transpositions, $A_3$ and $S_3$; this gives the list. The subgroup $V\langle (1\,2) \rangle$ is $\lbrace e, (1\,2), (3\,4), (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3), (1\,3\,2\,4), (1\,4\,2\,3) \rbrace$, a dihedral group of order $8$, and the other two are its conjugates. $VA_3$ consists of even permutations and has order $12$, so it is $A_4$.

(b) By the same theorem $K$ is normal exactly when $K \cap P$ is normal in $P$. The normal subgroups of $S_3$ are $\lbrace e \rbrace$, $A_3$ and $S_3$, giving $V$, $A_4$ and $S_4$.

(c) The subgroups of $\langle (1\,2) \rangle$ are $\lbrace e \rbrace$ and itself, giving $A_3$ and $S_3$; both subgroups of $C_2$ are normal, so both are normal.

**Techniques.** [[tech.apply-dedekind-modular-law]], through the theorem used.

**Where else.** The correspondence between subgroups of $G$ containing $N$ and subgroups of $G/N$ ([[grp.homs.correspondence]]) gives the same list, with $H \cong G/N$; [[grp.zoo.s4-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.13 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 13.** Find:

(a) a finite group $G$ with normal subgroups $N_1 \cong N_2$ such that $N_1$ has a complement and $N_2$ has none;
(b) a finite group $G = N_1 \rtimes H_1 = N_2 \rtimes H_2$ with $|N_1| = |N_2|$, $N_1 \not\cong N_2$ and $H_1 \not\cong H_2$.

<details>
<summary>Solution</summary>

**Answer.** (a) $G = C_4 \times C_2$, $N_1 = \langle (0, 1) \rangle$, $N_2 = \langle (2, 0) \rangle$. (b) $G = C_4 \times C_2 \times C_2$, $N_1 = H_2 = C_4 \times 0 \times 0$, $N_2 = H_1 = 0 \times C_2 \times C_2$.

(a) Both subgroups have order $2$ and are normal, $G$ being abelian. $N_1$ has the complement $\langle (1, 0) \rangle$, which has order $4$ and does not contain $(0, 1)$. A complement of $N_2$ would be a subgroup of order $4$ not containing $(2, 0)$. The subgroups of order $4$ are $\langle (1, 0) \rangle$ and $\langle (1, 1) \rangle$, which contain $2(1, 0) = 2(1, 1) = (2, 0)$, and the set $\lbrace (0,0), (2,0), (0,1), (2,1) \rbrace$ of elements of order at most $2$; all three contain $(2, 0)$. So $N_2$ has no complement.

(b) In an abelian group every subgroup is normal. $N_1 \cap H_1 = \lbrace 0 \rbrace$ and $N_1 + H_1 = G$, so $G = N_1 \rtimes H_1$ (indeed a direct product), and likewise with the roles exchanged. $N_1 \cong C_4$ and $N_2 \cong V_4$ have order $4$ and are not isomorphic, and the complements are the same two groups the other way round.

So neither the isomorphism type of a normal subgroup decides whether it has a complement, nor does the order of the normal factor decide the factors.

**Techniques.** None from the registry. Both parts are found by listing the subgroups of small abelian groups.

**Where else.** [[grp.products.eg-d4-two-ways]] gives two non-isomorphic normal factors with the same complement; [[grp.products.false-factor-unique-as-subgroup]] for direct factors.

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.14 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 14.** Find the wrong step in this argument, and say whether its conclusion is true.

*Claim.* $Q_8$ is isomorphic to $C_4 \rtimes C_2$ for some action.

1. $N = \langle i \rangle = \lbrace 1, i, -1, -i \rbrace$ has index $2$ in $Q_8$, so $N \trianglelefteq Q_8$.
2. $Q_8/N$ has order $2$, so it is generated by the coset $jN$.
3. Let $H = \langle j \rangle$, the subgroup generated by the chosen representative $j$; it is isomorphic to $Q_8/N$, so $H \cong C_2$.
4. $N \cap H = \lbrace 1 \rbrace$, because $H$ has order $2$ and its element other than $1$, namely $j$, is not in $N$.
5. $|N| \cdot |H| = 8 = |Q_8|$, so $Q_8 = N \rtimes H$ by the finite criterion, and $Q_8 \cong C_4 \rtimes C_2$.

<details>
<summary>Solution</summary>

**Answer.** Step 3 is wrong. The conclusion is false.

The element $j$ has order $4$, since $j^2 = -1$, so $\langle j \rangle = \lbrace 1, j, -1, -j \rbrace$ has order $4$, not $2$. A representative of a coset of order $2$ in $G/N$ need not have order $2$ in $G$: its square need only lie in $N$, and here $j^2 = -1 \in N$. Steps 4 and 5 follow correctly from what step 3 asserts. With the true $H$, $N \cap H = \lbrace \pm 1 \rbrace$.

No other choice repairs the argument: a complement of $N$ would have order $2$, and the only element of order $2$ in $Q_8$ is $-1 \in N$. By part 3 of [[grp.products.internal-semidirect-product]], an isomorphism $Q_8 \cong C_4 \rtimes C_2$ would give a normal subgroup isomorphic to $C_4$ with a complement of order $2$, so the claim is false ([[grp.products.eg-no-decomposition]]).

**Techniques.** [[tech.rule-out-a-complement-by-element-orders]], for the falsity of the claim.

**Where else.** The same confusion between a coset of order $2$ and an element of order $2$ underlies [[grp.products.false-quotient-lifts-to-subgroup]] and [[grp.products.false-trivial-intersection-not-needed]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.15 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 15.** Let $G = N \rtimes H$. True or false? Give a proof or a witness.

(a) Every complement of $N$ in $G$ is isomorphic to $H$.
(b) If $M \trianglelefteq G$ and $M \le N$, then $M$ has a complement in $G$.
(c) If $H \le K \le G$, then $K = (K \cap N) \rtimes H$.
(d) If $K \le G$ and $K \cap N = \lbrace e \rbrace$, then $K$ is isomorphic to a subgroup of $H$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) True.

(a) Every complement is isomorphic to $G/N$ ([[grp.products.semidirect-unique-factorisation]]), and so is $H$.

(b) In $D_4 = \langle r \rangle \rtimes \langle s \rangle$ take $M = \langle r^2 \rangle$, normal and inside $\langle r \rangle$. A complement of $M$ would have order $4$ and miss $r^2$; but every subgroup of order $4$ contains $r^2$ (Exercise 5).

(c) $K \cap N$ is normal in $K$, and it meets $H$ in $\lbrace e \rbrace$. Dedekind's law with $H \le K$ gives $(N \cap K) H = NH \cap K = K$ ([[grp.cosets.dedekind-law]]). So $K = (K \cap N) \rtimes H$.

(d) Restrict the projection $\pi : G \to H$, $\pi(nh) = h$, to $K$. Its kernel is $K \cap N = \lbrace e \rbrace$, so $\pi$ maps $K$ isomorphically onto the subgroup $\pi(K)$ of $H$.

**Techniques.** [[tech.apply-dedekind-modular-law]] in (c).

**Where else.** Statement (b) is [[grp.products.false-complement-passes-to-smaller-normal]]; (c) and part 1 of [[grp.products.semidirect-intermediate-subgroups]] are the two halves of [[tech.apply-dedekind-modular-law]] for a factorisation; (d) is the projection of [[grp.products.semidirect-unique-factorisation]] restricted to a subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.16 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 16.** Let $r$ be an endomorphism of $G$ with $r \circ r = r$. The lines below, in the right order, prove that $G = \ker r \rtimes r(G)$. Two of them do not belong. Give the order of the others.

- A. For this, let $g \in G$. Since $r$ is a homomorphism and $r(g) \in H$, line B gives $r\bigl(g\, r(g)^{-1}\bigr) = r(g)\, r(g)^{-1} = e$.
- B. So $r(x) = x$ for every $x \in H$.
- C. Let $x \in H$, say $x = r(y)$ with $y \in G$; then $r(x) = r(r(y)) = r(y) = x$.
- D. If $x \in N \cap H$, then $x = r(x) = e$, using line B; so $N \cap H = \lbrace e \rbrace$. It remains to show that $NH = G$.
- E. Let $N = \ker r$ and $H = r(G)$. Then $N$ is the kernel of a homomorphism, so $N \trianglelefteq G$; and $H$, an image, is a subgroup.
- F. Hence $g\, r(g)^{-1} \in N$ and $g = \bigl(g\, r(g)^{-1}\bigr) r(g) \in NH$; with lines D and E, $G = N \rtimes H$.
- G. Since $r \circ r = r$, the map $r$ is injective.
- H. Since $r$ is idempotent, $r(g) = g$ for every $g \in G$.

<details>
<summary>Solution</summary>

**Answer.** E, C, B, D, A, F. Lines G and H do not belong.

E comes first, because it introduces $N$ and $H$, which every other line uses. B ("So") records what C shows, so C comes directly before B. D uses line B, so it comes after B; it ends by saying what remains, and A ("For this") begins on that, so A comes directly after D. F ("Hence") continues with the element $g$ that A introduces, so F comes directly after A. These constraints leave exactly one order: E, C, B, D, A, F.

Line G is false: the trivial endomorphism is idempotent and not injective unless $G$ is trivial. Line H is false for the same map; $r$ fixes the elements of its image, not of $G$.

**Techniques.** None from the registry. The proof splits $g$ as a kernel element times an image element, which is the proof of [[grp.products.semidirect-by-retraction]].

**Where else.** The same splitting $v = (v - p(v)) + p(v)$ for an idempotent linear map $p$ writes a vector space as the direct sum of the kernel and the image of $p$; [[grp.products.retraction-gives-direct-factor]] uses a retraction onto the normal factor instead.

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.17 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 17.** An endomorphism $r$ of $G$ is *idempotent* if $r \circ r = r$. Find the number of idempotent endomorphisms of each of $C_4$, $V_4$, $S_3$ and $Q_8$.

<details>
<summary>Solution</summary>

**Answer.** $C_4$: $2$. $V_4$: $8$. $S_3$: $5$. $Q_8$: $2$.

By the retraction criterion [[grp.products.semidirect-by-retraction]], idempotent endomorphisms correspond one to one to pairs $(N, H)$ with $G = N \rtimes H$. Two pairs, $(\lbrace e \rbrace, G)$ and $(G, \lbrace e \rbrace)$, exist in every group and give the identity and the trivial map. The others are the decompositions with both factors non-trivial.

- $C_4$ and $Q_8$ have none ([[grp.products.eg-no-decomposition]]): $0 + 2 = 2$.
- $V_4$: each of its three subgroups of order $2$ is normal and has the other two as complements: $6 + 2 = 8$.
- $S_3$: $A_3$ with three complements (Exercise 5): $3 + 2 = 5$. Concretely, for the complement $\langle t \rangle$ with $t$ a transposition, $r$ sends even permutations to $e$ and odd ones to $t$.

A direct check for $C_4$: an endomorphism is $x \mapsto kx$ for $k \in \lbrace 0, 1, 2, 3 \rbrace$, and it is idempotent when $k^2 \equiv k \pmod 4$, that is $k \in \lbrace 0, 1 \rbrace$.

**Techniques.** None from the registry. The count is read off the bijection of [[grp.products.semidirect-by-retraction]].

**Where else.** For $V_4$, viewed as a plane over $\mathbb{F}_2$, the six non-trivial idempotents are the projections onto a line along another line, as in [[grp.products.aut-of-elementary-abelian]]; the triangular and affine examples [[grp.products.eg-triangular-by-diagonal]], [[grp.products.eg-affine-maps]] were found by writing down such an $r$.

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.18 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 18.** In $S_4$ consider the chain $\lbrace e \rbrace \le W \le V \le A_4 \le S_4$, where $W = \langle (1\,2)(3\,4) \rangle$ and $V$ is the Klein group, together with $H_1 = W$, $H_2 = \langle (1\,3)(2\,4) \rangle$, $H_3 = \langle (1\,2\,3) \rangle$ and $H_4 = \langle (1\,2) \rangle$.

(a) Check that each subgroup in the chain is normal in the next, with complement the corresponding $H_i$.
(b) Write $(1\,2\,3\,4)$ and $(1\,3)$ as $h_1 h_2 h_3 h_4$ with $h_i \in H_i$.
(c) Is $W$ normal in $S_4$?

<details>
<summary>Solution</summary>

**Answer.** (b) $(1\,2\,3\,4) = (1\,2)(3\,4) \cdot (1\,3)(2\,4) \cdot (1\,2\,3) \cdot (1\,2)$ and $(1\,3) = e \cdot e \cdot (1\,2\,3) \cdot (1\,2)$. (c) No.

(a) $W \trianglelefteq V$ because $V$ is abelian, and $V = W \rtimes H_2$ since $H_2 \not\le W$ and $2 \cdot 2 = 4$. $V \trianglelefteq A_4$ and $A_4 = V \rtimes H_3$ by [[grp.products.eg-s4-over-klein]]. $A_4 \trianglelefteq S_4$ and $S_4 = A_4 \rtimes H_4$ by [[grp.products.eg-sn-by-a-transposition]]. So by [[grp.products.semidirect-iterated]] every element is $h_1 h_2 h_3 h_4$ in exactly one way, and $24 = 2 \cdot 2 \cdot 3 \cdot 2$.

(b) Peel the factors off from the right. $(1\,2\,3\,4)$ is odd, so $h_4 = (1\,2)$, and $(1\,2\,3\,4)(1\,2) = (1\,3\,4)$. Next $h_3 = c^k$ with $(1\,3\,4) c^{-k} \in V$, $c = (1\,2\,3)$: for $k = 1$, $(1\,3\,4)(1\,3\,2) = (1\,4)(2\,3) \in V$, so $h_3 = (1\,2\,3)$. Next $(1\,4)(2\,3) = h_1 h_2$: since $(1\,4)(2\,3) \notin W$, $h_2 = (1\,3)(2\,4)$ and $h_1 = (1\,4)(2\,3)(1\,3)(2\,4) = (1\,2)(3\,4)$. For $(1\,3)$: it is odd, so $h_4 = (1\,2)$, and $(1\,3)(1\,2) = (1\,2\,3)$, so $h_3 = (1\,2\,3)$ and $h_1 = h_2 = e$.

(c) Conjugating $(1\,2)(3\,4)$ by $(1\,3)$ relabels it to $(3\,2)(1\,4) = (1\,4)(2\,3) \notin W$. So the chain is not a chain of normal subgroups of $S_4$; the theorem needs each term to be normal only in the next. As an iterated product, $S_4 \cong \bigl((C_2 \times C_2) \rtimes C_3\bigr) \rtimes C_2$.

**Techniques.** [[tech.rewrite-to-a-normal-form]] in (b); [[tech.conjugate-by-relabelling]] in (c).

**Where else.** The same peeling from the right finds the coordinates of an element of a wreath product ([[grp.products.wreath-product]]); chains with each term normal in the next are the subnormal series of [[grp.series.subnormal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.19 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 19.** Consider five groups of order $12$: $C_{12}$; $C_6 \times C_2$; $D_6$; $\mathrm{Dic}_3 = C_3 \rtimes_{-1} C_4$, in which a generator $y$ of $C_4$ inverts a generator $x$ of $C_3$ ([[grp.zoo.dic3]]); and $A_4$.

(a) For each, decide whether it is a semidirect product $C_3 \rtimes Q$ with $|Q| = 4$, and whether it is a semidirect product $Q' \rtimes C_3$ with $|Q'| = 4$ (normal factor written first). When it is, say whether the factor of order $4$ is cyclic or a Klein group.
(b) State a conjecture saying, for a group of order $12$, when each kind of decomposition exists, and when both do. Prove it.
(c) What does (b) say about every group of order $12$?

<details>
<summary>Solution</summary>

**Answer to (a).**

- $C_{12}$: both; $C_3 \times C_4$ and $C_4 \times C_3$, with a cyclic factor.
- $C_6 \times C_2$: both; $C_3 \times V_4$ and $V_4 \times C_3$.
- $D_6$: $C_3 \rtimes V_4$ only.
- $\mathrm{Dic}_3$: $C_3 \rtimes C_4$ only.
- $A_4$: $V_4 \rtimes C_3$ only.

*Finding them.* In the two abelian groups the subgroups of orders $3$ and $4$ are unique and normal, meet only in the identity and have product of order $12$. In $D_6$ (rotation $\rho$ of order $6$, reflection $\sigma$): $\langle \rho^2 \rangle$ is normal, being the only subgroup of order $3$; $\lbrace e, \rho^3, \sigma, \rho^3 \sigma \rbrace \cong V_4$ meets it only in the identity, so $D_6 = C_3 \rtimes V_4$. The subgroups of order $4$ are the three sets $\lbrace e, \rho^3, \rho^i \sigma, \rho^{i+3} \sigma \rbrace$, $i = 0, 1, 2$, so none is normal. In $\mathrm{Dic}_3$: $\langle x \rangle$ is normal, $\langle y \rangle \cong C_4$ meets it only in the identity; but $x y x^{-1} = x \cdot x y = x^2 y$, so $\langle y \rangle$ is not normal, and the three subgroups $\langle y \rangle$, $\langle xy \rangle$, $\langle x^2 y \rangle$ are its conjugates, so no subgroup of order $4$ is normal. In $A_4$: $V_4$ is normal with complement $\langle (1\,2\,3) \rangle$ ([[grp.products.eg-s4-over-klein]]); there are four subgroups of order $3$, so none is normal.

**(b) Conjecture and proof.** For $|G| = 12$: $G$ is $C_3 \rtimes Q$ exactly when its subgroup of order $3$ is unique (equivalently normal); $G$ is $Q' \rtimes C_3$ exactly when its subgroup of order $4$ is unique (equivalently normal); and both hold exactly when $G$ is abelian.

The subgroups of order $3$ and of order $4$ are the Sylow subgroups, and a Sylow subgroup is normal exactly when it is the only one of its order, because they are all conjugate. If $G = N \rtimes Q$ with $|N| = 3$, then $N$ is a normal Sylow $3$-subgroup. Conversely, if a Sylow $3$-subgroup $P$ is normal, take a Sylow $2$-subgroup $S$, of order $4$ ([[grp.sylow.existence]]); the orders $3$ and $4$ are coprime with product $12$, so $G = P \rtimes S$ by the finite criterion. The same argument with $2$ and $3$ exchanged gives the second statement. If both Sylow subgroups are normal, they meet only in the identity and their product is $G$, so $G$ is their internal direct product (Exercise 3); groups of order $3$ and $4$ are abelian, so $G$ is abelian. If $G$ is abelian, every subgroup is normal.

**(c)** Every group of order $12$ has a normal Sylow $2$-subgroup or a normal Sylow $3$-subgroup ([[grp.sylow.order-12]]), so every group of order $12$ is a semidirect product of its two Sylow subgroups in at least one order. In $D_6$ and $\mathrm{Dic}_3$ the factor of order $4$ acts on $C_3$ with a kernel of order $2$, and the two groups are told apart by the type of that factor.

The table in (a) also shows that the five groups are pairwise non-isomorphic. The factor of order $4$ is a Sylow $2$-subgroup, and all Sylow $2$-subgroups of a group are conjugate, hence isomorphic, so its type (cyclic or Klein) is an invariant of the group; so is the normality of each Sylow subgroup. $C_{12}$ and $C_6 \times C_2$ are the two abelian groups, and their Sylow $2$-subgroups are of different types. Among the non-abelian ones, $A_4$ alone has a normal Sylow $2$-subgroup, and $D_6$ and $\mathrm{Dic}_3$ differ in the type of their Sylow $2$-subgroups. The classification of groups of order $12$ ([[grp.products.semidirect-products-of-order-12]]) says there are no others.

**Techniques.** [[tech.recognise-a-product-from-inside]].

**Where else.** [[grp.sylow.order-12]]; [[grp.products.semidirect-products-of-order-12]], where the five groups are built from the other side, as external products.

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.20 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 20.** Work in $SL_2(\mathbb{F}_3)$, the group of $24$ matrices of determinant $1$ over $\mathbb{F}_3$ ([[grp.zoo.sl2-f3]]). Write $-I$ for the matrix with rows $(-1, 0)$, $(0, -1)$, and let

$$i = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}, \qquad j = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}, \qquad k = ij, \qquad x = \begin{pmatrix} 0 & 1 \\ -1 & -1 \end{pmatrix} .$$

(a) Show that $Q = \lbrace \pm I, \pm i, \pm j, \pm k \rbrace$ is a normal subgroup isomorphic to $Q_8$, and that $SL_2(\mathbb{F}_3) = Q \rtimes \langle x \rangle$. Find the action of $x$ on $i$, $j$, $k$.
(b) You may use that $-I$ is the only element of order $2$ in $SL_2(\mathbb{F}_3)$. Show that the centre $Z = \lbrace \pm I \rbrace$ has no complement.
(c) Deduce that $SL_2(\mathbb{F}_3)$ is not isomorphic to $C_2 \times A_4$.

<details>
<summary>Solution</summary>

(a) *$Q$ is a copy of $Q_8$.* Squaring over $\mathbb{F}_3$: $i^2$ has rows $(-1, 0)$, $(0, -1)$, so $i^2 = -I$; $j^2$ has rows $(2, 0)$, $(0, 2)$, which is $-I$; and $k = ij$ has rows $(1, -1)$, $(-1, -1)$, with $k^2 = -I$. Direct multiplication also gives $jk = i$ and $ki = j$, and $ji = -k$, $kj = -i$, $ik = -j$. The eight matrices $\pm I, \pm i, \pm j, \pm k$ are distinct, as their entries show, and $-I$ is a scalar matrix, so it commutes with every matrix. Hence the product of any two of the eight is one of the eight, with its sign and letter given by the products just listed, exactly as in the multiplication table of $Q_8$. So $Q$ is closed under multiplication, and, being finite, it is a subgroup; and the map sending $\pm 1, \pm i, \pm j, \pm k$ in $Q_8$ to the matrices of the same names is an isomorphism $Q_8 \to Q$.

*The product.* The matrix $x$ has determinant $0 \cdot (-1) - 1 \cdot (-1) = 1$, and $x^3 = I$ with $x \ne I$, so $x$ has order $3$ and $\langle x \rangle \cap Q = \lbrace I \rbrace$ by Lagrange's theorem. Since $|Q| \cdot |\langle x \rangle| = 8 \cdot 3 = 24$, the product set $Q \langle x \rangle$ has $24$ elements by the product formula, so $Q \langle x \rangle = SL_2(\mathbb{F}_3)$. (This step does not need $Q$ to be normal; see the remark after [[grp.products.semidirect-finite-criterion]].)

*Normality and the action.* Direct multiplication gives $x i x^{-1} = j$, $x j x^{-1} = k$, $x k x^{-1} = i$. Conjugation by $x$ is a homomorphism fixing the scalar matrices $\pm I$, so it also sends $-i \mapsto -j$, $-j \mapsto -k$, $-k \mapsto -i$; so it maps $Q$ onto $Q$, and so does conjugation by every power $x^m$. Conjugation by an element of $Q$ maps $Q$ onto $Q$, as $Q$ is a subgroup. Every element of $SL_2(\mathbb{F}_3)$ is $q x^m$ with $q \in Q$, and conjugation by $q x^m$ is conjugation by $x^m$ followed by conjugation by $q$, so it maps $Q$ onto $Q$. So $Q$ is normal, and the finite criterion gives $SL_2(\mathbb{F}_3) = Q \rtimes \langle x \rangle$, with $x$ cycling $i \mapsto j \mapsto k \mapsto i$. Relabelling along the isomorphism $Q \to Q_8$ above and $x \mapsto$ a generator of $C_3$ ([[grp.products.semidirect-relabel-factors]]), $SL_2(\mathbb{F}_3) \cong Q_8 \rtimes C_3$ with $C_3$ cycling $i, j, k$.

(b) A complement of $Z$ would be a subgroup of order $12$. Its order is even, so it contains an element of order $2$ ([[grp.actions.cauchy]]), and that element is $-I \in Z$. So it meets $Z$ in more than the identity, and $Z$ has no complement.

(c) $C_2 \times A_4$ has the normal subgroup $C_2 \times \lbrace e \rbrace$ of order $2$, with complement $\lbrace 0 \rbrace \times A_4$. An isomorphism $C_2 \times A_4 \to SL_2(\mathbb{F}_3)$ would carry them, by part 3 of [[grp.products.internal-semidirect-product]], to a normal subgroup of order $2$ with a complement. A normal subgroup of order $2$ in $SL_2(\mathbb{F}_3)$ consists of $I$ and an element of order $2$, so it is $Z$, which has no complement by (b).

So $SL_2(\mathbb{F}_3)$ splits over $Q$ but not over $Z$, although $SL_2(\mathbb{F}_3)/Z$ is isomorphic to $A_4$, which does split. To see the isomorphism: $Z \le Q$ and $Z$ is normal, so by part 2 of [[grp.products.semidirect-intermediate-subgroups]], $SL_2(\mathbb{F}_3)/Z = (Q/Z) \rtimes (\langle x \rangle Z/Z)$ and $\langle x \rangle Z / Z = \langle xZ \rangle$ has order $3$. The group $Q/Z = \lbrace Z, iZ, jZ, kZ \rbrace$ has order $4$ and the square of each element lies in $Z$, so it is a Klein group, and $xZ$ cycles $iZ \mapsto jZ \mapsto kZ$. In $A_4 = V \rtimes \langle c \rangle$ ([[grp.products.eg-s4-over-klein]]) the element $c = (1\,2\,3)$ cycles $y_1 \mapsto y_2 \mapsto y_3$. The isomorphisms $\alpha : Q/Z \to V$, $iZ \mapsto y_1$, $jZ \mapsto y_2$, $kZ \mapsto y_3$, and $\beta : \langle xZ \rangle \to \langle c \rangle$, $xZ \mapsto c$, carry the one conjugation action to the other, so by [[grp.products.semidirect-relabel-factors]] and the recognition theorem both groups are isomorphic to the same $V \rtimes \langle c \rangle$.

**Techniques.** [[tech.rule-out-a-complement-by-element-orders]] in (b); [[tech.recognise-a-product-from-inside]] in (a).

**Where else.** [[grp.zoo.sl2-f3-quaternion-subgroup]]; [[grp.zoo.sl2-f3-no-subgroup-of-order-12]], which (b) reproves; Exercise 7(b), where the same count of involutions rules out a complement in $Q_8$.

</details>

<!-- unit: kind=exercise id=x.grp.products.internal-semidirect-product.21 form=prove marking=judged level=4 check=attacked -->
**Exercise 21.** Let $G = N \rtimes H$ be finite, with $N$ abelian and $\gcd(|N|, |H|) = 1$. Prove that every complement $K$ of $N$ is conjugate to $H$ by an element of $N$.

<details>
<summary>Solution</summary>

Write $\varphi_h(n) = hnh^{-1}$ and $m = |H|$.

*A function recording $K$.* Each coset $Nh$ ($h \in H$) contains exactly one element of $K$, since $K$ is a transversal of $N$ ([[grp.products.semidirect-unique-factorisation]]). Write it as $d(h)\, h$ with $d(h) \in N$. For $h, h' \in H$, the product $d(h) h \cdot d(h') h'$ lies in $K$ and in the coset $N h h'$, so it is $d(hh')\, hh'$. Moving $h$ past $d(h')$,

$$d(hh')\, hh' = d(h)\, \varphi_h\bigl(d(h')\bigr)\, h h', \qquad\text{so}\qquad d(hh') = d(h)\, \varphi_h\bigl(d(h')\bigr) .$$

*Average over $H$.* Let $u = \prod_{h' \in H} d(h')$; the order of the factors does not matter because $N$ is abelian. Fix $h$ and multiply the identity over all $h' \in H$. As $h'$ runs over $H$ so does $hh'$, so the left side gives $u$. Since $\varphi_h$ is a homomorphism of the abelian group $N$, the right side gives $d(h)^m\, \varphi_h(u)$. So

$$d(h)^m = u\, \varphi_h(u)^{-1} \qquad\text{for every } h \in H .$$

*Take an $m$-th root.* The map $n \mapsto n^m$ is a homomorphism of $N$, as $N$ is abelian. It is injective: if $n^m = e$, the order of $n$ divides $m$ and $|N|$, which are coprime, so $n = e$. So it is a bijection of the finite group $N$; let $v \in N$ with $v^m = u$. Since $\varphi_h$ is a homomorphism, $\bigl(v\, \varphi_h(v)^{-1}\bigr)^m = u\, \varphi_h(u)^{-1} = d(h)^m$, and by injectivity $d(h) = v\, \varphi_h(v)^{-1} = v h v^{-1} h^{-1}$.

*Conclude.* The element of $K$ in the coset $Nh$ is $d(h) h = v h v^{-1}$. So $K = \lbrace v h v^{-1} : h \in H \rbrace = v H v^{-1}$.

**Techniques.** None from the registry. The move is to multiply an identity over every element of a finite group and then divide the exponent $m = |H|$ out, which coprimality allows; the solution also uses [[tech.rewrite-to-a-normal-form]] to write each element of $K$ as $d(h) h$.

**Where else.** The map $d$ is a crossed homomorphism, and complements of $N$ correspond to such maps ([[grp.products.complements-and-crossed-homomorphisms]]). The same averaging proves Maschke's theorem ([[grp.extensions.maschke]]) and the conjugacy half of [[grp.solvable.schur-zassenhaus]] when the normal subgroup is abelian.

</details>

## Techniques in this lesson

**[[tech.recognise-a-product-from-inside]]: find a normal subgroup and a subgroup that meets it only in the identity and fills out the group.** It is the main theorem of the lesson. Used in the examples of $S_n$, $S_4$, $A_4$, $D_4$, the linear groups and the affine group, and in Exercises 4, 5, 8, 10, 11, 19 and 20. Where else: [[grp.products.internal-direct-product]], when both factors are normal; [[grp.sylow.order-pq]]; [[grp.zoo.dicn-small-and-odd-cases]].

**[[tech.compare-sizes-to-force-equality]]: prove one inclusion, or injectivity, and let the count give the rest.** Used in both proofs of the finite criterion, and through that criterion in every finite example. Where else: [[grp.cosets.product-formula]]; [[grp.products.coprime-normal-subgroups]].

**[[tech.apply-dedekind-modular-law]]: intersect a factorisation with a subgroup containing one factor.** Used in the proof of [[grp.products.semidirect-intermediate-subgroups]] (three times) and in Exercises 12 and 15(c). Where else: [[grp.cosets.dedekind-law]]; [[grp.products.complements-in-intermediate-and-quotient]].

**[[tech.slide-across-the-diamond]]: pass between $H/(H \cap N)$ and $HN/N$.** Used in Proof A of unique factorisation and in part 2 of the theorem on intermediate subgroups. Where else: [[grp.homs.second-isomorphism]]; [[grp.products.quotient-of-internal-product]].

**[[tech.identify-a-quotient-by-a-surjection]]: build a surjection and read the quotient off its kernel.** Used in Proof B of unique factorisation and in Exercise 9(b). Where else: [[grp.products.semidirect-structure]]; [[grp.products.direct-factor-quotient]].

**[[tech.rewrite-to-a-normal-form]]: push every element into the shape $nh$ and multiply in that shape.** Used in the pair, in Exercises 1 and 18, and to record a complement in Exercise 21. Where else: [[grp.zoo.dn-normal-form]]; [[grp.products.metacyclic-construction]].

**[[tech.trap-a-commutator-in-two-normal-subgroups]]: a commutator of elements of two normal subgroups lies in their intersection.** Used in Exercise 3 and, through the lemma, Exercise 9. Where else: [[grp.products.normal-trivial-intersection-commute]].

**[[tech.rule-out-a-complement-by-element-orders]]: show that the elements a complement would need all lie in the normal subgroup.** Used in Exercises 5, 7(a)–(b), 14 and 20(b). Where else: [[grp.products.false-quotient-lifts-to-subgroup]]; [[grp.zoo.sl2-f3-no-subgroup-of-order-12]].

**[[tech.conjugate-by-relabelling]]** in the example of $S_4$ and Exercise 18(c). **[[tech.drop-a-hypothesis]]**: the false statements on trivial intersection and on exact factorisations drop one hypothesis each of the recognition theorem; dropping $NH = G$ only replaces $G$ by the subgroup $NH$, by the same theorem. **[[tech.transport-structure-along-an-isomorphism]]** in part 3 of the recognition theorem, in the theorem on relabelling the factors ([[grp.products.semidirect-relabel-factors]]), which every example and exercise that names a semidirect product of abstract groups uses, and in Exercise 6(a).

Exercises 2, 13, 16 and 17 use none of these techniques, and the main move of Exercise 21 (multiply an identity over the whole group, then take an $m$-th root) is not in the registry; each says so in its solution, with what it uses instead.

## Connections

- **What the lesson uses.** The external semidirect product and its structure theorem ([[grp.products.semidirect-product]], [[grp.products.semidirect-structure]]), the unique representation lemma of the internal direct product ([[grp.products.unique-representation-iff-trivial-intersection]]), and from earlier clusters the product formula, Dedekind's law and the first and second isomorphism theorems ([[grp.cosets.product-formula]], [[grp.cosets.dedekind-law]], [[grp.homs.first-isomorphism]], [[grp.homs.second-isomorphism]]).
- **What it specialises to.** When the complement is normal too, the internal semidirect product is the internal direct product ([[grp.products.internal-direct-product]]); Exercise 3 gives four equivalent forms of that condition, matching [[grp.products.semidirect-direct-iff-trivial-action]] for external products.
- **What it is the same as.** The recognition theorem and the structure theorem of the external product are two directions of one equivalence: a group is a semidirect product, up to isomorphism, exactly when it has a normal subgroup with a complement. The theorem on intermediate subgroups and quotients is the same fact as [[grp.products.complements-in-intermediate-and-quotient]], stated with complements. The finite criterion is the semidirect form of [[grp.products.coprime-normal-subgroups]], by the same count.
- **What it contrasts with.** The retraction criterion uses an idempotent endomorphism onto the complement and gives a semidirect product; a homomorphism onto the normal factor that is the identity on it gives a direct factor ([[grp.products.retraction-gives-direct-factor]]). Dropping the trivial intersection breaks the semidirect and the direct recognition theorems differently, with the same witness $Q_8 = \langle i \rangle \langle j \rangle$: the map from $N \rtimes_\varphi H$ stays a surjective homomorphism and only stops being injective, while the map from the direct product is not even a homomorphism, because normal subgroups that meet in more than the identity need not commute ([[grp.products.false-normal-and-product-suffice]]).
- **What uses it.** Complements and split extensions ([[grp.products.complement]]); the families built as semidirect products ([[grp.products.dihedral-as-semidirect]], [[grp.products.sn-as-semidirect]], [[grp.products.affine-group]], [[grp.products.euclidean-group]]); the classifications of the groups of order $pq$ and of order $12$ ([[grp.sylow.order-pq]], [[grp.classification.order-12]]), each of which finds a normal Sylow subgroup and a complement and then quotes this theorem. The lemma that a group of order $12$ has a normal Sylow $2$-subgroup or a normal Sylow $3$-subgroup ([[grp.sylow.order-12]]) is not among them: its proof, by the action on the Sylow $3$-subgroups, does not use this lesson, and this lesson assumes it in Exercise 19(c). The Schur–Zassenhaus theorem ([[grp.solvable.schur-zassenhaus]]) also uses this lesson, so Exercise 7(d) cites it only as a later result. The example of $S_4$ shows $S_4 \cong V_4 \rtimes \operatorname{Aut}(V_4)$, the holomorph of $V_4$ ([[grp.products.holomorph]]).
- **What it is easily confused with.** A factorisation $G = HK$ with $H \cap K = \lbrace e \rbrace$ and neither factor normal ([[grp.products.false-exact-factorisation-is-semidirect]]); a normal subgroup without a complement ([[grp.products.false-quotient-lifts-to-subgroup]]); and the idea that the group determines its normal factor ([[grp.products.eg-d4-two-ways]]). No connection was looked for outside group theory, apart from the remark in Exercise 16 on idempotent linear maps.

## Check record

**Attack, round 1.** An attacker read the whole lesson, recomputed its concrete claims with an independent brute-force script, and raised $20$ objections. All units present in round 1 are marked `attacked`. The theorem [[grp.products.semidirect-relabel-factors]] and its proof were added in answer to objection 5; they were examined in round 2 and are now marked `attacked`.

1. `x.grp.products.internal-semidirect-product.16`, error. The answer E, C, B, D, A, F was not the only correct order: the statement already named $N$ and $H$, so E could move later (C, B, E, D, A, F and C, B, D, E, A, F were also valid). Fixed: the statement no longer names $N$ and $H$; line E introduces them, so it must come first; D now ends "It remains to show that $NH = G$" and A begins "For this", so A follows D directly; F continues A's element $g$. Exactly one order survives, and the solution derives it from these links.
2. `x.grp.products.internal-semidirect-product.06` (Where else), error. "Exercise 21 proves it when $N$ is abelian" was false, as part (c) itself shows. Fixed: "when $N$ is abelian of order coprime to its index", with a note that (c) shows coprimality cannot simply be dropped.
3. `x.grp.products.internal-semidirect-product.09` (b), gap. The forward direction showed only $K \subseteq Z$ and never concluded $A = F^\ast$. Fixed: added that $a \mapsto a^n$ is a bijection of $F^\ast$ mapping $A$ onto $F^\ast$, so $A = F^\ast$ and $K$ is the group of non-zero scalar matrices.
4. `x.grp.products.internal-semidirect-product.20` (a), gap. Normality of $Q$ rested on a fact granted only in (b); the closure argument omitted that the eight matrices are distinct and that $-I$ is central. Fixed: (a) now lists the further products $jk = i$, $ki = j$, $kj = -i$, $ik = -j$, notes distinctness and centrality of $-I$, obtains $Q\langle x \rangle = SL_2(\mathbb{F}_3)$ by the product formula without normality, and proves normality by conjugating by $x$ and by $Q$. The unused permission was removed from (b). The script asserts the new products, the distinctness and the action on $-i, -j, -k$.
5. `x.grp.products.internal-semidirect-product.04`, and the same move in `grp.products.eg-sn-by-a-transposition`, `grp.products.eg-s4-over-klein`, `grp.products.eg-d4-two-ways` and Exercise 8(a), gap. Passing from $N \rtimes_\varphi H$ to $C_q \rtimes_\varphi C_p$ (and similar) needed a lemma stated nowhere. Fixed: added the theorem [[grp.products.semidirect-relabel-factors]] (isomorphisms $\alpha$, $\beta$ of the factors induce $N \rtimes_\varphi H \cong N_0 \rtimes_\psi H_0$ with $\psi_{\beta(h)} = \alpha \varphi_h \alpha^{-1}$) with a proof, and cited it, naming $\alpha$ and $\beta$, in those units and also in `grp.products.eg-gl-by-diagonal`, `grp.products.eg-affine-maps`, Exercise 11 and Exercise 20. In Exercise 4 the transported action is now called $\psi$. The script checks one instance, $D_4 \cong C_4 \rtimes_{-1} C_2$ by $r^k s^j \mapsto (k, j)$.
6. Front matter `assumes`, gap. Units cited in proofs or solutions were missing. Fixed: added [[grp.zoo.smallest-nonabelian-group]], [[grp.products.crt]], [[grp.products.centre-of-product]] and [[grp.zoo.dic3]] with reasons. [[grp.products.complement]] belongs to a later lesson; the definition now says so ("studied for their own sake in a later lesson; here the word only names $H$") instead of citing it as the source of the term.
7. Front matter `assumes` reasons, nit. Fixed: the reasons for the product formula (Exercise 14 removed; the false statement on trivial intersection named), Sylow conjugacy (Exercise 19(b) added), index two (now the example of $D_4$, the false statement on trivial intersection, Exercises 5, 8 and 14), conjugacy by relabelling (Exercise 18(c) and the false statement on exact factorisations added) and unique representation (Proof B of unique factorisation added). The reason for Sylow existence now also names Exercise 7(d).
8. `grp.products.eg-orthogonal-by-a-reflection`, unclear. The citation of [[grp.linear.odd-orthogonal-groups-split]] for the centre of $O(n)$ looked mis-targeted or circular. Answered: the blueprint gives that unit as computing the centre of $O(n)$ as well as proving the splitting for odd $n$; the example takes only the centre from it and derives the splitting, which is not circular. The `assumes` reason now says this.
9. `x.grp.products.internal-semidirect-product.07` (d), unclear. "Two cases are within reach" was not so: the first case ended by saying the needed subgroup is the content of the theorem; and "Exercise 4 is the case $|G| = pq$" was too broad. Fixed: the solution now says that, by the finite criterion and Lagrange's theorem, a complement exists exactly when $G$ has a subgroup of order $[G:N]$, and gives the case that is within reach: $[G:N]$ a prime power, where a Sylow subgroup has that order. This covers $|G| = pq$ in both orders, Exercise 4 being the case $|N| = q > p$. The attacker's suggested fix (Sylow's theorem supplies the subgroup when $N$ is a Sylow subgroup) was not used: then the subgroup needed has order coprime to $p$ and is not a Sylow subgroup in general.
10. `grp.products.eg-no-decomposition`, unclear. "A semidirect product in one way" could be read as "exactly one way"; $SL_2(\mathbb{F}_3)$ has four decompositions. Fixed: "a semidirect product over one of its normal subgroups (its quaternion subgroup) but has another normal subgroup, its centre, with no complement". The script asserts both halves.
11. `grp.products.false-quotient-lifts-to-subgroup`, nit. "The two most natural extra hypotheses", while Exercise 7 tests four. Fixed.
12. `grp.products.semidirect-intermediate-subgroups`, nit. "The complement of $N/M$" suggested uniqueness. Fixed: "this complement $HM/M$ … $N/M$ may have other complements (Exercise 6)".
13. `x.grp.products.internal-semidirect-product.19`, nit. "A reader may also find that the five groups are pairwise non-isomorphic". Fixed: the non-isomorphism is now argued from invariants in the table (abelian or not, normality of each Sylow subgroup, type of the Sylow $2$-subgroups), and the script asserts that these invariants separate the five groups.
14. `x.grp.products.internal-semidirect-product.20` (closing remark), nit. $SL_2(\mathbb{F}_3)/Z \cong A_4$ was asserted without reason. Fixed: proved from part 2 of the theorem on intermediate subgroups and the relabelling theorem, by matching $Q/Z$ with $V$ and $xZ$ with $c$. The script asserts that $q x^m \mapsto \alpha(qZ) c^m$ is a surjective homomorphism onto $A_4$ with kernel $Z$.
15. `x.grp.products.internal-semidirect-product.05`, nit. The solution did not say why the reflection subgroups of $D_4$ are not normal. Fixed: $r s r^{-1} = r^2 s$ and $r(rs)r^{-1} = r^3 s$, asserted by the script with the list of normal subgroups.
16. `x.grp.products.internal-semidirect-product.06`, nit. Marked `marking=rule` though part (a) is a proof. Fixed: the marking is now `judged`; parts (b) and (c) still have definite answers.
17. `x.grp.products.internal-semidirect-product.11`, nit. The solution used $O = O(2)$, which the givens did not supply. Fixed: added to the givens that a linear isometry of $\mathbb{R}^2$ is orthogonal, so $O = O(2)$.
18. *Uses* lines, nit. Proof B of the recognition theorem, Proof B of unique factorisation and Proof B of the finite criterion omitted units they rely on. Fixed: added [[grp.cosets.normal-subgroup]], [[grp.homs.conjugation-automorphism]] and [[grp.products.semidirect-product-is-a-group]] to the first, [[grp.cosets.normal-subgroup]] to the second and [[grp.cosets.lagrange]] to the third.
19. The marks `script` on Exercises 15, 19 and 20, unclear. These exercises contain general arguments (15(a), (c), (d); 19(b); 20(b), (c)) that no script checks. Answered: by section 8 of the format, `script` means every *concrete* claim in the unit is asserted, and these general arguments contain no concrete claim beyond those asserted (the witness in 15(b), the table of 19(a), the matrices, orders, action and normal subgroups of 20). The marks stay; the paragraph below now says exactly what the mark covers in these three units.
20. Front matter `connections`, false-trivial-intersection-not-needed and false-normal-and-product-suffice, nit. The relation was `contrasts-with` while the reason said both fail "for the same reason". Fixed, and the old reason was also wrong in substance: in the direct case the map $H \times K \to G$ is not even a homomorphism, since normal subgroups that meet in more than the identity need not commute, while in the semidirect case the map from $N \rtimes_\varphi H$ stays a surjective homomorphism. The reason and the Connections section now state this contrast.

**Attack, round 2.** A second attacker examined the $24$ units changed in round 1 (among them the units whose round-1 objection was an error or a gap, and the new theorem [[grp.products.semidirect-relabel-factors]] with its proof), the front matter, the Techniques and Connections sections and this record. It recomputed by brute force the products in $D_4$, the complement counts of Exercise 5, the matrix products and the action of $x$ in Exercise 20, the Sylow data of the five groups of order $12$, and Exercise 8(b), (c) for $D_{2n}$ with $n = 2, \dots, 7$; all agreed with the lesson. It found the round-1 fixes present and correct and raised $7$ objections. All are resolved; no unit is disputed.

1. Front matter `assumes` ([[grp.sylow.order-12]]) and the Connections section, unclear. The lesson assumed [[grp.sylow.order-12]] while Connections listed it among the units that use this lesson. Fixed: the blueprint gives [[grp.sylow.order-12]] as the lemma that a group of order $12$ has a normal Sylow $2$- or $3$-subgroup, proved by the action on the four Sylow $3$-subgroups, which does not use this lesson; so it stays in `assumes`. Connections now names the classification [[grp.classification.order-12]] as the user, beside [[grp.sylow.order-pq]], and says why [[grp.sylow.order-12]] is not one.
2. Front matter `assumes` ([[grp.solvable.schur-zassenhaus]]), unclear. The lesson's own text placed the Schur–Zassenhaus theorem after it. Verified: the plan of the solvable cluster lists [[grp.products.internal-semidirect-product]] among the prerequisites of the Schur–Zassenhaus lesson, so assuming it here made a cycle. Fixed: removed from `assumes`; Exercise 7(d) now answers "True, by a theorem proved in a later lesson" and says that the theorem is not assumed here and that its proof uses this lesson; the part within reach (index a prime power) is still proved in the solution. Connections says the same.
3. Front matter `assumes` reasons, nit. Fixed: the product formula now names Exercise 20(a); [[grp.products.internal-direct-product]] now names the Connections section, the front-matter connection and the solution of Exercise 4 (which passes from an internal to an external direct product), not Exercise 3; [[grp.zoo.s4]] now names Exercise 5, whose solution now cites it for the normal subgroups of $S_4$; the second isomorphism theorem now names its part 1 in the proof of the theorem on iterated products.
4. `x.grp.products.internal-semidirect-product.08` (b), gap. To show $\rho\sigma \notin E$ the solution ruled out only the reflections of $E$. Fixed: it now also rules out the rotations, since $\rho\sigma = \rho^l$ would make $\sigma = \rho^{l-1}$ a rotation.
5. `x.grp.products.internal-semidirect-product.06`, nit. The form `compute` did not fit part (a), a proof. Fixed: the form is now `prove` (marking `judged`, as since round 1); parts (b) and (c) keep their definite answers.
6. Check record, nit. The paragraph on what `script` covers omitted Exercise 6(a), a general argument no script checks. Fixed: the paragraph below now says that in Exercise 6 the mark covers the answers to (b) and (c), and that 6(a) is checked by the attack only.
7. `grp.products.eg-affine-maps`, nit. The example used an idempotent endomorphism without naming the theorem it applies. Fixed: it now cites the retraction criterion [[grp.products.semidirect-by-retraction]].

**Script.** `checks/internal_semidirect_product.py` builds each finite group by closure from generators (permutations composed right to left, matrices over $\mathbb{F}_3$ and $\mathbb{F}_5$, and $C_n \rtimes_t C_m$ by its rule), finds all subgroups, normal subgroups and complements by brute force, and asserts the concrete claims of the units marked `script`:

- the pair (the factorisations in $S_3$ and $C_6$, the rule $c^{i + (-1)^j k} t^{j+l}$ on all $36$ products, the sample product);
- the examples on $S_4$ and $A_4$ (the decompositions, $\varphi_\sigma(y_j) = y_{\sigma(j)}$ for all six $\sigma$, the action of $c$, faithfulness), on $D_4$ (both decompositions, the products of $r$ and $s$, the action of $s$ on $V$) and the non-examples $C_4$, $C_9$, $Q_8$;
- the witnesses of the false statements on lifting quotients, trivial intersection, subgroups of a semidirect product and exact factorisations (including the normal subgroups of $S_4$);
- the answers to Exercises 1, 5, 6, 10, 12, 13, 14, 15(b), 17, 18, 19 and 20, including the counts of complements and of their conjugacy classes, the five idempotent endomorphisms of $S_3$, and the action of $x$ on $Q_8$.

In Exercises 15, 19 and 20 the mark `script` covers the concrete claims only: the witness of 15(b); the table of 19(a), the invariants that separate the five groups, and the kernels of the actions in 19(c); and in 20 the products of $\pm i, \pm j, \pm k$, the order and action of $x$, the normal subgroups, the absence of a complement of $Z$ and the isomorphism $SL_2(\mathbb{F}_3)/Z \cong A_4$. The general arguments 15(a), (c), (d), 19(b) and 20(b), (c) are checked by the attack only. The same holds for Exercise 6: its mark `script` covers the answers to (b) and (c), and the general argument 6(a) is checked by the attack only. The script also asserts the new concrete claims added in round 1 (objections 4, 5, 10, 13, 14 and 15).

It also checks instances only, which do not earn the mark `script`: the decomposition of $S_n$ for $n = 2, \dots, 5$; for the false statement on non-simple groups, the concrete claims about $C_4$, $Q_8$, $S_3$ and $D_4$ (the unit also argues about all cyclic groups of prime-power order and about minimality, which no script checks); for Exercise 7, the witnesses $C_4$ and $Q_8$; and for the example of $GL_n$ and Exercise 9, the decomposition of $GL_2(\mathbb{F}_3)$, that its only normal subgroup of order $2$ is $\lbrace \pm I \rbrace \subseteq SL_2(\mathbb{F}_3)$, and that the centraliser of $SL_2(\mathbb{F}_5)$ in $GL_2(\mathbb{F}_5)$ is the scalars. The general statements, proofs and the solutions of Exercises 2, 3, 4, 8, 9, 11, 16 and 21 are not checked by any script.
