---
id: lesson.grp.cosets.normal-calculus
title: Working with normal subgroups, and why normality is not transitive
cluster: grp.cosets
state: draft
assumes:
  - id: grp.foundations.subgroup
    reason: "Used throughout; for instance part 3 of the theorem on a subgroup times a normal subgroup needs H ∩ N to be a subgroup of H, and Exercise 11(b) that V_4 is a subgroup of A_4."
  - id: grp.foundations.intersection-of-subgroups
    reason: "Part 1 of Proof A on intersections, products and joins, and part 3 of the proof that normal subgroups meeting only in the identity commute, start from the fact that an intersection of subgroups is a subgroup."
  - id: grp.foundations.generated-subgroup
    reason: "The joins in the theorem on intersections, products and joins, and the cyclic subgroups to which part 3 of the theorem on permuting subgroups and Exercise 16 reduce, are generated subgroups."
  - id: grp.foundations.join-of-subgroups
    reason: "The joins of part 2 to part 4 of the theorem on intersections, products and joins are joins of subgroups in this sense."
  - id: grp.foundations.subgroups-of-cyclic
    reason: "Both proofs that subgroups of a cyclic normal subgroup are normal, and Exercise 18(b), use that every subgroup of a cyclic group ⟨c⟩ is ⟨c^d⟩ for some d ≥ 0, with one subgroup of each order dividing a finite order."
  - id: grp.foundations.commuting-coprime-orders
    reason: "The example of an element of order 15 and Exercise 7 use that commuting elements of coprime orders m and n have a product of order mn."
  - id: grp.foundations.cyclic-group
    reason: "Exercise 7(b) concludes that a group of order 15 with an element of order 15 is cyclic."
  - id: grp.cosets.set-product-laws
    reason: "Part 3 of the proof on permuting subgroups and Exercise 15(a) take inverses of set products, (ST)^{-1} = T^{-1} S^{-1}; Exercise 6 regroups N_1 ⋯ N_m = (N_1 ⋯ N_{m-1}) N_m."
  - id: grp.cosets.coset
    reason: "The proof on permuting subgroups writes HK as the union of the left cosets hK and KH as the union of the right cosets Kh."
  - id: grp.cosets.lagrange
    reason: "Part 3 of the theorem on normal subgroups meeting only in the identity, the minimality claim of the false statement on normal products, and Exercises 7, 9, 11 and 18, use that the order of a subgroup of a finite group divides the order of the group."
  - id: grp.cosets.prime-order-cyclic
    reason: "The example of an element of order 15 uses that every non-identity element of a group of prime order has that order; the solution of Exercise 18(b) uses that a group of prime order is cyclic."
  - id: grp.cosets.index-multiplicative
    reason: "Exercise 9(b) uses the tower law for N ≤ HN ≤ G."
  - id: grp.cosets.prime-index-maximal
    reason: "Exercise 12(d) uses that a subgroup of prime index is maximal."
  - id: grp.cosets.coprime-orders-meet-trivially
    reason: "Part 3 of the theorem on normal subgroups meeting only in the identity and Exercise 7(a) are this corollary for two normal subgroups; both re-derive it in place from Lagrange's theorem."
  - id: grp.cosets.product-fibres
    reason: "Exercise 8 uses that hk = h'k' holds exactly when h' = hx and k' = x^{-1} k for some x in H ∩ K."
  - id: grp.cosets.product-formula
    reason: "Products of finite subgroups are counted as |HK| = |H||K| / |H ∩ K|, for instance in the example of HN in S_4, the minimality claim of the false statement on normal products and Exercises 1, 3, 6 and 15; Exercise 9(a) uses part 1, that HK is a union of [H : H ∩ K] cosets of K."
  - id: grp.cosets.product-is-subgroup
    reason: "The preamble, Proof A on intersections, products and joins, and the proofs on a subgroup times a normal subgroup and on maximal permutable subgroups use that HK is a subgroup, and then the join, exactly when HK = KH."
  - id: grp.cosets.join-of-permuting-family
    reason: "Part 3 of Proof A on intersections, products and joins reads off the join of a family of normal subgroups from this theorem, since normal subgroups permute in pairs; Exercise 6(c) extends Exercise 6(a) to subgroups that permute in pairs."
  - id: grp.cosets.dedekind-law
    reason: "The proof that the normal subgroups form a modular lattice applies Dedekind's law H(K ∩ L) = HK ∩ L for H ≤ L."
  - id: grp.cosets.modular-identity-for-permuting-subgroups
    reason: "The remark after the theorem on the modular lattice of normal subgroups says that when M permutes with N ≤ L the products NM and N(M ∩ L) are joins, which is this theorem."
  - id: grp.cosets.false-one-sided-containment
    reason: "The remark after the proof on maximal permutable subgroups uses this witness: in an infinite group, g M g^{-1} ⊆ M for one g need not be an equality."
  - id: grp.cosets.conjugate-subgroup
    reason: "The proofs on maximal permutable subgroups and on subgroups of cyclic normal subgroups, and Exercise 11(a), use that g H g^{-1} is a subgroup with the same order as H, and that conjugation by g is a product-preserving bijection."
  - id: grp.cosets.conjugation-preserves-structure
    reason: "Proof A on intersections, products and joins uses part 2, g(xy)g^{-1} = (g x g^{-1})(g y g^{-1}); Proof B on cyclic normal subgroups and Exercise 16 use part 3 on powers; Exercise 5 uses part 4 on orders; the proof on maximal permutable subgroups and Exercise 15 use part 7 on conjugating sets."
  - id: grp.cosets.conjugation-respects-meets-and-joins
    reason: "Proof B of the theorem on intersections, products and joins uses that conjugation carries intersections to intersections and joins to joins."
  - id: grp.cosets.normal-subgroup
    reason: "Every proof tests normality by one of its numbered equivalent conditions: 1, g N g^{-1} = N for all g; 2, g N g^{-1} ⊆ N for all g; 3, gN = Ng for all g; 5, N is a union of conjugacy classes."
  - id: grp.cosets.move-past-normal
    reason: "The proof that a subgroup times a normal subgroup permutes moves h past n as hn = (h n h^{-1}) h."
  - id: grp.cosets.abelian-all-normal
    reason: "The pair, the definition of Dedekind groups, the false statements on transitivity and on normal products, and Exercises 4, 18 and 21 use that every subgroup of an abelian group is normal in it."
  - id: grp.cosets.normality-on-generators
    reason: "The example of an element of order 15 and Exercise 20 check normality on generators, in a finite group."
  - id: grp.cosets.unique-subgroup-of-its-order-normal
    reason: "The solution of Exercise 11 compares its argument with this theorem."
  - id: grp.cosets.eg-classes-of-small-groups
    reason: "The pair reads off the classes of D_4, and the false statement on transitivity reuses them."
  - id: grp.cosets.eg-classes-of-dn
    reason: "Exercise 20 conjugates in D_n by r^j s r^{-j} = r^{2j} s and s r^k s^{-1} = r^{-k}."
  - id: grp.cosets.eg-normal-subgroups-of-s4
    reason: "The examples in S_4, the false statement on normal products and Exercise 4 use that the normal subgroups of S_4 are {e}, V_4, A_4 and S_4."
  - id: x.grp.cosets.normal-subgroups.02
    reason: "Its lists of the normal subgroups of D_4 and of Q_8 are used in the definition of Dedekind groups, the examples on D_4 and on lattices, the false statement on normal products and Exercise 16."
  - id: x.grp.cosets.normal-subgroups.07
    reason: "The pair and Exercises 4 and 14 use that the normal subgroups of A_4 are {e}, V_4 and A_4."
  - id: x.grp.cosets.normal-subgroups.18
    reason: "Its list of the normal subgroups of D_n (the subgroups of the rotations, D_n, and for even n the two subgroups ⟨r^2, s⟩ and ⟨r^2, rs⟩) is used in Exercises 3, 18 and 20 and, for S_3 = D_3, in the false statement on normal products."
  - id: grp.classification.order-up-to-7
    reason: "The minimality claims of the false statements on transitivity and on normal products, the definition of Dedekind groups and Exercise 13(a) use that every group of order at most 7 is abelian or S_3."
  - id: grp.classification.order-8
    reason: "The false statement on transitivity uses the list of the five groups of order 8 to say that D_4 is the only witness of that order."
  - id: grp.classification.order-up-to-15
    reason: "The minimality claim of the false statement on permutable subgroups and Exercise 18 use the list of groups of order at most 15."
  - id: grp.products.direct-product
    reason: "Exercises 16 and 17 work in direct products Q_8 × A and Q_8 × C_n."
  - id: grp.products.crt
    reason: "Exercise 16 solves k ≡ 3 (mod 4) and k ≡ 1 (mod m) for odd m by the Chinese remainder theorem."
  - id: grp.zoo.q8
    reason: "Q_8 = {±1, ±i, ±j, ±k}, its six subgroups and its products ij = k, ji = -k are used in the definition of Dedekind groups, the lattices example and Exercises 12, 13, 16 and 17."
  - id: grp.zoo.dn
    reason: "D_n has order 2n, with r of order n and s with s r s^{-1} = r^{-1}; D_4 is labelled as in the lesson on normal subgroups."
  - id: grp.zoo.q-and-q-mod-z
    reason: "The remark after the theorem on maximal permutable subgroups uses that the rationals under addition have no maximal subgroup."
  - id: grp.cosets.eg-factorisations-of-s4
    reason: "The remark after the theorem on permuting subgroups and the false statement on normal products use the factorisation S_4 = DS of this example."
  - id: grp.zoo.dic3
    reason: "Exercise 18 lists the subgroups of the dicyclic group of order 12."
techniques: [tech.trap-a-commutator-in-two-normal-subgroups, tech.multiply-by-a-normal-subgroup, tech.show-normal-by-uniqueness, tech.pass-through-a-characteristic-subgroup, tech.define-the-smallest-such-object, tech.search-the-small-groups-first, tech.test-against-infinite-groups, tech.ask-for-the-converse, tech.drop-a-hypothesis, tech.tabulate-and-guess, tech.compare-sizes-to-force-equality]
connections:
  - from: grp.cosets.permutable-subgroups
    rel: generalises
    to: grp.cosets.subgroup-times-normal
    reason: "A normal subgroup permutes with every subgroup, which is part 1 of the theorem on a subgroup times a normal subgroup; the group of order 16 in the false statement on permutable subgroups shows that permutable is strictly weaker than normal."
  - from: grp.cosets.dedekind-group
    rel: uses
    to: grp.zoo.q8
    reason: "Q_8 is the smallest non-abelian group in which every subgroup is normal, and every Hamiltonian group contains it."
  - from: grp.cosets.normal-intersection-and-product
    rel: specialises
    to: grp.cosets.join-of-permuting-family
    reason: "Normal subgroups permute in pairs, so the description of the join of a pairwise permuting family applies to every family of normal subgroups; what is added here is that the join is again normal."
  - from: grp.cosets.normal-lattice-modular
    rel: specialises
    to: grp.cosets.modular-identity-for-permuting-subgroups
    reason: "When N ≤ L and M are normal, M permutes with N and the products NM and N(M ∩ L) are joins, so the identity between joins for permuting subgroups becomes the modular law in the lattice of normal subgroups."
  - from: grp.cosets.normal-intersection-and-product
    rel: specialises
    to: grp.order.normal-subgroup-lattice
    reason: "Parts 1, 3 and 4 say that the normal subgroups form a complete sublattice of the lattice of subgroups, the case of the inner automorphisms in that theorem."
  - from: grp.cosets.subgroup-of-normal-cyclic
    rel: specialises
    to: grp.homs.characteristic-subgroup
    reason: "Every subgroup of a cyclic group is characteristic in it, since an automorphism preserves order and index; a characteristic subgroup of a normal subgroup is normal. Proof A here is that argument for cyclic groups."
  - from: grp.cosets.subgroup-times-normal
    rel: illuminates
    to: grp.homs.second-isomorphism
    reason: "The three facts HN is a subgroup, N is normal in HN, and H ∩ N is normal in H are exactly what is needed to state that HN/N is isomorphic to H/(H ∩ N); Exercise 9 counts both sides."
  - from: grp.cosets.disjoint-normals-commute
    rel: illuminates
    to: grp.series.minimal-normal-subgroups-commute
    reason: "Two different minimal normal subgroups meet only in the identity, so they commute elementwise by this theorem; Exercise 19 proves it."
  - from: grp.cosets.false-normality-transitive
    rel: illuminates
    to: grp.series.subnormal-subgroup
    reason: "Because normality is not transitive, a chain K ⊴ N ⊴ G defines a weaker relation, subnormality, which is transitive by construction."
checks:
  scripts: [checks/normal_calculus.py]
  attack: {date: 2026-12-05, objections: 17, open: 0, note: "two rounds: round 1 read the whole lesson (8 objections: 1 gap, 2 unclear, 5 nit); round 2 the changed units, the preamble and the assumes (9 objections: 2 unclear, 7 nit); all 17 resolved; no error of mathematics found"}
---

# Working with normal subgroups, and why normality is not transitive

Throughout, $G$ is a group with identity $e$. For a subset $S$ and $g \in G$, $g S g^{-1} = \lbrace g s g^{-1} : s \in S \rbrace$, and products of subsets are set products, $AB = \lbrace ab : a \in A,\ b \in B \rbrace$. A subgroup $N$ is normal, $N \trianglelefteq G$, when it satisfies the equivalent conditions of [[grp.cosets.normal-subgroup]]; this lesson uses four of them, and cites them by their numbers in that unit: (1) $g N g^{-1} = N$ for every $g \in G$; (2) $g N g^{-1} \subseteq N$ for every $g$; (3) $gN = Ng$ for every $g$; (5) $N$ is a union of conjugacy classes of $G$. Two subgroups $H$ and $K$ **permute** if $HK = KH$; this is an equality of sets, and it holds exactly when $HK$ is a subgroup, which is then the join $\langle H, K \rangle$ ([[grp.cosets.product-is-subgroup]]). Permutations compose right to left, $(\sigma\tau)(i) = \sigma(\tau(i))$. $D_n$ has order $2n$, with a rotation $r$ of order $n$ and a reflection $s$ with $s r s^{-1} = r^{-1}$; in $D_4$ the labels are those of the lesson on normal subgroups: the corners of a square are $1, 2, 3, 4$ in order, $r = (1\,2\,3\,4)$ and $s = (2\,4)$, so that $r^2 = (1\,3)(2\,4)$, $r^2 s = (1\,3)$, $rs = (1\,2)(3\,4)$ and $r^3 s = (1\,4)(2\,3)$.

## Two cases first

<!-- unit: kind=pair id=grp.cosets.pair-reflection-in-d4-and-double-transposition-in-a4 check=attacked,script -->
**Two towers of three subgroups.**

*Case 1: a reflection in $D_4$.* Let $V = \lbrace e, r^2, s, r^2 s \rbrace = \lbrace e, (1\,3)(2\,4), (2\,4), (1\,3) \rbrace$ and $K = \langle s \rangle = \lbrace e, (2\,4) \rbrace$. The group $V$ is abelian (each element is its own inverse and $r^2$ is central), so every subgroup of $V$ is normal in $V$ ([[grp.cosets.abelian-all-normal]]); in particular $K \trianglelefteq V$. The classes of $D_4$ are $\lbrace e \rbrace$, $\lbrace r^2 \rbrace$, $\lbrace r, r^3 \rbrace$, $\lbrace s, r^2 s \rbrace$ and $\lbrace rs, r^3 s \rbrace$ ([[grp.cosets.eg-classes-of-small-groups]]), and $V$ is the union of the first, second and fourth, so $V \trianglelefteq D_4$. But

$$r s r^{-1} = r (s r^{-1}) = r (r s) = r^2 s = (1\,3) \notin K ,$$

using $s r^{-1} = r s$, which is $s r s^{-1} = r^{-1}$ inverted and rearranged. So $K \trianglelefteq V \trianglelefteq D_4$, and $K$ is not normal in $D_4$.

*Case 2: a product of two transpositions in $A_4$.* Let $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, and $K = \lbrace e, (1\,2)(3\,4) \rbrace$. Again $V_4$ is abelian, so $K \trianglelefteq V_4$, and $V_4 \trianglelefteq A_4$ ([[x.grp.cosets.normal-subgroups.07]]). Conjugating by $(1\,2\,3)$ renames each entry $i$ of a cycle as its image under $(1\,2\,3)$:

$$(1\,2\,3)\,(1\,2)(3\,4)\,(1\,2\,3)^{-1} = (2\,3)(1\,4) \notin K .$$

So $K \trianglelefteq V_4 \trianglelefteq A_4$, and $K$ is not normal in $A_4$.

**Prompt.** In each case, $K$ is normal in the middle group and the middle group is normal in the whole group, and still $K$ is not normal in the whole group. Which conjugations does "$K$ is normal in the middle group" control, and which conjugation broke the tower? What does the middle group have that lets this happen?

<details>
<summary>What the two cases share</summary>

"$K \trianglelefteq V$" says only that conjugating by elements *of $V$* leaves $K$ in place. The conjugation that broke each tower was by an element outside the middle group: $r \notin V$ and $(1\,2\,3) \notin V_4$. Normality of $V$ in the whole group says that such a conjugation carries $V$ onto itself, but it may move the subgroups *inside* $V$ around: it carried $\langle s \rangle$ to $\langle r^2 s \rangle$, and $\langle (1\,2)(3\,4) \rangle$ to $\langle (1\,4)(2\,3) \rangle$, other subgroups of $V$ of the same order.

That is possible because in both cases the middle group has several subgroups of order $2$, all normal in it, which conjugation by the larger group can permute. When the small subgroup is the only one of its kind inside the middle group, for instance any subgroup of a cyclic middle group, conjugation has nowhere else to send it, and normality does pass up ([[grp.cosets.subgroup-of-normal-cyclic]]). The lesson collects the rules for combining normal subgroups that do hold, and the witnesses for those that fail.

</details>

## Statements

<!-- unit: kind=theorem id=grp.cosets.normal-intersection-and-product check=attacked -->
**Theorem (intersections, products and joins of normal subgroups).** Let $G$ be any group.

1. If $(N_i)_{i \in I}$ is a non-empty family of normal subgroups of $G$, then $\bigcap_{i \in I} N_i$ is a normal subgroup of $G$.
2. If $N, M \trianglelefteq G$, then $NM = MN$; so $NM$ is a subgroup, it is the join of $N$ and $M$, and $NM \trianglelefteq G$.
3. If $(N_i)_{i \in I}$ is a non-empty family of normal subgroups of $G$, any two members permute, and the join $\bigl\langle \bigcup_i N_i \bigr\rangle$ is the set of all products $n_1 n_2 \cdots n_k$ with $k \ge 1$, $n_j \in N_{i_j}$, and the indices $i_1, \dots, i_k$ distinct. This join is normal in $G$. For a finite family $N_1, \dots, N_m$ the join is the product set $N_1 N_2 \cdots N_m$.
4. Hence the normal subgroups of $G$, ordered by inclusion, form a **complete lattice**: every set $\mathcal{S}$ of normal subgroups has a greatest lower bound and a least upper bound among the normal subgroups. For non-empty $\mathcal{S}$ they are the intersection and the join of the members of $\mathcal{S}$, the same as in the lattice of all subgroups; for empty $\mathcal{S}$ they are $G$ and $\lbrace e \rbrace$.

No finiteness is assumed. The family in parts 1 and 3 may be infinite; each element of the join still involves only finitely many members.

<!-- unit: kind=theorem id=grp.cosets.subgroup-times-normal check=attacked -->
**Theorem (a subgroup times a normal subgroup).** Let $H \le G$ and $N \trianglelefteq G$.

1. $hN = Nh$ for every $h \in H$, and $HN = NH$; so $HN$ is a subgroup of $G$, the join of $H$ and $N$.
2. $N \trianglelefteq HN$.
3. $H \cap N \trianglelefteq H$.
4. If $H$ is normal as well, then $HN \trianglelefteq G$ (part 2 of [[grp.cosets.normal-intersection-and-product]]).

Only one of the two factors needs to be normal for $HN$ to be a subgroup; if both are normal, $HN$ is normal; and $HN$ can be normal with neither factor normal ([[grp.cosets.false-normal-product-has-normal-factor]]). $H$ need not be normal in $HN$ ([[grp.cosets.eg-hn-in-s4]]), and $H \cap N$ need not be normal in $G$ ([[grp.cosets.false-intersection-with-normal-is-normal]]). No finiteness is assumed. When $H$ and $N$ are finite, $|HN| = |H||N| / |H \cap N|$ by [[grp.cosets.product-formula]].

<!-- unit: kind=theorem id=grp.cosets.permutable-subgroups check=attacked -->
**Definition and theorem (permuting and permutable subgroups).** Let $H, K \le G$.

1. If $hK = Kh$ for every $h \in H$, then $H$ and $K$ permute. The hypothesis $hK = Kh$ holds when every element of $H$ commutes with every element of $K$, and when $K \trianglelefteq G$. When instead $H \trianglelefteq G$, the hypothesis may fail, but the same argument with the letters exchanged ($kH = Hk$ for every $k \in K$) still gives $HK = KH$.
2. A subgroup $H$ of $G$ is **permutable** in $G$ (some authors say *quasinormal*) if it permutes with every subgroup of $G$. By part 1, every normal subgroup is permutable. The converse is false ([[grp.cosets.false-permutable-is-normal]]).
3. To test whether $H$ is permutable it is enough to test the cyclic subgroups: if $H \langle k \rangle = \langle k \rangle H$ for every $k \in G$, then $HK = KH$ for every $K \le G$.

The condition in part 1 is sufficient and not necessary, in either direction. In $S_4$ let $D$ be the symmetries of the square with corners $1, 2, 3, 4$ in order, of order $8$, and $S$ the permutations fixing $4$; then $S_4 = DS = SD$ ([[grp.cosets.eg-factorisations-of-s4]]), so $D$ and $S$ permute. But $(1\,2\,3\,4) S$ is the set of permutations sending $4$ to $1$, while $S (1\,2\,3\,4)$ is the set of those sending $3$ to $4$; and $(1\,2) D \ne D (1\,2)$, since $(1\,2)(1\,3)(1\,2)^{-1} = (2\,3) \notin D$ shows $(1\,2) D (1\,2)^{-1} \ne D$.

<!-- unit: kind=theorem id=grp.cosets.maximal-permutable-normal check=attacked -->
**Theorem (a maximal subgroup that permutes with its conjugates is normal).** Let $M$ be a **maximal subgroup** of $G$: $M \ne G$, and no subgroup lies strictly between $M$ and $G$. If $M$ permutes with each of its conjugates $g M g^{-1}$, $g \in G$, then $M \trianglelefteq G$. In particular, a maximal subgroup that is permutable is normal.

No finiteness is assumed, either of $G$ or of the index of $M$. The hypothesis is only about the conjugates of $M$, which is weaker than permutability. Maximality cannot be dropped: the subgroup of order $2$ in [[grp.cosets.false-permutable-is-normal]] is permutable and not normal. (Some groups, such as the rationals under addition, have no maximal subgroups at all ([[grp.zoo.q-and-q-mod-z]]); then the theorem says nothing.)

<!-- unit: kind=theorem id=grp.cosets.normal-lattice-modular check=attacked -->
**Theorem (the normal subgroups form a modular lattice).** Let $N$, $M$, $L$ be normal subgroups of $G$ with $N \le L$. Then

$$N(M \cap L) = NM \cap L .$$

In the lattice of normal subgroups, where the meet is the intersection and the join is the product (part 2 of [[grp.cosets.normal-intersection-and-product]]), this is the **modular law**: $N \vee (M \wedge L) = (N \vee M) \wedge L$ whenever $N \le L$. As an identity of sets it holds for any subgroups $N \le L$ and any subgroup $M$, by Dedekind's law ([[grp.cosets.dedekind-law]]); when $M$ permutes with $N$, the products $NM$ and $N(M \cap L)$ are subgroups (the second because it equals $NM \cap L$), so they are the joins $N \vee M$ and $N \vee (M \cap L)$, and the identity is the modular law $N \vee (M \wedge L) = (N \vee M) \wedge L$ for this triple in the lattice of all subgroups ([[grp.cosets.modular-identity-for-permuting-subgroups]]). The lattice of normal subgroups need not be **distributive**: in $D_4$, $N \cap (MK) \ne (N \cap M)(N \cap K)$ for some normal $N$, $M$, $K$ ([[grp.cosets.eg-normal-subgroup-lattices]]).

<!-- unit: kind=theorem id=grp.cosets.normality-is-relative check=attacked -->
**Theorem (normality is relative to the ambient group).**

1. If $N \trianglelefteq G$ and $N \le H \le G$, then $N \trianglelefteq H$.
2. Equivalently: if $K \le H \le G$ and $K$ is not normal in $H$, then $K$ is not normal in $G$.
3. The reverse passage fails: $K \trianglelefteq N$ and $N \trianglelefteq G$ do not give $K \trianglelefteq G$ ([[grp.cosets.false-normality-transitive]]).

Normality is a relation between a subgroup and a group containing it, not a property of the subgroup alone; part 1 says it can be restricted to an intermediate group, part 3 that it cannot be extended along a chain.

<!-- unit: kind=theorem id=grp.cosets.disjoint-normals-commute check=attacked -->
**Theorem (normal subgroups that meet only in the identity commute).** Let $N, M \trianglelefteq G$.

1. For all $n \in N$ and $m \in M$, the element $n m n^{-1} m^{-1}$ lies in $N \cap M$.
2. If $N \cap M = \lbrace e \rbrace$, then $nm = mn$ for all $n \in N$ and $m \in M$.
3. In particular, if $N$ and $M$ are finite of coprime orders, they commute elementwise.

Both subgroups must be normal: [[grp.cosets.false-disjoint-subgroups-commute]] has one normal and one not. No finiteness is assumed in parts 1 and 2.

<!-- unit: kind=theorem id=grp.cosets.subgroup-of-normal-cyclic check=attacked -->
**Theorem (subgroups of a cyclic normal subgroup are normal).** Let $C$ be a cyclic normal subgroup of $G$, finite or infinite. Then every subgroup of $C$ is normal in $G$.

Cyclic cannot be weakened to abelian: $V_4 \trianglelefteq S_4$ is abelian and its subgroup $\langle (1\,2)(3\,4) \rangle$ is not normal in $S_4$ ([[x.grp.cosets.normal-calculus.04]]).

<!-- unit: kind=definition id=grp.cosets.dedekind-group check=attacked,script -->
**Definition (Dedekind and Hamiltonian groups).** A group is a **Dedekind group** if every subgroup of it is normal. A non-abelian Dedekind group is a **Hamiltonian group**.

- Every abelian group is a Dedekind group ([[grp.cosets.abelian-all-normal]]).
- $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ is Hamiltonian: its six subgroups $\lbrace 1 \rbrace$, $\lbrace \pm 1 \rbrace$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$, $Q_8$ are normal ([[x.grp.cosets.normal-subgroups.02]]), and $ij = k \ne -k = ji$. It is the smallest: every group of order less than $8$ is abelian or $S_3$ ([[grp.classification.order-up-to-7]]), and $S_3$ has the subgroup $\langle (1\,2) \rangle$, which is not normal.
- In a Dedekind group any two subgroups permute (part 1 of [[grp.cosets.permutable-subgroups]]), and normality is transitive, since every subgroup is normal.
- *The classification, stated here without proof.* A group is Hamiltonian if and only if it is isomorphic to $Q_8 \times E \times B$, where $E$ is an abelian group in which $x^2 = e$ for every $x$ and $B$ is an abelian group in which every element has odd order. The proof is in [[grp.nilpotent.dedekind-groups]]; Exercise 16 proves that every group of this form is Hamiltonian, and Exercise 17 tests the other direction on $Q_8 \times C_n$.

## Proofs

<!-- unit: kind=proof id=grp.cosets.normal-intersection-and-product.proof-conjugate-each-factor of=grp.cosets.normal-intersection-and-product check=attacked -->
**Proof A of the theorem on intersections, products and joins: conjugate each factor.**

*Idea.* Conjugation by $g$ preserves products, so the conjugate of a product of elements of normal subgroups is the product of their conjugates, each in the same subgroup as before; and $NM = MN$ because $nM = Mn$.

*Part 1.* Write $D = \bigcap_i N_i$. It is a subgroup, as an intersection of subgroups ([[grp.foundations.intersection-of-subgroups]]). Let $g \in G$ and $x \in D$. For each $i$, $x \in N_i$ and $N_i \trianglelefteq G$, so $g x g^{-1} \in N_i$ by condition 2 of [[grp.cosets.normal-subgroup]]. Hence $g x g^{-1} \in D$, and $D \trianglelefteq G$ by the same condition.

*Part 2.* For $n \in N$, condition 3 of [[grp.cosets.normal-subgroup]] for $M$ gives $nM = Mn$. So

$$NM = \bigcup_{n \in N} nM = \bigcup_{n \in N} Mn = MN .$$

By [[grp.cosets.product-is-subgroup]], $NM$ is a subgroup and is the join of $N$ and $M$. For $g \in G$, $n \in N$, $m \in M$, part 2 of [[grp.cosets.conjugation-preserves-structure]] gives

$$g (nm) g^{-1} = (g n g^{-1})(g m g^{-1}) ,$$

and the two factors lie in $N$ and in $M$; so $g (nm) g^{-1} \in NM$, and $NM \trianglelefteq G$.

*Part 3.* By part 2 any two members of the family permute, so [[grp.cosets.join-of-permuting-family]] applies: its statement 3 is the description of the join given here, and its statement 2 gives the finite case. For normality, let $g \in G$ and let $x = n_1 \cdots n_k$ be an element of the join as described. Then

$$g x g^{-1} = (g n_1 g^{-1})(g n_2 g^{-1}) \cdots (g n_k g^{-1}) ,$$

by part 2 of [[grp.cosets.conjugation-preserves-structure]] applied $k - 1$ times; each factor $g n_j g^{-1}$ lies in the same $N_{i_j}$ as $n_j$, and the indices are still distinct. So $g x g^{-1}$ is again such a product, and the join is normal.

*Part 4.* Let $\mathcal{S}$ be a non-empty set of normal subgroups. Its intersection $D$ is normal by part 1. A subgroup contained in every member of $\mathcal{S}$ is contained in $D$, so $D$ is the greatest lower bound of $\mathcal{S}$ among all subgroups, and, being normal, also among the normal ones. Its join $J$ is normal by part 3, and every subgroup containing all members of $\mathcal{S}$ contains $J$ ([[grp.foundations.join-of-subgroups]]); so $J$ is the least upper bound of $\mathcal{S}$ among all subgroups and among the normal ones. For empty $\mathcal{S}$, every normal subgroup is a lower bound and an upper bound; the greatest is $G$ and the least is $\lbrace e \rbrace$, both normal. $\blacksquare$

*Uses.* [[grp.foundations.intersection-of-subgroups]], [[grp.foundations.join-of-subgroups]], [[grp.cosets.normal-subgroup]], [[grp.cosets.product-is-subgroup]], [[grp.cosets.join-of-permuting-family]], [[grp.cosets.conjugation-preserves-structure]].
*Packaging.* Direct, part by part.

<!-- unit: kind=proof id=grp.cosets.normal-intersection-and-product.proof-conjugate-the-join of=grp.cosets.normal-intersection-and-product check=attacked -->
**Proof B of the normality in parts 1 to 3: conjugate the intersection and the join as wholes.**

*Idea.* Conjugation by $g$ carries intersections to intersections and joins to joins. If it fixes each member of a family, it fixes their intersection and their join, without looking at a single element.

Let $(N_i)_{i \in I}$ be a non-empty family of normal subgroups and $g \in G$. By [[grp.cosets.conjugation-respects-meets-and-joins]],

$$g \Bigl(\bigcap_i N_i\Bigr) g^{-1} = \bigcap_i g N_i g^{-1} = \bigcap_i N_i, \qquad g \Bigl\langle \bigcup_i N_i \Bigr\rangle g^{-1} = \Bigl\langle \bigcup_i g N_i g^{-1} \Bigr\rangle = \Bigl\langle \bigcup_i N_i \Bigr\rangle ,$$

using $g N_i g^{-1} = N_i$ (condition 1 of [[grp.cosets.normal-subgroup]]) in the second step of each. So the intersection and the join satisfy condition 1. The join of two normal subgroups $N$ and $M$ is in particular normal; that this join is the set $NM$ still needs $NM = MN$, as in Proof A. $\blacksquare$

*Uses.* [[grp.cosets.conjugation-respects-meets-and-joins]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof A works with elements and gets more: an explicit description of the join as a set of finite products, which is what makes counting possible (Exercise 6). Proof B never looks inside a subgroup; it uses only that conjugation by $g$ is a bijection of $G$ preserving products, so it maps the lattice of subgroups to itself preserving meets and joins. That is why Proof B generalises: the same two lines show that the subgroups fixed by any set of automorphisms of $G$, for example the characteristic subgroups, are closed under intersections and joins ([[grp.order.normal-subgroup-lattice]]). The ideas differ: one pushes $g$ through a product of elements, the other through a lattice operation.

<!-- unit: kind=proof id=grp.cosets.subgroup-times-normal.proof-move-n-across-h of=grp.cosets.subgroup-times-normal check=attacked -->
**Proof of the theorem on a subgroup times a normal subgroup.**

*Idea.* An element of $N$ can be moved across $h$ at the price of conjugating it: $hn = (h n h^{-1}) h$. So $HN = NH$, and the rest is restriction of conjugators.

*Part 1.* Let $h \in H$ and $n \in N$. By [[grp.cosets.move-past-normal]], $hn = n' h$ with $n' = h n h^{-1} \in N$, so $hN \subseteq Nh$; and $nh = h n''$ with $n'' = h^{-1} n h \in N$, so $Nh \subseteq hN$. Taking the union over $h \in H$, $HN = \bigcup_h hN = \bigcup_h Nh = NH$. By [[grp.cosets.product-is-subgroup]], $HN$ is a subgroup and the join of $H$ and $N$.

*Part 2.* $N \le HN \le G$ and $N \trianglelefteq G$, so $N \trianglelefteq HN$ by part 1 of [[grp.cosets.normality-is-relative]].

*Part 3.* $H \cap N$ is a subgroup of $H$. Let $h \in H$ and $x \in H \cap N$. Then $h x h^{-1} \in H$, because $H$ is a subgroup containing $h$ and $x$, and $h x h^{-1} \in N$, because $N \trianglelefteq G$. So $h x h^{-1} \in H \cap N$, which is condition 2 of [[grp.cosets.normal-subgroup]] inside the group $H$.

*Part 4* is part 2 of [[grp.cosets.normal-intersection-and-product]]. $\blacksquare$

*Uses.* [[grp.cosets.move-past-normal]], [[grp.cosets.product-is-subgroup]], [[grp.cosets.normality-is-relative]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct.

Part 1 is also the case "$K \trianglelefteq G$" of part 1 of [[grp.cosets.permutable-subgroups]], with the roles of the letters changed; the proof below of that theorem uses the same union of cosets.

<!-- unit: kind=proof id=grp.cosets.permutable-subgroups.proof-union-of-cosets-both-ways of=grp.cosets.permutable-subgroups check=attacked -->
**Proof of the theorem on permuting and permutable subgroups.**

*Idea.* $HK$ is the union of the cosets $hK$ and $KH$ the union of the cosets $Kh$, over $h \in H$; if these agree one by one, the unions agree.

*Part 1.* $HK = \bigcup_{h \in H} hK$ and $KH = \bigcup_{h \in H} Kh$, directly from the definition of the set product. If $hK = Kh$ for each $h$, the two unions are equal. If every $h$ commutes with every $k \in K$, then $hk = kh$ gives $hK = Kh$. If $K \trianglelefteq G$, then $hK = Kh$ by condition 3 of [[grp.cosets.normal-subgroup]]. If $H \trianglelefteq G$, then $kH = Hk$ for every $k \in K$, and the same argument with the letters exchanged gives $KH = HK$.

*Part 2.* If $N \trianglelefteq G$ and $K \le G$, part 1 with $N$ in the place of $K$ (the normal factor) gives $KN = NK$. So $N$ permutes with every subgroup.

*Part 3.* Suppose $H \langle k \rangle = \langle k \rangle H$ for every $k \in G$, and let $K \le G$. For $k \in K$, $Hk \subseteq H \langle k \rangle = \langle k \rangle H \subseteq KH$. Taking the union over $k \in K$ gives $HK \subseteq KH$. Taking inverses preserves inclusion, and $(HK)^{-1} = K^{-1} H^{-1} = KH$ and $(KH)^{-1} = HK$, since a subgroup is its own inverse ([[grp.cosets.set-product-laws]], parts 3 and 5). So $KH = (HK)^{-1} \subseteq (KH)^{-1} = HK$, and $HK = KH$. $\blacksquare$

*Uses.* [[grp.cosets.coset]], [[grp.cosets.normal-subgroup]], [[grp.cosets.set-product-laws]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.cosets.maximal-permutable-normal.proof-product-with-a-conjugate of=grp.cosets.maximal-permutable-normal check=attacked -->
**Proof that a maximal subgroup permuting with its conjugates is normal.**

*Idea.* $M \cdot g M g^{-1}$ is a subgroup containing $M$, so by maximality it is $M$ or $G$. If it is $M$, then $g M g^{-1} \subseteq M$. If it is $G$, write $g$ as a product of an element of $g M g^{-1}$ and an element of $M$; the conjugate $g M g^{-1}$ then turns out to be a conjugate of $M$ by an element of $g M g^{-1}$ itself, which forces it to equal $M$ and the product to be $M$, not $G$.

Let $g \in G$ and put $M' = g M g^{-1}$, a subgroup of $G$ ([[grp.cosets.conjugate-subgroup]]). By hypothesis $M M' = M' M$, so $P = M M'$ is a subgroup ([[grp.cosets.product-is-subgroup]]), and it contains $M = Me$. Since $M$ is maximal, $P = M$ or $P = G$.

*Suppose $P = G$.* Then $M' M = M M' = G$, so $g = x m$ for some $x \in M'$ and $m \in M$. Since $m \in M$, $m M m^{-1} = M$, and so, by part 7 of [[grp.cosets.conjugation-preserves-structure]],

$$M' = g M g^{-1} = x (m M m^{-1}) x^{-1} = x M x^{-1} .$$

Conjugating both sides by $x^{-1}$ gives $x^{-1} M' x = M$. But $x \in M'$ and $M'$ is a subgroup, so $x^{-1} M' x = M'$. Hence $M' = M$, and then $G = P = M M = M$, which contradicts $M \ne G$. So this case does not occur.

*So $P = M$.* Then $M' \subseteq P = M$, that is, $g M g^{-1} \subseteq M$.

This holds for every $g \in G$, so $M \trianglelefteq G$ by condition 2 of [[grp.cosets.normal-subgroup]]. $\blacksquare$

*Uses.* [[grp.cosets.conjugate-subgroup]], [[grp.cosets.product-is-subgroup]], [[grp.cosets.conjugation-preserves-structure]], [[grp.cosets.normal-subgroup]].
*Packaging.* Case split on the two subgroups allowed by maximality; the second case is refuted by contradiction.

**Where finiteness would have crept in.** In the case $P = M$ the proof concludes only $g M g^{-1} \subseteq M$ for one $g$, and in an infinite group an inclusion of a conjugate need not be an equality ([[grp.cosets.false-one-sided-containment]]). The proof does not need equality: condition 2 asks for the inclusion for every $g$, and every $g$ was allowed. (For a maximal $M$ the inclusion is in fact an equality: $g M g^{-1} \subsetneq M$ would give $M \subsetneq g^{-1} M g$, so $g^{-1} M g = G$ by maximality, and then $M = G$.) The argument in the case $P = G$ uses no maximality at all: for any proper subgroup $H$ and any $g$, $G \ne H \cdot g H g^{-1}$ (Exercise 15).

<!-- unit: kind=proof id=grp.cosets.normal-lattice-modular.proof-apply-dedekind-law of=grp.cosets.normal-lattice-modular check=attacked -->
**Proof that the normal subgroups form a modular lattice.**

*Idea.* Dedekind's law is an identity of sets for any three subgroups with $N \le L$; for normal subgroups both sides are joins and meets in the lattice of normal subgroups.

By Dedekind's law ([[grp.cosets.dedekind-law]]), for subgroups $N \le L$ and any subgroup $M$,

$$N(M \cap L) = NM \cap L$$

as sets. Now let $N$, $M$, $L$ be normal. By part 1 of [[grp.cosets.normal-intersection-and-product]], $M \cap L$ is normal and is the meet $M \wedge L$ in the lattice of normal subgroups. By part 2, $N(M \cap L)$ and $NM$ are normal and are the joins $N \vee (M \wedge L)$ and $N \vee M$. So $NM \cap L$ is the meet $(N \vee M) \wedge L$, and the displayed identity reads $N \vee (M \wedge L) = (N \vee M) \wedge L$. $\blacksquare$

*Uses.* [[grp.cosets.dedekind-law]], [[grp.cosets.normal-intersection-and-product]].
*Packaging.* Direct: a special case read in lattice terms.

<!-- unit: kind=proof id=grp.cosets.normality-is-relative.proof-restrict-the-conjugators of=grp.cosets.normality-is-relative check=attacked -->
**Proof that normality restricts to intermediate subgroups.**

*Idea.* "For every $g \in G$" includes every $g \in H$.

*Part 1.* $N$ is a subgroup of $H$. For every $g \in G$, $g N g^{-1} = N$ (condition 1 of [[grp.cosets.normal-subgroup]]); in particular for every $g \in H$. That is condition 1 for $N$ inside the group $H$.

*Part 2.* It is the contrapositive of part 1, with $K$ in place of $N$: if $K$ were normal in $G$, then, as $K \le H \le G$, it would be normal in $H$.

*Part 3* is the false statement [[grp.cosets.false-normality-transitive]], with its witness. $\blacksquare$

*Uses.* [[grp.cosets.normal-subgroup]].
*Packaging.* Direct; part 2 by contraposition.

<!-- unit: kind=proof id=grp.cosets.disjoint-normals-commute.proof-commutator-lies-in-both of=grp.cosets.disjoint-normals-commute check=attacked -->
**Proof that normal subgroups meeting only in the identity commute.**

*Idea.* Bracket the element $n m n^{-1} m^{-1}$ in two ways: as $(n m n^{-1}) m^{-1}$ it is a conjugate of an element of $M$ times an element of $M$, and as $n (m n^{-1} m^{-1})$ it is an element of $N$ times a conjugate of an element of $N$.

*Part 1.* Let $c = n m n^{-1} m^{-1}$. Since $M \trianglelefteq G$, $n m n^{-1} \in M$, so $c = (n m n^{-1}) m^{-1} \in M$. Since $N \trianglelefteq G$, $m n^{-1} m^{-1} \in N$, so $c = n (m n^{-1} m^{-1}) \in N$. Hence $c \in N \cap M$.

*Part 2.* If $N \cap M = \lbrace e \rbrace$, part 1 gives $n m n^{-1} m^{-1} = e$; multiplying on the right by $m$ and then by $n$ gives $nm = mn$.

*Part 3.* Suppose $N$ and $M$ are finite of coprime orders. The intersection $N \cap M$ is a subgroup ([[grp.foundations.intersection-of-subgroups]]) contained in $N$ and in $M$, so a subgroup of each, and by Lagrange's theorem ([[grp.cosets.lagrange]]), applied in the finite groups $N$ and $M$, its order divides $|N|$ and divides $|M|$. Their only common positive divisor is $1$, so $N \cap M = \lbrace e \rbrace$, and part 2 applies. (This is the corollary on intersections of finite subgroups, `grp.cosets.coprime-orders-meet-trivially`, proved here in place.) $\blacksquare$

*Uses.* [[grp.cosets.normal-subgroup]], [[grp.foundations.intersection-of-subgroups]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

The first bracketing used only that $M$ is normal, the second only that $N$ is. In fact each used less: only that $n M n^{-1} \subseteq M$ for $n \in N$, and that $m N m^{-1} \subseteq N$ for $m \in M$. So parts 1 and 2 hold whenever each of $N$ and $M$ normalises the other; normality in $G$ is the usual way to get this. With one of them dropped, $c$ lies in only one of the two subgroups, and [[grp.cosets.false-disjoint-subgroups-commute]] shows that it need not be $e$.

<!-- unit: kind=proof id=grp.cosets.subgroup-of-normal-cyclic.proof-unique-subgroup-of-its-order of=grp.cosets.subgroup-of-normal-cyclic check=attacked -->
**Proof A that subgroups of a cyclic normal subgroup are normal: each is the only one of its kind.**

*Idea.* Conjugation by $g$ maps $C$ onto itself and preserves products, so it carries a subgroup of $C$ to a subgroup of $C$ of the same order and of the same index in $C$. A cyclic group has only one subgroup of each order (if finite) or of each index (if infinite).

Write $C = \langle c \rangle$ and let $H \le C$ and $g \in G$. Since $C \trianglelefteq G$, $g C g^{-1} = C$. By [[grp.cosets.conjugate-subgroup]], the map $\varphi(x) = g x g^{-1}$ is a bijection that preserves products, so it restricts to a bijection from $C$ onto $g C g^{-1} = C$ preserving products, and $\varphi(H) = g H g^{-1}$ is a subgroup of $C$ with $|\varphi(H)| = |H|$. Moreover $\varphi$ carries each left coset $xH$ with $x \in C$ to the left coset $\varphi(x) \varphi(H)$ in $C$, and this is a bijection between the cosets of $H$ in $C$ and those of $\varphi(H)$ in $C$, so the two have the same index in $C$.

*If $C$ is finite*, of order $n$, it has exactly one subgroup of each order dividing $n$ ([[grp.foundations.subgroups-of-cyclic]]). So $g H g^{-1}$, a subgroup of $C$ of order $|H|$, is $H$.

*If $C$ is infinite*, every subgroup of $C$ is $\langle c^d \rangle$ for some $d \ge 0$ ([[grp.foundations.subgroups-of-cyclic]]). For $d \ge 1$, $\langle c^d \rangle$ has exactly $d$ cosets in $C$, namely $c^i \langle c^d \rangle$ for $0 \le i < d$, by division with remainder of exponents; for $d = 0$ it is $\lbrace e \rbrace$, the only subgroup of order $1$. So distinct subgroups of $C$ have distinct indices or distinct orders, and $g H g^{-1}$, which has the same order and the same index in $C$ as $H$, is $H$.

In both cases $g H g^{-1} = H$ for every $g \in G$. $\blacksquare$

*Uses.* [[grp.cosets.conjugate-subgroup]], [[grp.foundations.subgroups-of-cyclic]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct, by cases on the order of $C$.

<!-- unit: kind=proof id=grp.cosets.subgroup-of-normal-cyclic.proof-conjugate-the-generator of=grp.cosets.subgroup-of-normal-cyclic check=attacked -->
**Proof B: conjugation acts on $C$ as a power map.**

*Idea.* $g c g^{-1}$ lies in $C$, so it is a power $c^k$; then conjugation by $g$ raises every element of $C$ to the power $k$, and every subgroup of $C$ is closed under powers.

Write $C = \langle c \rangle$, let $H \le C$ and $g \in G$. Since $C \trianglelefteq G$, $g c g^{-1} \in C$, so $g c g^{-1} = c^k$ for some integer $k$. By [[grp.foundations.subgroups-of-cyclic]], $H = \langle c^d \rangle$ for some $d \ge 0$. For every integer $t$, part 3 of [[grp.cosets.conjugation-preserves-structure]] gives

$$g (c^d)^t g^{-1} = (g c g^{-1})^{dt} = c^{kdt} = (c^d)^{kt} \in H .$$

So $g H g^{-1} \subseteq H$ for every $g$, and $H \trianglelefteq G$ by condition 2 of [[grp.cosets.normal-subgroup]]. $\blacksquare$

*Uses.* [[grp.foundations.subgroups-of-cyclic]], [[grp.cosets.conjugation-preserves-structure]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof B is shorter and needs no case split: it uses only that $g c g^{-1}$ lies in $C$, and it shows more, namely that conjugation by any $g$ acts on $C$ as the single power map $x \mapsto x^k$. Proof A never computes; it uses that the subgroup is determined by an invariant (its order, or its index in $C$) that every product-preserving bijection of $C$ onto itself respects. That is the idea that generalises: a subgroup of a normal subgroup $N$ that is the only one of its order in $N$, or more generally that every automorphism of $N$ fixes, is normal in $G$ (Exercise 11, and [[grp.homs.characteristic-subgroup]]). Proof B generalises in another direction, to subgroups defined by powers, such as $\lbrace x^d : x \in A \rbrace$ in an abelian normal subgroup $A$.

## Examples and false neighbours

<!-- unit: kind=example id=grp.cosets.eg-hn-in-s4 check=attacked,script -->
**Example ($HN$ in $S_4$ is a dihedral group).** Let $H = \langle (1\,2) \rangle$ and $N = V_4 \trianglelefteq S_4$. The only even element of $H$ is $e$, so $H \cap N = \lbrace e \rbrace$ and $|HN| = 2 \cdot 4 = 8$ ([[grp.cosets.product-formula]]). By [[grp.cosets.subgroup-times-normal]], $HN$ is a subgroup. Its elements are those of $N$ and those of $(1\,2) N$:

$$(1\,2)\,(1\,2)(3\,4) = (3\,4), \qquad (1\,2)\,(1\,3)(2\,4) = (1\,3\,2\,4), \qquad (1\,2)\,(1\,4)(2\,3) = (1\,4\,2\,3) .$$

So $HN = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3), (1\,2), (3\,4), (1\,3\,2\,4), (1\,4\,2\,3) \rbrace$. With $\rho = (1\,3\,2\,4)$, of order $4$ with $\rho^2 = (1\,2)(3\,4)$, this is the group of symmetries of a square whose corners, in order, are $1, 3, 2, 4$: the rotations $e, \rho, \rho^2, \rho^3$; the reflections $(3\,4)$ and $(1\,2)$ in the diagonals, the first fixing the corners $1$ and $2$ and the second fixing $3$ and $4$; and the two reflections $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$ in lines through the midpoints of opposite sides. It is generated by $\rho$ and $(1\,2)$.

Here $N \trianglelefteq HN$, as part 2 of the theorem says, and $H \cap N = \lbrace e \rbrace \trianglelefteq H$. But $H$ is not normal in $HN$: $\rho (1\,2) \rho^{-1} = (3\,4)$. And $HN$ is not normal in $S_4$, since the normal subgroups of $S_4$ have orders $1, 4, 12, 24$ ([[grp.cosets.eg-normal-subgroups-of-s4]]). The three subgroups $\langle (1\,2) \rangle V_4$, $\langle (1\,3) \rangle V_4$, $\langle (1\,4) \rangle V_4$ are distinct and are all the subgroups of order $8$ of $S_4$; the script checks this.

<!-- unit: kind=example id=grp.cosets.eg-element-of-order-fifteen check=attacked,script -->
**Example (normal subgroups of orders $3$ and $5$ give an element of order $15$).** Suppose $P, Q \trianglelefteq G$ with $|P| = 3$ and $|Q| = 5$. Their orders are coprime, so they meet in $\lbrace e \rbrace$ and commute elementwise ([[grp.cosets.disjoint-normals-commute]], part 3). Take $a \in P$ and $b \in Q$ other than $e$; they have orders $3$ and $5$, since in a group of prime order every element other than $e$ generates the group ([[grp.cosets.prime-order-cyclic]]). They commute and their orders are coprime, so $ab$ has order $15$ ([[grp.foundations.commuting-coprime-orders]]).

A non-abelian instance: in $S_8$, let $G = \langle (1\,2\,3),\ (4\,5\,6\,7\,8),\ (4\,8)(5\,7) \rangle$, of order $30$. The last generator commutes with $(1\,2\,3)$ (disjoint support) and conjugates $(4\,5\,6\,7\,8)$ to $(4\,8\,7\,6\,5)$, its inverse; so $P = \langle (1\,2\,3) \rangle$ and $Q = \langle (4\,5\,6\,7\,8) \rangle$ are normal (each generator of $G$ conjugates the generator of $P$, and of $Q$, into the subgroup, which suffices in a finite group by [[grp.cosets.normality-on-generators]]). The element $(1\,2\,3)(4\,5\,6\,7\,8)$ has order $15$, while $G$ is not abelian.

<!-- unit: kind=example id=grp.cosets.eg-d4-product-of-normal-abelian check=attacked,script -->
**Example ($D_4$ is a product of two normal abelian subgroups without being abelian).** Let $R = \langle r \rangle$ and $V = \lbrace e, r^2, s, r^2 s \rbrace$. Both are normal in $D_4$ ([[x.grp.cosets.normal-subgroups.02]]) and abelian: $R$ is cyclic, and in $V$ every element is its own inverse and $r^2$ is central. They meet in $\lbrace e, r^2 \rbrace$, so $|RV| = 4 \cdot 4 / 2 = 8$ and $RV = D_4$. But $rs = (1\,2)(3\,4)$ and $sr = r^{-1} s = r^3 s = (1\,4)(2\,3)$, so $D_4$ is not abelian.

What went wrong with "abelian times abelian, and they commute with each other"? They do not commute with each other: $R \cap V \ne \lbrace e \rbrace$, so [[grp.cosets.disjoint-normals-commute]] does not apply, and indeed $r s \ne s r$. If two abelian normal subgroups $N$ and $M$ with $N \cap M = \lbrace e \rbrace$ have $NM = G$, then $G$ is abelian: $(nm)(n'm') = (nn')(mm') = (n'n)(m'm) = (n'm')(nm)$, using that $m$ commutes with $n'$ and $m'$ with $n$ (Exercise 13).

<!-- unit: kind=example id=grp.cosets.eg-normal-subgroup-lattices check=attacked,script -->
**Example (the lattices of normal subgroups of $D_4$, $Q_8$ and $S_4$).**

- *$D_4$.* The six normal subgroups ([[x.grp.cosets.normal-subgroups.02]]) are $\lbrace e \rbrace$; $Z = \lbrace e, r^2 \rbrace$; the three subgroups of order $4$, $R = \langle r \rangle$, $V = \lbrace e, r^2, s, r^2 s \rbrace$ and $V' = \lbrace e, r^2, rs, r^3 s \rbrace$, each containing $Z$; and $D_4$. Drawn by order, this is a chain $\lbrace e \rbrace < Z$, then three incomparable subgroups above $Z$, then $D_4$ above all three. The product of any two of the three subgroups of order $4$ has $4 \cdot 4 / 2 = 8$ elements, so it is $D_4$; the intersection of any two is $Z$.
- *$Q_8$.* All six subgroups are normal: $\lbrace 1 \rbrace < \lbrace \pm 1 \rbrace$, then $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$, each containing $-1$, then $Q_8$. The lattice has the same shape as that of $D_4$, although the groups are not isomorphic. A lattice of normal subgroups does not determine the group.
- *$S_4$.* The four normal subgroups form a chain: $\lbrace e \rbrace < V_4 < A_4 < S_4$ ([[grp.cosets.eg-normal-subgroups-of-s4]]).

In each lattice the modular law holds, as [[grp.cosets.normal-lattice-modular]] says (the script checks every triple). The distributive law does not hold in $D_4$: with the three subgroups of order $4$,

$$R \cap (V V') = R \cap D_4 = R, \qquad (R \cap V)(R \cap V') = Z Z = Z \ne R .$$

<!-- unit: kind=false-statement id=grp.cosets.false-normality-transitive check=attacked,script -->
**False: "if $K \trianglelefteq N$ and $N \trianglelefteq G$, then $K \trianglelefteq G$."**

*Why it is tempting.* Being a subgroup is transitive: a subgroup of a subgroup is a subgroup. And for the chains that come first, $\lbrace e \rbrace \le C \le G$ or $\langle r^2 \rangle \le \langle r \rangle \le D_n$, normality does pass up.

*Witness.* $G = D_4$, $N = \lbrace e, r^2, s, r^2 s \rbrace$ and $K = \langle s \rangle$, as in the pair: $K \trianglelefteq N$ because $N$ is abelian, $N \trianglelefteq D_4$ because it is a union of classes, and $r s r^{-1} = r^2 s \notin K$. The pair gives a second witness in $A_4$, and [[x.grp.cosets.normal-calculus.04]] a third in $S_4$.

No group of order less than $8$ is a witness. Such a group is abelian or is $S_3$ ([[grp.classification.order-up-to-7]]). In an abelian group every subgroup is normal. In $S_3$ the normal subgroups are $\lbrace e \rbrace$, $A_3$ and $S_3$. In a chain $K \trianglelefteq N \trianglelefteq S_3$: if $N$ is $\lbrace e \rbrace$ or $A_3$, then $K$ is $\lbrace e \rbrace$ or $A_3$, both normal in $S_3$; if $N = S_3$, then $K \trianglelefteq S_3$ by hypothesis. Of the groups of order $8$, the abelian ones and $Q_8$ (a Dedekind group) are not witnesses, so up to isomorphism $D_4$ is the only witness of order $8$ ([[grp.classification.order-8]]).

*Where the argument fails.* To show $g K g^{-1} = K$ for $g \in G$, the hypotheses give two facts: $g N g^{-1} = N$, and $y K y^{-1} = K$ for $y \in N$. Conjugation by $g$ maps $N$ onto $N$, so it maps $K$ to *some* subgroup of $N$ isomorphic to $K$; but $g$ need not lie in $N$, so the second fact says nothing about which. Here $r$ maps $\langle s \rangle$ to $\langle r^2 s \rangle$. Normality does pass up when $K$ is pinned down inside $N$ by a property every automorphism of $N$ respects: [[grp.cosets.subgroup-of-normal-cyclic]], and the characteristic subgroups of [[grp.homs.characteristic-subgroup]].

<!-- unit: kind=false-statement id=grp.cosets.false-disjoint-subgroups-commute check=attacked,script -->
**False: "if $H \cap K = \lbrace e \rbrace$, then every element of $H$ commutes with every element of $K$."**

*Why it is tempting.* It is the theorem on normal subgroups that meet only in the identity with one hypothesis left out, and the conclusion does not mention normality.

*Witness.* In $S_3$ let $H = \langle (1\,2) \rangle$ and $K = A_3 = \langle (1\,2\,3) \rangle$. They meet in $\lbrace e \rbrace$, and $K$ is normal. But $(1\,2)(1\,2\,3) = (2\,3)$ and $(1\,2\,3)(1\,2) = (1\,3)$. Since groups of order less than $6$ are abelian, $S_3$ is the smallest group with a witness.

*Where the argument fails.* For $n = (1\,2)$ and $m = (1\,2\,3)$, the element $c = n m n^{-1} m^{-1}$ is $(1\,3\,2)(1\,3\,2) = (1\,2\,3)$. The bracketing $c = (n m n^{-1}) m^{-1}$ puts it in $K$, because $K$ is normal. The other bracketing, $c = n (m n^{-1} m^{-1}) = (1\,2)(2\,3) = (1\,2\,3)$, would put it in $H$ only if $H$ were normal; it is not, and $c \notin H$.

<!-- unit: kind=false-statement id=grp.cosets.false-intersection-with-normal-is-normal check=attacked,script -->
**False: "if $N \trianglelefteq G$ and $H \le G$, then $H \cap N \trianglelefteq G$."**

*Why it is tempting.* An intersection of two *normal* subgroups is normal, and $H \cap N$ is normal in $H$ ([[grp.cosets.subgroup-times-normal]]).

*Witness.* The degenerate one: $N = G = S_3$ and $H = \langle (1\,2) \rangle$, so $H \cap N = H$, which is not normal. With $N$ proper: in $S_4$, $N = A_4$ and $H = \langle (1\,2\,3\,4) \rangle$; the even elements of $H$ are $e$ and $(1\,3)(2\,4)$, so $H \cap A_4 = \langle (1\,3)(2\,4) \rangle$, which is not normal in $S_4$, its conjugate by $(1\,2)$ being $\langle (2\,3)(1\,4) \rangle$. In $D_4$: $N = \lbrace e, r^2, s, r^2 s \rbrace$ and $H = \langle s \rangle$, with $H \cap N = H$ not normal.

*Where the argument fails.* $H \cap N$ is closed under conjugation by elements of $H$ (they preserve $H$ and $N$) but conjugation by an element outside $H$ preserves only $N$.

<!-- unit: kind=false-statement id=grp.cosets.false-permutable-is-normal check=attacked,script -->
**False: "a subgroup that permutes with every subgroup is normal."**

*Why it is tempting.* It is the converse of part 2 of [[grp.cosets.permutable-subgroups]]; in each of $S_3$, $D_4$, $Q_8$, $A_4$ and $S_4$ the permutable subgroups are exactly the normal ones (the script checks this); and a maximal subgroup that is permutable is normal ([[grp.cosets.maximal-permutable-normal]]).

*Witness.* Let $G$ be the group of the sixteen maps $t \mapsto u t + v$ of $\mathbb{Z}/8$ with $u \in \lbrace 1, 5 \rbrace$ and $v \in \mathbb{Z}/8$, under composition. Let $a$ be $t \mapsto t + 1$, of order $8$, and $b$ be $t \mapsto 5t$, of order $2$ since $25 \equiv 1$. Then $b a b^{-1} : t \mapsto 5(5t + 1) = t + 5$, so $b a b^{-1} = a^5$; every element is $a^i b^j$ with $0 \le i < 8$ and $j \in \lbrace 0, 1 \rbrace$. Let $B = \langle b \rangle = \lbrace e, b \rbrace$.

*$B$ is not normal:* $a b a^{-1} = a (b a^{-1} b^{-1}) b = a \cdot a^{-5} \cdot b = a^4 b$, and $a^4 b \notin B$ (it is $t \mapsto 5t + 4$).

*$B$ permutes with every subgroup $X$.* First, for any subgroup $\lbrace e, h \rbrace$ of order $2$: if $h \notin X$, then $\lbrace e, h \rbrace X = X \cup hX$ and $X \lbrace e, h \rbrace = X \cup Xh$, where $hX$ and $Xh$ are disjoint from $X$; so the two products are equal exactly when $hX = Xh$, that is when $h X h^{-1} = X$. So it is enough to show that $b X b^{-1} = X$ whenever $b \notin X$. Conjugation by $b$ sends $a^i$ to $a^{5i}$ and $a^i b$ to $a^{5i} b$. Now $X \cap \langle a \rangle = \langle a^d \rangle$ for some $d$, and $b \langle a^d \rangle b^{-1} = \langle a^{5d} \rangle = \langle a^d \rangle$, since $5$ is prime to $8$. If $X \subseteq \langle a \rangle$ we are done. Otherwise $X$ contains some $a^i b$. For two elements $a^i b$ and $a^{i'} b$ of $X$, the element $(a^i b)^{-1} a^{i'} b = b^{-1} a^{i' - i} b$ lies in $X \cap \langle a \rangle$; so the elements of $X$ outside $\langle a \rangle$ form the single coset $a^i b \langle a^d \rangle$, and $X = \langle a^d \rangle \cup a^i b \langle a^d \rangle$. Then $b X b^{-1} = \langle a^d \rangle \cup a^{5i} b \langle a^d \rangle$, which is $X$ exactly when $(a^i b)^{-1} a^{5i} b \in \langle a^d \rangle$; this element is $b^{-1} a^{4i} b = a^{20 i} = a^{4i}$. If $i$ is even, $a^{4i} = e$. If $i$ is odd, $a^{4i} = a^4$, and $(a^i b)^2 = a^i (b a^i b^{-1}) = a^{6i} \ne e$, so $\langle a^d \rangle = X \cap \langle a \rangle$ contains the non-identity element $a^{6i}$ of $\langle a \rangle$; every non-trivial subgroup of the cyclic group $\langle a \rangle$ of order $8$ contains its unique element of order $2$, which is $a^4$. In every case $b X b^{-1} = X$.

So $B$ is permutable and not normal. (In this group any two subgroups permute; the script checks all pairs.)

*No smaller witness.* An abelian group has every subgroup normal. The non-abelian groups of order less than $16$ are $S_3$, $D_4$, $Q_8$, $D_5$, $A_4$, $D_6$, the dicyclic group of order $12$ and $D_7$ ([[grp.classification.order-up-to-15]]); the check script tests every subgroup of each and finds no permutable subgroup that is not normal.

*Where the argument fails.* Permuting with every subgroup gives $X B = B X$ as sets; normality would need $x B = B x$ for each single element $x$, a much finer condition. Here $a B = \lbrace a, ab \rbrace$ and $B a = \lbrace a, ba \rbrace = \lbrace a, a^5 b \rbrace$, different sets, while $\langle a \rangle B = B \langle a \rangle = G$. Permutable subgroups are still close to normal ones: in a finite group every permutable subgroup is subnormal (a theorem of Ore, not proved here; see [[grp.series.subnormal-subgroup]] for the notion).

<!-- unit: kind=false-statement id=grp.cosets.false-normal-product-has-normal-factor check=attacked,script -->
**False: "if $H, K \le G$ and $HK$ is a normal subgroup of $G$, then $H$ or $K$ is normal."**

*Why it is tempting.* It reverses the facts that one normal factor makes $HK$ a subgroup and two make it normal ([[grp.cosets.subgroup-times-normal]]).

*Witness.* In $D_4$ let $H = \langle s \rangle$ and $K = \langle r^2 s \rangle$. Since $r^2$ is central, $s \cdot r^2 s = r^2$, so $HK = \lbrace e, s, r^2 s, r^2 \rbrace$, the four-group $V$, which is normal ([[x.grp.cosets.normal-subgroups.02]]). Neither factor is normal: $r s r^{-1} = r^2 s \notin H$ and $r (r^2 s) r^{-1} = r^4 s = s \notin K$. A witness with $HK = G$: in $S_4$ let $D$ be the symmetries of the square with corners $1, 2, 3, 4$ in order, of order $8$, and $S$ the permutations fixing $4$, of order $6$; then $DS = S_4$ ([[grp.cosets.eg-factorisations-of-s4]]), and neither factor is normal, since the normal subgroups of $S_4$ have orders $1, 4, 12, 24$ ([[grp.cosets.eg-normal-subgroups-of-s4]]). See also [[grp.cosets.false-factorisation-needs-normal-factor]].

No group of order less than $8$ is a witness: such a group is abelian, where every subgroup is normal ([[grp.cosets.abelian-all-normal]]), or $S_3$ ([[grp.classification.order-up-to-7]]). The normal subgroups of $S_3 = D_3$ are $\lbrace e \rbrace$, $A_3$ and $S_3$ ([[x.grp.cosets.normal-subgroups.18]]), so its non-normal subgroups are the three subgroups $\langle (1\,2) \rangle$, $\langle (1\,3) \rangle$, $\langle (2\,3) \rangle$ of order $2$ (by Lagrange's theorem any other subgroup has order $1$, $3$ or $6$, and a subgroup of order $3$ consists of $e$ and two elements of order $3$, the two $3$-cycles, so it is $A_3$); a product of one of them with itself is itself, not normal, and two different ones meet in $\lbrace e \rbrace$, so their product has $2 \cdot 2 / 1 = 4$ elements ([[grp.cosets.product-formula]]) and is not a subgroup, since $4$ does not divide $6$ ([[grp.cosets.lagrange]]). The script also checks all pairs in $S_3$.

*Where the argument fails.* Normality of $HK$ is a property of the set $HK$; conjugation may move $H$ and $K$ around inside $HK$, as $r$ swaps $\langle s \rangle$ and $\langle r^2 s \rangle$ inside $V$.

## Exercises

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In each case $N$ is normal in $G$. Find $|H \cap N|$ and $|HN|$, and identify the subgroup $HN$.

(a) $G = A_4$, $N = V_4$, $H = \langle (1\,2\,3) \rangle$.
(b) $G = D_6$, $N = \langle r^2 \rangle$, $H = \lbrace e, r^3, s, r^3 s \rbrace$.
(c) $G = S_4$, $N = A_4$, $H = \langle (1\,2\,3\,4) \rangle$.
(d) $G = S_4$, $N = V_4$, $H$ the six permutations fixing $4$.

<details>
<summary>Solution</summary>

**Answer.** (a) $1$, $12$, $HN = A_4$. (b) $1$, $12$, $HN = D_6$. (c) $2$, $24$, $HN = S_4$. (d) $1$, $24$, $HN = S_4$.

In each case $HN$ is a subgroup because $N$ is normal ([[grp.cosets.subgroup-times-normal]]), and $|HN| = |H||N| / |H \cap N|$ ([[grp.cosets.product-formula]]).

(a) $H = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ and $V_4$ share only $e$. So $|HN| = 3 \cdot 4 = 12$, and a subgroup of $A_4$ with $12$ elements is $A_4$.

(b) $N = \lbrace e, r^2, r^4 \rbrace$; the rotations in $H$ are $e$ and $r^3$, and $r^3 \notin N$. So $|HN| = 4 \cdot 3 = 12 = |D_6|$.

(c) The even elements of $H = \lbrace e, (1\,2\,3\,4), (1\,3)(2\,4), (1\,4\,3\,2) \rbrace$ are $e$ and $(1\,3)(2\,4)$, a $4$-cycle being odd. So $|HN| = 4 \cdot 12 / 2 = 24$.

(d) The only element of $V_4$ fixing $4$ is $e$. So $|HN| = 6 \cdot 4 = 24$.

**Techniques.** [[tech.multiply-by-a-normal-subgroup]], [[tech.compare-sizes-to-force-equality]].

**Where else.** The same count builds a dihedral group in [[grp.cosets.eg-hn-in-s4]]; parts (c) and (d) are factorisations of $S_4$ as in [[grp.cosets.eg-factorisations-of-s4]]; part (d) with $H \cap N = \lbrace e \rbrace$ is a semidirect product, [[grp.products.internal-semidirect-product]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.02 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $H, K \le G$ and $N \trianglelefteq G$. True or false?

(a) If $K \trianglelefteq N$, then $K \trianglelefteq G$.
(b) If $N \le H$, then $N \trianglelefteq H$.
(c) $H \cap N \trianglelefteq G$.
(d) $H \cap N \trianglelefteq H$.
(e) If $HK$ is a normal subgroup of $G$, then $H$ or $K$ is normal in $G$.
(f) $H \trianglelefteq HN$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False. (d) True. (e) False. (f) False.

(a) $\langle s \rangle \trianglelefteq \lbrace e, r^2, s, r^2 s \rbrace \trianglelefteq D_4$ and $\langle s \rangle$ is not normal in $D_4$ ([[grp.cosets.false-normality-transitive]]).

(b) Every $g \in H$ is in $G$, so $g N g^{-1} = N$ ([[grp.cosets.normality-is-relative]]).

(c) $N = G = S_3$, $H = \langle (1\,2) \rangle$ ([[grp.cosets.false-intersection-with-normal-is-normal]]).

(d) Conjugating by $h \in H$ keeps an element of $H \cap N$ in $H$ and in $N$ ([[grp.cosets.subgroup-times-normal]], part 3).

(e) $\langle s \rangle \langle r^2 s \rangle = \lbrace e, r^2, s, r^2 s \rbrace$ in $D_4$ ([[grp.cosets.false-normal-product-has-normal-factor]]).

(f) In $S_4$ with $H = \langle (1\,2) \rangle$ and $N = V_4$, the subgroup $HN$ contains $\rho = (1\,3\,2\,4)$ and $\rho (1\,2) \rho^{-1} = (3\,4) \notin H$ ([[grp.cosets.eg-hn-in-s4]]).

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The same five small groups supply the witnesses of [[grp.cosets.false-every-subgroup-normal]] and of [[grp.cosets.false-permuting-means-commuting]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** In $D_6$ (order $12$, $r$ of order $6$) the normal subgroups are $\lbrace e \rbrace$, $A = \langle r^3 \rangle$, $B = \langle r^2 \rangle$, $R = \langle r \rangle$, $P = \langle r^2, s \rangle$, $P' = \langle r^2, rs \rangle$ and $D_6$.

(a) Give the order of each and every inclusion among them.
(b) Verify the modular law $N(M \cap L) = NM \cap L$ for $N = B$, $M = A$, $L = P$.
(c) Find three normal subgroups $X$, $Y$, $W$ of $D_6$ with $X \cap (YW) \ne (X \cap Y)(X \cap W)$.

<details>
<summary>Solution</summary>

**Answer.** (a) Orders $1, 2, 3, 6, 6, 6, 12$. Inclusions (besides $\lbrace e \rbrace$ in all and all in $D_6$): $A \le R$; $B \le R$, $B \le P$, $B \le P'$. (b) Both sides are $B$. (c) $X = R$, $Y = P$, $W = P'$.

(a) $A = \lbrace e, r^3 \rbrace$ and $B = \lbrace e, r^2, r^4 \rbrace$ lie in $R$, of order $6$. $P = \lbrace e, r^2, r^4, s, r^2 s, r^4 s \rbrace$ and $P' = \lbrace e, r^2, r^4, rs, r^3 s, r^5 s \rbrace$ have order $6$; their rotations are those of $B$, so each contains $B$ and neither contains $r^3$, hence neither contains $A$. Subgroups of the same order are not contained in one another unless equal, so there are no other inclusions.

(b) $M \cap L = A \cap P = \lbrace e \rbrace$, since $r^3 \notin P$; so $N(M \cap L) = B$. And $NM = BA$ has $3 \cdot 2 = 6$ elements, all rotations, so $BA = R$, and $R \cap P = B$, the rotations of $P$. Both sides are $B$.

(c) $P P'$ has $6 \cdot 6 / 3 = 12$ elements, so $P P' = D_6$ and $R \cap (P P') = R$. But $R \cap P = R \cap P' = B$, so $(R \cap P)(R \cap P') = B \ne R$. The lattice is modular ([[grp.cosets.normal-lattice-modular]]) and not distributive.

**Techniques.** None from the registry. The solution computes meets and joins from the element lists and the product formula, and reads the distributive failure off three subgroups above a common one, as in [[grp.cosets.eg-normal-subgroup-lattices]].

**Where else.** The list of normal subgroups is [[x.grp.cosets.normal-subgroups.18]]. The modular law for subgroups is [[grp.cosets.dedekind-law]], and lattices in general are in [[grp.order.modular-lattice]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.04 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 4.** Let $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ and $K = \lbrace e, (1\,2)(3\,4) \rbrace$.

(a) Show that $K \trianglelefteq V$ and that $K$ is not normal in $S_4$.
(b) Find every subgroup $K'$ of $S_4$ for which some $N$ has $K' \trianglelefteq N \trianglelefteq S_4$ and $K'$ is not normal in $S_4$.

<details>
<summary>Solution</summary>

**Answer.** (b) Exactly the three subgroups of order $2$ of $V$.

(a) $V$ is abelian (each element is its own inverse, and the product of two distinct non-identity elements is the third, in either order), so every subgroup of $V$ is normal in $V$ ([[grp.cosets.abelian-all-normal]]). Conjugating by $(1\,3)$ renames $1 \leftrightarrow 3$: $(1\,3)\,(1\,2)(3\,4)\,(1\,3)^{-1} = (3\,2)(1\,4) = (1\,4)(2\,3) \notin K$. So $K$ is not normal in $S_4$, although $K \trianglelefteq V \trianglelefteq S_4$.

(b) $N$ must be one of $\lbrace e \rbrace$, $V$, $A_4$, $S_4$ ([[grp.cosets.eg-normal-subgroups-of-s4]]). If $N = S_4$ or $N = \lbrace e \rbrace$, every $K'$ normal in $N$ is normal in $S_4$. If $N = A_4$, its normal subgroups are $\lbrace e \rbrace$, $V$ and $A_4$ ([[x.grp.cosets.normal-subgroups.07]]), all normal in $S_4$. If $N = V$, its subgroups are $\lbrace e \rbrace$, $V$ and the three subgroups of order $2$, each generated by a product of two transpositions; the three products of two transpositions form one class of $S_4$, so each of these subgroups has a conjugate different from it, as in (a). So the subgroups sought are exactly $\langle (1\,2)(3\,4) \rangle$, $\langle (1\,3)(2\,4) \rangle$ and $\langle (1\,4)(2\,3) \rangle$.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The same subgroup appears in [[x.grp.cosets.normal-subgroups.21]]; the pair of this lesson has the same tower inside $A_4$; and the failure is what subnormal subgroups measure ([[grp.series.subnormal-subgroup]]).

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.05 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 5.** The following "proof" that $K \trianglelefteq N \trianglelefteq G$ implies $K \trianglelefteq G$ contains exactly one invalid inference. Name the step and say why it fails.

> (1) Let $g \in G$ and $k \in K$; we must show $g k g^{-1} \in K$.
> (2) Since $k \in K \subseteq N$ and $N \trianglelefteq G$, the element $x = g k g^{-1}$ lies in $N$.
> (3) The elements $k$ and $x$ are conjugate in $G$, so they have the same order.
> (4) Since $K \trianglelefteq N$, $K$ is a union of conjugacy classes of $N$.
> (5) The element $x$ lies in $N$ and is conjugate to $k$, so it lies in the conjugacy class of $k$, and that class is contained in $K$.
> (6) Hence $g k g^{-1} \in K$, and $K \trianglelefteq G$.

<details>
<summary>Solution</summary>

**Answer.** Step (5).

Step (4) speaks of classes *of $N$*: the class of $k$ in $N$ is $\lbrace y k y^{-1} : y \in N \rbrace$. In step (5), $x$ is conjugate to $k$ by $g$, which is an element of $G$ and need not lie in $N$. That $x$ itself lies in $N$ does not help: an element of $N$ that is conjugate to $k$ in $G$ need not be conjugate to $k$ in $N$. In $D_4$ with $N = \lbrace e, r^2, s, r^2 s \rbrace$ and $k = s$: the class of $s$ in the abelian group $N$ is $\lbrace s \rbrace$, while $x = r s r^{-1} = r^2 s$ lies in $N$ and is conjugate to $s$ in $D_4$.

Steps (1) and (6) frame the argument; (2) is condition 2 for $N$; (3) is true ([[grp.cosets.conjugation-preserves-structure]]) and unused; (4) is condition 5 of [[grp.cosets.normal-subgroup]] ("a union of conjugacy classes") applied in the group $N$.

**Techniques.** None from the registry. The solution separates "conjugate in $G$" from "conjugate in $N$", the distinction that [[grp.cosets.false-conjugate-in-subgroup]] makes for elements.

**Where else.** [[grp.cosets.false-normality-transitive]], whose "Where the argument fails" is the same gap; [[grp.cosets.false-conjugate-in-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.06 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 6.** (a) Let $N_1, \dots, N_m$ be finite normal subgroups of a group $G$, which need not be finite. Prove that $|N_1 N_2 \cdots N_m|$ divides $|N_1| \cdot |N_2| \cdots |N_m|$.
(b) Show that the conclusion can fail for three subgroups of $S_3$ of order $2$.
(c) What did the proof of (a) use about the $N_i$?

<details>
<summary>Solution</summary>

(a) By induction on $m$. For $m = 1$ there is nothing to prove. Let $m \ge 2$ and put $P = N_1 \cdots N_{m-1}$. By part 3 of [[grp.cosets.normal-intersection-and-product]], $P$ is a normal subgroup (the join of $N_1, \dots, N_{m-1}$), and it is finite, since it is the image of the finite set $N_1 \times \cdots \times N_{m-1}$ under multiplication. By the induction hypothesis, $|P|$ divides $|N_1| \cdots |N_{m-1}|$. By associativity of set products ([[grp.cosets.set-product-laws]]), $N_1 \cdots N_m = P N_m$, and by the product formula ([[grp.cosets.product-formula]]) for the finite subgroups $P$ and $N_m$,

$$|P N_m| \cdot |P \cap N_m| = |P| \cdot |N_m| .$$

So $|P N_m|$ divides $|P| \cdot |N_m|$, which divides $|N_1| \cdots |N_{m-1}| \cdot |N_m|$. $\blacksquare$

(b) Let $T_1 = \langle (1\,2) \rangle$, $T_2 = \langle (1\,3) \rangle$, $T_3 = \langle (2\,3) \rangle$. The set $T_1 T_2$ is $\lbrace e, (1\,2), (1\,3), (1\,2)(1\,3) \rbrace$ with $(1\,2)(1\,3) = (1\,3\,2)$. Multiplying each of these on the right by $(2\,3)$ gives $(2\,3)$, $(1\,2)(2\,3) = (1\,2\,3)$, $(1\,3)(2\,3) = (1\,3\,2)$ and $(1\,3\,2)(2\,3) = (1\,3)$. So $T_1 T_2 T_3 = T_1 T_2 \cup T_1 T_2 (2\,3)$ contains $e$, $(1\,2)$, $(1\,3)$, $(2\,3)$, $(1\,2\,3)$ and $(1\,3\,2)$: it is all of $S_3$, with $6$ elements, and $6$ does not divide $2 \cdot 2 \cdot 2 = 8$.

(c) Only that $P = N_1 \cdots N_{m-1}$ is a finite subgroup at each step; the formula $|XY| \cdot |X \cap Y| = |X||Y|$ holds for any two finite subgroups. So the conclusion holds for any finite subgroups that permute in pairs ([[grp.cosets.join-of-permuting-family]]); in (b), $T_1 T_2$ has $4$ elements and is not a subgroup.

**Techniques.** [[tech.drop-a-hypothesis]], in (b) and (c).

**Where else.** The induction is the one in [[grp.cosets.poincare-several-subgroups.proof-induct-on-the-number]]; for three subgroups that do not permute, divisibility statements also fail in [[grp.cosets.false-pairwise-products-give-three-subgroup-divisibility]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.07 form=prove marking=judged level=2 check=attacked -->
**Exercise 7.** (a) Let $N$ and $M$ be finite normal subgroups of $G$ of coprime orders. Show that every element of $N$ commutes with every element of $M$, and that $|NM| = |N| \cdot |M|$.
(b) Let $G$ be a group of order $15$ with a normal subgroup of order $3$ and a normal subgroup of order $5$. Show that $G$ is cyclic.

<details>
<summary>Solution</summary>

(a) $|N \cap M|$ divides both $|N|$ and $|M|$, by Lagrange's theorem in $N$ and in $M$ ([[grp.cosets.lagrange]]), so it is $1$. For $n \in N$ and $m \in M$, the element $n m n^{-1} m^{-1}$ is $(n m n^{-1}) m^{-1} \in M$ and $n (m n^{-1} m^{-1}) \in N$, because both subgroups are normal; so it lies in $N \cap M = \lbrace e \rbrace$, and $nm = mn$. The product formula gives $|NM| = |N||M| / 1$.

(b) Let $P$ and $Q$ be the normal subgroups of orders $3$ and $5$. By (a) they commute elementwise. Take $a \in P$ and $b \in Q$ other than $e$; they have orders $3$ and $5$, by Lagrange's theorem in $P$ and in $Q$. Since they commute and $\gcd(3, 5) = 1$, $ab$ has order $15$ ([[grp.foundations.commuting-coprime-orders]]). So $\langle ab \rangle$ has $15$ elements and is $G$, which is cyclic.

**Techniques.** [[tech.trap-a-commutator-in-two-normal-subgroups]].

**Where else.** Every group of order $15$ has such normal subgroups, by the Sylow theorems ([[grp.sylow.order-pq]]), so every group of order $15$ is cyclic. The same commutator argument is the core of [[grp.products.internal-direct-product]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** Let $N, M \trianglelefteq G$ with $N \cap M = \lbrace e \rbrace$ and $NM = G$. Prove that every $g \in G$ can be written as $g = nm$ with $n \in N$ and $m \in M$ in exactly one way, and that $(nm)(n'm') = (nn')(mm')$ for all $n, n' \in N$ and $m, m' \in M$.

<details>
<summary>Solution</summary>

*Existence.* $G = NM$ says every $g$ is some $nm$.

*Uniqueness.* If $nm = n'm'$ with $n, n' \in N$ and $m, m' \in M$, then by [[grp.cosets.product-fibres]] there is $x \in N \cap M$ with $n' = nx$ and $m' = x^{-1} m$. Here $x = e$, so $n' = n$ and $m' = m$. (Directly: $n^{-1} n' = m m'^{-1}$ lies in $N \cap M = \lbrace e \rbrace$.)

*Products.* By [[grp.cosets.disjoint-normals-commute]], $m n' = n' m$. So $(nm)(n'm') = n (m n') m' = n (n' m) m' = (nn')(mm')$. $\blacksquare$

So the map $(n, m) \mapsto nm$ from the pairs in $N \times M$, multiplied entry by entry, to $G$ is a bijection that preserves products: $G$ is the internal direct product of $N$ and $M$.

**Techniques.** [[tech.trap-a-commutator-in-two-normal-subgroups]].

**Where else.** This is one direction of [[grp.products.internal-direct-product]]; the uniqueness step is [[grp.cosets.transversal-product]] in another form.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.09 form=prove marking=judged level=3 check=attacked -->
**Exercise 9.** Let $H \le G$ and $N \trianglelefteq G$.

(a) Prove that $[HN : N] = [H : H \cap N]$, whether these indices are finite or infinite.
(b) Suppose $H$ is finite, $[G : N]$ is finite, and $|H|$ and $[G : N]$ are coprime. Prove that $H \le N$.

<details>
<summary>Solution</summary>

(a) $HN$ is a subgroup ([[grp.cosets.subgroup-times-normal]]). By part 1 of [[grp.cosets.product-formula]], the rule $h(H \cap N) \mapsto hN$ is a bijection from the left cosets of $H \cap N$ in $H$ to the left cosets of $N$ contained in $HN$. Since $HN$ is a subgroup containing $N$, the left cosets of $N$ contained in $HN$ are exactly the left cosets of $N$ in $HN$, and their number is $[HN : N]$. So $[HN : N] = [H : H \cap N]$.

(b) By (a), $[HN : N] = [H : H \cap N]$, which divides $|H|$ by Lagrange's theorem in $H$. By the tower law for $N \le HN \le G$ ([[grp.cosets.index-multiplicative]]), $[G : N] = [G : HN]\,[HN : N]$, so $[HN : N]$ divides $[G : N]$. Being a common divisor of two coprime numbers, $[HN : N] = 1$, so $HN = N$, and $H \subseteq HN = N$. $\blacksquare$

**Techniques.** [[tech.multiply-by-a-normal-subgroup]].

**Where else.** Part (a) is the count behind [[grp.homs.second-isomorphism]]. Applied to a subgroup $H$ of order $|N|$ when $|N|$ is coprime to $[G : N]$, part (b) gives $H = N$: such an $N$ is the only subgroup of its order, as in [[grp.cosets.normal-coprime-index-unique]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.10 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 10.** Put some of these lines in order to prove: *if $N, M \trianglelefteq G$ and $N \cap M = \lbrace e \rbrace$, then $nm = mn$ for all $n \in N$, $m \in M$.* Two lines do not belong. Give an order and name the two.

> A. Let $n \in N$ and $m \in M$, and put $c = n m n^{-1} m^{-1}$.
> B. Since $M \trianglelefteq G$, $n m n^{-1} \in M$, so $c = (n m n^{-1}) m^{-1} \in M$.
> C. Since $N \trianglelefteq G$, $m n^{-1} m^{-1} \in N$, so $c = n (m n^{-1} m^{-1}) \in N$.
> D. Hence $c \in N \cap M = \lbrace e \rbrace$, so $n m n^{-1} m^{-1} = e$ and $nm = mn$.
> E. Since $N \cap M = \lbrace e \rbrace$, the subgroup generated by $n$ and $m$ is cyclic.
> F. Since $NM = MN$, $nm = mn$.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D; the order A, C, B, D is equally correct. Lines E and F do not belong.

A introduces $c$; B and C each place $c$ in one of the two subgroups and do not depend on each other; D combines them. Line F confuses an equality of sets with an equality of elements: $NM = MN$ only says $nm = m'n'$ for *some* $m' \in M$, $n' \in N$ ([[grp.cosets.false-permuting-means-commuting]]). Line E is false: in the abelian group $G = V_4$, the subgroups $N = \langle (1\,2)(3\,4) \rangle$ and $M = \langle (1\,3)(2\,4) \rangle$ are normal and meet only in the identity, and $(1\,2)(3\,4)$ and $(1\,3)(2\,4)$ generate $V_4$, which is not cyclic.

**Techniques.** [[tech.trap-a-commutator-in-two-normal-subgroups]].

**Where else.** [[grp.cosets.disjoint-normals-commute.proof-commutator-lies-in-both]]; [[grp.solvable.commutator]], where the element $c$ is the commutator.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.11 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 11.** (a) Let $N \trianglelefteq G$, and let $K$ be a finite subgroup of $N$ such that no other subgroup of $N$ has $|K|$ elements. Prove that $K \trianglelefteq G$.
(b) Show that $A_4$ has exactly one subgroup of order $4$, and deduce from (a) that $V_4 \trianglelefteq S_4$.
(c) Show that in (a) the hypothesis on $K$ cannot be replaced by "$K \trianglelefteq N$".

<details>
<summary>Solution</summary>

(a) Let $g \in G$. Since $N \trianglelefteq G$, $g K g^{-1} \subseteq g N g^{-1} = N$, and $g K g^{-1}$ is a subgroup with $|K|$ elements ([[grp.cosets.conjugate-subgroup]]). By hypothesis it is $K$. So $K \trianglelefteq G$.

(b) The elements of $A_4$ are $e$, the three products of two transpositions (order $2$) and the eight $3$-cycles (order $3$); the $4$-cycles are odd. A subgroup of order $4$ has no element of order $3$ (Lagrange), so it lies in the set $V_4$ of the four elements of order $1$ or $2$, and having $4$ elements, it equals $V_4$; and $V_4$ is a subgroup. Now $A_4 \trianglelefteq S_4$, so $V_4 \trianglelefteq S_4$ by (a).

(c) $K = \langle (1\,2)(3\,4) \rangle$ is normal in $N = V_4 \trianglelefteq S_4$ but not normal in $S_4$ ([[x.grp.cosets.normal-calculus.04]]); it is not the only subgroup of order $2$ of $V_4$.

**Techniques.** [[tech.show-normal-by-uniqueness]], [[tech.pass-through-a-characteristic-subgroup]], [[tech.compare-sizes-to-force-equality]] in (b).

**Where else.** The same argument with $N = G$ is [[grp.cosets.unique-subgroup-of-its-order-normal]]; Proof A of [[grp.cosets.subgroup-of-normal-cyclic]] is the case of cyclic $N$; [[grp.homs.characteristic-subgroup]] replaces uniqueness by invariance under all automorphisms.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.12 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 12.** True or false?

(a) Every normal subgroup is permutable.
(b) In $D_4$ the subgroup $\langle s \rangle$ is permutable.
(c) In $Q_8$ every subgroup is permutable.
(d) If $H$ is permutable in $G$ and $[G : H]$ is a prime, then $H \trianglelefteq G$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) True.

(a) Part 2 of [[grp.cosets.permutable-subgroups]].

(b) $\langle s \rangle \langle rs \rangle = \lbrace e, s, rs, s \cdot rs \rbrace$ with $s \cdot rs = s r s = r^{-1} = r^3$, while $\langle rs \rangle \langle s \rangle = \lbrace e, rs, s, rs \cdot s \rbrace$ with $rs \cdot s = r$. The two sets differ.

(c) Every subgroup of $Q_8$ is normal ([[grp.cosets.dedekind-group]]), hence permutable by (a).

(d) A subgroup of prime index is maximal ([[grp.cosets.prime-index-maximal]]), and a maximal permutable subgroup is normal ([[grp.cosets.maximal-permutable-normal]]).

**Techniques.** [[tech.search-the-small-groups-first]] for (b).

**Where else.** The pairs of reflection subgroups of $D_4$ that do not permute are listed in [[x.grp.cosets.product-of-subgroups.15]]. Without the prime index, (d) fails: [[grp.cosets.false-permutable-is-normal]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.13 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 13.** (a) Find a non-abelian group $G$ with abelian normal subgroups $N$ and $M$ such that $G = NM$, and show that no group of smaller order has one.
(b) Show that if moreover $N \cap M = \lbrace e \rbrace$, then $G$ is abelian.

<details>
<summary>Solution</summary>

**Answer.** (a) $D_4 = RV$ (or $Q_8 = \langle i \rangle \langle j \rangle$); order $8$ is the least.

(a) In $D_4$, $R = \langle r \rangle$ and $V = \lbrace e, r^2, s, r^2 s \rbrace$ are abelian and normal and $RV = D_4$ ([[grp.cosets.eg-d4-product-of-normal-abelian]]). In $Q_8$, $\langle i \rangle$ and $\langle j \rangle$ are cyclic, normal, meet in $\lbrace \pm 1 \rbrace$, and their product has $4 \cdot 4 / 2 = 8$ elements. A non-abelian group of order less than $8$ is $S_3$ ([[grp.classification.order-up-to-7]]); its abelian normal subgroups are $\lbrace e \rbrace$ and $A_3$ (the subgroup $S_3$ itself is not abelian), and every product of two of them lies in $A_3$.

(b) By [[grp.cosets.disjoint-normals-commute]], each element of $N$ commutes with each element of $M$. For $n, n' \in N$, $m, m' \in M$: $(nm)(n'm') = n n' m m' = n' n m' m = (n'm')(nm)$, using in turn $m n' = n' m$, that $N$ and $M$ are abelian, and $n m' = m' n$. Every element of $G$ is some $nm$, so $G$ is abelian.

**Techniques.** [[tech.search-the-small-groups-first]], [[tech.trap-a-commutator-in-two-normal-subgroups]].

**Where else.** A product of two nilpotent normal subgroups is nilpotent, which is how the Fitting subgroup is built ([[grp.nilpotent.fitting-subgroup]]); (a) shows that "abelian" is not kept by the same product. Part (b) is [[grp.products.internal-direct-product]] for abelian factors.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.14 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 14.** A **minimal normal subgroup** of $G$ is a normal subgroup $N \ne \lbrace e \rbrace$ that contains no normal subgroup of $G$ other than $\lbrace e \rbrace$ and $N$. A **maximal normal subgroup** is a normal subgroup $N \ne G$ contained in no normal subgroup of $G$ other than $N$ and $G$. Find the minimal and the maximal normal subgroups of $D_4$, $Q_8$, $A_4$, $S_4$ and $D_6$.

<details>
<summary>Solution</summary>

**Answer.**

| Group | minimal normal | maximal normal |
|---|---|---|
| $D_4$ | $\langle r^2 \rangle$ | $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$, $\lbrace e, r^2, rs, r^3 s \rbrace$ |
| $Q_8$ | $\lbrace \pm 1 \rbrace$ | $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ |
| $A_4$ | $V_4$ | $V_4$ |
| $S_4$ | $V_4$ | $A_4$ |
| $D_6$ | $\langle r^3 \rangle$, $\langle r^2 \rangle$ | $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$ |

Read each off the lattice of normal subgroups. $D_4$ and $Q_8$: the lattices of [[grp.cosets.eg-normal-subgroup-lattices]]; every non-trivial normal subgroup contains $r^2$, respectively $-1$, and the three subgroups of order $4$ lie only in the whole group. $A_4$: the normal subgroups are $\lbrace e \rbrace < V_4 < A_4$ ([[x.grp.cosets.normal-subgroups.07]]), so $V_4$ is both. $S_4$: the chain $\lbrace e \rbrace < V_4 < A_4 < S_4$. $D_6$: the lattice of [[x.grp.cosets.normal-calculus.03]]; $\langle r^3 \rangle$ and $\langle r^2 \rangle$ have prime order, so contain no non-trivial proper subgroup at all; each of the three subgroups of order $6$ lies only in $D_6$, and every other proper normal subgroup lies in one of them.

**Techniques.** None from the registry. The solution reads extreme elements off a finite lattice already found.

**Where else.** Minimal normal subgroups are studied in [[grp.series.minimal-normal-subgroup]]; maximal normal subgroups are those with simple quotient, [[grp.homs.simple-group]]. In $D_6$ the two minimal normal subgroups commute elementwise, as Exercise 19 predicts.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.15 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 15.** (a) Let $H$ be a subgroup of $G$ with $H \ne G$, and $g \in G$. Prove that $H \cdot g H g^{-1} \ne G$.
(b) In $S_4$ let $H$ be the subgroup of permutations fixing $4$. Find $g$ with $g H g^{-1} \ne H$ and compute $|H \cdot g H g^{-1}|$.

<details>
<summary>Solution</summary>

(a) Put $H' = g H g^{-1}$ and suppose $H H' = G$. Taking inverses of both sides, $H' H = (H H')^{-1} = G^{-1} = G$ ([[grp.cosets.set-product-laws]]). So $g = x h$ with $x \in H'$ and $h \in H$. Then

$$H' = g H g^{-1} = x (h H h^{-1}) x^{-1} = x H x^{-1} ,$$

since $h H h^{-1} = H$. So $H = x^{-1} H' x$ ([[grp.cosets.conjugation-preserves-structure]], part 7). As $x \in H'$, $x^{-1} H' x = H'$. Hence $H' = H$, and $G = H H' = HH = H$, a contradiction. $\blacksquare$

(b) $g = (1\,4)$ carries the permutations fixing $4$ to those fixing $1$. These two subgroups of order $6$ meet in $\lbrace e, (2\,3) \rbrace$, so the product set has $36 / 2 = 18$ elements ([[grp.cosets.product-formula]]): more than half of $S_4$, and still not all of it, as (a) requires.

**Techniques.** None from the registry. The solution rewrites one conjugate of $H$ as a conjugate by an element of that conjugate, which is the step used in [[grp.cosets.maximal-permutable-normal.proof-product-with-a-conjugate]].

**Where else.** [[grp.cosets.maximal-permutable-normal]]; a related fact, that a proper subgroup of finite index is not the union of its conjugates, is [[grp.cosets.union-of-conjugates]]; the products in (b) were described in [[x.grp.cosets.product-of-subgroups.05]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.16 form=prove marking=judged level=3 check=attacked -->
**Exercise 16.** Let $A$ be an abelian group in which every element has finite order and no element has order divisible by $4$. Prove that every subgroup of $Q_8 \times A$ is normal, so that $Q_8 \times A$ is a Hamiltonian group.

<details>
<summary>Solution</summary>

*Reduction to cyclic subgroups.* If every cyclic subgroup is normal, so is every subgroup $X$: for $x \in X$ and any $g$, $g x g^{-1} \in g \langle x \rangle g^{-1} = \langle x \rangle \subseteq X$.

*Conjugates in $Q_8$.* For $q, p \in Q_8$: if $q = \pm 1$, then $q$ is central and $p q p^{-1} = q$. If $q$ has order $4$, then $p q p^{-1}$ lies in $\langle q \rangle = \lbrace \pm 1, \pm q \rbrace$, which is normal in $Q_8$ ([[x.grp.cosets.normal-subgroups.02]]), and has order $4$, so it is $q$ or $-q = q^3 = q^{-1}$.

*A cyclic subgroup.* Let $x = (q, y)$ with $q \in Q_8$ and $y \in A$, and let $(p, z) \in Q_8 \times A$. Since $A$ is abelian, $(p, z)(q, y)(p, z)^{-1} = (p q p^{-1}, y)$. If $p q p^{-1} = q$, this is $x$. Otherwise $q$ has order $4$ and the conjugate is $(q^3, y)$. Let $d$ be the order of $y$; by hypothesis $d = m$ or $d = 2m$ with $m$ odd. Choose an integer $k$ with $k \equiv 3 \pmod 4$ and $k \equiv 1 \pmod m$; it exists by the Chinese remainder theorem, since $4$ and $m$ are coprime ([[grp.products.crt]]). Then $k$ is odd, so $k \equiv 1 \pmod{2m}$ as well (it is $1$ modulo $m$ and modulo $2$, which are coprime); in both cases $y^k = y$. Also $q^k = q^3$. So $x^k = (q^k, y^k) = (q^3, y)$, and the conjugate lies in $\langle x \rangle$. Writing $h$ for the conjugating element $(p, z)$, this gives $h x h^{-1} \in \langle x \rangle$, so $h x^t h^{-1} = (h x h^{-1})^t \in \langle x \rangle$ for every integer $t$ (part 3 of [[grp.cosets.conjugation-preserves-structure]]), and $\langle x \rangle \trianglelefteq Q_8 \times A$ by condition 2 of [[grp.cosets.normal-subgroup]]. Hence every cyclic subgroup is normal, and so every subgroup is.

Finally $Q_8 \times A$ is not abelian, since $(i, e)(j, e) = (k, e) \ne (-k, e) = (j, e)(i, e)$. $\blacksquare$

For any $E$ and $B$ as in the classification in [[grp.cosets.dedekind-group]], the abelian group $A = E \times B$ satisfies the hypothesis: an element $(x, b)$ has finite order $\mathrm{lcm}(|x|, |b|)$, where $|x|$ is $1$ or $2$ and $|b|$ is odd, so this order is $|b|$ or $2|b|$, not divisible by $4$. So Exercise 16 contains the "if" half of the classification. The script checks $Q_8 \times C_n$ for $n \le 8$ and $Q_8 \times C_2 \times C_2$.

**Techniques.** None from the registry. The solution reduces normality to cyclic subgroups and then solves a pair of congruences for the exponent that realises the conjugate as a power.

**Where else.** The reduction to cyclic subgroups is part 3 of [[grp.cosets.permutable-subgroups]] in another setting; Proof B of [[grp.cosets.subgroup-of-normal-cyclic]] also realises a conjugate as a power; [[grp.nilpotent.dedekind-groups]] proves the converse.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.17 form=example-hunt marking=rule level=3 check=attacked -->
**Exercise 17.** (a) Write $C_4 = \langle c \rangle$. Find a subgroup of $Q_8 \times C_4$ that is not normal.
(b) For which $n \ge 1$ is $Q_8 \times C_n$ a Hamiltonian group?

<details>
<summary>Solution</summary>

**Answer.** (a) $X = \langle (i, c) \rangle$. (b) Exactly when $4$ does not divide $n$.

(a) $X = \lbrace (i^t, c^t) : 0 \le t < 4 \rbrace$, of order $4$. Conjugating by $(j, e)$ gives $(j i j^{-1}, c) = (-i, c)$. An element $(i^t, c^t)$ of $X$ equal to $(-i, c)$ would need $i^t = -i$, so $t \equiv 3 \pmod 4$, and $c^t = c$, so $t \equiv 1 \pmod 4$. No $t$ does both, so $(-i, c) \notin X$ and $X$ is not normal.

(b) If $4 \nmid n$, the cyclic group $C_n$ has no element of order divisible by $4$ (orders divide $n$), so $Q_8 \times C_n$ is Hamiltonian by Exercise 16. If $4 \mid n$, let $c'$ be an element of $C_n$ of order $4$; then $L = Q_8 \times \langle c' \rangle$ is a subgroup isomorphic to $Q_8 \times C_4$, and by (a) the subgroup $\langle (i, c') \rangle$ is not normal in $L$. By part 2 of [[grp.cosets.normality-is-relative]] it is not normal in $Q_8 \times C_n$ either.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The classification in [[grp.cosets.dedekind-group]] predicts (b), since $C_n$ is of the form $E \times B$ exactly when $4 \nmid n$ ([[grp.products.crt]]). The passage from a subgroup to the whole group in (b) is also used in [[x.grp.cosets.normal-calculus.20]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.18 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 18.** Call $G$ a **T-group** if normality is transitive in $G$: whenever $K \trianglelefteq N \trianglelefteq G$, also $K \trianglelefteq G$.

(a) Decide which groups of order at most $12$ are T-groups. (The non-abelian ones are $S_3$, $D_4$, $Q_8$, $D_5$, $A_4$, $D_6$ and the dicyclic group $\langle x, y \rangle$ of order $12$ with $x^3 = e$, $y^4 = e$, $y x y^{-1} = x^{-1}$.)
(b) State a sufficient condition for being a T-group that covers $S_3$, $D_5$, $Q_8$ and the dicyclic group, prove it, and say which of the T-groups of (a) it misses.

<details>
<summary>Solution</summary>

**Answer.** (a) All except $D_4$ and $A_4$. (b) For instance: *if every normal subgroup of $G$ other than $G$ is cyclic, then $G$ is a T-group.* Among the T-groups of (a) it covers $S_3$, $D_5$, $Q_8$, the dicyclic group, the cyclic groups, $C_2 \times C_2$ and $C_3 \times C_3$; it misses $D_6$, $C_2 \times C_4$, $C_2 \times C_2 \times C_2$ and $C_2 \times C_6$.

(a) Abelian groups and $Q_8$ are Dedekind groups, so T-groups. $D_4$ and $A_4$ are not (the pair). For the rest, list the normal subgroups:

- $S_3$ and $D_5$: $\lbrace e \rbrace$, the rotations, the whole group ([[x.grp.cosets.normal-subgroups.18]]).
- $D_6$: $\lbrace e \rbrace$, $\langle r^3 \rangle$, $\langle r^2 \rangle$, $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$, $D_6$ ([[x.grp.cosets.normal-calculus.03]]). The two non-cyclic proper ones are copies of $D_3 \cong S_3$ with rotation subgroup $\langle r^2 \rangle$; their normal subgroups are $\lbrace e \rbrace$, $\langle r^2 \rangle$ and themselves.
- The dicyclic group: $y^2$ is central (it commutes with $y$, and $y^2 x y^{-2} = x$), and the subgroups are $\lbrace e \rbrace$, $\langle y^2 \rangle$, $\langle x \rangle$, $\langle x y^2 \rangle$ (cyclic of order $6$), the three cyclic subgroups $\langle x^t y \rangle$ of order $4$, and the whole group. The normal ones are $\lbrace e \rbrace$, $\langle y^2 \rangle$, $\langle x \rangle$, $\langle x y^2 \rangle$ and the whole group; the three subgroups of order $4$ are conjugate to one another and not normal.

In each of these four groups, take $K \trianglelefteq N \trianglelefteq G$. If $N = G$, $K \trianglelefteq G$. If $N$ is cyclic, $K$ is normal in $G$ by [[grp.cosets.subgroup-of-normal-cyclic]]. The only remaining case is $N \cong S_3$ in $D_6$, whose normal subgroups $\lbrace e \rbrace$, $\langle r^2 \rangle$, $N$ are normal in $D_6$. So these are T-groups.

(b) Let $K \trianglelefteq N \trianglelefteq G$. If $N = G$, then $K \trianglelefteq G$. Otherwise $N$ is cyclic by hypothesis, and $K$ is a subgroup of the cyclic normal subgroup $N$, so $K \trianglelefteq G$ by [[grp.cosets.subgroup-of-normal-cyclic]]. $\blacksquare$

*What it covers and misses.* Every proper normal subgroup of $S_3$, $D_5$ and the dicyclic group is in the lists above, and each is cyclic. The proper subgroups of $Q_8$, all normal, are $\lbrace 1 \rbrace$, $\lbrace \pm 1 \rbrace$, $\langle i \rangle$, $\langle j \rangle$ and $\langle k \rangle$ ([[grp.cosets.dedekind-group]]), each cyclic. In a cyclic group every subgroup is cyclic ([[grp.foundations.subgroups-of-cyclic]]). In $C_2 \times C_2$ and in $C_3 \times C_3$ every proper subgroup has order $1$ or a prime, by Lagrange's theorem ([[grp.cosets.lagrange]]), so it is cyclic ([[grp.cosets.prime-order-cyclic]]). The condition fails in $D_6$, whose copies of $S_3$ are proper, normal and not cyclic; there the argument of (a) was needed. It fails in the abelian groups $C_2 \times C_4$, $C_2 \times C_2 \times C_2$ and $C_2 \times C_6$, each of which contains a copy of $C_2 \times C_2$ as a proper subgroup, normal because the group is abelian and not cyclic because each of its elements has order at most $2$; these groups are T-groups because every subgroup of an abelian group is normal. The script checks all of this.

*What else a reader might find.* Both failures, $D_4$ and $A_4$, have a normal four-group with a subgroup of order $2$ that the whole group moves. Testing more dihedral groups suggests that $D_n$ is a T-group exactly when $4 \nmid n$, which is Exercise 20. A reader might also look for T-groups whose proper normal subgroups are not all cyclic or Dedekind; $D_6 \cong S_3 \times C_2$ is the first, and $S_3 \times C_n$ gives more to test. Testing suggests that it is a T-group exactly when $3 \nmid n$ (the script checks $n \le 12$). For $3 \mid n$ there is a failure: write $c$ for a generator of $C_n$ and $c' = c^{n/3}$, of order $3$. The subgroup $N = A_3 \times C_n$ is abelian, and it is normal, since conjugating $(a, z)$ by $(g, w)$ gives $(g a g^{-1}, z)$ with $g a g^{-1} \in A_3$; so $K = \langle ((1\,2\,3), c') \rangle \trianglelefteq N$; but conjugating by $((1\,2), e)$ gives $((1\,3\,2), c')$, which would be $((1\,2\,3)^t, c'^t)$ only if $t \equiv 2$ and $t \equiv 1 \pmod 3$ at once.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.search-the-small-groups-first]].

**Where else.** The list of small groups is [[grp.classification.order-up-to-15]]; groups in which normality is transitive are the setting of [[grp.series.subnormal-subgroup]], where every subnormal subgroup of a T-group is normal; the dicyclic group is [[grp.zoo.dic3]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.19 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 19.** Let $N$ be a minimal normal subgroup of $G$ (Exercise 14).

(a) Prove that for every $M \trianglelefteq G$, either $N \le M$ or $N \cap M = \lbrace e \rbrace$.
(b) Prove that two different minimal normal subgroups of $G$ commute elementwise.

<details>
<summary>Solution</summary>

(a) $N \cap M$ is a normal subgroup of $G$ ([[grp.cosets.normal-intersection-and-product]], part 1) contained in $N$. By minimality of $N$ it is $\lbrace e \rbrace$ or $N$; in the second case $N \le M$.

(b) Let $N \ne N'$ be minimal normal. By (a) with $M = N'$, either $N \le N'$ or $N \cap N' = \lbrace e \rbrace$. If $N \le N'$, then $N$ is a normal subgroup of $G$ inside $N'$ other than $\lbrace e \rbrace$, so $N = N'$ by minimality of $N'$, which is excluded. So $N \cap N' = \lbrace e \rbrace$, and [[grp.cosets.disjoint-normals-commute]] gives $nn' = n'n$ for all $n \in N$ and $n' \in N'$. $\blacksquare$

In $D_6$ the minimal normal subgroups $\langle r^3 \rangle$ and $\langle r^2 \rangle$ meet only in the identity and commute; the script checks it.

**Techniques.** [[tech.trap-a-commutator-in-two-normal-subgroups]].

**Where else.** [[grp.series.minimal-normal-subgroups-commute]]; the product of the minimal normal subgroups, the socle, is built in [[grp.series.minimal-normal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.20 form=prove marking=judged level=4 check=attacked -->
**Exercise 20.** Let $n \ge 3$. Prove that normality is transitive in $D_n$ (in the sense of Exercise 18) if and only if $4$ does not divide $n$.

<details>
<summary>Solution</summary>

The normal subgroups of $D_n$ are the subgroups of the rotation group $R = \langle r \rangle$, the whole group, and, when $n$ is even, $P = \langle r^2, s \rangle$ and $P' = \langle r^2, rs \rangle$, each of order $n$ ([[x.grp.cosets.normal-subgroups.18]]).

*If $4 \mid n$, there is a failure.* Let $N = P = \langle r^2, s \rangle$, normal in $D_n$, and $K = \langle r^4, s \rangle$. In $D_n$, the rotations of $K$ are the powers of $r^4$, of which there are $n/4$, and $K = \langle r^4 \rangle \cup \langle r^4 \rangle s$ has $n/2$ elements. $K \trianglelefteq N$: on the generators $r^2, s$ of $N$ and $r^4, s$ of $K$, $r^2 r^4 r^{-2} = r^4$, $s r^4 s^{-1} = r^{-4}$, $r^2 s r^{-2} = r^4 s$ and $s s s^{-1} = s$ all lie in $K$, which suffices in a finite group ([[grp.cosets.normality-on-generators]]). But $r s r^{-1} = r^2 s$, and $r^2 s \in K$ would need $r^2 \in \langle r^4 \rangle$, that is $2 \equiv 4t \pmod n$ for some $t$, impossible because $4 \mid n$ makes $4t \bmod n$ divisible by $4$. So $K \trianglelefteq N \trianglelefteq D_n$ and $K$ is not normal in $D_n$. (For $n = 4$, $K = \langle s \rangle$: the pair.)

*If $4 \nmid n$, normality is transitive.* Let $K \trianglelefteq N \trianglelefteq D_n$. If $N = D_n$, then $K \trianglelefteq D_n$. If $N \le R$, then $N$ is a subgroup of the cyclic normal subgroup $R$ and $K$ is a subgroup of $R$, so $K \trianglelefteq D_n$ by [[grp.cosets.subgroup-of-normal-cyclic]]. Otherwise $n$ is even and $N$ is $P$ or $P'$. Write $n = 2m$; since $4 \nmid n$, $m$ is odd, and $m \ge 3$ because $n \ge 3$ and $n$ even with $4 \nmid n$ gives $n \ge 6$. The group $N$ is a dihedral group of order $2m$ with rotation $\rho = r^2$ of order $m$ and reflection $s$ (or $rs$). By [[x.grp.cosets.normal-subgroups.18]] applied to $D_m$ with $m$ odd, the normal subgroups of $N$ are the subgroups of $\langle \rho \rangle$ and $N$ itself. The subgroups of $\langle \rho \rangle \le R$ are normal in $D_n$ as before, and $N$ is normal in $D_n$. So $K \trianglelefteq D_n$. $\blacksquare$

The script checks the equivalence for $3 \le n \le 16$.

**Techniques.** None from the registry. The solution sorts the normal subgroups of $D_n$ by the known list, settles all but one case with the theorem on cyclic normal subgroups, and in the last case writes down the failing subgroup $\langle r^4, s \rangle$.

**Where else.** Exercise 17(b) passes in the same way between a subgroup and the whole group; [[grp.zoo.dn]] collects the subgroups of $D_n$.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-calculus.21 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 21.** Let $N \trianglelefteq G$ and $K \le N$. True or false?

(a) If $N$ is abelian, then $K \trianglelefteq G$.
(b) If $N$ is cyclic, then $K \trianglelefteq G$.
(c) If every subgroup of $N$ is normal in $N$, then $K \trianglelefteq G$.
(d) If $N$ is cyclic, then every subgroup of $K$ is normal in $G$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False. (d) True.

(a) and (c): $N = V_4 \trianglelefteq S_4$ is abelian, so every subgroup of it is normal in it, and $K = \langle (1\,2)(3\,4) \rangle$ is not normal in $S_4$ ([[x.grp.cosets.normal-calculus.04]]).

(b) [[grp.cosets.subgroup-of-normal-cyclic]].

(d) A subgroup of $K$ is a subgroup of $N$, so (b) applies to it.

**Techniques.** None from the registry. Parts (b) and (d) apply the theorem on cyclic normal subgroups directly; parts (a) and (c) reuse one witness.

**Where else.** [[grp.cosets.false-normality-transitive]]; [[x.grp.cosets.normal-subgroups.21]].

</details>

## Techniques in this lesson

**[[tech.trap-a-commutator-in-two-normal-subgroups]]: bracket $n m n^{-1} m^{-1}$ two ways to place it in $N \cap M$.** Used in [[grp.cosets.disjoint-normals-commute.proof-commutator-lies-in-both]], in the analysis of [[grp.cosets.false-disjoint-subgroups-commute]], and in Exercises 7, 8, 10, 13 and 19. Where else: [[grp.products.internal-direct-product]]; [[grp.series.minimal-normal-subgroups-commute]]; [[grp.solvable.commutator]].

**[[tech.multiply-by-a-normal-subgroup]]: form $HN$ with $N$ normal, a subgroup of order $|H||N|/|H \cap N|$.** Used in [[grp.cosets.subgroup-times-normal]], [[grp.cosets.eg-hn-in-s4]] and Exercises 1 and 9. Where else: [[grp.homs.second-isomorphism]]; [[x.grp.cosets.normal-subgroups.20]].

**[[tech.show-normal-by-uniqueness]]: a subgroup that is the only one of its kind is normal.** Used in Proof A of [[grp.cosets.subgroup-of-normal-cyclic]] and in Exercise 11. Where else: [[grp.cosets.unique-subgroup-of-its-order-normal]]; [[grp.sylow.normal-iff-unique]].

**[[tech.pass-through-a-characteristic-subgroup]]: a subgroup of a normal subgroup defined without choices is normal in the whole group.** Used in Exercise 11 and, for cyclic normal subgroups, in Proof A of [[grp.cosets.subgroup-of-normal-cyclic]]; the false statement on transitivity shows why the subgroup must be defined without choices. Where else: [[grp.homs.characteristic-subgroup]].

**[[tech.define-the-smallest-such-object]]: define by "smallest containing", then describe from inside.** The join of a family of normal subgroups is defined as the smallest subgroup containing them and described in part 3 of [[grp.cosets.normal-intersection-and-product]] as a set of finite products. Where else: [[grp.cosets.join-of-permuting-family]]; [[grp.cosets.normal-closure]].

**[[tech.search-the-small-groups-first]]: try $S_3$, $D_4$, $Q_8$, $A_4$, $S_4$ in turn.** Used for every witness of the false statements and their minimality claims, and in Exercises 2, 4, 12, 13, 17 and 18. Where else: [[grp.cosets.false-every-subgroup-normal]]; [[grp.zoo.counterexamples]].

**[[tech.test-against-infinite-groups]]: check whether a statement proved by counting survives in an infinite group.** The proof that a maximal permutable subgroup is normal avoids the counting step "an inclusion of conjugates is an equality", which fails in infinite groups; Proof A on cyclic normal subgroups treats the infinite cyclic case separately and Proof B avoids the split. Where else: [[grp.cosets.false-one-sided-containment]]; [[grp.cosets.false-infinite-intersection-finite-index]].

**[[tech.ask-for-the-converse]]: state the converse and test it.** The false statements on permutable subgroups (converse of "normal implies permutable") and on normal products (converse of "two normal factors give a normal product") are converses that fail, with their smallest witnesses. Where else: [[grp.cosets.false-all-subgroups-normal-implies-abelian]]; [[grp.cosets.false-converse-of-lagrange]].

**[[tech.drop-a-hypothesis]]: remove a hypothesis and look for a witness.** The false statement on subgroups meeting only in the identity drops the normality of one factor; Exercise 6(b) and (c) drops the permuting of the factors. Where else: [[grp.cosets.false-dedekind-without-containment]]; [[grp.cosets.false-euler-without-coprime]].

**[[tech.tabulate-and-guess]]: compute small cases and guess.** Exercise 18 tabulates the groups of order at most $12$, and the dihedral cases lead to the statement of Exercise 20. Where else: [[x.grp.cosets.normal-subgroups.18]]; [[x.grp.cosets.conjugation.02]].

**[[tech.compare-sizes-to-force-equality]]: an inclusion between finite sets of the same size is an equality.** Used in Exercises 1 and 11(b), where a subgroup or subset of a known group with the right number of elements is that group. Where else: [[grp.cosets.factorisation-criterion]]; [[grp.cosets.false-conjugate-into-is-equal]].

The proof on maximal permutable subgroups, Exercise 15 and Exercise 16 turn on moves that the registry does not record: rewriting a conjugate of $H$ as a conjugate by an element of that conjugate, and realising a conjugate as a power of the element by solving congruences for the exponent. Exercises 3, 5, 14, 15, 16, 20 and 21 use no registered technique; each says so in its solution.

## Connections

- **What the lesson uses.** The equivalent conditions for normality ([[grp.cosets.normal-subgroup]]) and moving an element past a normal subgroup ([[grp.cosets.move-past-normal]]); products of subgroups, their sizes and when they are subgroups ([[grp.cosets.product-formula]], [[grp.cosets.product-is-subgroup]], [[grp.cosets.join-of-permuting-family]]); Dedekind's law ([[grp.cosets.dedekind-law]]); conjugation of subgroups and of lattices of subgroups ([[grp.cosets.conjugate-subgroup]], [[grp.cosets.conjugation-respects-meets-and-joins]]).
- **What uses it.** Quotient groups need $N \trianglelefteq G$ and the second isomorphism theorem needs exactly [[grp.cosets.subgroup-times-normal]] ([[grp.homs.second-isomorphism]]). Internal direct products rest on [[grp.cosets.disjoint-normals-commute]] ([[grp.products.internal-direct-product]]). The lattice of normal subgroups and its modularity are studied in [[grp.order.normal-subgroup-lattice]] and [[grp.order.modular-lattice]]. Minimal normal subgroups ([[grp.series.minimal-normal-subgroups-commute]]) and characteristic subgroups ([[grp.homs.characteristic-subgroup]]) use the rules here.
- **What it generalises or specialises.** The theorem on permutable subgroups contains part 1 of the theorem on a subgroup times a normal subgroup; the theorem on joins of normal subgroups is the case of [[grp.cosets.join-of-permuting-family]] in which every pair permutes because of normality; the modular law for normal subgroups is a case of [[grp.cosets.modular-identity-for-permuting-subgroups]]; Proof A on cyclic normal subgroups is the case of cyclic groups of "characteristic in normal is normal".
- **What it is easily confused with.** Normality is not transitive ([[grp.cosets.false-normality-transitive]]), and its failure is the reason for the notion of a subnormal subgroup ([[grp.series.subnormal-subgroup]]). Subgroups meeting only in the identity need not commute unless both are normal ([[grp.cosets.false-disjoint-subgroups-commute]]). Permutable is weaker than normal ([[grp.cosets.false-permutable-is-normal]]), though the two agree for maximal subgroups. A normal product need not have a normal factor ([[grp.cosets.false-normal-product-has-normal-factor]]). Two groups with the same lattice of normal subgroups need not be isomorphic ($D_4$ and $Q_8$ in [[grp.cosets.eg-normal-subgroup-lattices]]).
- No connection was looked for outside group theory.

## Check record

**Attack, round 1 (2026-12-05).** A second agent, given only the text of the lesson, examined every unit. It recomputed every permutation product, the classes of $D_4$, $HN$ in $S_4$, the subgroups of order $8$ of $S_4$, the group of order $30$, the factorisation $S_4 = DS = SD$, $T_1 T_2 T_3 = S_3$, the subgroups of the dicyclic group and the computations in the group of order $16$; it confirmed by its own script the group-level claims (the permutable non-normal subgroup of order $2$ in the group of order $16$ and the absence of one in smaller non-abelian groups and in $S_4$; the T-groups of order at most $12$; $D_n$ for $3 \le n \le 16$; $Q_8 \times C_n$ for $n \le 12$ and $Q_8 \times C_2 \times C_2$; no proper $H \le S_4$ with $H \cdot g H g^{-1} = S_4$); and it re-derived every proof, including the infinite cases. It found no error of mathematics and raised eight objections: one gap, two unclear passages and five nits. All eight are fixed; none is open. Every unit is now marked `attacked`.

1. *gap*, x.grp.cosets.normal-calculus.18. Part (b) asked for a condition covering all the T-groups found in (a), and the condition given (every proper normal subgroup is cyclic) does not cover $D_6$ and some abelian groups, as the solution itself said. **fixed:** (b) now asks for a sufficient condition covering $S_3$, $D_5$, $Q_8$ and the dicyclic group, its proof, and which T-groups of (a) it misses. Re-deriving the answer showed that the old remark "the non-cyclic abelian groups" was also inexact: $C_2 \times C_2$ and $C_3 \times C_3$ satisfy the condition. The answer now says it misses exactly $D_6$, $C_2 \times C_4$, $C_2 \times C_2 \times C_2$ and $C_2 \times C_6$, and a new paragraph proves both lists; the script builds the five non-cyclic abelian groups of order at most $12$ and asserts which satisfy the condition.
2. *unclear*, grp.cosets.normal-lattice-modular. The remark "the same identity holds for any subgroups $N \le L$ and any $M$ that permutes with $N$" suggested that permuting is needed for the identity of sets, which Dedekind's law gives for any $M$. **fixed:** the remark now says that as an identity of sets it holds for any subgroups by [[grp.cosets.dedekind-law]], and that when $M$ permutes with $N$ both sides are joins ([[grp.cosets.modular-identity-for-permuting-subgroups]]); the `assumes` reason for the latter is updated.
3. *unclear*, x.grp.cosets.normal-calculus.05. "Condition 5 of [[grp.cosets.normal-subgroup]]" used a numbering the lesson's preamble did not show. **fixed in wording:** the citation itself was right (the cited unit lists seven conditions and number 5 is "a union of conjugacy classes", and the conditions 1, 2, 3 cited elsewhere match it too), but the preamble listed four conditions unnumbered and in its own order. The preamble now numbers them (1), (2), (3), (5), as in the cited unit, and says so; the solution of Exercise 5 names the condition beside its number; the `assumes` reason gives the numbers.
4. *nit*, grp.cosets.dedekind-group. The normality of the six subgroups of $Q_8$ was cited to a unit not in `assumes`. **fixed:** it is now cited to [[x.grp.cosets.normal-subgroups.02]], which is in `assumes` and whose reason now names this use.
5. *nit*, grp.cosets.disjoint-normals-commute.proof-commutator-lies-in-both. Part 3 cited a lesson id rather than the corollary on intersections of finite subgroups, which is in `assumes` and whose reason said part 3 used it. **fixed:** the gate's check for banned words flags the corollary's id, `grp.cosets.coprime-orders-meet-trivially`, wherever it is written as a reference in the body, in the *Uses* line as in the prose, since its last word is one FORMAT.md forbids. So part 3 now proves the fact in place from [[grp.cosets.lagrange]] ($N \cap M$ is a subgroup of both, so its order divides both coprime orders), names the corollary's id in code type, and *Uses* cites [[grp.cosets.lagrange]] only. The `assumes` entry for the corollary is kept, with a reason that says it is used in part 3, in the example of an element of order $15$ and in Exercise 7(a), and re-derived in place.
6. *nit*, four units cited, as support, units not in `assumes`. **fixed:** grp.cosets.false-normal-product-has-normal-factor now counts the product of two different subgroups of order $2$ of $S_3$ as $2 \cdot 2 / 1 = 4$ by [[grp.cosets.product-formula]] and rules it out as a subgroup by [[grp.cosets.lagrange]], since $4 \nmid 6$; the script asserts the count. x.grp.cosets.normal-calculus.06 now writes out $T_1 T_2$ and its four products with $(2\,3)$, and the script asserts each product. For grp.cosets.maximal-permutable-normal.proof-product-with-a-conjugate, [[grp.cosets.false-one-sided-containment]] is added to `assumes` with its reason, since its witness cannot be restated in a line. In x.grp.cosets.normal-calculus.16 the citation of the primary decomposition is gone with the fix of objection 8.
7. *nit*, grp.cosets.permutable-subgroups. "This holds in particular … when $K \trianglelefteq G$; by symmetry, also when $H \trianglelefteq G$" read as if the hypothesis $hK = Kh$ held when $H$ is normal, which can fail. **fixed:** part 1 now says that the hypothesis holds when the elements commute and when $K$ is normal, and that when instead $H$ is normal the hypothesis may fail but the argument with the letters exchanged still gives $HK = KH$.
8. *nit*, x.grp.cosets.normal-calculus.16. The remark after the proof said "the same argument works for $Q_8 \times E \times B$ in general", as if that case needed more, and reached the finite case through the primary decomposition. **fixed:** the remark now shows directly that $A = E \times B$ meets the hypothesis, as $(x, b)$ has order $\mathrm{lcm}(|x|, |b|)$, which is $|b|$ or $2|b|$ with $|b|$ odd; so Exercise 16 contains the "if" half of the classification.

Units changed in substance in round 1, for a second attack: x.grp.cosets.normal-calculus.18 (statement of (b), the answer and a new paragraph in the solution); x.grp.cosets.normal-calculus.06 (part (b)); x.grp.cosets.normal-calculus.16 (the remark after the proof); grp.cosets.false-normal-product-has-normal-factor (the minimality paragraph); grp.cosets.disjoint-normals-commute.proof-commutator-lies-in-both (part 3 and *Uses*). Changed in wording only: grp.cosets.normal-lattice-modular, grp.cosets.permutable-subgroups, grp.cosets.dedekind-group, x.grp.cosets.normal-calculus.05, the preamble, and the front matter (`assumes` reasons for the normal-subgroup conditions, the modular identity, the coprime corollary, Lagrange's theorem, the product formula and Exercise 2 of the lesson on normal subgroups; the new entry for [[grp.cosets.false-one-sided-containment]]). No new unit ids were created.

**Attack, round 2 (2026-12-05).** A second agent read the units changed in round 1, the preamble and the front matter, recomputed the concrete claims there ($D_4$ labels, the flawed step and witness of Exercise 5, the products of Exercise 6, the factorisation $S_4 = DS = SD$, the $D_4$ witness for normal products, the T-groups of order at most $12$ and the dicyclic group, the CRT argument of Exercise 16) and found them correct. It confirmed that round-1 fixes 1 and 3 to 8 resolve their objections. It raised nine objections: two unclear passages and seven nits, no error and no gap. All nine are resolved; none is open.

9. *unclear*, grp.cosets.normal-lattice-modular. Round-1 fix 2 said that when $M$ permutes with $N$ "both sides are joins"; the right side $NM \cap L$ is a meet, not a join, and the `assumes` reason repeated the phrase. **fixed:** re-derived from [[grp.cosets.modular-identity-for-permuting-subgroups]]: the remark now says that the products $NM$ and $N(M \cap L)$ are subgroups (the second as it equals $NM \cap L$), hence the joins $N \vee M$ and $N \vee (M \cap L)$, and that the identity is then the modular law for this triple in the lattice of all subgroups. The `assumes` reason now says "the products NM and N(M ∩ L) are joins".
10. *unclear*, x.grp.cosets.normal-calculus.18. "$S_3 \times C_n$ for odd $n$" pointed the reader at a family that already fails at $n = 3$. **fixed:** re-derived: in $S_3 \times C_3$, $K = \langle ((1\,2\,3), c) \rangle$ is normal in the abelian normal subgroup $A_3 \times C_3$, and its conjugate by $((1\,2), e)$ is $((1\,3\,2), c) \notin K$. The paragraph now says that testing suggests $S_3 \times C_n$ is a T-group exactly when $3 \nmid n$, notes $D_6 \cong S_3 \times C_2$, and gives the failure for every $n$ divisible by $3$ with $c' = c^{n/3}$. The script asserts the T-group property for $1 \le n \le 12$ (true exactly when $3 \nmid n$), that $S_3 \times C_2$ has the element orders of $D_6$, and, for $n = 3, 6, 9, 12$, the subgroups $A_3 \times C_n$ and $K$ and the conjugate. The claim for all $n$ prime to $3$ is stated as a finding of the tests, not proved.
11. *nit*, x.grp.cosets.normal-calculus.18. The covering sentence of (b) said the proper normal subgroups of $Q_8$ were "in the lists above", but (a) listed none. **fixed:** (b) now lists the five proper subgroups of $Q_8$, all normal and cyclic ([[grp.cosets.dedekind-group]]); the script asserts it.
12. *nit*, x.grp.cosets.normal-calculus.16. The step from $g x g^{-1} \in \langle x \rangle$ to the normality of $\langle x \rangle$ was not stated, and the normality of $\langle q \rangle$ in $Q_8$ was uncited. **fixed:** the solution now says $h x^t h^{-1} = (h x h^{-1})^t \in \langle x \rangle$ (part 3 of [[grp.cosets.conjugation-preserves-structure]]) and applies condition 2, and cites [[x.grp.cosets.normal-subgroups.02]] for $\langle q \rangle \trianglelefteq Q_8$.
13. *nit*, grp.cosets.false-normal-product-has-normal-factor. The minimality paragraph cited nothing for "abelian or $S_3$", did not say why abelian groups fail, and did not support "the non-normal subgroups of $S_3$ are the three of order $2$". **fixed:** it now cites [[grp.cosets.abelian-all-normal]], [[grp.classification.order-up-to-7]] and [[x.grp.cosets.normal-subgroups.18]] (for $S_3 = D_3$), and finds the other subgroups of $S_3$ by Lagrange's theorem and the elements of order $3$. The script asserts the subgroup orders $1, 2, 2, 2, 3, 6$ of $S_3$ and the three subgroups of order $2$.
14. *nit*, grp.cosets.false-normal-product-has-normal-factor. The witness with $HK = G$ rested on a unit not in `assumes`. **fixed:** the witness is now given in place: $D$ (order $8$) and $S$ (the stabiliser of $4$) with $DS = S_4$ by [[grp.cosets.eg-factorisations-of-s4]], neither normal by the orders of the normal subgroups of $S_4$ ([[grp.cosets.eg-normal-subgroups-of-s4]]); the old reference stays as "see also". The script asserts $|D| = 8$, $|S| = 6$, $DS = S_4$, that neither is normal and the orders $1, 4, 12, 24$.
15. *nit*, grp.cosets.permutable-subgroups.proof-union-of-cosets-both-ways. Part 3 went from $HK \subseteq KH$ to $HK = KH$ through condition letters of [[grp.cosets.product-is-subgroup]] that the lesson never shows. **fixed:** the step is proved in place by taking inverses, $KH = (HK)^{-1} \subseteq (KH)^{-1} = HK$, by parts 3 and 5 of [[grp.cosets.set-product-laws]]; *Uses* now lists that unit in place of [[grp.cosets.product-is-subgroup]], which the proof no longer cites.
16. *nit*, grp.cosets.disjoint-normals-commute and its proof. The proof uses less than normality in $G$, and part 3 uses that $N \cap M$ is a subgroup without citing it; the attacker also noted that the reason given for round-1 fix 5 (the banned-word rule) could not be checked from the lesson. **fixed:** the remark after the proof now says that parts 1 and 2 need only that each of $N$, $M$ normalises the other; part 3 and *Uses* cite [[grp.foundations.intersection-of-subgroups]]. **answered** on the last point: the rule is section 9 of `lessons/FORMAT.md`, and the gate `tools/check_lessons.py` enforces it with a pattern that contains the last word of the corollary's id; the lesson cannot show this, and need not.
17. *nit*, front matter `assumes`. Twelve reasons did not match how the body uses the unit (for instance Exercise 19 checks no subgroup, the classes of $Q_8$ are never read off, Exercises 3 and 14 conjugate nothing in $D_n$). **fixed:** each was re-checked against the body and rewritten to name the main places that use the unit, without claiming to list them all: [[grp.foundations.subgroup]], [[grp.cosets.eg-classes-of-small-groups]], [[grp.cosets.eg-classes-of-dn]], [[x.grp.cosets.normal-subgroups.02]], [[x.grp.cosets.normal-subgroups.18]], [[x.grp.cosets.normal-subgroups.07]], [[grp.cosets.abelian-all-normal]], [[grp.cosets.conjugation-preserves-structure]], [[grp.cosets.join-of-permuting-family]], [[grp.cosets.product-formula]], [[grp.classification.order-up-to-7]], and the corollary on intersections of finite subgroups, whose reason now says that the two places that are instances of it re-derive it in place. The same re-check corrected four reasons the attacker did not name: [[grp.cosets.conjugate-subgroup]] (Exercise 11(a), not Exercise 15), [[grp.foundations.subgroups-of-cyclic]] (Exercise 18(b), not Exercise 20), [[grp.cosets.set-product-laws]] and [[grp.cosets.product-is-subgroup]] (after objection 15), and it added the new uses from objections 13, 14 and 16 to the reasons of [[grp.cosets.eg-normal-subgroups-of-s4]], [[grp.cosets.eg-factorisations-of-s4]] and [[grp.foundations.intersection-of-subgroups]].

Units changed in substance in round 2: x.grp.cosets.normal-calculus.18 (the covering sentence for $Q_8$ and the paragraph on $S_3 \times C_n$); grp.cosets.false-normal-product-has-normal-factor (the witness with $HK = G$ and the minimality paragraph); grp.cosets.permutable-subgroups.proof-union-of-cosets-both-ways (part 3 and *Uses*); grp.cosets.disjoint-normals-commute.proof-commutator-lies-in-both (the remark on weaker hypotheses, part 3 and *Uses*). Changed in wording only: grp.cosets.normal-lattice-modular; x.grp.cosets.normal-calculus.16 (a stated step and a citation); the front matter (`assumes` reasons and `checks.attack`). No new unit ids were created, and no `check` attribute changed.

**Script.** `checks/normal_calculus.py` is plain Python with its own right-to-left composition of permutations, and recomputes every permutation product written in the lesson. It builds $S_3$, $S_4$, $A_4$, $D_4$ with the labels of the lesson, $D_n$ for $3 \le n \le 16$, $Q_8$, the dicyclic group of order $12$, the group of order $16$ of affine maps of $\mathbb{Z}/8$, a group of order $30$ in $S_8$, and $Q_8 \times C_n$ for $n \le 8$ and $Q_8 \times C_2 \times C_2$, and lists all their subgroups by closing up joins of cyclic subgroups. It asserts the concrete claims of the units marked `script`: the two towers of the pair and the conjugates that break them; the elements of $HN$ in $S_4$, the generator $\rho$, the conjugate $\rho (1\,2) \rho^{-1}$, and that the three subgroups $\langle (1\,i) \rangle V_4$ are all the subgroups of order $8$; the group of order $30$ and its element of order $15$; $D_4 = RV$; the normal subgroups of $D_4$, $Q_8$ and $S_4$ and the failure of the distributive law in $D_4$; the witnesses of all five false statements, with their minimality claims (no transitivity failure in the groups of order less than $8$; no permutable non-normal subgroup in the eight non-abelian groups of order less than $16$, which it checks are of the stated orders and pairwise distinguished by element orders where orders agree; no normal product with non-normal factors in $S_3$, with the count of $4$ elements for two different subgroups of order $2$), the relation $b a b^{-1} = a^5$, the element $a b a^{-1} = a^4 b$, the lemma on subgroups of order $2$ for every subgroup of the group of order $16$, and that any two of its subgroups permute; that $Q_8$ is Hamiltonian and $S_3$ is not Dedekind; and the answers to Exercises 1, 2, 3, 4, 5 (the witness), 6(b) (with each product written in the solution), 11(b), 12, 13, 14, 15(b), 18 (including that the three subgroups of order $4$ of the dicyclic group are conjugate, and, for (b), which of the groups of (a), among them the five non-cyclic abelian groups of order at most $12$, have every proper normal subgroup cyclic), 19 (in $D_6$) and 21; since round 2 also the subgroups of $S_3$ and the $S_4$ witness with $HK = G$ for the false statement on normal products, the proper subgroups of $Q_8$, and $S_3 \times C_n$ for $n \le 12$ in Exercise 18. It also checks, as instances only, which do not earn the mark `script`: Exercise 7 in the group of order $30$ and in $C_{15}$; Exercises 16 and 17(b) for $Q_8 \times C_n$ with $n \le 8$ and for $Q_8 \times C_2 \times C_2$, with the subgroup of 17(a); Exercise 20 for $3 \le n \le 16$, with the subgroups $K$ and $N$ of its solution; the remark after the theorem on permuting subgroups ($S_4 = DS = SD$, the two cosets of $S$, and $(1\,2) D \ne D (1\,2)$) and that the permutable subgroups of $S_4$ are its normal ones; parts 1 and 2 of the theorem on intersections and products, the theorem on a subgroup times a normal subgroup, the modular law, the restriction of normality, the commuting of normal subgroups meeting only in the identity, and the theorem on cyclic normal subgroups, for every relevant choice in $S_3$, $D_4$, $Q_8$, $A_4$, $S_4$ and $D_6$; Exercise 6(a) for all triples of normal subgroups of $D_4$, $S_4$, $Q_8$ and $D_6$; and, in those groups and in the group of order $16$, that every maximal subgroup permuting with its conjugates is normal and that no proper subgroup $H$ has $H \cdot g H g^{-1} = G$.

**Independent mathematics review, 10 December 2026.** Re-derived the arguments about products, conjugates, normality and the modular law. SageMath independently checked the subgroup and lattice identities through $S_4$, the cyclic test for permutability, and the minimal orders of the stated counterexamples. The lesson's computation script passed.
