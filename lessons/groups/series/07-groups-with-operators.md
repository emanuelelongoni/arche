---
id: lesson.grp.series.groups-with-operators
title: Groups with operators, in outline
cluster: grp.series
state: draft
assumes:
  - id: grp.series.subnormal-subgroup
    reason: W-series are subnormal series whose terms are W-subgroups; their length (which counts repeated terms) and their factors are as defined there.
  - id: grp.series.refinement
    reason: W-refinements and W-equivalence are refinements and equivalence as defined there, with the factors compared by W-isomorphisms.
  - id: grp.series.composition-series
    reason: The case of no operators; the conventions that a composition series has no repeated terms and that the trivial group has the series of length 0 are carried over to W-composition series.
  - id: grp.series.composition-iff-unrefinable
    reason: Part 1 of Proof A of the operator Jordan–Hölder theorem repeats its proof with W-subgroups.
  - id: grp.series.butterfly-grid
    reason: Proof A of the operator Jordan–Hölder theorem uses the grid of subgroups H_(i,j), K_(j,i), X_(i,j), Y_(i,j) and the two equalities that make each cell a perspectivity.
  - id: grp.series.schreier-refinement
    reason: Proof A of the operator Jordan–Hölder theorem repeats its Proof A (the bijection of positions and the deletion of repeated terms) for W-series.
  - id: grp.series.jordan-holder
    reason: The theorem for no operators; Proofs A and B of the operator form repeat its Proofs A and B, and Exercise 16(b) uses it to give every composition series of G the length l(G).
  - id: grp.series.two-maximal-normal-subgroups
    reason: Proof B of the operator Jordan–Hölder theorem proves the operator form of this lemma inside the proof, following its Proof A.
  - id: grp.series.equivalence-ignores-trivial-factors
    reason: Deleting repeated terms from a W-series is part 1 of that lemma, applied to W-series; Proof A of the operator Jordan–Hölder theorem and the theorem on normal W-subgroups use it.
  - id: grp.series.refine-to-composition-series
    reason: Part 4 of the operator Jordan–Hölder theorem is the operator form of the bound in its part 1; Exercise 16 uses both clauses of its part 1 for ordinary series, the bound in (a) and the refinement to a composition series in (b).
  - id: grp.series.length-additive
    reason: The case of no operators of the theorem on normal W-subgroups; the proof given here follows its proof that cuts a composition series by N.
  - id: x.grp.series.composition-series.13
    reason: The proof of the theorem on normal W-subgroups is the operator form of that exercise, which cuts a composition series by a normal subgroup.
  - id: grp.homs.homomorphism
    reason: Operators are endomorphisms, and W-homomorphisms are homomorphisms with an extra condition.
  - id: grp.homs.kernel-normal
    reason: The kernel of a W-homomorphism is a normal subgroup.
  - id: grp.homs.first-isomorphism
    reason: Part 3 of the operator isomorphism theorems starts from the ordinary isomorphism and checks that it commutes with the operators.
  - id: grp.homs.second-isomorphism
    reason: Part 4 of the operator isomorphism theorems, used for every perspectivity and for the diamond in Proof B.
  - id: grp.homs.third-isomorphism
    reason: Part 5 of the operator isomorphism theorems.
  - id: grp.homs.correspondence
    reason: Part 6 of the operator isomorphism theorems restricts the correspondence to W-subgroups; Exercises 4 and 13 use the ordinary correspondence.
  - id: grp.homs.butterfly
    reason: Part 7 of the operator isomorphism theorems says that the subgroups and the isomorphism of the butterfly lemma are compatible with operators.
  - id: grp.homs.simple-group
    reason: W-simple groups generalise simple groups; Exercise 16 compares the two.
  - id: grp.homs.characteristic-subgroup
    reason: The special case W = Aut(G); Exercises 6 and 9.
  - id: grp.homs.automorphism-group
    reason: The special case W = Aut(G), and the automorphisms of D_4 in Exercise 9.
  - id: grp.homs.inner-automorphisms
    reason: The special cases W = G acting by conjugation and W = Inn(G); Exercises 1 and 6.
  - id: grp.cosets.normal-subgroup
    reason: A subgroup is a W-subgroup for conjugation exactly when it is normal; every W-series has each term normal in the one before.
  - id: grp.cosets.normal-intersection-and-product
    reason: Proof B uses that the product and the intersection of two normal subgroups are normal; the theorem on normal W-subgroups uses the same inside each term.
  - id: grp.cosets.dedekind-law
    reason: The proof of the theorem on normal W-subgroups shows that no step of the cut series is trivial on both sides by Dedekind's law.
  - id: grp.products.direct-product
    reason: The examples C_4 × C_2, C_2 × C_2 × C_2, C_3 × C_3 and C_2 × S_3.
  - id: grp.zoo.a4
    reason: The pair and the first false statement use V_4 inside A_4.
  - id: grp.zoo.s4
    reason: The example of the chief series of S_4 and Exercise 2.
  - id: grp.zoo.d4
    reason: The examples and Exercises 1, 2, 6 and 9 use D_4 with r of order 4 and s a reflection.
  - id: grp.zoo.dn
    reason: Exercise 2 uses D_6, of order 12.
  - id: grp.zoo.q8
    reason: Exercise 8 lists the groups of order 8, and part (b) of Exercise 9 uses the subgroups of Q_8 and the automorphism of Q_8 that permutes i, j, k cyclically.
  - id: grp.classification.order-up-to-7
    reason: The least witnesses of two false statements (that a W-simple group is simple, and that every subgroup of an abelian W-group is a W-subgroup) and part (b) of Exercise 9 use the list of the groups of order at most 7.
  - id: grp.classification.order-8
    reason: Part (b) of Exercise 8 runs through the five groups of order 8, and part (b) of Exercise 9 checks for each of them whether a characteristic subgroup fails to be fully invariant.
  - id: grp.series.abelian-composition-series
    reason: The false statement about (Q, +) contrasts it with the fact that an abelian group with a composition series is finite, and uses that fact to show that (Q, +) has no composition series.
  - id: grp.foundations.subgroups-of-cyclic
    reason: A cyclic group has exactly one subgroup of each order dividing its order; Exercises 2(d) and 9(b) and the false statement on admissible subgroups (every subgroup of C_4 is fully invariant) use it.
  - id: grp.actions.fixed-point-congruence
    reason: Exercise 17 counts the fixed points of a p-group acting on a p-group.
techniques: [tech.ask-what-the-proof-used, tech.carry-over-by-analogy, tech.check-well-definedness, tech.slide-across-the-diamond, tech.take-a-maximal-normal-subgroup, tech.induct-along-a-series, tech.restrict-and-project-a-series, tech.check-on-generators, tech.pass-through-a-characteristic-subgroup, tech.factor-through-the-quotient, tech.list-the-possible-kernels, tech.lift-from-a-quotient, tech.do-linear-algebra-over-fp, tech.search-the-small-groups-first, tech.pin-down-a-map-by-generator-images, tech.drop-a-hypothesis, tech.stabilise-a-flag, tech.act-on-normal-subgroup-by-automorphisms, tech.induct-on-the-order, tech.choose-an-extremal-object, tech.count-fixed-points-mod-p]
connections:
  - from: grp.series.operator-jordan-holder
    rel: generalises
    to: grp.series.jordan-holder
    reason: With no operators every subgroup is a W-subgroup and every isomorphism a W-isomorphism, and the operator theorem reads word for word as the Jordan–Hölder theorem.
  - from: grp.series.chief-jordan-holder
    rel: specialises
    to: grp.series.operator-jordan-holder
    reason: A chief series of G is a W-composition series of G for W = G acting by conjugation (part 2 of the theorem on special cases), and W-isomorphic chief factors are in particular isomorphic.
  - from: grp.series.operator-isomorphism-theorems
    rel: uses
    to: grp.homs.second-isomorphism
    reason: Each operator isomorphism theorem is the ordinary isomorphism, checked to commute with the operators; the second isomorphism theorem carries every perspectivity of the grid and the diamond.
  - from: grp.series.special-cases-of-operators
    rel: illuminates
    to: grp.extensions.maschke
    reason: A representation of a finite group H over a field is an abelian group with the elements of the group algebra as operators, and Maschke's theorem says that, when the characteristic does not divide the order of H, every W-subgroup has a complementary W-subgroup.
  - from: grp.series.dimension-from-jordan-holder
    rel: illuminates
    to: grp.abelian.rank-well-defined
    reason: One proof that the rank of a free abelian group Z^n is well defined passes to Z^n / pZ^n, a vector space over F_p with a basis of n elements, and the dimension theorem here makes n an invariant of that space.
  - from: grp.series.dimension-from-jordan-holder.proof-exchange-lemma
    rel: same-idea-as
    to: grp.series.krull-remak-schmidt
    reason: Both replace the members of one decomposition by members of another one at a time while keeping the whole space or group generated; here basis vectors are exchanged, there direct factors.
checks:
  scripts: [checks/groups_with_operators.py]
  attack: {date: 2026-12-05, objections: 25, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 14 changed units and units with an error or gap, and the assumes list"}
---

# Groups with operators, in outline

Throughout, series are written downwards, $G = G_0 \ge G_1 \ge \cdots \ge G_n = 1$, as in [[grp.series.subnormal-subgroup]]. The *length* of a series is $n$ and counts repeated terms; where the number of non-trivial factors is meant, this lesson says so in those words. $D_n$ is the dihedral group of order $2n$, generated by a rotation $r$ of order $n$ and a reflection $s$ with $s r s^{-1} = r^{-1}$. Inside $A_4$, $V_4 = \lbrace e, a, b, c \rbrace$ with $a = (1\,2)(3\,4)$, $b = (1\,3)(2\,4)$, $c = (1\,4)(2\,3)$. For $g$ in a group, $c_g$ is conjugation by $g$, the automorphism $x \mapsto g x g^{-1}$.

This lesson is an outline. It sets up one language in which composition series, chief series, series of characteristic subgroups, and composition series of modules and vector spaces are all the same thing, and it checks, step by step, that the proofs of lessons 04 and 05 go through in that language. Later lessons use it: [[lesson.grp.series.chief-series]] for chief series, [[lesson.grp.series.chain-conditions]] and [[lesson.grp.series.fitting-lemma]] for chain conditions and endomorphisms.

## Two cases first

<!-- unit: kind=pair id=grp.series.pair-v4-alone-and-v4-in-a4 check=attacked,script -->
**One group, two answers.**

*Case 1: $V_4$ on its own.* $V_4$ has five subgroups: $1$, $\langle a \rangle$, $\langle b \rangle$, $\langle c \rangle$ and $V_4$. It is abelian, so all of them are normal. It has three composition series,

$$V_4 > \langle a \rangle > 1, \qquad V_4 > \langle b \rangle > 1, \qquad V_4 > \langle c \rangle > 1,$$

each of length $2$ with factors $C_2, C_2$.

*Case 2: $V_4$ inside $A_4$, admitting only the subgroups that $A_4$ respects.* Now allow only those subgroups $H$ of $V_4$ that every conjugation $c_g$ with $g \in A_4$ carries into $H$. Take $t = (1\,2\,3)$. Conjugating by $t$ renames each point $i$ as $t(i)$, so

$$t a t^{-1} = (2\,3)(1\,4) = c, \qquad t c t^{-1} = (2\,4)(3\,1) = b, \qquad t b t^{-1} = (2\,1)(3\,4) = a .$$

So $c_t$ moves $\langle a \rangle$ to $\langle c \rangle$, $\langle c \rangle$ to $\langle b \rangle$ and $\langle b \rangle$ to $\langle a \rangle$: none of the three subgroups of order $2$ is admitted. Only $1$ and $V_4$ remain, and the only chain of admitted subgroups from $V_4$ down to $1$ that cannot be made longer is $V_4 > 1$, of length $1$.

**Prompt.** The group is the same in both cases. What changed between them, and why did the longest chain get shorter? If one wanted a Jordan–Hölder theorem for Case 2, what would the "factor" $V_4 / 1$ have to remember besides being a group of order $4$?

<details>
<summary>What the two cases share</summary>

What changed is the set of subgroups allowed. In Case 2 a subgroup is allowed only if a given set of endomorphisms of $V_4$ (the conjugations by elements of $A_4$, restricted to $V_4$) maps it into itself. With fewer subgroups allowed, $V_4$ has no allowed proper non-trivial normal subgroup, so it behaves as a simple group would, and the chain stops after one step. Case 1 is the same construction with no endomorphisms imposed.

A Jordan–Hölder theorem for Case 2 would compare factors not just as groups but as groups on which $A_4$ acts: two factors should count as the same only if some isomorphism between them carries the action of each $g$ on one to its action on the other. The rest of this lesson makes both ideas precise. A group together with a set of endomorphisms is a *group with operators*; the allowed subgroups are its *W-subgroups*; and the proofs of the refinement theorem and of the Jordan–Hölder theorem never use a subgroup that is not built from allowed ones, so they hold in this setting too. The chain $A_4 > V_4 > 1$ is a chief series of $A_4$, and Case 2 is the reason it cannot be refined.

</details>

## Statements

<!-- unit: kind=definition id=grp.series.operator-group check=attacked -->
**Definition (group with operators).** Let $W$ be a set. A *group with operator set $W$*, or *$W$-group*, is a group $G$ together with a map from $W$ to the set of endomorphisms of $G$ (homomorphisms $G \to G$, [[grp.homs.homomorphism]]). The endomorphism attached to $w \in W$ is written $x \mapsto w(x)$, so $w(xy) = w(x)\,w(y)$ for all $x, y \in G$. The elements of $W$ are the *operators*.

- A *$W$-subgroup* (also called an *admissible* subgroup) is a subgroup $H \le G$ with $w(h) \in H$ for every $w \in W$ and $h \in H$. A *normal $W$-subgroup* is a $W$-subgroup that is normal in $G$. Each operator maps a $W$-subgroup $H$ into itself, so it restricts to an endomorphism of $H$, and $H$ is a $W$-group with the same operator set.
- Let $G$ and $H$ be $W$-groups with the same set $W$. A *$W$-homomorphism* is a homomorphism $f : G \to H$ with $f(w(x)) = w(f(x))$ for every $w \in W$ and $x \in G$. A *$W$-isomorphism* is a bijective $W$-homomorphism; we write $G \cong_W H$. The inverse of a $W$-isomorphism $f$ is again one: for $y \in H$, $f\big(w(f^{-1}(y))\big) = w(y)$, so $w(f^{-1}(y)) = f^{-1}(w(y))$.

Nothing more is asked. The map from $W$ need not be injective (two operators may act alike), $W$ need not be a group, and the endomorphisms need not be invertible. Whether a subgroup is a $W$-subgroup depends only on the set of endomorphisms attached to $W$, and does not change if that set is enlarged by all composites of its members and by the identity: if $w(H) \subseteq H$ and $w'(H) \subseteq H$ then $w(w'(H)) \subseteq H$. With $W$ empty, every subgroup is a $W$-subgroup and every homomorphism a $W$-homomorphism.

<!-- unit: kind=definition id=grp.series.operator-composition-series check=attacked -->
**Definition ($W$-series, $W$-simple groups, $W$-composition series).** Let $G$ be a $W$-group.

- A *$W$-series* of $G$ is a subnormal series $G = G_0 \ge G_1 \ge \cdots \ge G_n = 1$ in which every $G_i$ is a $W$-subgroup. Then $G_{i+1}$ is a normal $W$-subgroup of the $W$-group $G_i$, so the factor $G_i / G_{i+1}$ is a $W$-group with $w(x G_{i+1}) = w(x)\, G_{i+1}$ (part 2 of [[grp.series.operator-isomorphism-theorems]]). A *$W$-refinement* of a $W$-series is a refinement in the sense of [[grp.series.refinement]] that is itself a $W$-series.
- Two $W$-series $G = G_0 \ge \cdots \ge G_n = 1$ and $G = H_0 \ge \cdots \ge H_m = 1$ are *$W$-equivalent* if $n = m$ and there is a bijection $\sigma$ of $\lbrace 0, \dots, n-1 \rbrace$ with $G_i / G_{i+1} \cong_W H_{\sigma(i)} / H_{\sigma(i)+1}$ for every $i$. $W$-equivalent series are equivalent; the converse fails ([[grp.series.false-isomorphic-operator-groups-are-operator-isomorphic]]).
- $G$ is *$W$-simple* if $G \ne 1$ and its only normal $W$-subgroups are $1$ and $G$. Only normal $W$-subgroups count: a simple group with $W$ empty is $W$-simple and may have many subgroups. A normal $W$-subgroup $M \ne G$ is a *maximal normal $W$-subgroup* if no normal $W$-subgroup $K$ satisfies $M < K < G$.
- A *$W$-composition series* is a $W$-series all of whose factors are $W$-simple. A $W$-simple group is not trivial, so a $W$-composition series has no repeated terms, and its length is its number of factors. The trivial group has exactly one, of length $0$.

With $W$ empty these are subnormal series, simple groups and composition series ([[grp.series.composition-series]]).

<!-- unit: kind=theorem id=grp.series.operator-isomorphism-theorems check=attacked -->
**Theorem (the isomorphism theorems with operators).** Let $G$ and $H$ be $W$-groups.

1. *Closure.* The intersection of any family of $W$-subgroups is a $W$-subgroup. If $A$ and $B$ are $W$-subgroups and $AB$ is a subgroup, then $AB$ is a $W$-subgroup. The subgroup generated by any family of $W$-subgroups is a $W$-subgroup. If $f : G \to H$ is a $W$-homomorphism, the image of a $W$-subgroup of $G$ is a $W$-subgroup of $H$, the preimage of a $W$-subgroup of $H$ is a $W$-subgroup of $G$, and $\ker f$ is a normal $W$-subgroup of $G$.
2. *Quotients.* If $N$ is a normal $W$-subgroup of $G$, then $w(xN) = w(x)N$ is a well-defined endomorphism of $G/N$ for each $w \in W$. So $G/N$ is a $W$-group, and the quotient map $q : G \to G/N$ is a $W$-homomorphism.
3. *First isomorphism theorem.* If $f : G \to H$ is a $W$-homomorphism, then $x \ker f \mapsto f(x)$ is a $W$-isomorphism $G / \ker f \cong_W f(G)$.
4. *Second isomorphism theorem.* If $A$ and $B$ are $W$-subgroups of $G$ and every element of $A$ normalises $B$, then $AB$ is a $W$-subgroup, $B \trianglelefteq AB$, $A \cap B$ is a normal $W$-subgroup of $A$, and $a(A \cap B) \mapsto aB$ is a $W$-isomorphism $A/(A \cap B) \cong_W AB/B$.
5. *Third isomorphism theorem.* If $N \le K$ are normal $W$-subgroups of $G$, then $K/N$ is a normal $W$-subgroup of $G/N$ and $(G/N)/(K/N) \cong_W G/K$.
6. *Correspondence.* If $N$ is a normal $W$-subgroup of $G$, then $K \mapsto K/N$ is a bijection from the $W$-subgroups $K$ of $G$ that contain $N$ to the $W$-subgroups of $G/N$; it preserves inclusion, and $K \trianglelefteq G$ exactly when $K/N \trianglelefteq G/N$. In particular a normal $W$-subgroup $M$ of $G$ is a maximal normal $W$-subgroup exactly when $G/M$ is $W$-simple.
7. *Butterfly lemma.* If $A^\ast \trianglelefteq A$ and $B^\ast \trianglelefteq B$ are $W$-subgroups of $G$, then the four subgroups $A^\ast(A \cap B^\ast) \trianglelefteq A^\ast(A \cap B)$ and $B^\ast(A^\ast \cap B) \trianglelefteq B^\ast(A \cap B)$ of the butterfly lemma ([[grp.homs.butterfly]]) and the subgroup $(A^\ast \cap B)(A \cap B^\ast) \trianglelefteq A \cap B$ are $W$-subgroups, and the isomorphisms of the lemma are $W$-isomorphisms:

$$\frac{A^\ast(A \cap B)}{A^\ast(A \cap B^\ast)} \ \cong_W\ \frac{A \cap B}{(A^\ast \cap B)(A \cap B^\ast)} \ \cong_W\ \frac{B^\ast(A \cap B)}{B^\ast(A^\ast \cap B)} .$$

Not every natural subgroup is a $W$-subgroup. The kernel of a single operator need not be one: in $C_2 \times C_2$ with the two operators $p(x, y) = (x, 0)$ and $\tau(x, y) = (y, x)$, the kernel of $p$ is $0 \times C_2$, and $\tau$ carries it to $C_2 \times 0$. Nor need the centre be one (Exercise 9).

<!-- unit: kind=theorem id=grp.series.operator-jordan-holder check=attacked -->
**Theorem (refinement and Jordan–Hölder with operators).** Let $G$ be a $W$-group.

1. A $W$-series of $G$ without repeated terms is a $W$-composition series if and only if it has no proper $W$-refinement.
2. *Schreier.* Any two $W$-series of $G$, each of length at least $1$, have $W$-refinements that are $W$-equivalent to each other. If neither given series has a repeated term, the two refinements can be chosen without repeated terms.
3. *Jordan–Hölder.* If $G$ has a $W$-composition series, any two $W$-composition series of $G$ are $W$-equivalent.
4. If $G$ has a $W$-composition series of length $n$, then every $W$-series of $G$ has at most $n$ non-trivial factors.

By part 3 the following are well defined when $G$ has a $W$-composition series: its *$W$-composition factors*, the factors of any $W$-composition series counted with multiplicity and up to $W$-isomorphism, and its *$W$-composition length* $l_W(G)$, the length of any $W$-composition series. With $W$ empty, parts 1 to 4 are [[grp.series.composition-iff-unrefinable]], [[grp.series.schreier-refinement]], [[grp.series.jordan-holder]] and the bound in part 1 of [[grp.series.refine-to-composition-series]] (that part also says that every subnormal series without repeated terms refines to a composition series, and Exercise 16(b) uses that clause).

<!-- unit: kind=theorem id=grp.series.operator-normal-subgroup-and-quotient check=attacked -->
**Theorem (normal $W$-subgroups and quotients).** Let $G$ be a $W$-group with a $W$-composition series and let $N$ be a normal $W$-subgroup of $G$. Then $N$ and $G/N$ have $W$-composition series, the $W$-composition factors of $G$ are those of $N$ together with those of $G/N$ (with multiplicity, up to $W$-isomorphism), and

$$l_W(G) = l_W(N) + l_W(G/N) .$$

The proof of existence does not use the Jordan–Hölder theorem; only the last two claims do. With $W$ empty this is [[grp.series.length-additive]].

<!-- unit: kind=theorem id=grp.series.special-cases-of-operators check=attacked -->
**Theorem (the standard choices of operators).** Let $G$ be a group. Call a subgroup $H$ *fully invariant* if $f(H) \subseteq H$ for every endomorphism $f$ of $G$.

1. *No operators.* With $W$ empty, the $W$-subgroups are all subgroups and the $W$-composition series are the composition series.
2. *Conjugation.* Let $W = G$, with $g$ acting as $c_g$. The $W$-subgroups of $G$ are its normal subgroups. A $W$-series is a normal series, and the $W$-composition series of $G$ are the normal series without repeated terms into which no normal subgroup of $G$ can be inserted. Such a series is called a *chief series* of $G$ (they are studied in [[grp.series.chief-series]]). A *chief factor* of $G$ is a quotient $H/K$ of normal subgroups $K < H$ of $G$ with no normal subgroup of $G$ strictly between them; the factors of a chief series are chief factors. If $N \trianglelefteq G$, then $N$ is a $W$-group with the conjugations restricted to it, and its $W$-subgroups, and also its normal $W$-subgroups, are the normal subgroups of $G$ contained in $N$.
3. *Inner automorphisms.* With $W = \operatorname{Inn}(G)$, each automorphism acting as itself, the $W$-subgroups are again the normal subgroups.
4. *Automorphisms.* With $W = \operatorname{Aut}(G)$ the $W$-subgroups are the characteristic subgroups ([[grp.homs.characteristic-subgroup]]).
5. *Endomorphisms.* With $W = \operatorname{End}(G)$ the $W$-subgroups are the fully invariant subgroups. Since $\operatorname{Inn}(G) \subseteq \operatorname{Aut}(G) \subseteq \operatorname{End}(G)$, a fully invariant subgroup is characteristic and a characteristic subgroup is normal.
6. *Modules.* Let $R$ be a ring and $M$ a left $R$-module. With $W = R$, the element $r$ acting on the abelian group $(M, +)$ as $m \mapsto rm$, the $W$-subgroups of $M$ are its submodules, the $W$-homomorphisms between $R$-modules are the $R$-linear maps, and the quotient of $M$ by a $W$-subgroup $N$, with its operators, is the quotient module $M/N$. In particular, for a vector space over a field $K$ with $W = K$, the $W$-subgroups are the subspaces and the $W$-homomorphisms are the linear maps.

In 6 the operator structure forgets the module axioms $(rs)m = r(sm)$, $(r + s)m = rm + sm$ and $1m = m$. None of submodule, quotient module or linear map refers to them, so nothing listed in 6 is lost.

<!-- unit: kind=theorem id=grp.series.dimension-from-jordan-holder check=attacked -->
**Theorem (dimension from Jordan–Hölder).** Let $V$ be a vector space over a field $K$, regarded as a $K$-group as in part 6 of [[grp.series.special-cases-of-operators]].

1. If $v_1, \dots, v_n$ is a basis of $V$ and $V_i$ is the span of $v_{i+1}, \dots, v_n$ (so $V_0 = V$ and $V_n = 0$), then $V = V_0 > V_1 > \cdots > V_n = 0$ is a $K$-composition series of $V$.
2. Consequently, if $V$ has a basis of $n$ elements, every basis of $V$ has exactly $n$ elements, and $n = l_K(V)$.

So the dimension of a vector space with a finite basis is its composition length as a group with the scalars as operators.

## Proofs

<!-- unit: kind=proof id=grp.series.operator-isomorphism-theorems.proof-check-each-map-commutes-with-operators of=grp.series.operator-isomorphism-theorems check=attacked -->
**Proof of the isomorphism theorems with operators: check each subgroup and each map once.**

*Idea.* The ordinary theorems build their subgroups from given ones by intersections, products, images and preimages, and their maps from inclusions and quotient maps. Check once that each of these respects the operators; the rest is the ordinary theorem.

Throughout, $w$ is any element of $W$. An endomorphism sends $e$ to $e$ and inverses to inverses.

*1.* If $x$ lies in every member of a family of $W$-subgroups, so does $w(x)$; so the intersection is a $W$-subgroup. If $a \in A$ and $b \in B$ then $w(ab) = w(a)\,w(b) \in AB$. The subgroup generated by a family of subgroups consists of the products $x_1 \cdots x_k$ with each $x_j$ or $x_j^{-1}$ in a member of the family; $w$ sends such a product to $w(x_1) \cdots w(x_k)$, which is again such a product, because $w(x_j^{-1}) = w(x_j)^{-1}$ and $w$ maps each member into itself. For a $W$-homomorphism $f$: if $A$ is a $W$-subgroup of $G$ and $a \in A$, then $w(f(a)) = f(w(a)) \in f(A)$; if $B$ is a $W$-subgroup of $H$ and $f(x) \in B$, then $f(w(x)) = w(f(x)) \in B$, so $w(x) \in f^{-1}(B)$. The trivial subgroup of $H$ is a $W$-subgroup, since $w(e) = e$, so $\ker f$, its preimage, is a $W$-subgroup; it is normal by [[grp.homs.kernel-normal]].

*2.* If $xN = yN$ then $x^{-1} y \in N$, so $w(x)^{-1} w(y) = w(x^{-1} y) \in N$ because $N$ is a $W$-subgroup, and $w(x)N = w(y)N$: the rule does not depend on the representative. It is an endomorphism: $w(xN \cdot yN) = w(xy)N = w(x)w(y)N = w(xN)\, w(yN)$. And $q(w(x)) = w(x)N = w(q(x))$, so $q$ is a $W$-homomorphism.

*3.* By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $\varphi(x \ker f) = f(x)$ is a well-defined isomorphism $G/\ker f \to f(G)$. Here $\ker f$ is a normal $W$-subgroup and $f(G)$ a $W$-subgroup, by 1, so both are $W$-groups, and

$$\varphi\big(w(x \ker f)\big) = \varphi\big(w(x) \ker f\big) = f(w(x)) = w(f(x)) = w\big(\varphi(x \ker f)\big) .$$

*4.* By the second isomorphism theorem ([[grp.homs.second-isomorphism]]), $AB$ is a subgroup, $B \trianglelefteq AB$, $A \cap B \trianglelefteq A$, and $a \mapsto aB$ is a homomorphism from $A$ onto $AB/B$ with kernel $A \cap B$. By 1, $AB$ and $A \cap B$ are $W$-subgroups. The map is the inclusion $A \to AB$, which commutes with every $w$, followed by the quotient map $AB \to AB/B$, a $W$-homomorphism by 2; so it is a $W$-homomorphism, and 3 makes the induced isomorphism a $W$-isomorphism.

*5.* By the third isomorphism theorem ([[grp.homs.third-isomorphism]]), $xN \mapsto xK$ is a well-defined homomorphism from $G/N$ onto $G/K$ with kernel $K/N$. It commutes with the operators: $w(xN) = w(x)N \mapsto w(x)K = w(xK)$. So $K/N$ is a normal $W$-subgroup by 1, and 3 gives the $W$-isomorphism.

*6.* By the correspondence theorem ([[grp.homs.correspondence]]), $K \mapsto K/N = q(K)$ is a bijection from the subgroups containing $N$ to the subgroups of $G/N$, with inverse $L \mapsto q^{-1}(L)$, preserving inclusion and normality. By 1 and 2, $q(K)$ is a $W$-subgroup when $K$ is, and $q^{-1}(L)$ is a $W$-subgroup when $L$ is. So the bijection restricts to $W$-subgroups. For the last sentence: the normal $W$-subgroups $K$ with $M \le K \le G$ correspond to the normal $W$-subgroups of $G/M$. So "no normal $W$-subgroup strictly between $M$ and $G$" says that $G/M$ has no normal $W$-subgroup other than $1$ and itself, and "$M \ne G$" says $G/M \ne 1$.

*7.* Each of the five subgroups is a product of intersections of $W$-subgroups, and is a subgroup by the butterfly lemma, so it is a $W$-subgroup by 1. Put $C = A \cap B$, $D = (A^\ast \cap B)(A \cap B^\ast)$ and $P = A^\ast(A \cap B^\ast)$. The proof of the butterfly lemma shows that $P \trianglelefteq A^\ast(A \cap B) = PC$ and $P \cap C = D$; these are the two equalities written out in Step 4 of [[grp.series.butterfly-grid.proof-apply-the-butterfly-lemma-in-each-cell]]. So $C$ normalises $P$, and 4 applied to the $W$-subgroups $C$ and $P$ gives the $W$-isomorphism $C/D \cong_W PC/P$, $cD \mapsto cP$, which is the first isomorphism of the display read backwards. The second is the same with $A$ and $B$ exchanged. $\blacksquare$

*Uses.* [[grp.homs.kernel-normal]], [[grp.homs.first-isomorphism]], [[grp.homs.second-isomorphism]], [[grp.homs.third-isomorphism]], [[grp.homs.correspondence]], [[grp.homs.butterfly]], [[grp.series.butterfly-grid]].
*Packaging.* Direct; each part is the ordinary theorem plus one check.

No proof by a different idea is offered. When every operator is an automorphism one might instead work inside the semidirect product of $G$ by the group of automorphisms the operators generate; that route is not taken here, since it cannot handle operators that are not invertible, such as the scalar $0$ on a vector space.

<!-- unit: kind=proof id=grp.series.operator-jordan-holder.proof-repeat-the-butterfly-argument of=grp.series.operator-jordan-holder check=attacked -->
**Proof A of the operator Jordan–Hölder theorem: rerun the refinement grid with $W$-subgroups.**

*Idea.* Read the proofs of lessons 03, 04 and 05 and mark every subgroup they form and every isomorphism they use. Each subgroup is a product of intersections of terms of the given series, so it is a $W$-subgroup; each isomorphism is a second isomorphism map, so it is a $W$-isomorphism. Nothing else in those proofs needs changing.

*Part 1.* This is the proof of [[grp.series.composition-iff-unrefinable.proof-insert-a-normal-subgroup-of-a-factor]] with the correspondence theorem replaced by part 6 of [[grp.series.operator-isomorphism-theorems]]. Let $G = G_0 > G_1 > \cdots > G_n = 1$ be a $W$-series without repeated terms. Fix $i$. Part 6, applied to the $W$-group $G_i$ and its normal $W$-subgroup $G_{i+1}$, says that $K \mapsto K/G_{i+1}$ is a bijection from the $W$-subgroups $K$ with $G_{i+1} \le K \le G_i$ to the $W$-subgroups of $G_i/G_{i+1}$, preserving inclusion, with $K \trianglelefteq G_i$ exactly when $K/G_{i+1} \trianglelefteq G_i/G_{i+1}$. $(\ast)$

If the series is not a $W$-composition series, some factor $G_i/G_{i+1}$ is not $W$-simple. It is not trivial, because $G_i \ne G_{i+1}$, so it has a normal $W$-subgroup other than $1$ and itself. By $(\ast)$ that subgroup is $K/G_{i+1}$ with $K$ a normal $W$-subgroup of $G_i$ and $G_{i+1} < K < G_i$. Also $G_{i+1} \trianglelefteq K$, since conjugation by an element of $K \le G_i$ carries $G_{i+1}$ to itself. Inserting $K$ gives a proper $W$-refinement.

Conversely, suppose there is a proper $W$-refinement with a new term. As in the cited proof, some stretch of it from $G_i$ to $G_{i+1}$ reads $G_i = K_0 \ge K_1 \ge \cdots \ge K_r = G_{i+1}$ with each $K_{j+1} \trianglelefteq K_j$ and some $K_j$ new; the first $K_t$ different from $G_i$ satisfies $K_t \trianglelefteq K_{t-1} = G_i$ and $G_{i+1} < K_t < G_i$ (if $K_t$ were $G_{i+1}$, no term of the stretch would be new). $K_t$ is a $W$-subgroup, because the refinement is a $W$-series. By $(\ast)$, $K_t/G_{i+1}$ is a normal $W$-subgroup of $G_i/G_{i+1}$ other than $1$ and the whole factor, so the factor is not $W$-simple.

*Part 2.* Let $\mathcal{H} : G = H_0 \ge \cdots \ge H_m = 1$ and $\mathcal{K} : G = K_0 \ge \cdots \ge K_n = 1$ be $W$-series with $m, n \ge 1$. Form the grid of [[grp.series.butterfly-grid]]:

$$H_{i,j} = H_{i+1}(H_i \cap K_j), \quad K_{j,i} = K_{j+1}(K_j \cap H_i), \quad X_{i,j} = H_i \cap K_j, \quad Y_{i,j} = (H_{i+1} \cap K_j)(H_i \cap K_{j+1}) .$$

By the grid theorem each of these is a subgroup; each is a product of intersections of $W$-subgroups, so by part 1 of [[grp.series.operator-isomorphism-theorems]] each is a $W$-subgroup. So the refinements $\mathcal{H}^\ast$ and $\mathcal{K}^\ast$ of the grid theorem are $W$-refinements of $\mathcal{H}$ and $\mathcal{K}$, both of length $mn$. Step 4 of [[grp.series.butterfly-grid.proof-apply-the-butterfly-lemma-in-each-cell]] shows $X_{i,j} \le H_{i,j} = H_{i,j+1} X_{i,j}$ and $H_{i,j+1} \cap X_{i,j} = Y_{i,j}$. Since $H_{i,j+1} \trianglelefteq H_{i,j}$, the subgroup $X_{i,j}$ normalises $H_{i,j+1}$, and part 4 of the operator isomorphism theorems gives

$$\frac{X_{i,j}}{Y_{i,j}} \ \cong_W\ \frac{H_{i,j}}{H_{i,j+1}}, \qquad \text{and in the same way} \qquad \frac{X_{i,j}}{Y_{i,j}} \ \cong_W\ \frac{K_{j,i}}{K_{j,i+1}} .$$

So the bijection $\sigma(in + j) = jm + i$ of [[grp.series.schreier-refinement.proof-butterfly-grid]] matches each factor of $\mathcal{H}^\ast$ with a $W$-isomorphic factor of $\mathcal{K}^\ast$, and the two refinements are $W$-equivalent. For the second sentence, delete repeated terms as in that proof. Deleting a term equal to the one before it leaves a $W$-series, since the remaining terms are still $W$-subgroups, and removes one trivial factor without changing the others ([[grp.series.equivalence-ignores-trivial-factors]], part 1). A $W$-isomorphism between two groups makes both trivial or neither, so $\sigma$ matches non-trivial factors with non-trivial factors, and its restriction to them shows that the two reduced series are $W$-equivalent. They still refine $\mathcal{H}$ and $\mathcal{K}$, for the reason given in the cited proof.

*Part 3.* This is [[grp.series.jordan-holder.proof-equivalent-refinements-of-unrefinable-series]] with $W$ added. If $G = 1$ its only $W$-composition series is the series of length $0$. Otherwise let $S$ and $T$ be $W$-composition series, each of length at least $1$. By part 2 they have $W$-equivalent $W$-refinements $S^\ast$ and $T^\ast$. By part 1, $S$ has no proper $W$-refinement, so every term of $S^\ast$ is a term of $S$, and, as in the cited proof, the non-trivial factors of $S^\ast$ are exactly the factors of $S$, each once. Likewise for $T$. The bijection between the factors of $S^\ast$ and $T^\ast$ matches non-trivial factors with non-trivial ones, so its restriction matches the factors of $S$ with $W$-isomorphic factors of $T$. In particular $S$ and $T$ have the same length.

*Part 4.* Let $S$ be a $W$-composition series of length $n$ and $T$ any $W$-series. If $G = 1$, every factor of $T$ is trivial and $n = 0$. Otherwise $S$ and $T$ have length at least $1$, and part 2 gives $W$-equivalent $W$-refinements $S^\ast$ and $T^\ast$. As in part 3, $S^\ast$ has exactly $n$ non-trivial factors, so $T^\ast$ has exactly $n$. Each non-trivial factor of $T$, say $T_j \ne T_{j+1}$, gives at least one non-trivial factor of $T^\ast$ in the stretch of $T^\ast$ from $T_j$ down to $T_{j+1}$, and different $j$ give different stretches. So $T$ has at most $n$ non-trivial factors. $\blacksquare$

*Uses.* [[grp.series.operator-isomorphism-theorems]] (parts 1, 4 and 6), [[grp.series.butterfly-grid]], [[grp.series.schreier-refinement]], [[grp.series.composition-iff-unrefinable]], [[grp.series.jordan-holder]], [[grp.series.equivalence-ignores-trivial-factors]], [[grp.series.refinement]].
*Packaging.* Direct, by rereading earlier proofs; no induction.

<!-- unit: kind=proof id=grp.series.operator-normal-subgroup-and-quotient.proof-cut-the-series-by-n of=grp.series.operator-normal-subgroup-and-quotient check=attacked -->
**Proof of the theorem on normal $W$-subgroups: cut a $W$-composition series by $N$.**

*Idea.* Intersect each term of a $W$-composition series of $G$ with $N$, and multiply each term by $N$. Each factor of the given series survives on exactly one side, inside $N$ or in $G/N$, and the other side gets a trivial factor there. This is [[x.grp.series.composition-series.13]] and [[grp.series.length-additive.proof-cut-a-composition-series-by-n]], with each subgroup and each isomorphism checked against the operators.

Let $G = G_0 > G_1 > \cdots > G_n = 1$ be a $W$-composition series and put $A_i = N \cap G_i$ and $B_i = G_i N$.

*The $A_i$.* Each $A_i$ is a $W$-subgroup (part 1 of [[grp.series.operator-isomorphism-theorems]]) and is normal in $G_i$, because $N \trianglelefteq G$. The subgroup $A_i \le G_i$ normalises $G_{i+1}$, so part 4 gives $A_{i+1} = A_i \cap G_{i+1} \trianglelefteq A_i$ and

$$A_i / A_{i+1} \ \cong_W\ A_i G_{i+1} / G_{i+1} .$$

$A_i G_{i+1}$ is a product of two normal $W$-subgroups of $G_i$, so it is a normal $W$-subgroup of $G_i$ ([[grp.cosets.normal-intersection-and-product]] and part 1), and by part 6 its image is a normal $W$-subgroup of the $W$-simple group $G_i / G_{i+1}$. So either $A_i = A_{i+1}$, or $A_i G_{i+1} = G_i$ and $A_i/A_{i+1} \cong_W G_i/G_{i+1}$.

*The $B_i$.* Each $B_i$ is a subgroup, since $N$ is normal, and a $W$-subgroup by part 1. $B_{i+1} \trianglelefteq B_i$: elements of $G_i$ normalise $G_{i+1}$ and $N$; for $n \in N$ and $g \in G_{i+1}$, $n g n^{-1} = g \cdot (g^{-1} n g) n^{-1} \in G_{i+1} N$. The map $\psi : G_i \to B_i / B_{i+1}$, $x \mapsto x B_{i+1}$, is the inclusion followed by a quotient map, so a $W$-homomorphism. It is onto, because each element of $B_i$ is $xm$ with $x \in G_i$ and $m \in N \le B_{i+1}$. Its kernel contains $G_{i+1}$ and is a normal $W$-subgroup of $G_i$ (part 1), so its image in $G_i/G_{i+1}$ is $1$ or everything; that is, the kernel is $G_{i+1}$ or $G_i$. In the first case part 3 gives $B_i / B_{i+1} \cong_W G_i / G_{i+1}$; in the second $B_i = B_{i+1}$.

*Exactly one side is non-trivial.* If $A_i \ne A_{i+1}$, then $A_i G_{i+1} = G_i$, so $B_i = A_i G_{i+1} N = G_{i+1} N = B_{i+1}$, because $A_i \le N$. If $A_i = A_{i+1}$ and $B_i = B_{i+1}$, then by Dedekind's law ([[grp.cosets.dedekind-law]]), with $G_{i+1} \le G_i$,

$$G_i = G_i \cap G_{i+1} N = G_{i+1} (G_i \cap N) = G_{i+1} A_i = G_{i+1} A_{i+1} = G_{i+1},$$

since $A_{i+1} \le G_{i+1}$; this contradicts $G_i \ne G_{i+1}$.

*Conclusion.* $N = A_0 \ge A_1 \ge \cdots \ge A_n = 1$ is a $W$-series of $N$ whose non-trivial factors are $W$-simple. In $G/N$, the subgroups $B_i/N$ are $W$-subgroups by part 6, with $B_{i+1}/N \trianglelefteq B_i/N$ and $(B_i/N)/(B_{i+1}/N) \cong_W B_i/B_{i+1}$ by part 5 applied in $B_i$; so $G/N = B_0/N \ge \cdots \ge B_n/N = 1$ is a $W$-series whose non-trivial factors are $W$-simple. Deleting repeated terms from both ([[grp.series.equivalence-ignores-trivial-factors]], part 1, which holds for $W$-series since only terms are removed) gives $W$-composition series of $N$ and of $G/N$. Each index $i$ contributes one factor, $W$-isomorphic to $G_i/G_{i+1}$, to exactly one of the two. So the two lengths add up to $n$, and the factors of the given series are those of the two new series together. No step so far used the Jordan–Hölder theorem. By part 3 of [[grp.series.operator-jordan-holder]], the lengths and factors do not depend on the series chosen, which gives the last two claims. $\blacksquare$

*Uses.* [[grp.series.operator-isomorphism-theorems]] (parts 1, 3, 4, 5, 6; part 5 for the series of $G/N$), [[grp.cosets.normal-intersection-and-product]], [[grp.cosets.dedekind-law]], [[grp.series.equivalence-ignores-trivial-factors]], and for the last two claims [[grp.series.operator-jordan-holder]].
*Packaging.* Direct, one index at a time.

<!-- unit: kind=proof id=grp.series.operator-jordan-holder.proof-repeat-the-diamond-induction of=grp.series.operator-jordan-holder check=attacked -->
**Proof B of part 3 of the operator Jordan–Hölder theorem: the diamond, by induction on length.**

*Idea.* The second terms $M$ and $N$ of two $W$-composition series are maximal normal $W$-subgroups. If $M \ne N$, then $MN = G$, and the two opposite sides of the diamond $G, M, N, M \cap N$ give $W$-isomorphic quotients. This is [[grp.series.jordan-holder.proof-intersect-two-maximal-normal-subgroups]] with every subgroup checked to be a $W$-subgroup.

The induction is on the length of a series, not on the order of the group, because the theorem is wanted for infinite $W$-groups such as vector spaces over infinite fields. We prove by strong induction on $n \ge 0$:

> $P(n)$: if a $W$-group has a $W$-composition series $S$ of length $n$, then every $W$-composition series of it is $W$-equivalent to $S$.

*Base.* If $n = 0$ the group is trivial, and its only $W$-series without repeated terms is the series of length $0$.

*The diamond with operators.* Let $M \ne N$ be maximal normal $W$-subgroups of a $W$-group $G$ and $D = M \cap N$. (i) $MN$ is a normal subgroup ([[grp.cosets.normal-intersection-and-product]]) and a $W$-subgroup (part 1 of [[grp.series.operator-isomorphism-theorems]]). If $N \le M$, then $N \le M < G$, and the maximality of $N$ forces $N = M$; so $N \not\le M$, $M < MN$, and the maximality of $M$ gives $MN = G$. (ii) By part 4, with $A = N$ and $B = M$, $G/M = NM/M \cong_W N/D$; likewise $G/N \cong_W M/D$. (iii) $D$ is a normal $W$-subgroup of $G$, hence of $M$; $M/D \cong_W G/N$ is $W$-simple by part 6, since $N$ is a maximal normal $W$-subgroup; so $D$ is a maximal normal $W$-subgroup of $M$, and likewise of $N$.

*Step.* Let $n \ge 1$, assume $P(k)$ for all $k < n$, and let $S : G = G_0 > G_1 > \cdots > G_n = 1$ and $T : G = H_0 > H_1 > \cdots > H_m = 1$ be $W$-composition series. As $G \ne 1$, $m \ge 1$. Put $M = G_1$ and $N = H_1$; by part 6 they are maximal normal $W$-subgroups, since $G/M$ and $G/N$ are $W$-simple.

If $M = N$, the parts of $S$ and $T$ below $M$ are $W$-composition series of the $W$-group $M$, the first of length $n - 1$; by $P(n-1)$ they are $W$-equivalent, and matching the common top factor $G/M$ finishes.

If $M \ne N$ (so $n \ge 2$, since for $n = 1$ the only maximal normal $W$-subgroup of the $W$-simple group $G$ is $1$), put $D = M \cap N$. $M$ has the $W$-composition series $M = G_1 > \cdots > G_n = 1$ and $D$ is a normal $W$-subgroup of $M$, so $D$ has a $W$-composition series $D = D_0 > D_1 > \cdots > D_k = 1$ by [[grp.series.operator-normal-subgroup-and-quotient]], whose proof of existence does not use the Jordan–Hölder theorem. By the diamond,

$$S' : G > M > D > D_1 > \cdots > D_k = 1 \qquad \text{and} \qquad T' : G > N > D > D_1 > \cdots > D_k = 1$$

are $W$-composition series. In $M$, the series $M > G_2 > \cdots > G_n$ and $M > D > \cdots > D_k$ are $W$-composition series, the first of length $n-1$, so by $P(n-1)$ they are $W$-equivalent and $k + 1 = n - 1$; hence $S$ is $W$-equivalent to $S'$. $S'$ and $T'$ are $W$-equivalent by swapping their top two factors, by (ii). In $N$, the series $N > D > \cdots > D_k$ has length $k + 1 = n - 1$, so by $P(n-1)$ the series $N = H_1 > \cdots > H_m$ is $W$-equivalent to it; hence $T'$ is $W$-equivalent to $T$. Composing the bijections, $S$ is $W$-equivalent to $T$. $\blacksquare$

*Uses.* [[grp.series.operator-isomorphism-theorems]] (parts 1, 4 and 6), [[grp.series.operator-normal-subgroup-and-quotient]] (existence only), [[grp.cosets.normal-intersection-and-product]], [[grp.series.two-maximal-normal-subgroups]] (whose proof is repeated here), [[grp.series.refinement]].
*Packaging.* Strong induction on the length of one series, the statement quantified over all $W$-groups.

**Comparing the two proofs.** Both prove the theorem by rereading proofs written for no operators, and both succeed for the same reason: every subgroup those proofs form is a product or an intersection of terms of the given series, and every isomorphism they use is a second isomorphism map. That is all the operators need. Proof A carries the whole grid, and in exchange it proves the refinement theorem as well, for any two $W$-series, and gives part 4, the bound on the number of non-trivial factors, which the dimension theorem below uses. Proof B needs only the diamond and the existence half of the theorem on normal $W$-subgroups, and inducts on length. Proof C of [[grp.series.jordan-holder]], which inducts on the order, also carries over, but only to finite $W$-groups. What does *not* carry over is any argument that uses a particular element. The proof that a simple abelian group has prime order ([[grp.series.abelian-composition-series]]) uses the cyclic subgroup generated by one element, and cyclic subgroups need not be $W$-subgroups; this is exactly where [[grp.series.false-abelian-with-operator-composition-series-is-finite]] comes from.

<!-- unit: kind=proof id=grp.series.special-cases-of-operators.proof-unwind-admissibility of=grp.series.special-cases-of-operators check=attacked -->
**Proof of the standard choices of operators: unwind "mapped into itself".**

*Idea.* In each case, "every operator maps $H$ into $H$" is the definition of the named kind of subgroup, or follows from it in one line.

*1.* With $W$ empty the condition on $H$ is empty.

*2.* $H$ is a $W$-subgroup exactly when $g H g^{-1} \subseteq H$ for every $g \in G$, which is the definition of a normal subgroup ([[grp.cosets.normal-subgroup]]). So a $W$-series is a series whose terms are normal in $G$, that is a normal series. A $W$-composition series has no repeated terms, and its factor $G_i / G_{i+1}$ is $W$-simple exactly when, by part 6 of [[grp.series.operator-isomorphism-theorems]] in $G_i$, no normal $W$-subgroup $K$ of $G_i$ satisfies $G_{i+1} < K < G_i$. A $W$-subgroup here is a normal subgroup of $G$, and a normal subgroup of $G$ inside $G_i$ is normal in $G_i$; so the condition says that no normal subgroup of $G$ lies strictly between $G_{i+1}$ and $G_i$. For $N \trianglelefteq G$ with the conjugations restricted to $N$: a subgroup $H \le N$ is a $W$-subgroup exactly when $g H g^{-1} \subseteq H$ for all $g \in G$, that is when $H \trianglelefteq G$; and such an $H$ is normal in $N$ as well.

*3.* The automorphisms in $\operatorname{Inn}(G)$ are exactly the maps $c_g$ ([[grp.homs.inner-automorphisms]]), so the set of endomorphisms attached to $W$ is the same as in 2.

*4.* $H$ is characteristic when $\alpha(H) = H$ for every automorphism $\alpha$. That implies $\alpha(H) \subseteq H$; conversely, if $\alpha(H) \subseteq H$ for all $\alpha$, then also $\alpha^{-1}(H) \subseteq H$, so $H \subseteq \alpha(H)$, and $\alpha(H) = H$.

*5.* The first sentence is the definition. Enlarging the set of operators can only shrink the set of $W$-subgroups, and $\operatorname{Inn}(G) \subseteq \operatorname{Aut}(G) \subseteq \operatorname{End}(G)$.

*6.* Each $m \mapsto rm$ is an endomorphism of $(M, +)$, because $r(m + m') = rm + rm'$. A subgroup $N$ of $(M, +)$ with $rN \subseteq N$ for all $r$ is by definition a submodule; an additive map $f$ with $f(rm) = r f(m)$ is by definition $R$-linear; and the operators on $M/N$ given by part 2 of the isomorphism theorems, $r(m + N) = rm + N$, are the scalar multiplication of the quotient module. For a field $K$, submodules are subspaces and $K$-linear maps are linear maps. $\blacksquare$

*Uses.* [[grp.cosets.normal-subgroup]], [[grp.homs.inner-automorphisms]], [[grp.homs.characteristic-subgroup]], [[grp.series.operator-isomorphism-theorems]].
*Packaging.* Direct, case by case. The theorem is a list of definitions seen through one lens; no second proof is offered.

<!-- unit: kind=proof id=grp.series.dimension-from-jordan-holder.proof-flag-of-spans of=grp.series.dimension-from-jordan-holder check=attacked -->
**Proof A of the dimension theorem: a basis is a composition series.**

*Idea.* A basis gives a chain of spans that drops by one vector at each step. Each step is a one-dimensional quotient, which has no subspaces strictly inside it other than $0$, so the chain is a $K$-composition series; Jordan–Hölder then says its length does not depend on the basis.

*1.* Each $V_i$ is a subspace, so a $K$-subgroup, normal because $(V, +)$ is abelian. Every element of $V_i$ is $a v_{i+1} + u$ with $a \in K$ and $u \in V_{i+1}$, so $V_i / V_{i+1}$ is spanned by the coset $\bar v = v_{i+1} + V_{i+1}$. This coset is not zero: if $v_{i+1} \in V_{i+1}$, then $v_{i+1}$ would be a linear combination of $v_{i+2}, \dots, v_n$, against the linear independence of the basis. A space $U$ spanned by one non-zero vector $\bar v$ is $K$-simple: it is not $0$, and a non-zero subspace contains some $c \bar v$ with $c \ne 0$, hence $c^{-1}(c \bar v) = \bar v$ and all its multiples, so it is $U$. So every factor is $K$-simple and the series is a $K$-composition series, of length $n$.

*2.* Let $B$ be a second basis. Suppose first that $B$ has at least $n + 1$ elements, and choose distinct $u_1, \dots, u_{n+1}$ in $B$. Let $U_k$ be the span of $u_{k+1}, \dots, u_{n+1}$. Then $V \ge U_0 > U_1 > \cdots > U_{n+1} = 0$ is a $K$-series of $V$, and each inclusion $U_k > U_{k+1}$ is strict for the reason given in 1, so it has at least $n + 1$ non-trivial factors. That contradicts part 4 of [[grp.series.operator-jordan-holder]], since $V$ has a $K$-composition series of length $n$. So $B$ is finite, with $m$ elements say; by 1 it gives a $K$-composition series of length $m$, and part 3 of the same theorem gives $m = n$. Then $l_K(V) = n$ by definition. $\blacksquare$

*Uses.* [[grp.series.special-cases-of-operators]] (part 6), [[grp.series.operator-jordan-holder]] (parts 3 and 4).
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.series.dimension-from-jordan-holder.proof-exchange-lemma of=grp.series.dimension-from-jordan-holder check=attacked -->
**Proof B of the first claim of part 2 of the dimension theorem: exchange vectors one at a time.**

*Idea.* If $u_1, \dots, u_m$ are linearly independent and lie in the span of $v_1, \dots, v_n$, then the $u$'s can be fed into the spanning list one at a time, each pushing out one of the $v$'s and leaving the span unchanged. If there were more $u$'s than $v$'s, the $v$'s would run out first, and the remaining $u$'s would depend on the earlier ones.

*Exchange lemma.* Let $u_1, \dots, u_m$ be linearly independent vectors in the span $S$ of $v_1, \dots, v_n$. We show that for each $k \le \min(m, n)$ the $v$'s can be renumbered so that $u_1, \dots, u_k, v_{k+1}, \dots, v_n$ span $S$. For $k = 0$ there is nothing to do. Suppose it holds for some $k < \min(m, n)$. Then $u_{k+1} \in S$, so

$$u_{k+1} = a_1 u_1 + \cdots + a_k u_k + b_{k+1} v_{k+1} + \cdots + b_n v_n$$

for some scalars. Some $b_j$ is not zero, for otherwise $u_{k+1}$ would be a combination of $u_1, \dots, u_k$, against independence. Renumber $v_{k+1}, \dots, v_n$ so that $b_{k+1} \ne 0$. Then

$$v_{k+1} = b_{k+1}^{-1}\big(u_{k+1} - a_1 u_1 - \cdots - a_k u_k - b_{k+2} v_{k+2} - \cdots - b_n v_n\big),$$

so the span of $u_1, \dots, u_{k+1}, v_{k+2}, \dots, v_n$ contains $v_{k+1}$ and hence the whole list $u_1, \dots, u_k, v_{k+1}, \dots, v_n$, whose span is $S$; it is contained in $S$ too. This completes the step. Now if $m > n$, the case $k = n$ says that $u_1, \dots, u_n$ span $S$, so $u_{n+1} \in S$ is a combination of $u_1, \dots, u_n$, against independence. Hence $m \le n$.

*Part 2.* Let $v_1, \dots, v_n$ be a basis and $B$ another. Any $n + 1$ distinct elements of $B$ would be independent vectors in the span of $v_1, \dots, v_n$, which the lemma forbids; so $B$ is finite, with $m \le n$ elements. Exchanging the roles of the two bases gives $n \le m$. $\blacksquare$

This proves only that every basis has $n$ elements. The second claim, $n = l_K(V)$, does not come from the exchange lemma: by part 1 the basis $v_1, \dots, v_n$ gives a $K$-composition series of length $n$, and $l_K(V)$ is well defined by part 3 of [[grp.series.operator-jordan-holder]], as in Proof A.

*Uses.* For the first claim, only the definitions of span, linear independence and basis; nothing from group theory. For the second, part 1 of the theorem and part 3 of [[grp.series.operator-jordan-holder]].
*Packaging.* Induction on the number of vectors exchanged, then a contradiction.

**Comparing the two proofs.** They rest on different ideas. Proof A never chooses a vector to exchange: it works with the chain of subspaces and lets the Jordan–Hölder theorem, that is the second isomorphism theorem used over and over, do the comparison. Proof B works with vectors and linear combinations and needs no quotients at all. Each shows something the other hides. Proof A says that dimension is a *length*, which is why it is additive along subspaces and quotients (Exercise 5) and why it extends to modules over any ring that have a composition series, such as $\mathbb{Z}/p^2\mathbb{Z}$ over $\mathbb{Z}$, of length $2$ and with no basis at all. Proof B proves more about vectors: with $m \le n$, the lemma completes the independent list $u_1, \dots, u_m$ to a spanning list of $S$ of $n$ vectors by adding $n - m$ of the $v$'s. When $v_1, \dots, v_n$ is a basis of $S$, the completed list is a basis too: if it were dependent, one of its vectors would be a combination of the others, so the remaining $n - 1$ vectors would span $S$; then $v_1, \dots, v_n$ would be $n$ independent vectors in $S$, the span of those $n - 1$ vectors, and the lemma would give $n \le n - 1$. Its exchange idea works wherever an exchange property holds without quotients, such as algebraic independence in field extensions. The same move, replacing the members of one decomposition by those of another one at a time, comes back for direct factors in [[grp.series.krull-remak-schmidt]].

## Examples and false neighbours

<!-- unit: kind=example id=grp.series.eg-v4-under-conjugation check=attacked,script -->
**Example (a Klein four-group under three different conjugations).**

- *$A_4$ acting on $V_4$.* As in the pair, the $A_4$-subgroups of $V_4$ are $1$ and $V_4$. So $V_4$ is $A_4$-simple, with the single $A_4$-composition series $V_4 > 1$.
- *$S_4$ acting on $V_4$.* $S_4$ contains $A_4$, so a subgroup preserved by all of $S_4$ is preserved by $A_4$; again only $1$ and $V_4$.
- *$D_4$ acting on $K = \lbrace e, r^2, s, r^2 s \rbrace$.* $K$ is a normal subgroup of $D_4$ isomorphic to $V_4$. Conjugation by $r$ fixes $r^2$ and sends $s$ to $r s r^{-1} = r^2 s$ (since $s r^{-1} = r s$). So $\langle s \rangle$ and $\langle r^2 s \rangle$ are exchanged, while $\langle r^2 \rangle$, the centre of $D_4$, is fixed by every conjugation. The $D_4$-subgroups of $K$ are $1$, $\langle r^2 \rangle$ and $K$, and $K > \langle r^2 \rangle > 1$ is its only $D_4$-composition series. Both factors have order $2$, and every element of $D_4$ acts as the identity on each: on $\langle r^2 \rangle$ because it is central, and on $K / \langle r^2 \rangle$ because $s$ and $r^2 s$ lie in the same coset of $\langle r^2 \rangle$.

So the same abstract group $V_4$ has $D_4$-composition length $2$ here and $A_4$-composition length $1$ in the pair: what matters is how the operators move its three subgroups of order $2$. Under $A_4$ they form one orbit of size $3$; under $D_4$ one of them is fixed and the other two are swapped.

<!-- unit: kind=example id=grp.series.eg-modules check=attacked,script -->
**Example (modules).**

- *$\mathbb{Z}/12\mathbb{Z}$ as a $\mathbb{Z}$-module.* With $W = \mathbb{Z}$, the integer $n$ acting as $x \mapsto nx$, every subgroup is a $W$-subgroup, since a subgroup contains all multiples of its elements. So the $W$-composition series are the ordinary composition series: the operators change nothing (Exercise 7 says why, in general).
- *$(\mathbb{Z}/2\mathbb{Z})^2$ as a module over the $2 \times 2$ matrices over $\mathbb{F}_2$.* Here $W$ is the set of sixteen matrices, acting on column vectors. The group has five subgroups, but only $0$ and the whole group are $W$-subgroups: a matrix carries any non-zero vector to any other, so a $W$-subgroup containing a non-zero vector contains all three. So the module is $W$-simple, of $W$-composition length $1$, while the group has composition length $2$.

<!-- unit: kind=example id=grp.series.eg-chief-series-of-s4 check=attacked,script -->
**Example (a group acting on itself by conjugation, and on a normal subgroup).** Let $W = G$ act on $G$ by conjugation. By part 2 of [[grp.series.special-cases-of-operators]] the $W$-subgroups are the normal subgroups, so a $W$-composition series is a chief series. For $G = S_4$, the normal subgroups are $1$, $V_4$, $A_4$ and $S_4$, a single chain, so

$$S_4 > A_4 > V_4 > 1$$

is the only $S_4$-composition series, with $S_4$-composition length $3$. The ordinary composition series of $S_4$ have length $4$; there are three of them, $S_4 > A_4 > V_4 > \langle x \rangle > 1$ with $x$ one of $a, b, c$. The step from $V_4$ to $1$ cannot be split when the operators are the conjugations, by the pair.

A normal subgroup $N$ of $G$ is a $G$-group in the same way, and its $G$-subgroups are the normal subgroups of $G$ that lie in $N$, not the normal subgroups of $N$. In the pair, $N = V_4$ and $G = A_4$: every subgroup of $V_4$ is normal in $V_4$, but only $1$ and $V_4$ are normal in $A_4$.

<!-- unit: kind=example id=grp.series.eg-maps-that-are-not-operators check=attacked,script -->
**Non-example (maps that are not endomorphisms).** Operators must be endomorphisms. Squaring, $x \mapsto x^2$, is an endomorphism of every abelian group, but not of $S_3$: with $x = (1\,2)$ and $y = (1\,3)$, $x^2 = y^2 = e$ while $xy = (1\,3\,2)$ and $(xy)^2 = (1\,2\,3) \ne e = x^2 y^2$. So $S_3$ with squaring is not a group with operators. (Every subgroup contains the squares of its elements, so for squaring nothing would go wrong with subgroups; but nothing is gained either.)

For a map that is not an endomorphism, part 1 of [[grp.series.operator-isomorphism-theorems]] can fail. In $C_2 \times C_2 \times C_2$, let $\mu$ fix $(0,0,0)$, $(1,0,0)$ and $(0,1,0)$, send $(1,1,0)$ to $(0,0,1)$, and fix the other four elements. The subgroups $A = \lbrace 0, (1,0,0) \rbrace$ and $B = \lbrace 0, (0,1,0) \rbrace$ are mapped into themselves, but their product $AB$, which contains $(1,1,0)$, is not. The proof of part 1 used $w(ab) = w(a)w(b)$ at exactly this point.

<!-- unit: kind=false-statement id=grp.series.false-operator-simple-means-simple check=attacked,script -->
**False: "a $W$-simple group is a simple group."**

*Why it is tempting.* "$W$-simple" reads as "simple, with operators", and with no operators the two are the same.

*Witness.* $V_4$ with $W = A_4$ acting by conjugation, as in the pair: it is $W$-simple and is not simple. One operator already suffices: $c_t$ with $t = (1\,2\,3)$ permutes the three subgroups of order $2$ cyclically. $V_4$ is the least witness. The groups of order at most $4$ are $1$, $C_2$, $C_3$, $C_4$ and $V_4$ ([[grp.classification.order-up-to-7]]); $1$ is not $W$-simple, $C_2$ and $C_3$ are simple, and $C_4$ is $W$-simple for no $W$, because every endomorphism sends its subgroup of order $2$, the set of $x$ with $x^2 = e$, into itself.

*Where the argument fails.* A $W$-simple group has no normal subgroups that are also $W$-subgroups other than $1$ and itself. A normal subgroup that the operators move, such as $\langle a \rangle$ here, is not counted.

<!-- unit: kind=false-statement id=grp.series.false-every-subgroup-is-admissible check=attacked,script -->
**False: "every subgroup of an abelian group with operators is a $W$-subgroup."**

*Why it is tempting.* In an abelian group every subgroup is normal, and for $W = G$ acting by conjugation the $W$-subgroups are the normal subgroups.

*Witness.* $C_2 \times C_2$ with the single operator $\tau(x, y) = (y, x)$. The subgroup $C_2 \times 0$ is not mapped into itself. The $\tau$-subgroups are $0$, the diagonal $\lbrace (0,0), (1,1) \rbrace$ and the whole group. No abelian group of order less than $4$ will do, nor the other group of order $4$, $C_4$ ([[grp.classification.order-up-to-7]]): $C_1$, $C_2$ and $C_3$ have no subgroups other than $1$ and the whole group, and every subgroup of $C_4$ is fully invariant. Indeed $C_4$ has exactly one subgroup of each order $1$, $2$, $4$ ([[grp.foundations.subgroups-of-cyclic]]), and the one of order $2$ is the set of $x$ with $2x = 0$, which every endomorphism maps into itself.

*Where the argument fails.* Conjugation by elements of an abelian group is the identity, so it preserves every subgroup; but the operators of an abelian $W$-group can be any endomorphisms, and they need not come from conjugation.

<!-- unit: kind=false-statement id=grp.series.false-abelian-with-operator-composition-series-is-finite check=attacked -->
**False: "an abelian group with operators that has a $W$-composition series is finite."**

*Why it is tempting.* With no operators it is true: an abelian group with a composition series is finite, since its composition factors are abelian simple groups, so of prime order ([[grp.series.abelian-composition-series]]).

*Witness.* $(\mathbb{Q}, +)$ with $W = \mathbb{Q}$, the rational $c$ acting as $x \mapsto cx$: a one-dimensional vector space over $\mathbb{Q}$. A $W$-subgroup containing some $q \ne 0$ contains $c q$ for every $c \in \mathbb{Q}$, which is all of $\mathbb{Q}$. So $\mathbb{Q}$ is $W$-simple and $\mathbb{Q} > 0$ is a $W$-composition series of length $1$. As a group without operators, $\mathbb{Q}$ has no composition series at all: it is abelian and infinite, and an abelian group with a composition series is finite ([[grp.series.abelian-composition-series]]).

*Where the argument fails.* The proof that a simple abelian group has prime order picks an element $x \ne e$ and uses that $\langle x \rangle$ is a normal subgroup. With operators, $\langle x \rangle$ need not be a $W$-subgroup: here $\langle 1 \rangle = \mathbb{Z}$ is not mapped into itself by $x \mapsto \tfrac{1}{2} x$. The smallest $W$-subgroup containing $x$ is all of $\mathbb{Q}$.

<!-- unit: kind=false-statement id=grp.series.false-operator-length-equals-composition-length check=attacked,script -->
**False: "the $W$-composition length of a group equals its composition length."**

*Why it is tempting.* Jordan–Hölder holds in both settings, and both lengths count the steps of a longest chain.

*Witness.* $V_4$ under conjugation by $A_4$: its $A_4$-composition length is $1$ and its composition length is $2$. Also $S_4$ under conjugation, of lengths $3$ and $4$ ([[grp.series.eg-chief-series-of-s4]]).

*Where the argument fails.* A $W$-composition series is a chain that cannot be refined *by $W$-subgroups*. Fewer subgroups are available, so the chains can stop sooner. What is true is the inequality $l_W(G) \le l(G)$ whenever $G$ has a composition series, with equality exactly when some composition series consists of $W$-subgroups (Exercise 16).

<!-- unit: kind=false-statement id=grp.series.false-isomorphic-operator-groups-are-operator-isomorphic check=attacked,script -->
**False: "two $W$-groups that are isomorphic as groups are $W$-isomorphic", and its form for series, "two $W$-series of one $W$-group that are equivalent are $W$-equivalent".**

*Why it is tempting.* The Jordan–Hölder theorem with operators is often quoted as giving "the same factors", and the factors are groups.

*Witness.* $C_2$ with one operator $w$, once acting as the identity and once as the trivial endomorphism $x \mapsto e$. Both are $W$-simple, since $C_2$ is simple. They are isomorphic as groups, but the only isomorphism $\varphi : C_2 \to C_2$ is the identity, and $\varphi(w(x)) = w(\varphi(x))$ would say $x = e$ for the generator $x$. This is the least witness, since the trivial group carries only one $W$-structure. Similarly $C_3$ with $w$ acting as the identity and as inversion.

For series, take $G = C_2 \times C_2 \times C_2$, written additively, with one operator $w(x, y, z) = (x, 0, 0)$. The subgroups $A = \lbrace (x, y, 0) \rbrace$ and $B = \lbrace (0, y, z) \rbrace$ are $W$-subgroups ($w$ maps $A$ into $A$ and $B$ to $0$), so $G > A > 0$ and $G > B > 0$ are $W$-series. Each has one factor of order $2$ and one of order $4$, isomorphic to $C_2$ and $C_2 \times C_2$, so the two series are equivalent. On $G/A$, $w$ acts as the trivial endomorphism, since $w(G) \subseteq A$; on $G/B$ it acts as the identity, since $w(x, y, z) - (x, y, z) = (0, -y, -z) \in B$. A bijection of factors respecting orders must match $G/A$ with $G/B$, and these are not $W$-isomorphic, as for $C_2$ above. So the series are not $W$-equivalent. They are not $W$-composition series: $A$ and $B$ are not $W$-simple.

*Where the argument fails.* A $W$-isomorphism must carry the action of each operator on one group to its action on the other. The $W$-composition factors record the group *and* how the operators act on it, and the Jordan–Hölder theorem with operators asserts that this finer information is an invariant.

## Exercises

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** List the $W$-subgroups in each case.

(a) $V_4 = \lbrace e, a, b, c \rbrace$ with one operator $\alpha$, the automorphism exchanging $a$ and $b$ and fixing $c$.
(b) $D_4$ with one operator, conjugation by $r$.
(c) $C_4 \times C_2$, written additively as pairs $(u, v)$ with $u$ modulo $4$ and $v$ modulo $2$, with one operator $\beta(u, v) = (u, v + u)$, where $v + u$ is read modulo $2$.

<details>
<summary>Solution</summary>

**Answer.** (a) $1$, $\langle c \rangle$, $V_4$. (b) The six normal subgroups: $1$, $\langle r^2 \rangle$, $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$, $\lbrace e, r^2, rs, r^3 s \rbrace$, $D_4$. (c) Six of the eight subgroups: all except $\langle (1, 0) \rangle$ and $\langle (1, 1) \rangle$.

(a) $\alpha$ fixes $\langle c \rangle$ and exchanges $\langle a \rangle$ with $\langle b \rangle$.

(b) Conjugation by $r$ fixes the rotations, sends $s \mapsto r s r^{-1} = r^2 s$, $r^2 s \mapsto r^4 s = s$, $rs \mapsto r^3 s$ and $r^3 s \mapsto rs$. A subgroup is preserved exactly when it contains $r^2 s$ whenever it contains $s$, and $r^3 s$ whenever it contains $rs$, and conversely. Of the ten subgroups of $D_4$, this rules out the four of order $2$ generated by a reflection and keeps the other six. Those six are exactly the normal subgroups. Conjugation by $s$ also preserves each of them, and every conjugation $c_g$ is a composite of $c_r$ and $c_s$, since $c_{gh} = c_g c_h$ and $r, s$ generate $D_4$; so one operator here has the same $W$-subgroups as all of $D_4$ acting by conjugation.

(c) $\beta$ is an endomorphism because reduction modulo $2$ is a homomorphism from $\mathbb{Z}/4$ to $\mathbb{Z}/2$, and it is bijective. The eight subgroups are $0$; $\langle (2, 0) \rangle$, $\langle (0, 1) \rangle$, $\langle (2, 1) \rangle$; $\langle (1, 0) \rangle$, $\langle (1, 1) \rangle$, $E = \lbrace (0,0), (2,0), (0,1), (2,1) \rbrace$; and the whole group. $\beta$ fixes every element of $E$ (for $u$ even it changes nothing), so $0$, the three subgroups of order $2$ and $E$ are preserved, and so is the whole group. $\beta(1, 0) = (1, 1)$ and $\beta(1, 1) = (1, 0)$, so $\beta$ exchanges the two cyclic subgroups of order $4$.

**Techniques.** [[tech.check-on-generators]] (part (b): to show that the six subgroups are normal, check conjugation by the generators $r$ and $s$ only).

**Where else.** The normal closure of a subgroup is found by the same check ([[grp.cosets.normal-closure]]); the inner automorphisms are generated by those of the generators of $G$ ([[grp.homs.inner-automorphisms]]).

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** In each case $N$ is a normal subgroup of $G$, and $G$ acts on $N$ by conjugation. Find all the $G$-composition series of $N$, their factors, and how $G$ acts on each factor.

(a) $N = V_4$ in $G = A_4$. (b) $N = V_4$ in $G = S_4$. (c) $N = \lbrace e, r^2, s, r^2 s \rbrace$ in $G = D_4$. (d) $N = \langle r \rangle$, the rotations, in $G = D_6$.

<details>
<summary>Solution</summary>

**Answer.** (a) One series, $V_4 > 1$, with one factor $V_4$; each element of $V_4$ acts on it as the identity, and $A_4$ permutes $a, b, c$ only cyclically, the $3$-cycles giving the two cyclic permutations. (b) One series, $V_4 > 1$, with one factor $V_4$; each element of $V_4$ acts on it as the identity, and $S_4$ induces all six permutations of $\lbrace a, b, c \rbrace$, a transposition such as $(1\,2)$ fixing one of them and exchanging the other two. (c) One series, $N > \langle r^2 \rangle > 1$, factors $C_2, C_2$, with every element of $D_4$ acting as the identity on both. (d) Two series, $\langle r \rangle > \langle r^2 \rangle > 1$ and $\langle r \rangle > \langle r^3 \rangle > 1$; in both, one factor is $C_2$ with every element of $D_6$ acting as the identity and the other is $C_3$ with $s$ acting as inversion and $r$ as the identity.

The series in (a), (b) and (c) are found in the pair and in [[grp.series.eg-v4-under-conjugation]]. For the actions in (a) and (b): $V_4$ is abelian, so conjugation by its elements is the identity on it. Each $c_g$ restricts to an automorphism of $V_4$ and so permutes the three elements of order $2$, giving a homomorphism from $S_4$ to the permutations of $\lbrace a, b, c \rbrace$ whose kernel contains $V_4$. Restricted to $A_4$, the kernel contains $V_4$, of index $3$ in $A_4$, so the image has at most $3$ elements; the $3$-cycle $(1\,2\,3)$ permutes $a, b, c$ cyclically (the pair); so $A_4$ gives exactly the three cyclic permutations. In $S_4$ also the transposition $(1\,2)$ occurs: it fixes $a = (1\,2)(3\,4)$, and it sends $b = (1\,3)(2\,4)$ to $(2\,3)(1\,4) = c$, so it exchanges $b$ and $c$. Composing this exchange of $b$ and $c$ with the two cyclic permutations of $\lbrace a, b, c \rbrace$ gives the other two transpositions of $\lbrace a, b, c \rbrace$, so $S_4$ induces all six permutations, and the kernel, of index $6$ in $S_4$, is exactly $V_4$. So $V_4$ is the same group in (a) and (b), but $S_4$ moves its elements in more ways than $A_4$ does.

(d) $\langle r \rangle \cong C_6$ is cyclic, so it has exactly one subgroup of each order $1, 2, 3, 6$ ([[grp.foundations.subgroups-of-cyclic]]). Conjugation by any $g \in D_6$ maps $\langle r \rangle$ onto itself, because it is normal, and maps a subgroup of order $d$ to a subgroup of order $d$; so every subgroup of $\langle r \rangle$ is a $G$-subgroup. Hence the $G$-composition series are the composition series of $C_6$: $\langle r \rangle > \langle r^2 \rangle > 1$ (factors of orders $2$ and $3$) and $\langle r \rangle > \langle r^3 \rangle > 1$ (factors of orders $3$ and $2$). Since $s r s^{-1} = r^{-1}$, $s$ acts on $\langle r^2 \rangle$ and on $\langle r \rangle / \langle r^3 \rangle$ by inversion, which is not the identity on a group of order $3$; on a group of order $2$ inversion is the identity. The rotations act as the identity, since $\langle r \rangle$ is abelian. So the two series have $G$-isomorphic factors matched crosswise, as the Jordan–Hölder theorem with operators requires.

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]] (part (d): each subgroup of the cyclic group $\langle r \rangle$ is the only one of its order, so it is characteristic in $\langle r \rangle$ and therefore normal in $D_6$).

**Where else.** The same step shows that the Sylow subgroup of a normal subgroup, when it is the only one, is normal in the whole group ([[grp.sylow.counting]]); the centre and the derived subgroup of a normal subgroup are normal for the same reason ([[grp.homs.characteristic-subgroup]]).

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.03 form=prove marking=judged level=1 check=attacked -->
**Exercise 3.** Let $f : G \to H$ be a $W$-homomorphism and $N$ a normal $W$-subgroup of $G$ with $N \le \ker f$.

(a) Show that $\bar f(xN) = f(x)$ defines a $W$-homomorphism $\bar f : G/N \to H$, and that it is the only homomorphism with $\bar f(xN) = f(x)$ for all $x$.
(b) Show that a $W$-homomorphism out of a $W$-simple group is injective or sends every element to $e$.
(c) Deduce the first isomorphism theorem for $W$-groups from (a): $G/\ker f \cong_W f(G)$.

<details>
<summary>Solution</summary>

(a) If $xN = yN$ then $x^{-1}y \in N \le \ker f$, so $f(x)^{-1} f(y) = f(x^{-1}y) = e$ and $f(x) = f(y)$: $\bar f$ is well defined. It is a homomorphism: $\bar f(xN \cdot yN) = \bar f(xyN) = f(xy) = f(x)f(y)$. It commutes with the operators, using the operators on $G/N$ from part 2 of [[grp.series.operator-isomorphism-theorems]]:

$$\bar f\big(w(xN)\big) = \bar f\big(w(x)N\big) = f(w(x)) = w(f(x)) = w\big(\bar f(xN)\big) .$$

Every element of $G/N$ is some $xN$, so the condition $\bar f(xN) = f(x)$ leaves no choice.

(b) Let $S$ be $W$-simple and $f : S \to H$ a $W$-homomorphism. Its kernel is a normal $W$-subgroup of $S$ (part 1 of the operator isomorphism theorems), so it is $1$ or $S$. If it is $1$, $f$ is injective; if it is $S$, $f$ sends everything to $e$.

(c) $\ker f$ is a normal $W$-subgroup (part 1), so (a) with $N = \ker f$ gives a $W$-homomorphism $\bar f : G/\ker f \to H$, $x \ker f \mapsto f(x)$. Its image is $f(G)$, a $W$-subgroup of $H$. It is injective: $\bar f(x \ker f) = e$ means $f(x) = e$, that is $x \in \ker f$, so $x \ker f$ is the identity of $G/\ker f$. So $\bar f$ is a bijective $W$-homomorphism onto $f(G)$, that is a $W$-isomorphism; its inverse is a $W$-homomorphism by [[grp.series.operator-group]].

**Techniques.** [[tech.factor-through-the-quotient]] (parts (a) and (c)); [[tech.list-the-possible-kernels]] (part (b)).

**Where else.** Without operators: [[grp.homs.quotient-universal-property]]; a homomorphism out of a simple group is injective or trivial ([[grp.homs.simple-group]]). Part (b), for modules over a group algebra, is half of Schur's lemma.

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.04 form=prove marking=judged level=2 check=attacked -->
**Exercise 4.** A *minimal normal subgroup* of a group $G$ is a normal subgroup $N \ne 1$ such that the only normal subgroups of $G$ contained in $N$ are $1$ and $N$. Let $G$ act on its normal subgroups by conjugation.

(a) Show that a normal subgroup $N$ of $G$ is a minimal normal subgroup exactly when $N$ is $G$-simple.
(b) Let $K < H$ be normal subgroups of $G$. Show that $H/K$, as a $G$-group (with $g$ acting as $hK \mapsto g h g^{-1} K$), is $G$-simple exactly when $H/K$ is a minimal normal subgroup of $G/K$.

<details>
<summary>Solution</summary>

(a) By part 2 of [[grp.series.special-cases-of-operators]], the normal $G$-subgroups of $N$ are the normal subgroups of $G$ contained in $N$. So "$N \ne 1$ and its only normal $G$-subgroups are $1$ and $N$" says word for word that $N$ is a minimal normal subgroup.

(b) The action of $g$ on $H/K$ is the restriction of conjugation by $gK$ in $G/K$, since $gK \cdot hK \cdot (gK)^{-1} = g h g^{-1} K$. So a subgroup of $H/K$ is a $G$-subgroup exactly when it is normalised by every element of $G/K$, that is when it is normal in $G/K$; and such a subgroup is normal in $H/K$. Hence $H/K$ is $G$-simple exactly when $H/K \ne 1$ and its only subgroups normal in $G/K$ are $1$ and $H/K$, which is the definition of a minimal normal subgroup of $G/K$. By the correspondence theorem ([[grp.homs.correspondence]]) the same condition says that no normal subgroup of $G$ lies strictly between $K$ and $H$: $H/K$ is a chief factor of $G$, as defined in part 2 of [[grp.series.special-cases-of-operators]].

**Techniques.** [[tech.lift-from-a-quotient]] (part (b): normal subgroups of $G/K$ inside $H/K$ are the images of normal subgroups of $G$ between $K$ and $H$).

**Where else.** Chief factors are minimal normal subgroups of quotients in [[grp.series.chief-series]]; minimal normal subgroups are studied in [[grp.series.minimal-normal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.05 form=prove marking=judged level=3 check=attacked -->
**Exercise 5.** Let $V$ be a vector space over a field $K$ with a basis of $n$ elements, and let $U$ be a subspace. Without assuming any theorem of linear algebra about dimension, show:

(a) $U$ and $V/U$ have finite bases, and $\dim U + \dim V/U = \dim V$, where $\dim$ is the number of elements of a basis;
(b) $U$ has a complement $C$ (a subspace with $U \cap C = 0$ and $U + C = V$), and every complement $C$ of $U$ has $\dim C = \dim V - \dim U$.

<details>
<summary>Solution</summary>

(a) $V$ is a $K$-group with the $K$-composition series of [[grp.series.dimension-from-jordan-holder]], and $U$ is a normal $K$-subgroup (a subspace, in an abelian group). By [[grp.series.operator-normal-subgroup-and-quotient]], $U$ and $V/U$ have $K$-composition series and $l_K(U) + l_K(V/U) = l_K(V) = n$.

A $K$-composition series of a space $X$ gives a basis. Let $X = X_0 > X_1 > \cdots > X_k = 0$ be one. Each factor $X_{i-1}/X_i$ is $K$-simple; any non-zero vector of it spans a non-zero subspace, which must be the whole factor. Choose $x_i \in X_{i-1}$ outside $X_i$. We show by downward induction on $i$ that $x_{i+1}, \dots, x_k$ is a basis of $X_i$. For $i = k$ the list is empty and $X_k = 0$. If $x_{i+1}, \dots, x_k$ is a basis of $X_i$, then every $y \in X_{i-1}$ satisfies $y + X_i = c(x_i + X_i)$ for some $c \in K$, so $y - c x_i \in X_i$, and $x_i, \dots, x_k$ span $X_{i-1}$; if $c x_i + \sum_{j > i} c_j x_j = 0$, then $c x_i \in X_i$, so $c = 0$ (otherwise $x_i \in X_i$), and then all $c_j = 0$. So $X$ has a basis of $k = l_K(X)$ elements, and by the dimension theorem every basis of $X$ has $l_K(X)$ elements. Applied to $U$ and $V/U$, this gives finite bases and $\dim U + \dim V/U = n$.

(b) Let $b_1, \dots, b_m$ be vectors of $V$ whose cosets $b_j + U$ form a basis of $V/U$, and let $C$ be the span of the $b_j$. If $\sum a_j b_j \in U$, with scalars $a_j \in K$, then $\sum a_j (b_j + U) = 0$, so all $a_j = 0$; this shows both that $U \cap C = 0$ and that $b_1, \dots, b_m$ are linearly independent. For $v \in V$, write $v + U = \sum a_j (b_j + U)$; then $v - \sum a_j b_j \in U$, so $v \in U + C$. Hence $C$ is a complement. Now let $C$ be any complement of $U$. The map $C \to V/U$, $c \mapsto c + U$, is linear, so a $K$-homomorphism; it is injective because $C \cap U = 0$, and onto because every $v = u + c$ with $u \in U$, $c \in C$ has $v + U = c + U$. So this map, call it $\varphi$, is a $K$-isomorphism $C \to V/U$. By (a), applied to the subspace $C$, $C$ has a finite basis $d_1, \dots, d_k$. Its image $\varphi(d_1), \dots, \varphi(d_k)$ is a basis of $V/U$: it spans, because $\varphi$ is linear and onto, and it is independent, because $\sum a_i \varphi(d_i) = 0$ gives $\varphi(\sum a_i d_i) = 0$, so $\sum a_i d_i = 0$ as $\varphi$ is injective, and all $a_i = 0$. By the dimension theorem every basis of $V/U$ has $\dim V/U$ elements, so $\dim C = k = \dim V/U = \dim V - \dim U$.

**Techniques.** None from the registry. The solution reads dimension as a composition length and applies additivity of length; the construction in (b) only lifts a basis of the quotient.

**Where else.** Additivity of composition length without operators is [[grp.series.length-additive]]; the adapted bases of Exercise 10 are built as in this solution.

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** True or false? Give a proof or a witness for each. $G$ is a $W$-group.

(a) If $H$ is a $W$-subgroup of $G$ and $K$ is a $W$-subgroup of the $W$-group $H$, then $K$ is a $W$-subgroup of $G$.
(b) Every characteristic subgroup of a group $G$ is a $W$-subgroup for $W = \operatorname{Inn}(G)$.
(c) If $K$ is a normal $W$-subgroup of the $W$-group $H$, and $H$ is a normal $W$-subgroup of $G$, then $K$ is normal in $G$.
(d) If every operator is an inner automorphism of $G$ and $G$ is $W$-simple, then $G$ is simple.
(e) Every $W$-simple group is simple.
(f) An abelian $W$-group that has a $W$-composition series is finite.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False. (d) True. (e) False. (f) False.

(a) The operators of $H$ are the operators of $G$ restricted to $H$, so "every $w$ maps $K$ into $K$" means the same in $H$ and in $G$.

(b) A characteristic subgroup is mapped onto itself by every automorphism, in particular by every inner automorphism; so it is an $\operatorname{Inn}(G)$-subgroup, that is a normal subgroup ([[grp.series.special-cases-of-operators]], parts 3 and 4).

(c) Take $W$ empty, $G = D_4$, $H = \lbrace e, r^2, s, r^2 s \rbrace$ and $K = \langle s \rangle$. $K$ has index $2$ in $H$, so $K \trianglelefteq H$; $H$ has index $2$ in $D_4$, so $H \trianglelefteq D_4$; but $r s r^{-1} = r^2 s \notin K$. The statement becomes true when $W$ contains every conjugation $c_g$, $g \in G$: then every $W$-subgroup of $G$, $K$ included, is normal in $G$.

(d) An inner automorphism $c_g$ maps every normal subgroup $N$ into $N$. So if every operator is inner, every normal subgroup of $G$ is a $W$-subgroup, and a $W$-simple $G$ has no normal subgroups other than $1$ and $G$. The point of the pair is that the operators on $V_4$ coming from $A_4$ are not inner automorphisms of $V_4$; inner automorphisms of the abelian group $V_4$ are all the identity.

(e) $V_4$ with $W = A_4$ acting by conjugation is $W$-simple and not simple ([[grp.series.false-operator-simple-means-simple]]); by (d), the operators that make this possible cannot all be inner.

(f) $(\mathbb{Q}, +)$ with the rationals acting by multiplication is $W$-simple, so $\mathbb{Q} > 0$ is a $W$-composition series, and $\mathbb{Q}$ is infinite ([[grp.series.false-abelian-with-operator-composition-series-is-finite]]).

**Techniques.** [[tech.search-the-small-groups-first]] (part (c): the witness is found among the dihedral groups).

**Where else.** In the language of lesson 01, the witness of (c) is a subnormal subgroup of defect $2$ ([[grp.series.subnormal-subgroup]]). The comparison of operator sets behind part (b) also shows why a characteristic subgroup of a normal subgroup is normal, the fact which the Techniques note of part (d) of [[x.grp.series.groups-with-operators.02]] rephrases (the solution of 2(d) argues directly). Let $N \trianglelefteq G$. Each $c_g$ with $g \in G$ maps $N$ onto $N$, so its restriction to $N$ is an automorphism of $N$, and the set of endomorphisms of $N$ attached to the operators $G$ is contained in $\operatorname{Aut}(N)$. Enlarging the set of endomorphisms can only shrink the set of $W$-subgroups, since a subgroup mapped into itself by every member of the larger set is mapped into itself by every member of the smaller (the step used in [[grp.series.special-cases-of-operators.proof-unwind-admissibility]], part 5), so an $\operatorname{Aut}(N)$-subgroup of $N$, that is a characteristic subgroup of $N$, is a $G$-subgroup of $N$, that is a normal subgroup of $G$ (part 2 of the same theorem).

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.07 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 7.** True or false? Give a proof or a witness.

(a) Let $A$ be an abelian group, written multiplicatively, and let each integer $n$ act on $A$ by $x \mapsto x^n$. Then $A$ is a $\mathbb{Z}$-group, its $\mathbb{Z}$-subgroups are all its subgroups, and the $\mathbb{Z}$-homomorphisms between two such groups are all the homomorphisms.
(b) The same holds for every group, abelian or not.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False.

(a) In an abelian group $(xy)^n = x^n y^n$, so each $x \mapsto x^n$ is an endomorphism and $A$ is a $\mathbb{Z}$-group. A subgroup contains all powers of its elements, so every subgroup is a $\mathbb{Z}$-subgroup. A homomorphism $f$ satisfies $f(x^n) = f(x)^n$ for every integer $n$ (for $n \ge 0$ by induction on $n$, and for $n < 0$ because $f$ preserves inverses), so every homomorphism is a $\mathbb{Z}$-homomorphism. So for abelian groups, $\mathbb{Z}$-modules and groups with no operators are the same thing.

(b) In $S_3$, squaring is not an endomorphism ([[grp.series.eg-maps-that-are-not-operators]]): $(1\,2)^2 (1\,3)^2 = e$ but $\big((1\,2)(1\,3)\big)^2 = (1\,3\,2)^2 = (1\,2\,3)$. So the integers do not act on $S_3$ as operators by powers.

**Techniques.** [[tech.drop-a-hypothesis]] (part (b) drops "abelian" and finds the step, $(xy)^n = x^n y^n$, that needed it).

**Where else.** Dropping a hypothesis to find the step that needs it is how the false statements of this lesson were found, for instance [[grp.series.false-every-subgroup-is-admissible]]; finitely generated abelian groups are treated as $\mathbb{Z}$-modules in [[grp.abelian.rank-well-defined]].

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.08 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 8.** (a) The group $G = C_2 \times C_2 \times C_2$ has composition length $3$. Find one endomorphism $T$ of $G$ for which $G$, with the single operator $T$, is $T$-simple.
(b) Which of the five groups of order $8$ ($C_8$, $C_4 \times C_2$, $C_2 \times C_2 \times C_2$, $D_4$, $Q_8$) are $W$-simple for some set $W$ of operators? Give a reason for each.

<details>
<summary>Solution</summary>

**Answer.** (a) Many answers are right. One is $T(x, y, z) = (z, x + z, y)$, with $G$ viewed as $\mathbb{F}_2^3$. (b) Only $C_2 \times C_2 \times C_2$.

*Marking.* For (a), accept any endomorphism $T$ of $\mathbb{F}_2^3$ (every endomorphism is a linear map, given by a $3 \times 3$ matrix over $\mathbb{F}_2$) that maps none of the seven subspaces of dimension $1$ and none of the seven of dimension $2$ into itself; this is checked mechanically by applying $T$ to the seven non-zero vectors. For (b), the answer marked is the group $C_2 \times C_2 \times C_2$; the reason is in the solution.

(a) $G$ has order $8$, so composition length $3$ (three factors $C_2$). $T$ is a linear map of $\mathbb{F}_2^3$, so an endomorphism. Every subgroup of $G$ is normal, as $G$ is abelian, and is a subspace of $\mathbb{F}_2^3$, as the only scalars are $0$ and $1$; so a $T$-subgroup is a subspace $U$ with $T(U) \subseteq U$, and $G$ is $T$-simple exactly when the only such subspaces are $0$ and $G$. Apply $T$ repeatedly to $e_1 = (1, 0, 0)$:

$$(1,0,0) \mapsto (0,1,0) \mapsto (0,0,1) \mapsto (1,1,0) \mapsto (0,1,1) \mapsto (1,1,1) \mapsto (1,0,1) \mapsto (1,0,0) .$$

So $T$ permutes the seven non-zero vectors in a single cycle. A $T$-subgroup $U \ne 0$ contains some non-zero vector, hence all seven, so $U = G$. Hence $G$ is $T$-simple. In the language of linear algebra, $T$ has characteristic polynomial $X^3 + X + 1$, which has no root in $\mathbb{F}_2$ (it takes the value $1$ at $0$ and at $1$) and so no factor of degree $1$ or $2$; a $T$-invariant subspace of dimension $1$ or $2$ would give such a factor.

(b) In each group $H$ of order $8$ let $Q(H)$ be the subgroup generated by the squares $x^2$. Every endomorphism $f$ sends a square $x^2$ to the square $f(x)^2$, so $f(Q(H)) \subseteq Q(H)$: $Q(H)$ is fully invariant, hence a normal $W$-subgroup for every $W$. For $C_8$ it has order $4$; for $C_4 \times C_2$, $D_4$ and $Q_8$ it has order $2$ ($\langle (2,0) \rangle$, $\langle r^2 \rangle$, $\langle -1 \rangle$). So none of these four is $W$-simple for any $W$. In $C_2 \times C_2 \times C_2$ every square is $e$, and (a) shows that it can be $W$-simple.

**Techniques.** [[tech.do-linear-algebra-over-fp]] (part (a): an elementary abelian $2$-group is a vector space over $\mathbb{F}_2$, and $W$-subgroups are invariant subspaces).

**Where else.** Minimal normal subgroups of solvable groups are elementary abelian and are irreducible under the group acting by conjugation ([[grp.series.minimal-normal-subgroup]]); $\mathbb{F}_8^\times$, of order $7$, acting on the additive group of $\mathbb{F}_8$ gives the operator of (a), as multiplication by a root of $X^3 + X + 1$, inside the affine group of $\mathbb{F}_8$, of order $56$.

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.09 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 9.** (a) Sort the ten subgroups of $D_4$ into three nested classes: fully invariant, characteristic, normal. Give an endomorphism or an automorphism of $D_4$ showing that each inclusion between the classes is strict.
(b) Show that no group of order less than $8$ has a characteristic subgroup that is not fully invariant, and find the least order of a group with a normal subgroup that is not characteristic.

<details>
<summary>Solution</summary>

**Answer.** (a) Fully invariant: $1$, $\langle r^2 \rangle$, $D_4$. Characteristic: these and $\langle r \rangle$. Normal: these four and the two Klein four-subgroups $K = \lbrace e, r^2, s, r^2 s \rbrace$ and $K' = \lbrace e, r^2, rs, r^3 s \rbrace$. (b) Order $4$, with $V_4$.

(a) An endomorphism of $D_4$ is fixed by the images $f(r) = \rho$ and $f(s) = \sigma$, and such a choice works exactly when $\rho^4 = e$, $\sigma^2 = e$ and $\sigma \rho \sigma^{-1} = \rho^{-1}$ ([[grp.zoo.d4]]). There are $36$ endomorphisms, $8$ of them automorphisms. The normal subgroups are the six listed ([[x.grp.series.groups-with-operators.01]]).

- $\langle r^2 \rangle$ is fully invariant: it is the set of squares of elements of $D_4$ (each rotation squares into $\langle r^2 \rangle$, each reflection squares to $e$), and $f(x^2) = f(x)^2$.
- $\langle r \rangle$ is characteristic: it is the only cyclic subgroup of order $4$, and automorphisms preserve orders. It is not fully invariant: $\rho = s$, $\sigma = s$ satisfies the three conditions, and this endomorphism sends $r$ to $s \notin \langle r \rangle$.
- $K$ and $K'$ are normal (index $2$), but not characteristic: $\rho = r$, $\sigma = rs$ satisfies the conditions and is bijective, and this automorphism carries $K = \lbrace e, r^2, s, r^2 s \rbrace$ to $\lbrace e, r^2, rs, r^3 s \rbrace = K'$.
- The four subgroups of order $2$ generated by reflections are not normal.

(b) The groups of order less than $8$ are the cyclic groups $C_1, \dots, C_7$, $V_4$ and $S_3$ ([[grp.classification.order-up-to-7]]). In $C_n$ there is exactly one subgroup of each order $d$ dividing $n$ ([[grp.foundations.subgroups-of-cyclic]]). The set of $x$ with $x^d = e$ is a subgroup, since $C_n$ is abelian, and it has exactly $d$ elements: if $g$ generates $C_n$, then $(g^k)^d = e$ exactly when $n$ divides $kd$, that is when $n/d$ divides $k$. So the subgroup of order $d$ is this set; an endomorphism preserves the condition $x^d = e$, so every subgroup is fully invariant. In $V_4$ the automorphisms permute the three elements of order $2$ in every way. Indeed $V_4$ is described by saying that $a$, $b$, $c$ have order $2$ and that the product of any two distinct ones is the third; a bijection $\theta$ of $\lbrace a, b, c \rbrace$, extended by $\theta(e) = e$, preserves this description, so it preserves products and is an automorphism. So the characteristic subgroups are $1$ and $V_4$, both fully invariant, while the three subgroups of order $2$ are normal and not characteristic. In $S_3$ the normal subgroups are $1$, $A_3$ and $S_3$, and $A_3$ is the set of $x$ with $x^3 = e$, so fully invariant. So the least order with a normal subgroup that is not characteristic is $4$, and none below $8$ has a characteristic subgroup that is not fully invariant. Among the groups of order $8$ ([[grp.classification.order-8]]), $D_4$ is the only one with such a subgroup: it has one by (a), and the other four have none. In $C_8$ every subgroup is fully invariant, by the argument just given for $C_n$. In $C_4 \times C_2$, written as in Exercise 1(c), the subgroup $2G = \langle (2,0) \rangle$ of doubles and the subgroup $E = \lbrace x : 2x = 0 \rbrace$ are fully invariant, since $f(2x) = 2f(x)$ for every endomorphism $f$. The automorphism $\beta(u, v) = (u, v + u)$ of Exercise 1(c) exchanges $\langle (1,0) \rangle$ and $\langle (1,1) \rangle$, and $\gamma(u, v) = (u + 2v, v)$, which is well defined because $2v$ modulo $4$ depends only on $v$ modulo $2$, is an endomorphism equal to its own inverse that exchanges $\langle (0,1) \rangle$ and $\langle (2,1) \rangle$. So the characteristic subgroups of $C_4 \times C_2$ are $0$, $2G$, $E$ and the whole group, all fully invariant. The subgroups of $Q_8$ are $1$, $\langle -1 \rangle$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ and $Q_8$ ([[grp.zoo.q8]]); the bijection that fixes $\pm 1$ and sends $\pm i \mapsto \pm j \mapsto \pm k \mapsto \pm i$ preserves products, because it permutes the rules $i^2 = j^2 = k^2 = -1$ among themselves and the rules $ij = k$, $jk = i$, $ki = j$ (with $ji = -k$, $kj = -i$, $ik = -j$) among themselves, so it is an automorphism, and it permutes $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ cyclically. So the characteristic subgroups of $Q_8$ are $1$, $\langle -1 \rangle$ and $Q_8$, and $\langle -1 \rangle$ is the set of squares, so fully invariant. In $C_2 \times C_2 \times C_2$ the operator $T$ of Exercise 8(a) permutes the elements, so it is an automorphism, and only $1$ and the whole group are mapped into themselves by it; so these are the only characteristic subgroups. A further example: the centre $C_2 \times 1$ of $C_2 \times S_3$ is characteristic (as every centre is), but the endomorphism $(x, \pi) \mapsto (0, \tau^x)$, with $\tau = (1\,2)$, sends it to $1 \times \langle \tau \rangle$, outside the centre.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]] (the endomorphisms of $D_4$ by the images of $r$ and $s$); [[tech.search-the-small-groups-first]] (part (b)).

**Where else.** Automorphisms of cyclic groups are counted the same way ([[grp.homs.aut-of-cyclic]]); the operators $\operatorname{Aut}(G)$ give the series of characteristic subgroups of [[grp.series.characteristic-series]].

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.10 form=explore marking=judged level=3 check=attacked -->
**Exercise 10.** Let $K$ be a field, $V = K^n$ and $A$ an $n \times n$ matrix over $K$. Let $W$ consist of the scalars of $K$ together with $A$.

(a) What are the $W$-subgroups of $V$, and what does a $W$-composition series look like in a suitable basis?
(b) State what the Jordan–Hölder theorem with operators says about the diagonal blocks of such a block triangular form, and what it says when $K = \mathbb{C}$.
(c) Work out $A = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ over $\mathbb{F}_2$, $\mathbb{F}_3$ and $\mathbb{F}_5$.

<details>
<summary>Solution</summary>

(a) A $W$-subgroup is a subspace $U$ with $A U \subseteq U$: an *$A$-invariant subspace*. A $W$-series is a chain $V = V_0 > V_1 > \cdots > V_k = 0$ of invariant subspaces, and it is a $W$-composition series when each $V_{i-1}/V_i$ has no invariant subspace other than $0$ and itself (the map induced by $A$ on the quotient is *irreducible*). Such a series exists. If $V = 0$, the series of length $0$ is one. Otherwise, the scalars are among the operators, so every $W$-series is a $K$-series; $V$ has a $K$-composition series of length $n$ ([[grp.series.dimension-from-jordan-holder]]), so by part 4 of [[grp.series.operator-jordan-holder]], applied to $V$ with the operators $K$, every $W$-series without repeated terms has length at most $n$. The series $V > 0$ is one, so there is one of greatest length; as in Exercise 16(a), it has no proper $W$-refinement (deleting repeated terms from one would give a longer $W$-series without repeated terms), and by part 1 of the same theorem it is a $W$-composition series. Choose a basis of $V$ adapted to the chain: first a basis of $V_{k-1}$, then vectors completing it to a basis of $V_{k-2}$, and so on. This is possible. Each $V_{i-1}$ and each $V_{i-1}/V_i$ has a finite basis by Exercise 5(a). If $b_1, \dots, b_m \in V_{i-1}$ have cosets forming a basis of $V_{i-1}/V_i$, the solution of Exercise 5(b), applied in $V_{i-1}$, shows that they are independent and span a complement $C$ of $V_i$ in $V_{i-1}$; so a basis of $V_i$ followed by $b_1, \dots, b_m$ spans $V_i + C = V_{i-1}$, and it is independent because $V_i \cap C = 0$. In this basis $A$ is block upper triangular. Its diagonal blocks, from the top left, are the matrices of the maps induced on $V_{k-1}/V_k$, $V_{k-2}/V_{k-1}$, and so on up to $V_0/V_1$; that is, the block for $V_{i-1}/V_i$ is the matrix of the map induced on it, and each block is irreducible.

(b) Two factors are $W$-isomorphic exactly when there is a linear bijection between them carrying the induced map on one to the induced map on the other, that is when the two diagonal blocks are similar matrices. So the theorem says: in any two block triangular forms of $A$ with irreducible diagonal blocks, the blocks are the same up to order and similarity, and there are the same number of them. Over $\mathbb{C}$ every linear map of a non-zero finite-dimensional space has an eigenvector, since its characteristic polynomial has a root by the fundamental theorem of algebra; so the map induced by $A$ on any non-zero factor has an eigenvector, which spans an invariant line, so the irreducible blocks are $1 \times 1$, the form is triangular, and its diagonal entries are the same list, up to order, in every triangular form. (They are the eigenvalues with multiplicity, as the characteristic polynomial also shows.)

(c) An invariant line is spanned by an eigenvector, and the eigenvalues are the roots of $X^2 + 1$.

- Over $\mathbb{F}_3$, $X^2 + 1$ has no root (the squares in $\mathbb{F}_3$ are $0$ and $1$, and $-1 = 2$ is not one), so there is no invariant line: $V$ is $W$-simple, one block of size $2$.
- Over $\mathbb{F}_5$, $X^2 + 1 = (X - 2)(X - 3)$, with eigenvectors $(1, 3)$ for $2$ and $(1, 2)$ for $3$. There are two invariant lines and two $W$-composition series, $V > \langle (1,3) \rangle > 0$ and $V > \langle (1,2) \rangle > 0$, with diagonal entries $2, 3$ and $3, 2$: the same pair in the other order.
- Over $\mathbb{F}_2$, $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and $X^2 + 1 = (X + 1)^2$. The only invariant line is spanned by $(1, 1)$, so there is a single $W$-composition series, with both blocks equal to $(1)$. $A$ is not the identity, so it is not diagonalisable: the theorem fixes the blocks but says nothing about whether the triangular form can be made diagonal.

*What else one might find.* The determinant of $A$ is the product of the determinants of the blocks, and the characteristic polynomial of $A$ is the product of theirs. Whether the series splits as a direct sum is the subject of Maschke's theorem in the setting of group representations ([[grp.extensions.maschke]]).

**Techniques.** [[tech.stabilise-a-flag]] (a block triangular matrix is one that preserves a chain of subspaces).

**Where else.** The upper triangular matrices of $GL_n(\mathbb{F}_q)$ are the stabiliser of a complete flag ([[grp.linear.bruhat]]); a linear map splits along its invariant subspaces in [[grp.series.fitting-decomposition-of-a-linear-map]].

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.11 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 11.** In the following argument one step is missing, marked $[\ \ ?\ \ ]$. Supply it.

*Claim.* Let $A$ and $B$ be $W$-subgroups of a $W$-group $G$, with every element of $A$ normalising $B$. Then the isomorphism $\varphi : A/(A \cap B) \to AB/B$, $a(A \cap B) \mapsto aB$, given by the second isomorphism theorem, is a $W$-isomorphism.

*Argument.* $A \cap B$ is a normal $W$-subgroup of $A$ and $B$ a normal $W$-subgroup of $AB$, so both quotients are $W$-groups, with $w(a(A \cap B)) = w(a)(A \cap B)$ and $w(xB) = w(x)B$. $[\ \ ?\ \ ]$ So $\varphi$ is a bijective homomorphism commuting with every operator, a $W$-isomorphism.

<details>
<summary>Solution</summary>

**Answer.** *For $a \in A$ and $w \in W$, $w(a) \in A$ because $A$ is a $W$-subgroup, so $\varphi$ may be applied to $w(a)(A \cap B)$, and*

$$\varphi\big(w(a(A \cap B))\big) = \varphi\big(w(a)(A \cap B)\big) = w(a)B = w(aB) = w\big(\varphi(a(A \cap B))\big) .$$

The first and third equalities are the definitions of the operators on the two quotients; the second is the definition of $\varphi$.

**Techniques.** [[tech.check-well-definedness]] (the operators on a quotient are defined on representatives, and the step uses the representative $w(a)$ of $w(a(A \cap B))$).

**Where else.** The same check, with $A$ and $B$ the subgroups of one cell of the refinement grid, is what makes every perspectivity in Proof A of [[grp.series.operator-jordan-holder]] a $W$-isomorphism; the operators on $G/N$ were shown well defined in [[grp.series.operator-isomorphism-theorems]].

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.12 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 12.** Let $N$ be an abelian normal subgroup of $G$.

(a) Show that $c_g$ restricted to $N$ depends only on the coset $gN$, so that $G/N$ is a set of operators on $N$, and that the $G/N$-subgroups of $N$ are the normal subgroups of $G$ contained in $N$.
(b) Write $N$ additively. For a finite sum $\alpha = \sum_t a_t t$ with integer coefficients $a_t$ over the elements $t$ of $G/N$, put $\alpha \cdot x = \sum_t a_t (t \cdot x)$, where $t \cdot x$ is the operator of (a). These formal sums form the *integral group ring* of $G/N$, multiplied by multiplying the elements of $G/N$ and extending by distributivity. Show that $N$ is a module over this ring, and that its submodules are the normal subgroups of $G$ inside $N$.
(c) Unpack (b) for $G = S_3$ and $N = A_3$.

<details>
<summary>Solution</summary>

(a) For $n \in N$ and $x \in N$, $c_{gn}(x) = g n x n^{-1} g^{-1} = g x g^{-1}$, because $N$ is abelian. So $c_{gn}$ and $c_g$ agree on $N$, and $t \cdot x = g x g^{-1}$ for $t = gN$ is well defined. It maps $N$ into $N$ because $N$ is normal, and it is an endomorphism of $N$. A subgroup $H \le N$ is a $G/N$-subgroup exactly when $g H g^{-1} \subseteq H$ for all $g \in G$, that is when $H \trianglelefteq G$.

(b) Each $t$ acts additively, so each $\alpha$ does. For $t = gN$ and $t' = g'N$, $(tt') \cdot x = g g' x (g g')^{-1} = t \cdot (t' \cdot x)$, and the identity coset acts as the identity. By distributivity these give $(\alpha \beta) \cdot x = \alpha \cdot (\beta \cdot x)$, $(\alpha + \beta) \cdot x = \alpha \cdot x + \beta \cdot x$ and $1 \cdot x = x$: $N$ is a module. A subgroup closed under every $\alpha$ is closed under every $t$; conversely, closure under every $t$ and under sums and negatives gives closure under every $\alpha$. So the submodules are the $G/N$-subgroups, which by (a) are the normal subgroups of $G$ in $N$.

(c) $G/N = \lbrace 1, \bar t \rbrace$ has order $2$, with $\bar t$ the coset of the transpositions. A transposition conjugates the $3$-cycle $(1\,2\,3)$ to its inverse $(1\,3\,2)$, so $\bar t$ acts on $N \cong \mathbb{Z}/3$ as $x \mapsto -x$. The group ring consists of the sums $a + b \bar t$, acting by $(a + b\bar t) \cdot x = (a - b)x$. The submodules are $0$ and $N$, matching the normal subgroups $1$ and $A_3$ of $S_3$ inside $A_3$.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]] (conjugation gives a homomorphism $G \to \operatorname{Aut}(N)$ whose kernel contains $N$ because $N$ is abelian); [[tech.factor-through-the-quotient]] (so it factors through $G/N$).

**Where else.** The kernel of $G \to \operatorname{Aut}(N)$ is the centraliser $C_G(N)$ ([[grp.homs.n-over-c]]); the action of a quotient on an abelian normal subgroup is the data of an extension ([[grp.extensions.extension]]).

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.13 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 13.** The following argument has exactly one wrong step. Find it, say why it is wrong, and give a witness that the claim is false.

*Claim.* Let $K < H$ be normal subgroups of a group $G$ such that no normal subgroup of $G$ lies strictly between $K$ and $H$. Then $H/K$ is simple.

(A) Suppose $H/K$ is not simple. It is not trivial, since $K \ne H$, so it has a normal subgroup other than $1$ and $H/K$; by the correspondence theorem that subgroup is $L/K$ with $K < L < H$ and $L \trianglelefteq H$.
(B) $H/K$ is normal in $G/K$ and $L/K$ is normal in $H/K$, so $L/K$ is normal in $G/K$.
(C) By the correspondence theorem, $L$ is normal in $G$.
(D) This contradicts the hypothesis that no normal subgroup of $G$ lies strictly between $K$ and $H$. So $H/K$ is simple.

<details>
<summary>Solution</summary>

**Answer.** Step (B). A normal subgroup of a normal subgroup need not be normal in the whole group.

*Witness.* $G = A_4$, $H = V_4$, $K = 1$. The normal subgroups of $A_4$ are $1$, $V_4$ and $A_4$, so nothing lies strictly between $1$ and $V_4$, but $V_4$ is not simple. In the argument, $L = \langle (1\,2)(3\,4) \rangle$ is normal in $V_4$ (which is abelian) and not normal in $A_4$, by the pair.

*What is true.* The hypothesis says that $H/K$ is $G$-simple (Exercise 4), not that it is simple. Steps (A), (C) and (D) are correct; (B) is what would need every operator on $H/K$ to come from $H$.

**Techniques.** [[tech.search-the-small-groups-first]] (the witness $A_4$ comes from the standard list of small groups).

**Where else.** The same failure of transitivity is part (c) of [[x.grp.series.groups-with-operators.06]]; chief factors are described exactly in [[grp.series.chief-series]].

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.14 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 14.** The lines below, in the right order, prove that every finite $W$-group has a $W$-composition series. Two lines do not belong. Give the order of the others.

(A) Base of the induction: if $G = 1$, the series of length $0$ is a $W$-composition series.
(B) Otherwise the set of normal $W$-subgroups of $G$ other than $G$ is not empty, since it contains $1$.
(C) This set is finite, so it has a member $M$ of largest order.
(D) A normal $W$-subgroup $K$ with $M < K < G$ would be larger than $M$, so $M$ is a maximal normal $W$-subgroup, and $G/M$ is $W$-simple.
(E) $M$ is a $W$-group of order less than $|G|$, so it has a $W$-composition series $M = M_0 > M_1 > \cdots > M_k = 1$.
(F) Then $G > M_0 > M_1 > \cdots > M_k = 1$ is a $W$-series whose factors are all $W$-simple.
(P) Argue by strong induction on $|G|$, for all finite $W$-groups at once.
(X) $M$ is a maximal subgroup of $G$, so $G/M$ has prime order.
(Y) Every subgroup of $G$ is a $W$-subgroup, so $M$ is one.

<details>
<summary>Solution</summary>

**Answer.** P, A, B, C, then D and E in either order, then F: both P, A, B, C, D, E, F and P, A, B, C, E, D, F are correct. Lines X and Y do not belong.

P sets up the induction, which E uses on $M$. A is the base and says so, so it follows P, and B begins "otherwise", so it follows A. C needs the set of B; D needs $M$ from C, and uses part 6 of [[grp.series.operator-isomorphism-theorems]] for "$G/M$ is $W$-simple". E needs $M$ from C and $|M| < |G|$, true since $M \ne G$, and the induction of P; it does not use D, and D does not use E, so the two may come in either order. F needs both: the series from E, with $G$ put on top, and D for the $W$-simplicity of the new top factor $G/M$. X is false: a maximal normal $W$-subgroup need not be a maximal subgroup, and a $W$-simple quotient need not have prime order ($V_4$ in the pair). Y is false in general ([[grp.series.false-every-subgroup-is-admissible]]), and not needed: $M$ was chosen among $W$-subgroups.

**Techniques.** [[tech.take-a-maximal-normal-subgroup]]; [[tech.induct-on-the-order]].

**Where else.** Without operators this is Proof A of [[grp.series.composition-series-exists]]; for chief series it is the existence of chief series in [[grp.series.chief-series]].

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.15 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 15.** Let $\tau$ act on $C_p \times C_p$, written additively, by $\tau(x, y) = (y, x)$.

(a) For $p = 3$, find all the $\tau$-subgroups, all the $\tau$-composition series, and how $\tau$ acts on each factor.
(b) Do the same for $p = 2$.

<details>
<summary>Solution</summary>

**Answer.** (a) Four $\tau$-subgroups: $0$, the diagonal $\Delta = \lbrace (x, x) \rbrace$, the antidiagonal $\nabla = \lbrace (x, -x) \rbrace$, and the whole group. Two series, $G > \Delta > 0$ and $G > \nabla > 0$. In the first, $\tau$ acts on $G/\Delta$ by $x \mapsto -x$ and on $\Delta$ as the identity; in the second, on $G/\nabla$ as the identity and on $\nabla$ by $x \mapsto -x$. (b) Three $\tau$-subgroups, $0$, $\Delta$ and $G$; one series, $G > \Delta > 0$, with $\tau$ acting as the identity on both factors.

(a) The subgroups of order $3$ are the four lines through $0$ in $\mathbb{F}_3^2$, spanned by $(1,0)$, $(0,1)$, $(1,1)$, $(1,2)$. $\tau$ exchanges the first two and fixes the other two: $\tau(1,1) = (1,1)$ and $\tau(1,2) = (2,1) = 2 \cdot (1,2)$. So the $\tau$-subgroups are $0$, $\Delta = \langle (1,1) \rangle$, $\nabla = \langle (1,2) \rangle$ and $G$, and the two series follow. $\tau$ fixes $\Delta$ pointwise and acts on $\nabla$ as multiplication by $2 = -1$. Identify $G/\Delta$ with $\mathbb{F}_3$ by $(x, y) + \Delta \mapsto x - y$: then $\tau$ sends $x - y$ to $y - x$, so it acts by $-1$. Identify $G/\nabla$ with $\mathbb{F}_3$ by $(x, y) \mapsto x + y$: then $\tau$ acts as the identity. Both series have one factor with trivial action and one with $\tau = -1$, matched crosswise.

(b) For $p = 2$, $-1 = 1$, so $\Delta = \nabla$, and the lines are spanned by $(1,0)$, $(0,1)$, $(1,1)$; $\tau$ exchanges the first two and fixes the third. So $G > \Delta > 0$ is the only series. $\tau$ fixes $\Delta$ pointwise, and on $G/\Delta \cong \mathbb{F}_2$ (by $(x, y) \mapsto x + y$) it acts as the identity. Yet $\tau$ is not the identity on $G$: the series does not split into a direct sum of $\tau$-subgroups, while for $p = 3$, $G = \Delta \oplus \nabla$.

**Techniques.** [[tech.do-linear-algebra-over-fp]] (the $\tau$-subgroups are the eigenlines of the matrix of $\tau$ over $\mathbb{F}_p$).

**Where else.** The same computation in characteristic $2$ is the failure of Maschke's theorem when the characteristic divides the order of the group ([[grp.extensions.maschke]]); the eigenvalue argument is Exercise 10.

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.16 form=prove marking=judged level=3 check=attacked -->
**Exercise 16.** Let $G$ be a $W$-group.

(a) Show that if $G$ has a composition series, then it has a $W$-composition series, and $l_W(G) \le l(G)$.
(b) Show that, under the hypothesis of (a), $l_W(G) = l(G)$ exactly when some composition series of $G$ consists of $W$-subgroups.
(c) Show that the converse of the first claim of (a) fails.

<details>
<summary>Solution</summary>

Write $n = l(G)$.

(a) If $G = 1$ there is nothing to show. Otherwise, every $W$-series of $G$ without repeated terms is a subnormal series without repeated terms, so it has length at most $n$ by the bound in part 1 of [[grp.series.refine-to-composition-series]]. The series $G > 1$ is one, so among them there is one, $S$, of greatest length. If $S$ had a proper $W$-refinement, deleting repeated terms from it would leave a $W$-series without repeated terms that still contains a term not in $S$, so is longer than $S$; that is impossible. So $S$ has no proper $W$-refinement, and by part 1 of [[grp.series.operator-jordan-holder]] it is a $W$-composition series, of length at most $n$. So $l_W(G) \le n$.

(b) Suppose a composition series $G = G_0 > \cdots > G_n = 1$ consists of $W$-subgroups. Its factors are simple. A simple group with operators is $W$-simple, since its normal $W$-subgroups are among its normal subgroups. So it is a $W$-composition series, and by the Jordan–Hölder theorem with operators $l_W(G) = n$. Conversely, let $S$ be a $W$-composition series of length $n$. It is a subnormal series without repeated terms, so by the second clause of part 1 of [[grp.series.refine-to-composition-series]] it has a refinement that is a composition series, of length $n$ by [[grp.series.jordan-holder]]. A refinement of a series of length $n$ by a series of length $n$ inserts no terms, so $S$ is itself that composition series, and its terms are $W$-subgroups.

(c) $(\mathbb{Q}, +)$ with the rationals as operators has the $W$-composition series $\mathbb{Q} > 0$ and no composition series ([[grp.series.false-abelian-with-operator-composition-series-is-finite]]).

**Techniques.** [[tech.choose-an-extremal-object]] (part (a): a $W$-series of greatest length is a $W$-composition series).

**Where else.** Proof B of [[grp.series.composition-series-exists]] takes a series of greatest length in the same way; a chief series is a $W$-composition series for conjugation, so a finite group's chief length is at most its composition length ([[grp.series.chief-series]]).

</details>

<!-- unit: kind=exercise id=x.grp.series.groups-with-operators.17 form=prove marking=judged level=3 check=attacked -->
**Exercise 17.** Let $P$ be a finite $p$-group, for a prime $p$, and let $N$ be a normal subgroup of $P$. Let $P$ act on $N$ by conjugation.

(a) Show that every $P$-composition factor of $N$ has order $p$, and that every element of $P$ acts on it as the identity.
(b) Deduce that in every chief series of $P$ each factor $H/K$ has order $p$ and lies in the centre of $P/K$.

<details>
<summary>Solution</summary>

(a) Let $H/K$ be a factor of a $P$-composition series of $N$. Its terms $H$ and $K$ are normal in $P$, $H/K$ is $P$-simple, and $P$ acts on it by $g \cdot hK = g h g^{-1} K$. $H/K$ is a non-trivial $p$-group, so $|H/K|$ is divisible by $p$. The fixed points of this action form a subgroup $F$ of $H/K$, since each $g$ acts by an automorphism. The number of fixed points is congruent to $|H/K|$ modulo $p$ ([[grp.actions.fixed-point-congruence]]), so it is divisible by $p$; and $F$ contains the identity, so $|F| \ge p$ and $F \ne 1$. Choose $x \in F$ of order $p$ (a power of any non-identity element of the $p$-group $F$). Then $\langle x \rangle$ is fixed elementwise by $P$, so it is a $P$-subgroup. Every $P$-subgroup of $H/K$ is normal in $H/K$, because conjugation by elements of $H$ is among the operators. By $P$-simplicity $\langle x \rangle = H/K$. So $H/K$ has order $p$ and every element of $P$ acts on it as the identity.

(b) A chief series of $P$ is a $P$-composition series of $N = P$ ([[grp.series.special-cases-of-operators]], part 2). By (a) each factor $H/K$ has order $p$, and $g h g^{-1} K = hK$ for all $g \in P$ and $h \in H$, which says that $hK$ commutes with every $gK$ in $P/K$.

**Techniques.** [[tech.count-fixed-points-mod-p]].

**Where else.** The same count gives a non-trivial centre for every non-trivial $p$-group ([[grp.pgroups.centre-nontrivial]]); (b) says that a finite $p$-group has a central series with factors of order $p$, a first step towards [[grp.nilpotent.finite-characterisation]].

</details>

## Techniques in this lesson

**[[tech.ask-what-the-proof-used]] and [[tech.carry-over-by-analogy]]: reread a proof, mark what it used, and replace each term by its analogue.** Every result of the Statements section is proved this way: subgroups become $W$-subgroups and isomorphisms become $W$-isomorphisms, and the work is to check, at each step of the old proof, that the subgroups formed are products, intersections, images or preimages of $W$-subgroups. Used in the proof of [[grp.series.operator-isomorphism-theorems]], in both proofs of [[grp.series.operator-jordan-holder]] and in the proof of [[grp.series.operator-normal-subgroup-and-quotient]]. Where else: the Jordan–Hölder theorem for chief series ([[grp.series.chief-jordan-holder]]) and for series of characteristic subgroups ([[grp.series.characteristic-series]]); Fitting's lemma for linear maps ([[grp.series.fitting-decomposition-of-a-linear-map]]).

**[[tech.check-well-definedness]].** The operators on $G/N$ are defined on representatives (part 2 of the isomorphism theorems), and Exercise 11 uses that definition. Where else: [[grp.homs.quotient-universal-property]]; [[grp.series.normal-endomorphism]].

**[[tech.slide-across-the-diamond]].** The perspectivities of the grid and the diamond $G, M, N, M \cap N$ in Proof B pass between $A/(A \cap B)$ and $AB/B$. Where else: [[grp.series.two-maximal-normal-subgroups]]; [[grp.series.butterfly-grid]].

**[[tech.take-a-maximal-normal-subgroup]].** Proof B starts from the maximal normal $W$-subgroups $M$ and $N$; Exercise 14 builds a $W$-composition series from the top. Where else: [[grp.series.composition-series-exists]]; [[grp.series.jordan-holder]].

**[[tech.induct-along-a-series]].** Proof B inducts on the length of a $W$-composition series, one top factor at a time. Where else: [[grp.series.jordan-holder.proof-intersect-two-maximal-normal-subgroups]]; [[grp.series.length-additive]].

**[[tech.restrict-and-project-a-series]].** The proof of [[grp.series.operator-normal-subgroup-and-quotient]] intersects a $W$-composition series with $N$ and multiplies it by $N$. Where else: [[x.grp.series.composition-series.13]]; [[grp.series.series-on-subgroups-and-quotients]].

**[[tech.check-on-generators]].** Exercise 1(b): invariance under the conjugations by the generators $r$, $s$ gives invariance under all of $D_4$. Where else: [[grp.cosets.normal-closure]].

**[[tech.pass-through-a-characteristic-subgroup]].** Exercise 2(d): the subgroups of the cyclic normal subgroup $\langle r \rangle$ of $D_6$ are characteristic in it, so normal in $D_6$. Where else: [[grp.homs.characteristic-subgroup]]; [[grp.sylow.counting]].

**[[tech.factor-through-the-quotient]] and [[tech.list-the-possible-kernels]].** Exercise 3 (a $W$-homomorphism that kills $N$ factors through $G/N$; one out of a $W$-simple group is injective or trivial) and Exercise 12 (conjugation on an abelian normal subgroup factors through the quotient). Where else: [[grp.homs.quotient-universal-property]]; [[grp.homs.simple-group]].

**[[tech.lift-from-a-quotient]].** Exercise 4(b): normal subgroups of $G/K$ inside $H/K$ come from normal subgroups of $G$ between $K$ and $H$. Where else: [[grp.homs.correspondence]]; [[grp.series.splicing-series]].

**[[tech.do-linear-algebra-over-fp]].** Exercises 8 and 15: $W$-subgroups of an elementary abelian group under a linear operator are its invariant subspaces. Where else: [[grp.zoo.elementary-abelian]]; [[grp.series.minimal-normal-subgroup]].

**[[tech.stabilise-a-flag]].** Exercise 10: a $W$-composition series of $K^n$ under a matrix is a flag of invariant subspaces, and the matrix is block triangular in an adapted basis. Where else: [[grp.linear.bruhat]].

**[[tech.act-on-normal-subgroup-by-automorphisms]].** Exercise 12. Where else: [[grp.homs.n-over-c]].

**[[tech.search-the-small-groups-first]] and [[tech.pin-down-a-map-by-generator-images]].** The least witnesses of the false statements, Exercise 6(c), Exercise 9 (with the endomorphisms of $D_4$ found from the images of $r$ and $s$) and Exercise 13. Where else: [[grp.series.false-same-composition-factors-implies-isomorphic]]; [[grp.homs.aut-of-cyclic]].

**[[tech.drop-a-hypothesis]].** Exercise 7(b) drops "abelian". Where else: the false statements of this lesson and of [[grp.series.jordan-holder]].

**[[tech.induct-on-the-order]].** Exercise 14. Where else: [[grp.series.composition-series-exists]].

**[[tech.choose-an-extremal-object]].** Exercise 16(a): a $W$-series of greatest length. Where else: [[grp.series.composition-series-exists]].

**[[tech.count-fixed-points-mod-p]].** Exercise 17. Where else: [[grp.actions.fixed-point-congruence]]; [[grp.pgroups.centre-nontrivial]].

Exercise 5 uses none of these. It reads dimension as composition length and lifts a basis from a quotient.

## Connections

- **What it generalises.** With no operators, every result here is a result of lessons 03 to 05: [[grp.series.composition-iff-unrefinable]], [[grp.series.schreier-refinement]], [[grp.series.jordan-holder]], [[grp.series.length-additive]]. The isomorphism theorems with operators extend [[grp.homs.first-isomorphism]], [[grp.homs.second-isomorphism]], [[grp.homs.third-isomorphism]], [[grp.homs.correspondence]] and [[grp.homs.butterfly]], each by one check.
- **What it unifies, and what uses it.** Taking $G$ acting on itself by conjugation gives chief series, and [[grp.series.chief-jordan-holder]] is a special case of the operator theorem. Taking $\operatorname{Aut}(G)$ gives series of characteristic subgroups ([[grp.series.characteristic-series]]). Taking the scalars of a field gives vector spaces, and the dimension theorem; taking a ring gives modules. The chain conditions ([[grp.series.chain-conditions]]) and Fitting's lemma ([[grp.series.fitting-lemma]]), with its linear form [[grp.series.fitting-decomposition-of-a-linear-map]], are stated for operator groups so that they cover groups and vector spaces at once.
- **Representation theory.** A representation of a group $H$ over a field is an abelian group with the group algebra as operators; Maschke's theorem ([[grp.extensions.maschke]]) says when the composition series of such a module split, and Exercise 15 shows one that does not.
- **Same idea elsewhere.** The dimension theorem reads the size of a basis as a length, and one proof that the rank of a free abelian group is well defined passes to a vector space over $\mathbb{F}_p$ ([[grp.abelian.rank-well-defined]]). The exchange proof of the dimension theorem exchanges basis vectors one at a time, as [[grp.series.krull-remak-schmidt]] exchanges direct factors.
- **What it is easily confused with.** $W$-simple is not simple; the $W$-subgroups of a normal subgroup $N$ under conjugation by $G$ are the normal subgroups of $G$ in $N$, not those of $N$; $W$-equivalence is finer than equivalence; and an abelian group with operators can have a composition series of length $1$ and be infinite. Each is a false statement above with a witness.

## Check record

**Script.** `checks/groups_with_operators.py` asserts the concrete claims of the pair (the five subgroups of $V_4$ and its three composition series; the three conjugates by $(1\,2\,3)$; only $1$ and $V_4$ admitted); of the examples ($V_4$ under $A_4$ and $S_4$; the $D_4$-subgroups and the unique $D_4$-composition series of $\lbrace e, r^2, s, r^2 s \rbrace$ with every element acting as the identity on both factors; the six subgroups of $\mathbb{Z}/12$; the two submodules of $\mathbb{F}_2^2$ under all sixteen matrices, which carry any non-zero vector to any other; the normal subgroups and the single chief series of $S_4$ against its three composition series; squaring on $S_3$; the map $\mu$ on $C_2^3$); of the witnesses to the false statements, with the least witnesses ($C_4$ has a fully invariant subgroup of order $2$; the smaller abelian groups have only trivial subgroups and $C_4$ only fully invariant ones; the two $W$-structures on $C_2$ and on $C_3$; the two $W$-series of $C_2^3$ under $(x, y, z) \mapsto (x, 0, 0)$ and the action on their top factors); and the answers to Exercises 1, 2 (new after round 1: the permutations of $\lbrace a, b, c \rbrace$ induced by $A_4$, three, and by $S_4$, six, with kernel $V_4$ in $S_4$, and the action of $(1\,2\,3)$ and of $(1\,2)$), 6(c), 7(b), 8 (the cycle of $T$, its characteristic polynomial, the absence of $T$-subgroups, and the fully invariant subgroup generated by squares in the other four groups of order $8$, with all endomorphisms enumerated; new after round 2, the seven subspaces of each dimension $1$ and $2$ named in the marking rule), 9 (the $36$ endomorphisms and $8$ automorphisms of $D_4$, the three classes, the separating maps, the six automorphisms of $V_4$, the search through all groups of order at most $8$, and the centre of $C_2 \times S_3$; new after round 2, the characteristic and fully invariant subgroups of $C_8$, $C_4 \times C_2$, $Q_8$ and $C_2^3$ and the automorphisms $\beta$, $\gamma$, $\pm i \mapsto \pm j \mapsto \pm k$ and $T$ used in the check by hand), 12(c), 13 (the witness) and 15. It also asserts the remark on the kernel of an operator, and instances only, which do not earn the mark `script`: the invariant lines of Exercise 10 over $\mathbb{F}_2$, $\mathbb{F}_3$ and $\mathbb{F}_5$, and the conclusion of Exercise 17 for the chief series of $D_4$ and $Q_8$. The false statement about $(\mathbb{Q}, +)$ and all general proofs are not checked by script.

### Round 1 (attack of the whole lesson)

The attacker, given only the text, examined every unit and found no false mathematical claim in the statements or the main proofs; it checked that every subgroup the proofs build is a $W$-subgroup (the grid subgroups, the $A_i$, $B_i$ and $A_i G_{i+1}$, $\ker \psi$, $MN$, $D$, the butterfly subgroups, and those in Exercises 14, 16 and 17). It recomputed by brute force, and matched, the $36$ endomorphisms and $8$ automorphisms of $D_4$; the $3$ fully invariant, $4$ characteristic and $6$ normal subgroups of $D_4$; that no group of order at most $7$ has a characteristic subgroup that is not fully invariant, and that among those of order $8$ only $D_4$ has one; Exercise 1(c); the $7$-cycle of $T$ and its characteristic polynomial in Exercise 8; the eigenvectors over $\mathbb{F}_5$ in Exercise 10(c); and the pair. Fourteen objections, all resolved:

1. [[x.grp.series.groups-with-operators.14]], error. Marked `rule`, but the order is not unique: line E needs only C and P, not D, and D does not need E, so P, A, B, C, E, D, F is also correct. **Fixed.** The answer now accepts both orders, says why D and E are independent, and says that F needs both.
2. [[x.grp.series.groups-with-operators.02]], gap. The answer to (b) said that in $S_4$ the $3$-cycles permute $a, b, c$ cyclically, as in (a); but a transposition such as $(1\,2)$ fixes $a$ and exchanges $b$ and $c$, which is exactly the difference between (a) and (b). **Fixed.** The answer now separates (a) and (b): $A_4$ induces the three cyclic permutations of $\lbrace a, b, c \rbrace$, $S_4$ all six, and each element of $V_4$ acts as the identity; the solution proves this, and the script asserts the counts, the kernel and the two sample actions.
3. [[x.grp.series.groups-with-operators.16]], gap. Part 1 of [[grp.series.refine-to-composition-series]] is cited both for the bound on series without repeated terms and, in (b), for the refinement of such a series to a composition series; the attacker took the second citation to be wrong. **Answered.** Part 1 of that theorem states both: every subnormal series without repeated terms has length at most $n$ *and* has a refinement that is a composition series. The citation stands. To remove the doubt, (a) now cites "the bound in part 1", (b) "the second clause of part 1", the note after [[grp.series.operator-jordan-holder]] says which clause part 4 generalises and that Exercise 16(b) uses the other, and the reason in `assumes` names both.
4. [[grp.series.false-abelian-with-operator-composition-series-is-finite]] (and through it Exercises 6(f) and 16(c)), gap. "$(\mathbb{Q}, +)$ has no composition series" rested on [[grp.series.eg-groups-without-composition-series]], not in `assumes`. **Fixed.** The witness now derives it from [[grp.series.abelian-composition-series]], which is assumed: $\mathbb{Q}$ is abelian and infinite, and an abelian group with a composition series is finite. The reason in `assumes` says so. Exercises 6(f) and 16(c) cite the false statement and are unchanged.
5. [[x.grp.series.groups-with-operators.02]], [[x.grp.series.groups-with-operators.09]], [[grp.series.false-every-subgroup-is-admissible]], gap. They use that a cyclic group has exactly one subgroup of each order dividing its order, which was not assumed. **Fixed.** [[grp.foundations.subgroups-of-cyclic]] is added to `assumes` and cited in all three; 9(b) also shows that the set of $x$ with $x^d = e$ has exactly $d$ elements, and the false statement says why the subgroup of order $2$ of $C_4$ is fully invariant.
6. [[x.grp.series.groups-with-operators.08]], unclear. Marked `rule`, but (a) has many right answers. **Fixed.** The solution now states the rule: accept any group of composition length $3$ with a set $W$ of endomorphisms for which the only normal $W$-subgroups are $1$ and $G$, with a check of that; in (b) the group $C_2 \times C_2 \times C_2$ is what is marked.
7. [[x.grp.series.groups-with-operators.06]], unclear. "Where else" said part (b) is why a characteristic subgroup of a normal subgroup is normal, but part (b) concerns $\operatorname{Inn}(G)$ acting on $G$ itself. **Fixed.** It now gives the reason: for $N \trianglelefteq G$ each $c_g$ restricts to an automorphism of $N$, enlarging the set of operators shrinks the set of $W$-subgroups (part 5 of [[grp.series.special-cases-of-operators]]), so a characteristic subgroup of $N$ is a $G$-subgroup, that is normal in $G$ (part 2); it names Exercise 2(d) as the place that uses it.
8. [[x.grp.series.groups-with-operators.10]], gap. "What else one might find" claimed that the characteristic polynomial of $A$, a product, gives another proof that the blocks' characteristic polynomials are invariants; a product being invariant does not make its factors invariant without further facts (irreducible blocks have irreducible characteristic polynomials; unique factorisation in $K[X]$). And (b) used, unnamed, that every complex linear map of a non-zero space has an eigenvector. **Fixed.** The claim is dropped; the paragraph now only says that the determinant and the characteristic polynomial of $A$ are the products of those of the blocks. (b) now names the fundamental theorem of algebra as the reason an eigenvector exists.
9. [[x.grp.series.groups-with-operators.10]], nit. The basis is listed from $V_{k-1}$, so "the $i$-th diagonal block is the matrix of the map induced on $V_{i-1}/V_i$" had the order reversed. **Fixed.** The blocks are now listed from the top left as those for $V_{k-1}/V_k$, $V_{k-2}/V_{k-1}$, and so on up to $V_0/V_1$.
10. [[grp.series.dimension-from-jordan-holder.proof-exchange-lemma]], comparison paragraph, unclear. "Any independent set can be enlarged to a basis using vectors of a given spanning set" claimed more than the exchange lemma shows, which is only that the new list spans. **Fixed.** The paragraph now says the lemma completes the independent list to a spanning list of $n$ vectors, and adds the argument that, when the $v$'s form a basis, the completed list is independent too (a dependent spanning list of $n$ vectors would give $n - 1$ spanning vectors, and the lemma would then give $n \le n - 1$).
11. [[x.grp.series.groups-with-operators.05]], nit. In (b) the letter $w$ named vectors though it denotes operators throughout, $c$ named both scalars and elements of $C$, and "a $K$-isomorphism carries a $K$-composition series to one" lacked a reason. **Fixed.** The vectors are now $b_j$ and the scalars $a_j$; the last step now shows directly that a linear bijection $C \to V/U$ carries a basis to a basis, and applies the dimension theorem.
12. [[x.grp.series.groups-with-operators.09]], nit. "Any bijection of $\lbrace a, b, c \rbrace$ extends to an automorphism of $V_4$" lacked a reason. **Fixed.** The solution now gives it: $V_4$ is described by $a, b, c$ having order $2$ and the product of any two distinct ones being the third, and a bijection of $\lbrace a, b, c \rbrace$ fixing $e$ preserves that description.
13. [[grp.series.special-cases-of-operators]] and [[x.grp.series.groups-with-operators.04]], nit. Part 2 defined chief series by pointing to a later lesson not assumed, and 4(b) used "chief factor", defined nowhere here. **Fixed.** Part 2 now defines a chief series and a chief factor itself, and points to [[grp.series.chief-series]] only for further study; 4(b) cites part 2 for "chief factor".
14. Front matter, nit. The reason for [[grp.series.perspective-factors]] in `assumes` said Proof A matches factors through perspective quotients, but the id is never cited and Proof A uses only part 4 of the operator isomorphism theorems; several other entries ([[grp.homs.automorphism-group]], [[grp.products.direct-product]], the `grp.zoo` entries) are never cited. **Fixed** for the first: the entry is removed. **Answered** for the others: they are the notions and named groups the units use without a link ($\operatorname{Aut}(G)$ as an operator set, the direct products $C_4 \times C_2$, $C_2 \times S_3$ and others, and the small groups $A_4$, $S_4$, $D_4$, $D_6$, $Q_8$), and each reason says where; they are kept.

Nothing is left disputed. The changed units are listed in the entries above; the comparison paragraph after Proof B of the dimension theorem belongs to the unit [[grp.series.dimension-from-jordan-holder.proof-exchange-lemma]].

### Round 2 (second attack: changed units and units with an error or gap)

The attacker examined fourteen units: [[grp.series.operator-jordan-holder]], [[grp.series.special-cases-of-operators]], [[grp.series.dimension-from-jordan-holder.proof-exchange-lemma]] with its comparison paragraph, [[grp.series.false-every-subgroup-is-admissible]], [[grp.series.false-abelian-with-operator-composition-series-is-finite]], and Exercises 02, 04, 05, 06, 08, 09, 10, 14 and 16; also the `assumes` list and the round 1 entries about these. It recomputed and matched the $36$ endomorphisms and $8$ automorphisms of $D_4$ with its $3$ fully invariant, $4$ characteristic and $10$ subgroups; that among the groups of order $8$ only $D_4$ has a characteristic subgroup that is not fully invariant ($C_8$ with $8$ endomorphisms; $C_4 \times C_2$ with $32$ and $4$ characteristic subgroups; $Q_8$ with $28$ and $3$; all fully invariant); the $7$-cycle of $T$ and $X^3 + X + 1$; the eigenvectors over $\mathbb{F}_5$ and the cases $\mathbb{F}_2$, $\mathbb{F}_3$ of Exercise 10; all of Exercise 2, including $D_6$; and that exactly P, A, B, C, D, E, F and P, A, B, C, E, D, F are valid in Exercise 14. It judged round 1 fixes 1, 2, 3, 4, 9, 11, 12 and 13 right and complete, and fixes 5, 6, 7, 10 and 14 right with small residues, taken up below. It found [[grp.series.special-cases-of-operators]], the false statement about $(\mathbb{Q}, +)$, and Exercises 04, 05, 14 and 16 sound. Eleven objections, all resolved:

1. [[grp.series.dimension-from-jordan-holder.proof-exchange-lemma]], gap. "Proof B of part 2" never proves the claim $n = l_K(V)$ of part 2, and its *Uses* says "nothing from group theory". **Fixed.** The proof is now titled "Proof B of the first claim of part 2". A closing paragraph says that the second claim does not come from the exchange lemma: by part 1 the basis gives a $K$-composition series of length $n$, and $l_K(V)$ is well defined by part 3 of [[grp.series.operator-jordan-holder]], as in Proof A. *Uses* now separates the two claims.
2. [[x.grp.series.groups-with-operators.08]], unclear. Marked `rule`, but (a) accepted any group with a check of $W$-simplicity, and judging such a check (for instance $A_5^3$ with a cyclic shift) is reading a proof. **Fixed.** (a) now fixes $G = C_2 \times C_2 \times C_2$ and asks for one endomorphism $T$ making $G$ $T$-simple; the marking rule accepts any $T$ that maps none of the seven subspaces of dimension $1$ and none of the seven of dimension $2$ into itself, which is checked mechanically. (b) now asks which of the five groups of order $8$ are $W$-simple for some $W$; the group is what is marked, as in a true-false exercise, and the reason is in the solution. The marking stays `rule`, as section 5 of the format requires for an example hunt.
3. Front matter, the reason for [[grp.series.composition-iff-unrefinable]], error. "Exercise 16 uses it for ordinary composition series" is false: Exercise 16 uses part 1 of the operator theorem, [[grp.series.refine-to-composition-series]] and [[grp.series.jordan-holder]]. **Fixed.** The clause is deleted, and the reason for [[grp.series.jordan-holder]] now says that Exercise 16(b) uses it.
4. [[x.grp.series.groups-with-operators.09]] and the reason for [[grp.classification.order-8]], gap. "Among the groups of order $8$, $D_4$ is the only one with such a subgroup" had no reason in the text, and the reason in `assumes` said that 9(b) runs through the five groups of order $8$, which the solution did not do. **Fixed.** The solution now checks the other four by hand: in $C_8$ every subgroup is fully invariant; in $C_4 \times C_2$ the subgroups $2G$ and $E$ are fully invariant and the automorphisms $\beta(u, v) = (u, v + u)$ and $\gamma(u, v) = (u + 2v, v)$ exchange the other proper non-trivial subgroups in pairs; in $Q_8$ the automorphism $\pm i \mapsto \pm j \mapsto \pm k \mapsto \pm i$ permutes $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$, and $\langle -1 \rangle$ is the set of squares; in $C_2^3$ the automorphism $T$ of Exercise 8 leaves only $1$ and the whole group. The script asserts each of these. The reasons for [[grp.classification.order-8]] and [[grp.zoo.q8]] now say what 9(b) does with them.
5. Front matter, the reason for [[grp.classification.order-up-to-7]], and [[grp.series.false-every-subgroup-is-admissible]], nit. The reason said three false statements use the list; only the one on $W$-simple groups cited it, the one on admissible subgroups used the abelian groups of order at most $4$ without citing it, and the one on isomorphic $W$-groups does not need it. **Fixed.** The false statement on admissible subgroups now cites the list, and the reason names the two false statements that use it.
6. [[grp.series.false-every-subgroup-is-admissible]], nit. "No smaller abelian group will do", followed by $C_4$, which is not smaller than $V_4$. **Fixed.** It now reads "No abelian group of order less than $4$ will do, nor the other group of order $4$, $C_4$".
7. Comparison paragraph after [[grp.series.dimension-from-jordan-holder.proof-exchange-lemma]], unclear. "The lemma, applied to the $n$ independent vectors $v_1, \dots, v_n$ in their span" reads as the span of the $v$'s, but they must lie in $S$, the span of the $n - 1$ remaining vectors. **Fixed.** The sentence now says that $v_1, \dots, v_n$ would be $n$ independent vectors in $S$, the span of those $n - 1$ vectors.
8. [[grp.series.operator-jordan-holder]], the note after the statement, nit. "Such a series refines to a composition series" had no antecedent. **Fixed.** It now reads "every subnormal series without repeated terms refines to a composition series".
9. [[x.grp.series.groups-with-operators.06]], *Where else*, and [[x.grp.series.groups-with-operators.02]], nit. The text said that part (d) of Exercise 2 uses "a characteristic subgroup of a normal subgroup is normal", but 2(d) argues directly and only its *Techniques* note mentions characteristic subgroups; and the monotonicity "enlarging the set of endomorphisms can only shrink the set of $W$-subgroups" was cited to part 5 of [[grp.series.special-cases-of-operators]], whose statement does not contain it. **Fixed.** The text now says that the *Techniques* note of 2(d) rephrases the fact and that the solution argues directly; the monotonicity is given its one-line reason and cited to the proof, [[grp.series.special-cases-of-operators.proof-unwind-admissibility]], part 5.
10. [[x.grp.series.groups-with-operators.02]], nit. In (c) and (d) "trivial action" meant that every element acts as the identity, while the lesson elsewhere uses "the trivial endomorphism" for $x \mapsto e$; on $C_2$ these differ. **Fixed.** Both places now say "every element acting as the identity", and so does the Script paragraph above. The same phrase remains in Exercise 15, which round 2 did not examine; there it is followed by "and one with $\tau = -1$" and the solution says "as the identity", so it is left.
11. [[x.grp.series.groups-with-operators.10]], gap (minor). (a) and (b) spoke of "such a block triangular form" without showing that $K^n$ has a $W$-composition series, and "possible by Exercise 5" left implicit that a basis of $V_i$ with lifts of a basis of $V_{i-1}/V_i$ is a basis of $V_{i-1}$. **Fixed.** (a) now shows existence: every $W$-series is a $K$-series, so by part 4 of [[grp.series.operator-jordan-holder]] it has at most $n$ non-trivial factors, and one without repeated terms of greatest length is a $W$-composition series by part 1, as in Exercise 16(a). It also gives the half-line from the solution of Exercise 5(b): the lifts span a complement $C$ of $V_i$ in $V_{i-1}$, so together with a basis of $V_i$ they span $V_{i-1}$ and are independent because $V_i \cap C = 0$.

Nothing is left disputed. The units changed in round 2 are [[grp.series.operator-jordan-holder]], [[grp.series.dimension-from-jordan-holder.proof-exchange-lemma]], [[grp.series.false-every-subgroup-is-admissible]] and Exercises 02, 06, 08, 09 and 10, with the front matter.
