---
id: lesson.grp.products.goursat
title: Subgroups of a direct product, subdirect products and Goursat's lemma
cluster: grp.products
state: draft
assumes:
  - id: grp.products.direct-product
    reason: Every statement is about subgroups of G x H, and every proof multiplies pairs coordinate by coordinate.
  - id: grp.products.factors-in-product
    reason: Proof B of Goursat's lemma uses that G x 1 is normal in G x H, so that its intersection with L is normal in L; the proposition on normal subgroups and the solution of Exercise 12 use the subgroups G x 1 and 1 x H by name.
  - id: grp.products.centre-of-product
    reason: The proposition on normal subgroups that meet both factors only in the identity ends with Z(G x H) = Z(G) x Z(H); the solution of Exercise 3 uses the same formula for S_3 x C_2.
  - id: grp.products.order-in-product
    reason: Proof A of the count for C_p x C_p uses that every non-identity element of C_p x C_p has order p; the solution of Exercise 2 finds the order of ((1 2 3), a) as the least common multiple of the orders of its entries.
  - id: grp.products.aut-of-coprime-product
    reason: The false statement on counting subgroups quotes part 2 of that theorem (for coprime orders every subgroup is a product) as the case where the count does multiply; Exercises 5 and 6(c) compare their results with it.
  - id: grp.products.internal-direct-product
    reason: The solution of Exercise 3(e) uses the criterion for an internal direct product (both subgroups normal, product the whole group, intersection trivial).
  - id: grp.products.eg-s3-times-c2-is-d6
    reason: The solution of Exercise 8 transfers its count of 16 subgroups from S_3 x C_2 to the dihedral group D_6 through that isomorphism.
  - id: x.grp.products.direct-product.09
    reason: Part 2 of Proof A of the theorem on the diagonal points to that exercise for the fact that the diagonal is normal only when G is abelian.
  - id: grp.homs.fibres-of-homomorphism
    reason: Proof A of part 4 of Goursat's lemma uses that the fibres of the restriction of p_1 to L are the cosets of its kernel 1 x B_0.
  - id: grp.foundations.subgroups-of-z
    reason: The example of congruent pairs of integers uses that the subgroups of Z are the mZ with m >= 0, to find the axis parts of a subdirect product of Z and Z.
  - id: grp.cosets.coset
    reason: Proof A of Goursat's lemma uses that aA_0 = a'A_0 exactly when a^{-1}a' lies in A_0; Proof A of the theorem on the diagonal rewrites g^{-1}h in N as gN = hN; the solution of Exercise 7 uses the same criterion for cosets of the diagonal.
  - id: grp.cosets.lagrange
    reason: Case 1 of the pair, Proof B of part 4 of Goursat's lemma, the proof on fibre products, the proofs on C_p x C_p, and the solutions of Exercises 3 and 6 use that the order of a subgroup, and of a quotient, divides the order of the group.
  - id: grp.cosets.normal-subgroup
    reason: The Goursat data consist of normal subgroups A_0 of A and B_0 of B; Proof A checks normality from the definition by conjugating.
  - id: grp.cosets.quotient-group
    reason: The isomorphism of Goursat's lemma is between the quotient groups A/A_0 and B/B_0, whose product is computed on representatives.
  - id: grp.cosets.normaliser
    reason: The closing remark of the solution of Exercise 18(c) computes the normaliser of the diagonal of G x G.
  - id: grp.cosets.centre
    reason: The proposition on normal subgroups uses that the centre is a normal subgroup, so that a simple non-abelian group has trivial centre.
  - id: grp.cosets.product-formula
    reason: The solution of Exercise 3 computes |HK| = |H||K| / |H cap K|.
  - id: grp.cosets.subgroup-times-normal
    reason: The solution of Exercise 19 uses that (A cap B)A_0 and (A cap B_0)A_0 are subgroups because A_0 is normal in A.
  - id: grp.homs.image-of-normal-subgroup
    reason: Proof B of Goursat's lemma gets A_0 normal in A as the image of a normal subgroup of L under the surjection L -> A; the solution of Exercise 12 uses the same fact for a normal subgroup of G x H.
  - id: grp.homs.first-isomorphism
    reason: Proof B of Goursat's lemma identifies L/(A_0 x B_0) with A/A_0 and with B/B_0; the proof on fibre products identifies H/ker b with Q.
  - id: grp.homs.correspondence
    reason: Proof B of Goursat's lemma recovers L as the full preimage of a graph; the solution of Exercise 19 moves normality from A/A_0 up to A.
  - id: grp.homs.third-isomorphism
    reason: The solution of Exercise 19 rewrites a quotient of quotients of A/A_0 as a quotient of subgroups of A.
  - id: grp.homs.simple-group
    reason: The proposition on normal subgroups, the false statement on subdirect products of simple groups, and the theorem on the diagonal (maximal iff simple) use the definition.
  - id: grp.homs.aut-of-cyclic
    reason: Proof B of the count for C_p x C_p, the example of S_3 x S_3 and the solutions of Exercises 1, 8, 9, 16 and 17 count the automorphisms of a cyclic group C_d as phi(d); the example of congruent pairs of integers uses that the automorphisms of Z/n are the multiplications by units modulo n.
  - id: grp.homs.aut-of-s3
    reason: The example of S_3 x S_3 and the solution of Exercise 18 use that S_3 has six automorphisms, all inner.
  - id: grp.actions.conjugation-on-subgroups
    reason: The closing remark of the solution of Exercise 18(c) uses that the number of conjugates of a subgroup is the index of its normaliser.
  - id: grp.homs.aut-of-v4
    reason: The solution of Exercise 15 uses that V_4 has six automorphisms.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The example of Z/2 x Z/4 and the solutions of Exercises 1, 16 and 17 use that a cyclic group of order n has exactly one subgroup of each order dividing n, and that it is cyclic.
  - id: grp.foundations.totient-sum
    reason: The solution of Exercise 17 ends with the sum of phi(d) over the divisors d of g being g.
  - id: grp.permutations.sign
    reason: The example of the equal-sign pairs and the solutions of Exercises 3 and 12 use the sign homomorphism of S_3.
  - id: grp.permutations.a5-simple
    reason: The false statement on subdirect products of simple groups, the example A_5 x A_4 and the solution of Exercise 12 use that A_5 is simple and non-abelian.
  - id: grp.zoo.s3
    reason: The examples and several solutions use the subgroups of S_3 (one trivial, three of order 2, A_3, S_3), its normal subgroups (1, A_3, S_3) and its trivial centre.
  - id: grp.zoo.a4
    reason: The example A_5 x A_4 uses that the normal subgroups of A_4 are 1, V_4 and A_4.
  - id: grp.zoo.s4
    reason: The solution of Exercise 14 uses that the normal subgroups of S_4 are 1, V_4, A_4 and S_4.
  - id: grp.zoo.d4
    reason: The solution of Exercise 15 uses the normal subgroups of D_4 and the number of its elements of order 2 (five).
  - id: grp.zoo.q8
    reason: The solutions of Exercises 13 and 15 use the normal subgroups and the centre of Q_8; the solution of Exercise 15 also uses that Q_8 has only one element of order 2.
techniques: [tech.project-onto-a-factor, tech.check-well-definedness, tech.identify-a-quotient-by-a-surjection, tech.lift-from-a-quotient, tech.fibres-are-cosets, tech.trap-a-commutator-in-two-normal-subgroups, tech.count-two-ways, tech.count-by-successive-choices, tech.compare-sizes-to-force-equality, tech.bezout-on-exponents, tech.turn-coset-equality-into-membership, tech.transport-structure-along-an-isomorphism, tech.test-against-infinite-groups]
connections:
  - from: grp.products.goursat
    rel: illuminates
    to: grp.homs.butterfly
    reason: For A_0 normal in A and B_0 normal in B inside one group, the image of A cap B in (A/A_0) x (B/B_0) under x -> (xA_0, xB_0) is a subgroup whose Goursat isomorphism is the butterfly isomorphism; Exercise 19 carries this out.
  - from: grp.products.aut-of-coprime-product
    rel: specialises
    to: grp.products.goursat
    reason: Part 2 of that theorem (for coprime orders every subgroup is A x B) is the case of Goursat's lemma in which |A/A_0| divides both |G| and |H| and so is 1; Exercise 6(c) derives it this way.
  - from: grp.products.goursat
    rel: illuminates
    to: grp.products.false-subgroups-are-products
    reason: The witness there, the diagonal of C_2 x C_2, is the subgroup with Goursat data (C_2, 1, C_2, 1, identity); the products A x B are exactly the subgroups whose Goursat quotient is trivial.
  - from: grp.products.normal-subgroup-meeting-factors-trivially
    rel: same-idea-as
    to: grp.products.normal-trivial-intersection-commute
    reason: Both put a commutator of an element of one normal subgroup with an element of another into their intersection, which is trivial, so the two elements commute.
  - from: grp.products.normal-subgroup-meeting-factors-trivially
    rel: illuminates
    to: grp.products.central-product
    reason: The subgroup factored out of G x H to form a central product is the graph of an isomorphism between central subgroups; the proposition shows that these graphs are exactly the normal subgroups meeting both factors only in the identity.
  - from: grp.products.diagonal-subgroup
    rel: specialises
    to: grp.products.goursat
    reason: The subgroups of G x G containing the diagonal are the ones with Goursat data (G, N, G, N, identity of G/N), which is Proof B of the theorem on the diagonal.
  - from: grp.products.fibre-product
    rel: illuminates
    to: grp.products.crt
    reason: The image of Z in Z/m x Z/n is the fibre product of the reductions onto Z/d with d = gcd(m, n), of order mn/d; it is the whole product exactly when d = 1.
  - from: grp.products.subgroups-of-cp-squared
    rel: specialises
    to: grp.products.goursat
    reason: Proof B of the count lists the Goursat data of a subgroup of order p of C_p x C_p.
checks:
  scripts: [checks/goursat.py]
  attack: {date: 2026-12-05, objections: 25, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 17 changed units, the units with an error or gap in round 1, and the assumes list"}
---

# Subgroups of a direct product, subdirect products and Goursat's lemma

Throughout, $G$ and $H$ are groups, each written multiplicatively with identity $e$; which group $e$ belongs to is fixed by its position in a pair. Where a group is written additively ($\mathbb{Z}$, $\mathbb{Z}/n$) this is said, and its identity is $0$. The projections are $p_1 : G \times H \to G$ and $p_2 : G \times H \to H$, and $G \times 1$ and $1 \times H$ are the copies of the factors, as in [[grp.products.factors-in-product]].

For a subgroup $L$ of $G \times H$ we always write

$$A = p_1(L), \qquad B = p_2(L), \qquad A_0 = \lbrace g \in G : (g, e) \in L \rbrace, \qquad B_0 = \lbrace h \in H : (e, h) \in L \rbrace .$$

$A$ and $B$ are subgroups, as images of homomorphisms restricted to a subgroup. $A_0 \times 1 = L \cap (G \times 1)$ is an intersection of subgroups, so $A_0$ is a subgroup of $G$, and $A_0 \subseteq A$ because $x = p_1(x, e)$. Likewise $B_0 \le B$. We call $A$ and $B$ the *projections* of $L$, and $A_0$ and $B_0$ its *axis parts*. Draw $G \times H$ as a grid with a row for each element of $G$ and a column for each element of $H$: then $A$ is the set of rows that $L$ meets, and $A_0$ is the set of rows in which $L$ meets the column of $e$.

## Two cases first

<!-- unit: kind=pair id=grp.products.pair-subgroups-of-two-small-grids check=attacked,script -->
**Subgroups drawn on a grid.**

*Case 1: $\mathbb{Z}/2 \times \mathbb{Z}/2$, written additively.* Its subgroups have order $1$, $2$ or $4$ by Lagrange's theorem, and a subgroup of order $2$ is $\lbrace 0, x \rbrace$ for one of the three non-zero elements $x$, since $x + x = 0$. So there are five subgroups: $\lbrace (0,0) \rbrace$, $\mathbb{Z}/2 \times 0$, $0 \times \mathbb{Z}/2$, the whole group, and the diagonal $D = \lbrace (0,0), (1,1) \rbrace$. Four of them are rectangles $A \times B$. The fifth looks like this, with rows indexed by the first coordinate and columns by the second:

```
          0   1
     0    *   .
     1    .   *
```

*Case 2: $\mathbb{Z}/2 \times \mathbb{Z}/4$, written additively.* There are eight subgroups (all are listed in [[grp.products.eg-subgroups-of-c2-times-c4]] below). Six are rectangles $A \times B$, with $A$ one of the two subgroups $0$, $\mathbb{Z}/2$ of $\mathbb{Z}/2$ and $B$ one of the three subgroups $0$, $\lbrace 0, 2 \rbrace$, $\mathbb{Z}/4$ of $\mathbb{Z}/4$. The other two are $W = \langle (1, 2) \rangle = \lbrace (0,0), (1,2) \rbrace$ and $U = \langle (1, 1) \rangle = \lbrace (0,0), (1,1), (0,2), (1,3) \rbrace$:

```
   W:     0   1   2   3              U:     0   1   2   3
     0    *   .   .   .                0    *   .   *   .
     1    .   .   *   .                1    .   *   .   *
```

**Prompt.** For each subgroup $L$ above, read off its projections $A$ (the rows it meets), $B$ (the columns it meets) and its axis parts $A_0$ (the rows in which it meets column $0$) and $B_0$ (the columns in which it meets row $0$). How can the rectangles be recognised from these four sets? For the others, compare the part of $L$ in row $0$ with the part in row $1$: what does $L$ do with the cosets of $B_0$ in $B$?

<details>
<summary>What the two cases share</summary>

A rectangle $A \times B$ has $A_0 = A$ and $B_0 = B$. Each of the three non-rectangles has $A_0 \ne A$:

- $D$: $A = B = \mathbb{Z}/2$, $A_0 = B_0 = 0$.
- $W$: $A = \mathbb{Z}/2$, $A_0 = 0$, $B = \lbrace 0, 2 \rbrace$, $B_0 = 0$.
- $U$: $A = \mathbb{Z}/2$, $A_0 = 0$, $B = \mathbb{Z}/4$, $B_0 = \lbrace 0, 2 \rbrace$.

In $U$, row $0$ is the coset $B_0 = \lbrace 0, 2 \rbrace$ and row $1$ is the other coset $\lbrace 1, 3 \rbrace$ of $B_0$ in $B$. So $U$ is made of whole cosets of $A_0 \times B_0$, and it pairs each coset of $A_0$ in $A$ (here each row) with exactly one coset of $B_0$ in $B$: $0 \mapsto \lbrace 0, 2 \rbrace$, $1 \mapsto \lbrace 1, 3 \rbrace$. The same holds for $D$ ($0 \mapsto 0$, $1 \mapsto 1$) and $W$ ($0 \mapsto 0$, $1 \mapsto 2$), where $A_0$ and $B_0$ are trivial and the cosets are single elements. In every case the pairing is a bijection that respects addition: an isomorphism $A/A_0 \to B/B_0$. A rectangle is the case where both quotients are trivial.

So each subgroup sits inside the rectangle $A \times B$, contains the smaller rectangle $A_0 \times B_0$, and between the two it is the graph of an isomorphism of quotients. Goursat's lemma says this holds for every subgroup of every direct product, and that the data $(A, A_0, B, B_0, \text{isomorphism})$ can be chosen freely.

</details>

## Statements

<!-- unit: kind=definition id=grp.products.subdirect-product check=attacked -->
**Definition (subdirect product).** A *subdirect product* of $G$ and $H$ is a subgroup $L \le G \times H$ whose projections are the whole factors: $p_1(L) = G$ and $p_2(L) = H$. Equivalently, the restrictions of $p_1$ and $p_2$ to $L$ are surjective.

$G \times H$ is a subdirect product of $G$ and $H$; [[grp.products.false-subdirect-is-everything]] shows that it need not be the only one.

<!-- unit: kind=theorem id=grp.products.goursat check=attacked -->
**Theorem (Goursat's lemma).** A *section* of $G$ is a pair $(A, A_0)$ with $A \le G$ and $A_0 \trianglelefteq A$; its *quotient* is the group $A/A_0$. A section is also written $A/A_0$ when the pair, and not only the quotient group, is meant: $0/0$ and $(\mathbb{Z}/2)/(\mathbb{Z}/2)$ are two different sections of $\mathbb{Z}/2$ with trivial quotient. Call a *Goursat quintuple* for $(G, H)$ a quintuple $(A, A_0, B, B_0, \theta)$ in which $A \le G$, $A_0 \trianglelefteq A$, $B \le H$, $B_0 \trianglelefteq B$, and $\theta : A/A_0 \to B/B_0$ is an isomorphism of groups.

1. Let $L \le G \times H$, with projections $A$, $B$ and axis parts $A_0$, $B_0$. Then $A_0 \trianglelefteq A$ and $B_0 \trianglelefteq B$, and there is exactly one map $\theta_L : A/A_0 \to B/B_0$ with $\theta_L(aA_0) = bB_0$ whenever $(a, b) \in L$. It is an isomorphism, and
$$L = \lbrace (a, b) \in A \times B : \theta_L(aA_0) = bB_0 \rbrace .$$
2. Let $Q = (A, A_0, B, B_0, \theta)$ be a Goursat quintuple, and put $L_Q = \lbrace (a, b) \in A \times B : \theta(aA_0) = bB_0 \rbrace$. Then $L_Q$ is a subgroup of $G \times H$, its projections are $A$ and $B$, its axis parts are $A_0$ and $B_0$, and $\theta_{L_Q} = \theta$.
3. So $L \mapsto (A, A_0, B, B_0, \theta_L)$ and $Q \mapsto L_Q$ are mutually inverse bijections between the set of subgroups of $G \times H$ and the set of Goursat quintuples for $(G, H)$.
4. If $G$ and $H$ are finite, then $|L| = |A| \cdot |B_0| = |A_0| \cdot |B|$.

In the picture of the pair: $L$ contains $A_0 \times B_0$, is a union of cosets of it inside $A \times B$, and $L / (A_0 \times B_0)$ is the graph of $\theta_L$. $L$ is a product $A \times B$ exactly when $A_0 = A$, or equivalently $B_0 = B$ (Exercise 6). The isomorphism $\theta_L$ is the *Goursat isomorphism* of $L$, and $A/A_0 \cong B/B_0$ its *Goursat quotient*.

<!-- unit: kind=theorem id=grp.products.fibre-product check=attacked -->
**Proposition (fibre products).** Let $\alpha : G \to Q$ and $\beta : H \to Q$ be surjective homomorphisms onto the same group $Q$. Their *fibre product* is

$$G \times_Q H = \lbrace (g, h) \in G \times H : \alpha(g) = \beta(h) \rbrace .$$

1. $G \times_Q H$ is a subdirect product of $G$ and $H$. It contains $\ker \alpha \times \ker \beta$, and its axis parts are $\ker \alpha$ and $\ker \beta$.
2. Its Goursat quintuple is $(G, \ker \alpha, H, \ker \beta, \bar\beta^{-1} \circ \bar\alpha)$, where $\bar\alpha : G/\ker \alpha \to Q$ and $\bar\beta : H / \ker \beta \to Q$ are the isomorphisms induced by $\alpha$ and $\beta$.
3. If $G$ and $H$ are finite, $|G \times_Q H| = |G| \cdot |H| / |Q|$.

The notation hides that the fibre product depends on $\alpha$ and $\beta$, not only on $Q$.

<!-- unit: kind=theorem id=grp.products.subdirect-is-fibre-product check=attacked -->
**Corollary (every subdirect product is a fibre product).** Let $L$ be a subdirect product of $G$ and $H$, with axis parts $A_0$ and $B_0$. Then $L$ is the fibre product of the surjections $\theta_L \circ \pi_1 : G \to H/B_0$ and $\pi_2 : H \to H/B_0$, where $\pi_1 : G \to G/A_0$ and $\pi_2 : H \to H/B_0$ are the quotient maps. In particular $G/A_0 \cong H/B_0$: a subdirect product other than $G \times H$ exists only if $G$ and $H$ have isomorphic non-trivial quotients. Together with part 1 of the proposition, the subdirect products of $G$ and $H$ are exactly the fibre products of pairs of surjections from $G$ and from $H$ onto a common group.

<!-- unit: kind=theorem id=grp.products.normal-subgroup-meeting-factors-trivially check=attacked -->
**Proposition (normal subgroups that meet both factors only in the identity).** Let $N \trianglelefteq G \times H$ with $N \cap (G \times 1) = N \cap (1 \times H) = \lbrace (e, e) \rbrace$.

1. $N \le Z(G) \times Z(H) = Z(G \times H)$. More exactly, $N = \lbrace (a, \theta(a)) : a \in A \rbrace$ for an isomorphism $\theta : A \to B$ between a subgroup $A$ of $Z(G)$ and a subgroup $B$ of $Z(H)$. Conversely, every such set is a normal subgroup of $G \times H$ meeting both factors only in $(e, e)$.
2. If $G$ and $H$ are simple and non-abelian, the normal subgroups of $G \times H$ are exactly $1$, $G \times 1$, $1 \times H$ and $G \times H$.

In part 2 the hypothesis "non-abelian" cannot be dropped: $C_2$ is simple, and $C_2 \times C_2$ has a fifth normal subgroup, the diagonal, which is the graph of the identity of $Z(C_2) = C_2$ as part 1 allows.

<!-- unit: kind=theorem id=grp.products.diagonal-subgroup check=attacked -->
**Theorem (subgroups containing the diagonal).** Let $\Delta = \lbrace (g, g) : g \in G \rbrace \le G \times G$, the *diagonal*. For a normal subgroup $N$ of $G$ put

$$L_N = \lbrace (g, h) \in G \times G : g^{-1} h \in N \rbrace = \lbrace (g, h) : gN = hN \rbrace .$$

1. $N \mapsto L_N$ is a bijection from the set of normal subgroups of $G$ to the set of subgroups of $G \times G$ that contain $\Delta$. Its inverse sends $L$ to $\lbrace h \in G : (e, h) \in L \rbrace$. It preserves inclusion in both directions: $N \subseteq N'$ if and only if $L_N \subseteq L_{N'}$.
2. $\Delta = L_1$, and $\Delta$ is normal in $G \times G$ if and only if $G$ is abelian.
3. $\Delta$ is a maximal subgroup of $G \times G$ (a proper subgroup contained in no other proper subgroup) if and only if $G$ is simple.

<!-- unit: kind=theorem id=grp.products.subgroups-of-cp-squared check=attacked -->
**Proposition (subgroups of $C_p \times C_p$).** Let $p$ be a prime. Then $C_p \times C_p$ has exactly $p + 1$ subgroups of order $p$, and $p + 3$ subgroups in all.

## Proofs

<!-- unit: kind=proof id=grp.products.goursat.proof-graph-of-an-isomorphism of=grp.products.goursat check=attacked -->
**Proof A of Goursat's lemma: read the isomorphism off the pairs in $L$.**

*Idea.* Two pairs in $L$ have first entries in the same coset of $A_0$ exactly when they have second entries in the same coset of $B_0$. So "the coset of the first entry" determines "the coset of the second entry", and that rule is the isomorphism.

*Part 1, normality.* Let $a \in A$ and $x \in A_0$, and choose $b$ with $(a, b) \in L$. Then $(a, b)(x, e)(a, b)^{-1} = (a x a^{-1}, e)$ is a product of elements of $L$, so it lies in $L$, and $a x a^{-1} \in A_0$. Since $A_0$ is a subgroup of $A$ (see the opening of the lesson), $A_0 \trianglelefteq A$. In the same way $B_0 \trianglelefteq B$.

*Part 1, the key equivalence.* Let $(a, b)$ and $(a', b')$ lie in $L$. Then

$$aA_0 = a'A_0 \iff bB_0 = b'B_0 . \qquad (\ast)$$

Indeed $(a, b)^{-1}(a', b') = (a^{-1} a', b^{-1} b') \in L$. If $aA_0 = a'A_0$ then $a^{-1} a' \in A_0$ ([[grp.cosets.coset]]), so $(a^{-1} a', e) \in L$ and

$$(a^{-1} a', e)^{-1} (a^{-1} a', b^{-1} b') = (e, b^{-1} b') \in L ,$$

which says $b^{-1} b' \in B_0$, that is $bB_0 = b'B_0$. The converse is the same argument with the two coordinates exchanged.

*Part 1, the map.* Every coset of $A_0$ in $A$ is $aA_0$ for some $a \in A$, and for that $a$ there is some $b$ with $(a, b) \in L$. Define $\theta_L(aA_0) = bB_0$. By the forward direction of $(\ast)$ the value does not depend on the choice of $a$ in the coset or of $b$, so $\theta_L$ is well defined; and any map with the stated property takes these values, so it is the only one. By the backward direction of $(\ast)$, $\theta_L$ is injective. It is surjective: each $b \in B$ has some $a$ with $(a, b) \in L$, and then $\theta_L(aA_0) = bB_0$. It is a homomorphism: if $(a, b), (a', b') \in L$ then $(aa', bb') \in L$, so

$$\theta_L(aA_0 \cdot a'A_0) = \theta_L(aa'A_0) = bb'B_0 = bB_0 \cdot b'B_0 = \theta_L(aA_0)\, \theta_L(a'A_0),$$

using that cosets of a normal subgroup are multiplied by multiplying representatives ([[grp.cosets.quotient-group]]).

*Part 1, $L$ is the set of pairs matched by $\theta_L$.* Each $(a, b) \in L$ has $a \in A$, $b \in B$ and $\theta_L(aA_0) = bB_0$ by definition. Conversely let $a \in A$ and $b \in B$ with $\theta_L(aA_0) = bB_0$. Choose $b'$ with $(a, b') \in L$. Then $b'B_0 = \theta_L(aA_0) = bB_0$, so $b'^{-1} b \in B_0$ and $(e, b'^{-1} b) \in L$; hence $(a, b')(e, b'^{-1} b) = (a, b) \in L$.

*Part 2.* Let $Q = (A, A_0, B, B_0, \theta)$ be a Goursat quintuple. $L_Q$ is a subgroup: it contains $(e, e)$ because $\theta(A_0) = B_0$; if $(a, b), (a', b') \in L_Q$ then $\theta(aa'A_0) = \theta(aA_0)\theta(a'A_0) = bB_0 \cdot b'B_0 = bb'B_0$; and $\theta(a^{-1} A_0) = \theta(aA_0)^{-1} = b^{-1} B_0$. Now check the data, using one property of $\theta$ for each:

- *First projection* ($\theta$ is defined on all of $A/A_0$): for $a \in A$, $\theta(aA_0) = bB_0$ for some $b \in B$, and then $(a, b) \in L_Q$. So $p_1(L_Q) = A$.
- *Second projection* ($\theta$ is surjective): for $b \in B$ there is $a \in A$ with $\theta(aA_0) = bB_0$, so $(a, b) \in L_Q$. So $p_2(L_Q) = B$.
- *First axis part* ($\theta$ is injective): $(a, e) \in L_Q$ if and only if $a \in A$ and $\theta(aA_0) = B_0$, if and only if $aA_0 = A_0$, that is $a \in A_0$.
- *Second axis part* ($\theta$ sends the identity to the identity): $(e, b) \in L_Q$ if and only if $b \in B$ and $bB_0 = \theta(A_0) = B_0$, that is $b \in B_0$.
- *The map*: for $(a, b) \in L_Q$, $\theta_{L_Q}(aA_0) = bB_0 = \theta(aA_0)$, so $\theta_{L_Q} = \theta$.

*Part 3.* Part 1 says that going from a subgroup to its quintuple and back returns the subgroup. Part 2 says that going from a quintuple to its subgroup and back returns the quintuple. So the two maps are inverse to each other.

*Part 4.* Restricted to $L$, the projection $p_1$ is a homomorphism onto $A$ whose kernel is $\lbrace (e, b) \in L \rbrace = 1 \times B_0$. Its fibres are the cosets of the kernel ([[grp.homs.fibres-of-homomorphism]]), so $L$ is the union of $|A|$ disjoint sets of size $|B_0|$, and $|L| = |A| \cdot |B_0|$. The same argument with $p_2$ gives $|L| = |A_0| \cdot |B|$. $\blacksquare$

*Uses.* [[grp.products.direct-product]], [[grp.cosets.coset]], [[grp.cosets.normal-subgroup]], [[grp.cosets.quotient-group]], and for part 4 [[grp.homs.fibres-of-homomorphism]].
*Packaging.* Direct: an explicit map, checked to be well defined, bijective and multiplicative, then an explicit inverse.

<!-- unit: kind=proof id=grp.products.goursat.proof-two-projections-one-quotient of=grp.products.goursat check=attacked -->
**Proof B of Goursat's lemma: one quotient of $L$, seen from both sides.**

*Idea.* The two projections of $L$ have kernels $1 \times B_0$ and $A_0 \times 1$. Pushing each one further down to $A/A_0$ and to $B/B_0$ gives two surjections out of $L$ with the same kernel $A_0 \times B_0$, so by the first isomorphism theorem both quotients are $L/(A_0 \times B_0)$.

*Normality.* $G \times 1$ is normal in $G \times H$ ([[grp.products.factors-in-product]]), so $L \cap (G \times 1) = A_0 \times 1$ is normal in $L$. The restriction $q_1 : L \to A$ of $p_1$ is a surjective homomorphism, and the image of a normal subgroup under a surjective homomorphism is normal ([[grp.homs.image-of-normal-subgroup]]). So $A_0 = q_1(A_0 \times 1) \trianglelefteq A$. In the same way $B_0 \trianglelefteq B$.

*Two surjections with one kernel.* Let $\alpha : L \to A/A_0$ be $q_1$ followed by the quotient map, $\alpha(a, b) = aA_0$; it is a surjective homomorphism. Its kernel is $K = A_0 \times B_0$. For if $a \in A_0$ and $b \in B_0$ then $(a, e)$ and $(e, b)$ lie in $L$ and so does their product $(a, b)$, and $\alpha(a, b) = A_0$; and if $(a, b) \in L$ with $a \in A_0$, then $(a, e) \in L$ and $(e, b) = (a, e)^{-1}(a, b) \in L$, so $b \in B_0$. In the same way $\beta : L \to B/B_0$, $\beta(a, b) = bB_0$, is a surjective homomorphism with the same kernel $K$. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]) $\alpha$ and $\beta$ induce isomorphisms $\bar\alpha : L/K \to A/A_0$ and $\bar\beta : L/K \to B/B_0$. Put $\theta_L = \bar\beta \circ \bar\alpha^{-1}$, an isomorphism. For $(a, b) \in L$,

$$\theta_L(aA_0) = \bar\beta\big(\bar\alpha^{-1}(aA_0)\big) = \bar\beta\big((a, b)K\big) = bB_0 .$$

Every coset $aA_0$ with $a \in A$ comes from some $(a, b) \in L$, so this property fixes $\theta_L$, and no other map has it.

*$L$ is the preimage of a graph.* The map $\pi : A \times B \to (A/A_0) \times (B/B_0)$, $\pi(a, b) = (aA_0, bB_0)$, is a surjective homomorphism with kernel $A_0 \times B_0 = K$. The graph $\Gamma = \lbrace (u, \theta_L(u)) : u \in A/A_0 \rbrace$ is a subgroup of the target because $\theta_L$ is a homomorphism, and by the display above $\pi(L) = \Gamma$ (each $u = aA_0$ is reached). $L$ is a subgroup of $A \times B$ containing $\ker \pi$, so by the correspondence theorem ([[grp.homs.correspondence]]) $L = \pi^{-1}(\pi(L)) = \pi^{-1}(\Gamma)$, which is the set of $(a, b) \in A \times B$ with $\theta_L(aA_0) = bB_0$. This proves part 1.

*Parts 2 and 3.* For a quintuple $Q$, $L_Q = \pi^{-1}(\Gamma_\theta)$ is the preimage of the subgroup $\Gamma_\theta = \lbrace (u, \theta(u)) \rbrace$ under a homomorphism, so it is a subgroup. That its projections, axis parts and map are $A$, $B$, $A_0$, $B_0$ and $\theta$ is the same five-line check as in Proof A, part 2, and part 3 follows as there; this proof borrows both.

*Part 4.* $L/K \cong A/A_0$, so by Lagrange's theorem $|L| = |K| \cdot |A/A_0| = |A_0|\,|B_0| \cdot |A|/|A_0| = |A| \cdot |B_0|$, and likewise $|L| = |A_0| \cdot |B|$ from $L/K \cong B/B_0$. $\blacksquare$

*Uses.* [[grp.products.factors-in-product]], [[grp.homs.image-of-normal-subgroup]], [[grp.homs.first-isomorphism]], [[grp.homs.correspondence]], [[grp.cosets.lagrange]]; for parts 2 and 3, the check in Proof A.
*Packaging.* Direct: two applications of the first isomorphism theorem and one of the correspondence theorem.

**Comparing the two proofs.** Proof A works with elements: it needs only the definition of a coset and of a quotient group, and every step can be checked on a pair $(a, b)$. Its key equivalence $(\ast)$ is what an attempt to define "the coset that $a$ is paired with" runs into, so it shows where the axis parts come from. Proof B does not build $\theta_L$ coset by coset; it gets it as the composite $\bar\beta \circ \bar\alpha^{-1}$ of two induced isomorphisms, and so it explains why the two quotients are isomorphic (both are one quotient of $L$) and why $L$ is determined by $\theta_L$ (it is a full preimage). Proof B is the one that generalises: the same argument describes a subring of a product of rings, or a submodule of a product of modules, as the preimage of the graph of an isomorphism between quotients of subobjects, because there too every quotient is a quotient by a kernel (an ideal, a submodule). More generally the statement, with congruences on the projections in place of axis parts, holds for algebras whose congruences permute, though the proof there is different: a general algebra has no identity element and so no axis parts, and the argument has to be rebuilt from congruences. The statement fails for structures without that property: in the additive monoid $\mathbb{N} \times \mathbb{N}$ the submonoid $\lbrace (a, b) : a \le b \rbrace$ projects onto both factors, yet it contains $(0, 0)$, $(0, 1)$ and $(1, 1)$ and not $(1, 0)$. A preimage of the graph of a bijection of quotients would have to contain $(1, 0)$: the pairs $(0, 0)$ and $(0, 1)$ would put $0$ and $1$ in one class on the right, and then $(1, 1)$ would give $(1, 0)$. Both prove part 2 by the same direct check, so for the converse direction there is one idea, not two.

<!-- unit: kind=proof id=grp.products.fibre-product.proof-read-off-the-data of=grp.products.fibre-product check=attacked -->
**Proof of the proposition on fibre products.**

*Idea.* Compute the projections and the axis parts of $F = G \times_Q H$ directly; Goursat's lemma then gives the rest.

$F$ is a subgroup: $\alpha(e) = e = \beta(e)$, and if $\alpha(g) = \beta(h)$ and $\alpha(g') = \beta(h')$ then $\alpha(gg') = \alpha(g)\alpha(g') = \beta(h)\beta(h') = \beta(hh')$ and $\alpha(g^{-1}) = \alpha(g)^{-1} = \beta(h)^{-1} = \beta(h^{-1})$.

*Projections.* For $g \in G$, the element $\alpha(g)$ lies in $Q = \beta(H)$, so $\alpha(g) = \beta(h)$ for some $h$ and $(g, h) \in F$. So $p_1(F) = G$, and in the same way, using that $\alpha$ is surjective, $p_2(F) = H$.

*Axis parts.* $(g, e) \in F$ if and only if $\alpha(g) = \beta(e) = e$, that is $g \in \ker \alpha$. Likewise $(e, h) \in F$ if and only if $h \in \ker \beta$. Since $F$ is a subgroup containing $\ker \alpha \times 1$ and $1 \times \ker \beta$, it contains their product $\ker \alpha \times \ker \beta$.

*The Goursat map.* For $(g, h) \in F$, $\theta_F(g \ker \alpha) = h \ker \beta$ by part 1 of [[grp.products.goursat]]. Apply $\bar\beta$: $\bar\beta(h \ker \beta) = \beta(h) = \alpha(g) = \bar\alpha(g \ker \alpha)$. So $\bar\beta \circ \theta_F = \bar\alpha$ on every coset, and $\theta_F = \bar\beta^{-1} \circ \bar\alpha$.

*Order.* By part 4 of [[grp.products.goursat]], $|F| = |G| \cdot |\ker \beta|$, and $|\ker \beta| = |H|/|Q|$ by the first isomorphism theorem and Lagrange's theorem. $\blacksquare$

*Uses.* [[grp.products.goursat]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.subdirect-is-fibre-product.proof-compose-with-the-isomorphism of=grp.products.subdirect-is-fibre-product check=attacked -->
**Proof that every subdirect product is a fibre product.**

*Idea.* Goursat's lemma already says that $L$ is the set of pairs whose cosets are matched by $\theta_L$; composing with $\theta_L$ moves both cosets into the one group $H/B_0$.

Since $L$ is subdirect, its projections are $A = G$ and $B = H$, so by [[grp.products.goursat]] $A_0 \trianglelefteq G$, $B_0 \trianglelefteq H$ and $\theta_L : G/A_0 \to H/B_0$ is an isomorphism. The maps $\alpha = \theta_L \circ \pi_1$ and $\beta = \pi_2$ are surjective homomorphisms from $G$ and from $H$ onto $H/B_0$. For $(g, h) \in G \times H$,

$$\alpha(g) = \beta(h) \iff \theta_L(gA_0) = hB_0 \iff (g, h) \in L ,$$

the second step by part 1 of [[grp.products.goursat]]. So $L = G \times_{H/B_0} H$, and $\theta_L$ is an isomorphism $G/A_0 \to H/B_0$. If $L \ne G \times H$ then $A_0 \ne G$ (otherwise $\theta_L$ would map the trivial group onto $H/B_0$, forcing $B_0 = H$ and $L = G \times H$ by part 1), so $G/A_0 \cong H/B_0$ is a non-trivial quotient of both. The last sentence of the corollary combines this with part 1 of [[grp.products.fibre-product]]. $\blacksquare$

*Uses.* [[grp.products.goursat]], [[grp.products.fibre-product]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.normal-subgroup-meeting-factors-trivially.proof-commutator-falls-on-an-axis of=grp.products.normal-subgroup-meeting-factors-trivially check=attacked -->
**Proof of the proposition on normal subgroups: a commutator falls on an axis.**

*Idea.* Commuting an element $(a, b)$ of $N$ with $(g, e)$ gives an element of $N$ whose second entry is $e$; it lies on the first axis, where $N$ has only the identity.

*Part 1.* Let $(a, b) \in N$ and $g \in G$. The element

$$c = (g, e)(a, b)(g, e)^{-1}(a, b)^{-1} = (g a g^{-1} a^{-1},\ b b^{-1}) = (g a g^{-1} a^{-1}, e)$$

lies in $N$, because $(g, e)(a, b)(g, e)^{-1} \in N$ by normality and $(a, b)^{-1} \in N$. It also lies in $G \times 1$. So $c = (e, e)$, that is $ga = ag$. This holds for every $g \in G$, so $a \in Z(G)$. In the same way, with $(e, h)$ in place of $(g, e)$, $b \in Z(H)$. So $N \subseteq Z(G) \times Z(H)$, and this is $Z(G \times H)$ by [[grp.products.centre-of-product]].

The axis parts of $N$ are trivial by hypothesis, so by [[grp.products.goursat]] $\theta_N$ is an isomorphism $A/1 \to B/1$, that is an isomorphism $\theta : A \to B$ (identifying $a$ with its coset $\lbrace a \rbrace$), and $N = \lbrace (a, \theta(a)) : a \in A \rbrace$. Here $A = p_1(N) \subseteq Z(G)$ and $B \subseteq Z(H)$ by what was just shown.

Conversely, let $\theta : A \to B$ be an isomorphism with $A \le Z(G)$, $B \le Z(H)$. Its graph $N$ is a subgroup (part 2 of [[grp.products.goursat]] with $A_0 = B_0 = 1$), with trivial axis parts by the same part. It lies in $Z(G) \times Z(H) = Z(G \times H)$, so each of its elements commutes with everything, and $x n x^{-1} = n \in N$ for all $x$: $N$ is normal.

*Part 2.* Let $G$ and $H$ be simple and non-abelian. $Z(G)$ is a normal subgroup of $G$ ([[grp.cosets.centre]]) other than $G$, so $Z(G) = 1$; likewise $Z(H) = 1$. Let $N \trianglelefteq G \times H$ with axis parts $A_0$, $B_0$. For $g \in G$ and $x \in A_0$, $(g, e)(x, e)(g, e)^{-1} = (g x g^{-1}, e) \in N$, so $A_0 \trianglelefteq G$, and $A_0$ is $1$ or $G$; likewise $B_0$ is $1$ or $H$.

- If $A_0 = B_0 = 1$, part 1 gives $N \subseteq Z(G) \times Z(H) = 1$.
- If $A_0 = G$, then for $(a, b) \in N$ also $(a, e) \in N$, so $(e, b) = (a, e)^{-1}(a, b) \in N$ and $b \in B_0$. So $N \subseteq G \times B_0$; and $N$ contains $G \times 1$ and $1 \times B_0$, hence their product $G \times B_0$. So $N = G \times B_0$, which is $G \times 1$ or $G \times H$.
- If $B_0 = H$, in the same way $N$ is $1 \times H$ or $G \times H$.

All four are normal by [[grp.products.factors-in-product]]. $\blacksquare$

*Uses.* [[grp.products.goursat]], [[grp.products.centre-of-product]], [[grp.products.factors-in-product]], [[grp.cosets.centre]], [[grp.homs.simple-group]].
*Packaging.* Direct; part 2 by cases on the axis parts.

A second proof of part 1 can be built on Goursat's lemma: since the axis parts are trivial, $N$ is the graph of $\theta : A \to B$, and conjugating $(a, \theta(a))$ by $(g, e)$ gives $(g a g^{-1}, \theta(a))$, which lies in $N$ only if $\theta(g a g^{-1}) = \theta(a)$, so $g a g^{-1} = a$ by injectivity. That is the same commutator, read through $\theta$; it is one idea in two packagings, not two ideas.

<!-- unit: kind=proof id=grp.products.diagonal-subgroup.proof-shear-to-a-product of=grp.products.diagonal-subgroup check=attacked -->
**Proof A of the theorem on the diagonal: shear the second coordinate.**

*Idea.* Multiplying $(g, h)$ on the left by $(g, g)^{-1} \in \Delta$ moves it to $(e, g^{-1} h)$ on the second axis. So a subgroup containing $\Delta$ is decided by what it contains on that axis.

*Part 1.* Let $L$ be a subgroup containing $\Delta$, and $N = \lbrace h : (e, h) \in L \rbrace$, a subgroup (it corresponds to $L \cap (1 \times G)$). It is normal in $G$: for $g \in G$ and $n \in N$, $(g, g)(e, n)(g, g)^{-1} = (e, g n g^{-1}) \in L$. And $L = L_N$: if $(g, h) \in L$ then $(g, g)^{-1}(g, h) = (e, g^{-1} h) \in L$, so $g^{-1} h \in N$; if $g^{-1} h \in N$ then $(g, h) = (g, g)(e, g^{-1} h) \in L$.

Conversely let $N \trianglelefteq G$. $L_N$ contains $\Delta$, since $g^{-1} g = e \in N$. It is closed under products: if $g^{-1} h \in N$ and $g'^{-1} h' \in N$, then

$$(g g')^{-1} (h h') = g'^{-1} (g^{-1} h) g' \cdot g'^{-1} h' \in N ,$$

since $N$ is normal; and under inverses: $(g^{-1})^{-1} h^{-1} = g h^{-1} = g (g^{-1} h)^{-1} g^{-1} \in N$. And $\lbrace h : (e, h) \in L_N \rbrace = \lbrace h : h \in N \rbrace = N$. So the two maps are inverse to each other. Inclusions: if $N \subseteq N'$ then $L_N \subseteq L_{N'}$ from the definition; if $L_N \subseteq L_{N'}$ then $N = \lbrace h : (e, h) \in L_N \rbrace \subseteq N'$. The equality $L_N = \lbrace (g, h) : gN = hN \rbrace$ is [[grp.cosets.coset]].

*Part 2.* $L_1$ is the set of $(g, h)$ with $g^{-1} h = e$, which is $\Delta$. If $G$ is abelian then so is $G \times G$ and every subgroup is normal. If $\Delta$ is normal, then for $g, h \in G$, $(g, e)(h, h)(g, e)^{-1} = (g h g^{-1}, h) \in \Delta$, so $g h g^{-1} = h$ and $G$ is abelian. (This is also [[x.grp.products.direct-product.09]].)

*Part 3.* $L_G = G \times G$. By part 1, the subgroups $L$ with $\Delta \subsetneq L \subsetneq G \times G$ correspond to the normal subgroups $N$ with $1 \subsetneq N \subsetneq G$. So $\Delta$ is a maximal subgroup exactly when $\Delta \ne G \times G$ (that is, $G \ne 1$) and $G$ has no normal subgroup other than $1$ and $G$; that is the definition of a simple group ([[grp.homs.simple-group]]). $\blacksquare$

*Uses.* [[grp.cosets.normal-subgroup]], [[grp.cosets.coset]], [[grp.homs.simple-group]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.diagonal-subgroup.proof-goursat-data-of-an-overgroup of=grp.products.diagonal-subgroup check=attacked -->
**Proof B of part 1: the Goursat data of a subgroup containing $\Delta$.**

*Idea.* A subgroup containing $\Delta$ projects onto both factors, and the pairs $(g, g)$ force its Goursat isomorphism to be "the identity", which is possible only if the two axis parts are equal.

Let $L \supseteq \Delta$, with Goursat quintuple $(A, A_0, B, B_0, \theta)$ ([[grp.products.goursat]]). Since $(g, g) \in L$ for every $g$, $A = B = G$ and $\theta(gA_0) = gB_0$ for every $g \in G$. As $\theta$ is well defined, $gA_0 = A_0$ implies $gB_0 = \theta(A_0) = B_0$, so $A_0 \subseteq B_0$; as $\theta$ is injective, $B_0 \subseteq A_0$. So $A_0 = B_0 = N$, a normal subgroup of $G$, $\theta$ is the identity of $G/N$, and $L = \lbrace (g, h) : gN = hN \rbrace = L_N$. Conversely, for $N \trianglelefteq G$ the quintuple $(G, N, G, N, \mathrm{id})$ gives the subgroup $L_N$, which contains $\Delta$; distinct $N$ give distinct quintuples and so, by part 3 of Goursat's lemma, distinct subgroups. So $N \mapsto L_N$ is a bijection. The $N$ found from $L$ is its axis part $B_0 = \lbrace h : (e, h) \in L \rbrace$, so the inverse is the map stated in part 1. For the inclusions: if $N \subseteq N'$ then $L_N \subseteq L_{N'}$, since $g^{-1}h \in N$ implies $g^{-1}h \in N'$; and if $L_N \subseteq L_{N'}$ then $N = \lbrace h : (e, h) \in L_N \rbrace \subseteq \lbrace h : (e, h) \in L_{N'} \rbrace = N'$. $\blacksquare$

*Uses.* [[grp.products.goursat]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof A is self-contained and works by a change of coordinates, $(g, h) \mapsto (g, g^{-1} h)$, which is a bijection of $G \times G$ (in general not a homomorphism; it is one when $G$ is abelian) carrying $L_N$ onto $G \times N$. Proof B needs Goursat's lemma but explains the answer: a subgroup containing the diagonal is the graph of the identity of a quotient $G/N$, blown up by $N \times N$. Proof B adapts at once to subgroups containing the graph of an isomorphism $G \to H$; Proof A would need a different shear for each.

<!-- unit: kind=proof id=grp.products.subgroups-of-cp-squared.proof-count-generators of=grp.products.subgroups-of-cp-squared check=attacked -->
**Proof A of the count for $C_p \times C_p$: count the generators.**

*Idea.* Count the pairs (subgroup of order $p$, element generating it) in two ways.

$C_p \times C_p$ has $p^2$ elements, and by Lagrange's theorem its subgroups have order $1$, $p$ or $p^2$; there is one of order $1$ and one of order $p^2$. A subgroup $S$ of order $p$ is cyclic, and each of its $p - 1$ non-identity elements generates it, since the order of such an element is a divisor of $p$ other than $1$. Each non-identity element $x$ of $C_p \times C_p$ has order $p$ (by [[grp.products.order-in-product]] its order divides $p$), so it lies in exactly one subgroup of order $p$, namely $\langle x \rangle$: any subgroup of order $p$ containing $x$ is generated by $x$. Count the pairs $(x, S)$ with $S$ of order $p$ and $x \in S$, $x \ne e$: by elements there are $p^2 - 1$, and by subgroups there are $(p - 1)$ times the number of subgroups of order $p$. So that number is $(p^2 - 1)/(p - 1) = p + 1$, and the total is $p + 3$. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.products.order-in-product]].
*Packaging.* Direct: a count in two ways.

<!-- unit: kind=proof id=grp.products.subgroups-of-cp-squared.proof-graphs-and-one-vertical-line of=grp.products.subgroups-of-cp-squared check=attacked -->
**Proof B of the count: two axes and $p - 1$ graphs.**

*Idea.* By Goursat's lemma a subgroup of order $p$ is either an axis or the graph of an isomorphism $C_p \to C_p$.

Let $L \le C_p \times C_p$ have order $p$, with quintuple $(A, A_0, B, B_0, \theta)$. By part 4 of [[grp.products.goursat]], $|A| \cdot |B_0| = p$, and the subgroups of $C_p$ are $1$ and $C_p$. If $|B_0| = p$ then $B_0 = B = C_p$, $A = 1$, and $L = 1 \times C_p$. If $|B_0| = 1$ then $A = C_p$; the quotient $B/1 \cong A/A_0$ then has order $1$ or $p$. Order $1$ gives $B = 1$, $A_0 = C_p$ and $L = C_p \times 1$. Order $p$ gives $A_0 = 1$, $B = C_p$, and $\theta$ an automorphism of $C_p$; there are $p - 1$ of these ([[grp.homs.aut-of-cyclic]]), and by part 3 of Goursat's lemma each gives its own subgroup, the graph $\lbrace (x, \theta(x)) \rbrace$. That makes $2 + (p - 1) = p + 1$ subgroups of order $p$; with the trivial subgroup and the whole group, $p + 3$. $\blacksquare$

*Uses.* [[grp.products.goursat]], [[grp.homs.aut-of-cyclic]].
*Packaging.* Direct: a classification by cases on the Goursat data.

**Comparing the two proofs.** Proof A counts elements and needs only Lagrange's theorem; it is the count of lines through the origin in a plane over the field with $p$ elements, and it generalises to $(C_p)^n$, where it counts the subgroups of order $p$ as $(p^n - 1)/(p - 1)$. Proof B sorts the subgroups by shape: two axes and $p - 1$ graphs, the "slopes" of the lines. It generalises to any product of two cyclic groups (Exercise 17), where counting generators no longer gives every subgroup at once.

## Examples and false neighbours

<!-- unit: kind=example id=grp.products.eg-subgroups-of-c2-times-c4 check=attacked,script -->
**Example (the eight subgroups of $\mathbb{Z}/2 \times \mathbb{Z}/4$ by their Goursat data).** Write both groups additively. The subgroups of $\mathbb{Z}/2$ are $0$ and $\mathbb{Z}/2$; those of $\mathbb{Z}/4$ are $0$, $2\mathbb{Z}/4 = \lbrace 0, 2 \rbrace$ and $\mathbb{Z}/4$ ([[grp.foundations.subgroups-of-cyclic]]). By Goursat's lemma the subgroups correspond to pairs of sections, one of each factor, with isomorphic quotients, together with an isomorphism between the quotients (a section $(A, A_0)$, written $A/A_0$, is defined in the statement of [[grp.products.goursat]]). The sections of $\mathbb{Z}/2$ have trivial quotient (two sections: $0/0$ and $(\mathbb{Z}/2)/(\mathbb{Z}/2)$) or quotient of order $2$ (one section, $(\mathbb{Z}/2)/0$); those of $\mathbb{Z}/4$ have trivial quotient (three sections), quotient of order $2$ (two sections: $\lbrace 0, 2 \rbrace/0$ and $(\mathbb{Z}/4)/\lbrace 0, 2 \rbrace$) or quotient of order $4$ (one section, which matches nothing in $\mathbb{Z}/2$). Trivial quotients on both sides give the $2 \times 3 = 6$ products. A quotient of order $2$ on both sides pairs $(\mathbb{Z}/2)/0$ with $\lbrace 0, 2 \rbrace / 0$ or with $(\mathbb{Z}/4)/\lbrace 0, 2 \rbrace$, each with the one isomorphism between groups of order $2$. So there are $8$ subgroups:

| Subgroup | Elements | $A$ | $A_0$ | $B$ | $B_0$ | $\theta$ |
|---|---|---|---|---|---|---|
| $0$ | $(0,0)$ | $0$ | $0$ | $0$ | $0$ | trivial |
| $\mathbb{Z}/2 \times 0$ | $(0,0), (1,0)$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $0$ | $0$ | trivial |
| $0 \times 2\mathbb{Z}/4$ | $(0,0), (0,2)$ | $0$ | $0$ | $\lbrace 0,2 \rbrace$ | $\lbrace 0,2 \rbrace$ | trivial |
| $W = \langle (1,2) \rangle$ | $(0,0), (1,2)$ | $\mathbb{Z}/2$ | $0$ | $\lbrace 0,2 \rbrace$ | $0$ | $1 \mapsto 2$ |
| $0 \times \mathbb{Z}/4$ | $(0, j)$ for all $j$ | $0$ | $0$ | $\mathbb{Z}/4$ | $\mathbb{Z}/4$ | trivial |
| $U = \langle (1,1) \rangle$ | $(0,0), (1,1), (0,2), (1,3)$ | $\mathbb{Z}/2$ | $0$ | $\mathbb{Z}/4$ | $\lbrace 0,2 \rbrace$ | $1 \mapsto 1 + \lbrace 0,2 \rbrace$ |
| $\mathbb{Z}/2 \times 2\mathbb{Z}/4$ | $(i, 0), (i, 2)$ for all $i$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $\lbrace 0,2 \rbrace$ | $\lbrace 0,2 \rbrace$ | trivial |
| everything | all $8$ pairs | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $\mathbb{Z}/4$ | $\mathbb{Z}/4$ | trivial |

In each row the order of the subgroup is the order of $A$ times the order of $B_0$, as part 4 says. The orders are $1, 2, 2, 2, 4, 4, 4, 8$. The number of subgroups is $8$, not the product $2 \times 3 = 6$ of the numbers for the factors.

<!-- unit: kind=example id=grp.products.eg-graph-of-a-homomorphism check=attacked -->
**Example (graphs of homomorphisms).** Let $f : G \to H$ be a homomorphism. Its graph $\Gamma_f = \lbrace (g, f(g)) : g \in G \rbrace$ is a subgroup, the image of the homomorphism $g \mapsto (g, f(g))$. Its projections are $G$ and $f(G)$; its first axis part is $\lbrace g : f(g) = e \rbrace = \ker f$; its second axis part is trivial, because $(e, h) \in \Gamma_f$ forces $h = f(e) = e$. So its quintuple is $(G, \ker f, f(G), 1, \theta)$ with $\theta(g \ker f) = f(g)$: the Goursat isomorphism of a graph is the isomorphism $G / \ker f \to f(G)$ of the first isomorphism theorem.

Conversely, a subgroup $L \le G \times H$ is the graph of a homomorphism $G \to H$ exactly when $A = G$ and $B_0 = 1$, that is, when $p_1$ restricted to $L$ is a bijection onto $G$ (its kernel is $1 \times B_0$). Then $L = \Gamma_f$ with $f(g) = \theta_L(gA_0)$, an element of $B/1 = B$. For example, the graph of the sign map $S_3 \to C_2$ has quintuple $(S_3, A_3, C_2, 1, \theta)$, and the graph of reduction $\mathbb{Z}/4 \to \mathbb{Z}/2$ has quintuple $(\mathbb{Z}/4, \lbrace 0, 2 \rbrace, \mathbb{Z}/2, 0, \theta)$.

<!-- unit: kind=example id=grp.products.eg-count-subgroups-of-s3-squared check=attacked,script -->
**Example (the $60$ subgroups of $S_3 \times S_3$).** The subgroups of $S_3$ are $1$, the three subgroups $\langle (1\,2) \rangle$, $\langle (1\,3) \rangle$, $\langle (2\,3) \rangle$ of order $2$, $A_3$ and $S_3$; its normal subgroups are $1$, $A_3$ and $S_3$ ([[grp.zoo.s3]]). The sections $(A, A_0)$ of $S_3$ (defined in [[grp.products.goursat]]) are therefore: $(1, 1)$; $(C, 1)$ and $(C, C)$ for each subgroup $C$ of order $2$; $(A_3, 1)$ and $(A_3, A_3)$; $(S_3, 1)$, $(S_3, A_3)$ and $(S_3, S_3)$. Sorted by the quotient $A/A_0$:

- trivial quotient: $6$ sections (one for each subgroup);
- quotient of order $2$: $4$ sections, the three $(C, 1)$ and $(S_3, A_3)$;
- quotient $C_3$: $1$ section, $(A_3, 1)$;
- quotient $S_3$: $1$ section, $(S_3, 1)$.

By Goursat's lemma a subgroup of $S_3 \times S_3$ is a choice of a section on each side with isomorphic quotients, and an isomorphism. A group of order $2$ has one automorphism, $C_3$ has two ([[grp.homs.aut-of-cyclic]]) and $S_3$ has six ([[grp.homs.aut-of-s3]]). So the count is

$$6 \cdot 6 \cdot 1 + 4 \cdot 4 \cdot 1 + 1 \cdot 1 \cdot 2 + 1 \cdot 1 \cdot 6 = 36 + 16 + 2 + 6 = 60 .$$

The $36$ are the products $A \times B$. The $2$ with quotient $C_3$ are $\lbrace (c, c) : c \in A_3 \rbrace$ and $\lbrace (c, c^{-1}) : c \in A_3 \rbrace$. The $6$ with quotient $S_3$ are the graphs of the six automorphisms of $S_3$, the diagonal among them. Among the $16$ with quotient of order $2$ is the subgroup of the next example.

<!-- unit: kind=example id=grp.products.eg-equal-sign-pairs check=attacked,script -->
**Example (pairs of permutations of equal sign).** Let $\operatorname{sgn} : S_3 \to \lbrace \pm 1 \rbrace$ be the sign ([[grp.permutations.sign]]), a surjective homomorphism with kernel $A_3$. The fibre product of $\operatorname{sgn}$ with itself is

$$E = \lbrace (g, h) \in S_3 \times S_3 : \operatorname{sgn} g = \operatorname{sgn} h \rbrace .$$

By [[grp.products.fibre-product]] it is a subdirect product, of order $36/2 = 18$, containing $A_3 \times A_3$, with axis parts $A_3$ and $A_3$ and quintuple $(S_3, A_3, S_3, A_3, \theta)$, $\theta$ the only isomorphism between two groups of order $2$. It is not $S_3 \times S_3$. It is normal, being the kernel of the homomorphism $(g, h) \mapsto \operatorname{sgn}(g)\operatorname{sgn}(h)$.

<!-- unit: kind=example id=grp.products.eg-congruent-pairs-of-integers check=attacked -->
**Example (congruent pairs of integers).** Write $\mathbb{Z}$ additively and let $n \ge 1$. Reduction modulo $n$ is a surjection $\mathbb{Z} \to \mathbb{Z}/n$, and the fibre product of it with itself is

$$L_n = \lbrace (a, b) \in \mathbb{Z} \times \mathbb{Z} : a \equiv b \pmod n \rbrace .$$

It is a subdirect product of $\mathbb{Z}$ and $\mathbb{Z}$, it contains $n\mathbb{Z} \times n\mathbb{Z}$, its axis parts are $n\mathbb{Z}$ and $n\mathbb{Z}$, and $L_n/(n\mathbb{Z} \times n\mathbb{Z})$ is the graph of the identity of $\mathbb{Z}/n$. Its index in $\mathbb{Z} \times \mathbb{Z}$ is $n$: $(a, b)$ lies in the coset $(0, r) + L_n$ exactly when $b - a \equiv r$, so the $n$ cosets are those of $(0, 0), (0, 1), \dots, (0, n-1)$. Part 4 of Goursat's lemma does not apply to these infinite groups.

The same lemma finds every subdirect product of $\mathbb{Z}$ and $\mathbb{Z}$. Its axis parts are subgroups of $\mathbb{Z}$, so they are $m\mathbb{Z}$ and $m'\mathbb{Z}$ with integers $m, m' \ge 0$ ([[grp.foundations.subgroups-of-z]]), and $\mathbb{Z}/m\mathbb{Z} \cong \mathbb{Z}/m'\mathbb{Z}$. For $m, m' \ge 1$ the two quotients have orders $m$ and $m'$; for $m = 0$ (or $m' = 0$) the quotient is $\mathbb{Z}$, which is infinite; so $m = m'$. For $m = n \ge 1$, $\theta$ is an automorphism of $\mathbb{Z}/n$, which is multiplication by a unit $u$ modulo $n$ ([[grp.homs.aut-of-cyclic]]), and the subgroup is $\lbrace (x, y) : y \equiv ux \pmod n \rbrace$. For $m = 0$, $\theta$ is an automorphism of $\mathbb{Z}$. It sends $1$ to some $k$, and then $x$ to $kx$; it is onto, so $1 = kx$ for some integer $x$, and $k = \pm 1$. So $\theta$ is $x \mapsto x$ or $x \mapsto -x$, and the subgroup is the diagonal or the antidiagonal. ($n = 1$ gives $\mathbb{Z} \times \mathbb{Z}$.)

<!-- unit: kind=example id=grp.products.eg-a5-times-a4-no-subdirect check=attacked,script -->
**Example (a product with no proper subdirect product: $A_5 \times A_4$).** $A_5$ is simple ([[grp.permutations.a5-simple]]), so its quotients have orders $1$ and $60$. The normal subgroups of $A_4$ are $1$, $V_4$ and $A_4$ ([[grp.zoo.a4]]), so its quotients have orders $12$, $3$ and $1$. The two groups have no isomorphic non-trivial quotients, since even the orders do not match, so by [[grp.products.subdirect-is-fibre-product]] the only subdirect product of $A_5$ and $A_4$ is $A_5 \times A_4$. Yet $A_5 \times A_4$ has many subgroups that are not products: $A_4$ is a subgroup of $A_5$ (the even permutations fixing $5$), and the graph of the inclusion of that subgroup, read as the set of pairs $(x, x)$ with $x \in A_4$, has quintuple $(A_4, 1, A_4, 1, \mathrm{id})$. Its projection to $A_5$ is not onto. The Goursat quotient of a subgroup is a common quotient of *subgroups* of the factors, not of the factors themselves; see [[grp.products.false-goursat-quotient-is-a-common-quotient]].

<!-- unit: kind=false-statement id=grp.products.false-subdirect-is-everything check=attacked,script -->
**False: "a subgroup of $G \times H$ that projects onto both factors is all of $G \times H$."**

*Why it is tempting.* Every first coordinate occurs and every second coordinate occurs, so every pair seems to occur.

*Witness.* The diagonal $\lbrace (0, 0), (1, 1) \rbrace$ of $\mathbb{Z}/2 \times \mathbb{Z}/2$ projects onto both factors and has order $2$, not $4$. It is the smallest witness: in a product of order less than $4$ one factor is trivial, and a subgroup of $G \times 1$ that projects onto $G$ is $G \times 1$.

*Where the argument fails.* "Every first coordinate occurs" says $A = G$, not that $A_0 = G$. By Goursat's lemma, a subdirect product is $G \times H$ exactly when its axis parts are the whole factors.

<!-- unit: kind=false-statement id=grp.products.false-subgroup-count-multiplies check=attacked,script -->
**False: "the number of subgroups of $G \times H$ is the number for $G$ times the number for $H$."**

*Why it is tempting.* Distinct pairs $(A, B)$ give distinct products $A \times B$, so the product of the two numbers is a lower bound; and it is exactly right when the orders are coprime, by part 2 of [[grp.products.aut-of-coprime-product]].

*Witness.* $C_2$ has $2$ subgroups but $C_2 \times C_2$ has $5$. $S_3$ has $6$ and $C_2$ has $2$, but $S_3 \times C_2$ has $16$ (Exercise 8).

*Where the argument fails.* The products are the subgroups whose Goursat quotient is trivial. For finite $G$ and $H$ the count is the sum, over pairs of sections $(A, A_0)$ of $G$ and $(B, B_0)$ of $H$ with $A/A_0 \cong B/B_0$, of the number of isomorphisms $A/A_0 \to B/B_0$. The pairs with trivial quotients contribute the product of the two numbers. So the count is never smaller than the product, and it equals the product exactly when no section of $G$ with non-trivial quotient has its quotient isomorphic to the quotient of a section of $H$.

<!-- unit: kind=false-statement id=grp.products.false-normal-subgroups-are-products check=attacked,script -->
**False: "a normal subgroup of $G \times H$ is $M \times N$ with $M \trianglelefteq G$ and $N \trianglelefteq H$."**

*Why it is tempting.* The projections of a normal subgroup are normal, its axis parts are normal in the factors (conjugate by $(g, e)$ and by $(e, h)$), and $G \times 1$ and $1 \times H$ are normal.

*Witness.* The subgroup $E$ of pairs of equal sign in $S_3 \times S_3$, of [[grp.products.eg-equal-sign-pairs]]: it is normal, of order $18$, and both its projections are $S_3$, so it is not a product. A smaller, abelian witness is the diagonal of $C_2 \times C_2$, normal because the group is abelian.

*Where the argument fails.* Normality makes $A$, $A_0$, $B$ and $B_0$ normal in the factors, but it does not make the Goursat quotient trivial. What it does force: for $g \in G$ and $a \in A$, choose $(a, b) \in L$; the commutator of $(g, e)$ with $(a, b)$ is $(g a g^{-1} a^{-1}, e)$, which lies in $L \cap (G \times 1)$, so $g a g^{-1} a^{-1} \in A_0$. So $A/A_0$ lies in the centre of $G/A_0$, and in particular the Goursat quotient of a normal subgroup is abelian. In $E$ it is the group of order $2$.

<!-- unit: kind=false-statement id=grp.products.false-subdirect-of-simple-is-everything check=attacked,script -->
**False: "a subdirect product of two simple groups is the whole product."**

*Why it is tempting.* The axis part $A_0$ of a subdirect product $L$ is normal in its first projection, which is $G$ (part 1 of [[grp.products.goursat]]: conjugate $(x, e)$ by an element $(g, h)$ of $L$; conjugating by $(g, e)$ would not do, since $(g, e)$ need not lie in $L$). So $A_0$ is $1$ or $G$; and if $A_0 = G$ then $L = G \times H$.

*Witness.* The diagonal of $C_2 \times C_2$ ($C_2$ is simple), the smallest witness by the argument in [[grp.products.false-subdirect-is-everything]]. With non-abelian simple factors: the diagonal of $A_5 \times A_5$, of order $60$.

*Where the argument fails.* Each of its steps is right; it forgets the case $A_0 = 1$. Then $G \cong H/B_0$ by [[grp.products.subdirect-is-fibre-product]], and $B_0$ is $1$ or $H$; $B_0 = H$ would make $G$ trivial, so $G \cong H$ and $L$ is the graph of an isomorphism. So the statement is true when $G$ and $H$ are simple and not isomorphic, and for $G \cong H$ simple the subdirect products are $G \times H$ and the graphs of the isomorphisms $G \to H$.

<!-- unit: kind=false-statement id=grp.products.false-goursat-quotient-is-a-common-quotient check=attacked,script -->
**False: "the Goursat quotient of a subgroup of $G \times H$ is isomorphic to a quotient of $G$ and to a quotient of $H$."**

*Why it is tempting.* For subdirect products it is true ([[grp.products.subdirect-is-fibre-product]]), and the fibre product makes the common quotient visible.

*Witness.* In $S_3 \times C_3$, with $C_3 = \mathbb{Z}/3$ written additively, the subgroup $\langle ((1\,2\,3), 1) \rangle = \lbrace (e, 0), ((1\,2\,3), 1), ((1\,3\,2), 2) \rbrace$ has quintuple $(A_3, 1, C_3, 0, \theta)$, so its Goursat quotient is $C_3$. The quotients of $S_3$ have orders $1$, $2$ and $6$, so none is $C_3$.

*Where the argument fails.* The hypothesis that $L$ projects onto both factors has been dropped. In general $A/A_0$ is a quotient of the subgroup $A$, and a subgroup's quotients need not be quotients of the group.

## Exercises

<!-- unit: kind=exercise id=x.grp.products.goursat.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Write $C_3$ additively as $\mathbb{Z}/3$. List every subgroup of $\mathbb{Z}/3 \times \mathbb{Z}/3$, and for each give its projections $A$, $B$, its axis parts $A_0$, $B_0$, and the map $A/A_0 \to B/B_0$ it defines.

<details>
<summary>Solution</summary>

**Answer.** Six subgroups:

| Subgroup | $A$ | $A_0$ | $B$ | $B_0$ | map |
|---|---|---|---|---|---|
| $\lbrace (0,0) \rbrace$ | $0$ | $0$ | $0$ | $0$ | trivial |
| $\mathbb{Z}/3 \times 0$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | $0$ | $0$ | trivial |
| $0 \times \mathbb{Z}/3$ | $0$ | $0$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | trivial |
| $\lbrace (0,0), (1,1), (2,2) \rbrace$ | $\mathbb{Z}/3$ | $0$ | $\mathbb{Z}/3$ | $0$ | $x \mapsto x$ |
| $\lbrace (0,0), (1,2), (2,1) \rbrace$ | $\mathbb{Z}/3$ | $0$ | $\mathbb{Z}/3$ | $0$ | $x \mapsto -x$ |
| $\mathbb{Z}/3 \times \mathbb{Z}/3$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | $\mathbb{Z}/3$ | trivial |

The subgroups of $\mathbb{Z}/3$ are $0$ and $\mathbb{Z}/3$ ([[grp.foundations.subgroups-of-cyclic]]), so its sections are $0/0$, $(\mathbb{Z}/3)/0$ and $(\mathbb{Z}/3)/(\mathbb{Z}/3)$, with quotients of orders $1$, $3$, $1$. By [[grp.products.goursat]], a subgroup is a pair of sections with isomorphic quotients and an isomorphism. Trivial quotients on both sides give the four products $A \times B$. The quotient of order $3$ occurs once on each side, and $\mathbb{Z}/3$ has two automorphisms, $x \mapsto x$ and $x \mapsto 2x = -x$ ([[grp.homs.aut-of-cyclic]]); their graphs are the fourth and fifth rows. This agrees with [[grp.products.subgroups-of-cp-squared]] for $p = 3$: $4$ subgroups of order $3$, $6$ in all.

**Techniques.** [[tech.project-onto-a-factor]].

**Where else.** [[grp.products.eg-subgroups-of-c2-times-c4]]; [[grp.products.subgroups-of-cp-squared.proof-graphs-and-one-vertical-line]]; Exercise 16.

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** In $G = S_3 \times C_2$, where $C_2 = \langle a \rangle$, list the elements of the subgroup $M$ generated by $((1\,2\,3), e)$ and $(e, a)$. Is $M$ cyclic? Is it a product $A \times B$ of a subgroup of $S_3$ and a subgroup of $C_2$?

<details>
<summary>Solution</summary>

**Answer.** $M = \lbrace (e, e), ((1\,2\,3), e), ((1\,3\,2), e), (e, a), ((1\,2\,3), a), ((1\,3\,2), a) \rbrace = A_3 \times C_2$. It is cyclic, generated by $((1\,2\,3), a)$, and it is the product $A_3 \times C_2$.

The two generators $x = ((1\,2\,3), e)$ and $y = (e, a)$ commute, because their non-trivial entries sit in different coordinates. So every product of them and their inverses can be rearranged as $x^i y^j$, and $M = \lbrace x^i y^j : i = 0, 1, 2,\ j = 0, 1 \rbrace$, since $x^3 = y^2 = (e, e)$. These six elements are the ones listed, all distinct, and they are exactly the pairs $(c, z)$ with $c \in A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ and $z \in C_2$. By [[grp.products.order-in-product]] the order of $((1\,2\,3), a)$ is the least common multiple of $3$ and $2$, which is $6 = |M|$, so $M$ is cyclic. In the notation of Goursat's lemma $A = A_0 = A_3$ and $B = B_0 = C_2$.

**Techniques.** None from the registry. The subgroup generated by two commuting elements is listed directly, and the order of a pair is read off from the orders of its entries.

**Where else.** [[grp.products.crt]], for products of cyclic groups of coprime orders; Exercise 3, which looks at the other subgroups of order $6$ of the same group.

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.03 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 3.** Let $G = S_3 \times C_2$ with $C_2 = \langle a \rangle$, let $H = S_3 \times \lbrace e \rbrace$, and let $K$ be the subgroup generated by $((1\,2), a)$ and $((1\,2\,3), e)$.

(a) List the elements of $K$ and show $|K| = 6$.
(b) Show that $G = HK$.
(c) Show that $H$ and $K$ both have trivial centre.
(d) Find $Z(G)$.
(e) The centre of a direct product of two groups with trivial centre is trivial. Explain why (b), (c) and (d) do not contradict this.
(f) Does $G$ have a subgroup of order $6$ with trivial centre other than $H$ and $K$?

<details>
<summary>Solution</summary>

(a) Let $s : S_3 \to C_2$ send even permutations to $e$ and odd ones to $a$. It is a homomorphism, the sign written multiplicatively ([[grp.permutations.sign]]), so its graph $\Gamma = \lbrace (\sigma, s(\sigma)) : \sigma \in S_3 \rbrace$ is a subgroup of order $6$. Both generators lie in $\Gamma$, since $(1\,2)$ is odd and $(1\,2\,3)$ is even, so $K \le \Gamma$. And $K$ contains elements of orders $3$ and $2$, so $6$ divides $|K|$ by Lagrange's theorem. Hence $K = \Gamma$:

$$K = \lbrace (e, e),\ ((1\,2\,3), e),\ ((1\,3\,2), e),\ ((1\,2), a),\ ((1\,3), a),\ ((2\,3), a) \rbrace .$$

(b) $H \cap K$ is the set of $(\sigma, e)$ with $\sigma$ even, which is $A_3 \times \lbrace e \rbrace$, of order $3$. By the product formula ([[grp.cosets.product-formula]]), $|HK| = |H|\,|K| / |H \cap K| = 36/3 = 12 = |G|$. So the subset $HK$ of $G$ is all of $G$.

(c) $p_1$ restricted to $H$ and to $K$ is a bijective homomorphism onto $S_3$, so $H \cong S_3 \cong K$. An isomorphism carries the centre onto the centre, and $Z(S_3) = 1$ ([[grp.zoo.s3]]).

(d) By [[grp.products.centre-of-product]], $Z(G) = Z(S_3) \times Z(C_2) = 1 \times C_2 = \lbrace (e, e), (e, a) \rbrace$, which is not trivial.

(e) The fact applies to $G$ only if $G$ is the internal direct product of $H$ and $K$, which needs $H \cap K = 1$ as well as $G = HK$ and both normal ([[grp.products.internal-direct-product]]). Here $H$ and $K$ are normal (each has index $2$) and $G = HK$, but $H \cap K = A_3 \times \lbrace e \rbrace$. So $G$ is a product of two centreless subgroups in the sense of sets, $G = HK$, without being their direct product, and the centre of $G$ is not trivial.

(f) No. In Goursat's terms, $H$ is the product $S_3 \times 1$ and $K$ is the graph of the sign map, with quintuple $(S_3, A_3, C_2, 1, \theta)$. A subgroup $L$ of order $6$ has $|A| \cdot |B_0| = 6$ by part 4 of [[grp.products.goursat]], with $A \le S_3$ and $B_0 \le C_2$. If $B_0 = C_2$ then $|A| = 3$, $A = A_3$, the quotient $A/A_0 \cong B/B_0$ is trivial, and $L = A_3 \times C_2$, the abelian group of Exercise 2. If $B_0 = 1$ then $A = S_3$, and $S_3/A_0 \cong B$ has order at most $2$: either $A_0 = S_3$, $B = 1$ and $L = H$, or $A_0 = A_3$, $B = C_2$ and $L = K$. So there are three subgroups of order $6$, and $H$ and $K$ are the two with trivial centre.

**Techniques.** [[tech.compare-sizes-to-force-equality]]: in (a) $K \le \Gamma$ and $|K| \ge 6 = |\Gamma|$, and in (b) $HK \subseteq G$ with $|HK| = |G|$. [[tech.project-onto-a-factor]]: in (f), the subgroups of order $6$ are sorted by their projections and axis parts.

**Where else.** [[grp.products.false-normal-and-product-suffice]], where two normal subgroups with $HK = G$ also fail to give a direct product; [[grp.products.coprime-normal-subgroups]]; [[grp.products.eg-s3-times-c2-is-d6]], which identifies $G$ with the symmetry group of a hexagon.

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.04 form=example-hunt marking=rule level=1 check=attacked,script -->
**Exercise 4.** (a) Find a group $G = H \times K$ (a direct product, with $H$ and $K$ its two factors as subgroups) and a subgroup $S \ne 1$ with $S \cap H = S \cap K = 1$. In particular $S \ne (S \cap H)(S \cap K)$.
(b) Can $H$ and $K$ be chosen to be $p$-groups for one prime $p$? Give the smallest example you can and say why nothing smaller works.

<details>
<summary>Solution</summary>

**Answer.** (a) and (b): $G = C_p \times C_p$ for any prime $p$, $H = C_p \times 1$, $K = 1 \times C_p$, $S = \lbrace (x, x) : x \in C_p \rbrace$. The smallest is $p = 2$, with $|G| = 4$.

Write $C_p = \mathbb{Z}/p$ additively. $S$ is a subgroup of order $p$ (it is the image of $x \mapsto (x, x)$). An element $(x, x)$ of $S$ lies in $H$ only if $x = 0$, and in $K$ only if $x = 0$, so $S \cap H = S \cap K = 1$, and $(S \cap H)(S \cap K) = 1 \ne S$. Both factors have order $p$, so they are $p$-groups for the same prime.

Nothing smaller works: if $|G| < 4$ then $|H| \cdot |K| < 4$, so one factor, say $K$, is trivial, and then $S \cap H = S \cap G = S$. In Goursat's terms, $S$ has projections $C_p$ and $C_p$ and trivial axis parts; it is the graph of the identity of $C_p$.

**Techniques.** None from the registry. The witness is the diagonal, and its two intersections are read off from the definition.

**Where else.** [[grp.products.false-subgroups-are-products]]; [[grp.products.false-pairwise-trivial-suffices]]; Exercise 5, where the two primes differ and no such $S$ exists.

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** Let $p \ne q$ be primes, let $G_1$ be a group in which every element has order a power of $p$, and $G_2$ a group in which every element has order a power of $q$. Show that every subgroup $L$ of $G = G_1 \times G_2$ satisfies

$$L = \big(L \cap (G_1 \times 1)\big) \big(L \cap (1 \times G_2)\big),$$

so that $L = A \times B$ for a subgroup $A$ of $G_1$ and a subgroup $B$ of $G_2$.

<details>
<summary>Solution</summary>

Let $(x, y) \in L$. The order of $x$ is $p^i$ and the order of $y$ is $q^j$ for some $i, j \ge 0$, and these are coprime, so there are integers $u, v$ with $u p^i + v q^j = 1$. Then

$$(x, y)^{v q^j} = \big(x^{v q^j},\ (y^{q^j})^v\big) = \big(x^{1 - u p^i},\ e\big) = \big(x \cdot (x^{p^i})^{-u},\ e\big) = (x, e) ,$$

and this is a power of an element of $L$, so $(x, e) \in L$. In the same way $(x, y)^{u p^i} = (e, y) \in L$. So $(x, y) = (x, e)(e, y)$ is a product of an element of $L \cap (G_1 \times 1)$ and an element of $L \cap (1 \times G_2)$. This shows $L \subseteq \big(L \cap (G_1 \times 1)\big)\big(L \cap (1 \times G_2)\big)$; the other inclusion holds because $L$ is closed under products. With $A$, $B$ the projections and $A_0$, $B_0$ the axis parts of $L$, the right-hand side is $(A_0 \times 1)(1 \times B_0) = A_0 \times B_0$. So $L = A_0 \times B_0$; its first projection is then $A = A_0$ and its second is $B = B_0$, and $L = A \times B$.

There is a second route, through [[grp.products.goursat]]. The quotient $A/A_0$ is isomorphic to $B/B_0$. Every element of $A/A_0$ is a coset $aA_0$ with $a \in G_1$, and its order divides the order of $a$, a power of $p$; in the same way every element of $B/B_0$ has order a power of $q$. An isomorphism preserves the order of each element, so every element of $A/A_0$ has order both a power of $p$ and a power of $q$, that is order $1$. So $A_0 = A$, the isomorphic quotient $B/B_0$ is trivial too, and $L = A \times B$ by part 1 of the lemma. Neither route needs $G_1$ or $G_2$ to be finite, so both cover, for example, a product of a Prüfer $p$-group and a Prüfer $q$-group. Part 2 of [[grp.products.aut-of-coprime-product]] is the neighbouring statement for finite groups of coprime orders; the hypothesis here is on the orders of elements, not of the groups.

**Techniques.** [[tech.bezout-on-exponents]]: the element $(x, y)$ is split into its two coordinate parts by raising it to $v q^j$ and $u p^i$. [[tech.project-onto-a-factor]]: the second route.

**Where else.** [[grp.products.crt.proof-bezout-idempotents]]; [[grp.products.cyclic-coprime-splitting]]; [[grp.abelian.primary-decomposition]], where the same splitting, done in an abelian group, gives the $p$-primary parts.

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** Let $L \le G \times H$. True or false? Give a proof or a witness for each.

(a) $L = p_1(L) \times p_2(L)$.
(b) $L = p_1(L) \times p_2(L)$ if and only if $L$ contains $p_1(L) \times 1$.
(c) If $G$ and $H$ are finite of coprime orders, then $L = p_1(L) \times p_2(L)$.
(d) If $L$ is normal in $G \times H$, then $L = p_1(L) \times p_2(L)$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True. (d) False.

(a) Let $G = H \ne 1$ and let $L$ be the diagonal $\Delta = \lbrace (g, g) \rbrace$. Both projections are $G$, but for $g \ne e$ the pair $(g, e)$ is in $G \times G$ and not in $\Delta$. The smallest case is $G = C_2$.

(b) If $L = A \times B$ then $(a, e) \in L$ for all $a \in A$, so $L \supseteq A \times 1$. Conversely, if $A \times 1 \subseteq L$ then the first axis part is $A_0 = A$, so $A/A_0$ is trivial; by [[grp.products.goursat]] $B/B_0 \cong A/A_0$ is trivial too, so $B_0 = B$, and $L$ is the set of all $(a, b) \in A \times B$ (every pair satisfies the trivial condition), that is $L = A \times B$. The same holds with $1 \times B$ in place of $A \times 1$: $L$ is a product exactly when its Goursat quotient is trivial.

(c) By Lagrange's theorem $|A/A_0| = |A|/|A_0|$ divides $|A|$, which divides $|G|$; likewise $|B/B_0|$ divides $|H|$. The two quotients are isomorphic, so their common order divides $\gcd(|G|, |H|) = 1$. So $A_0 = A$, and (b) gives $L = A \times B$.

(d) The diagonal $\lbrace (0, 0), (1, 1) \rbrace$ of $\mathbb{Z}/2 \times \mathbb{Z}/2$ is normal, because the group is abelian, and it is not a product by (a). A non-abelian witness: the subgroup of pairs of equal sign in $S_3 \times S_3$ ([[grp.products.eg-equal-sign-pairs]]).

**Techniques.** [[tech.project-onto-a-factor]].

**Where else.** [[grp.products.aut-of-coprime-product]], part 2, which (c) reproves; [[grp.products.false-normal-subgroups-are-products]]; Exercise 5.

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.07 form=compute marking=rule level=2 check=attacked -->
**Exercise 7.** Let $\Delta = \lbrace (g, g) : g \in G \rbrace \subseteq G \times G$.

(a) Show that $\Delta$ is a subgroup.
(b) Describe the left coset $(x, y)\Delta$ and the right coset $\Delta(x, y)$ as sets of pairs $(u, v)$ satisfying one equation. How many left cosets are there when $G$ is finite?
(c) For $G = S_3$, find a left coset of $\Delta$ that is not a right coset.

<details>
<summary>Solution</summary>

**Answer.** (b) $(x, y)\Delta = \lbrace (u, v) : u v^{-1} = x y^{-1} \rbrace$ and $\Delta(x, y) = \lbrace (u, v) : u^{-1} v = x^{-1} y \rbrace$. There are $|G|$ left cosets. (c) The left coset $(e, (1\,2\,3))\Delta$.

(a) $(e, e) \in \Delta$; $(g, g)(h, h) = (gh, gh)$; $(g, g)^{-1} = (g^{-1}, g^{-1})$.

(b) $(u, v) \in (x, y)\Delta$ exactly when $(x, y)^{-1}(u, v) = (x^{-1} u, y^{-1} v)$ lies in $\Delta$, that is $x^{-1} u = y^{-1} v$. Multiplying this equation on the left by $x$ and on the right by $v^{-1}$ turns it into $u v^{-1} = x y^{-1}$, and multiplying that on the left by $x^{-1}$ and on the right by $v$ turns it back. So the left cosets are the level sets of $(u, v) \mapsto u v^{-1}$. In the same way $(u, v) \in \Delta(x, y)$ exactly when $(u, v)(x, y)^{-1} = (u x^{-1}, v y^{-1}) \in \Delta$, that is $u x^{-1} = v y^{-1}$, which is equivalent to $u^{-1} v = x^{-1} y$. The map $(u, v) \mapsto u v^{-1}$ takes every value $c \in G$ (at $(c, e)$), so the left cosets are in bijection with $G$, and there are $|G|$ of them; a set of representatives is $\lbrace (c, e) : c \in G \rbrace$.

(c) Let $c = (1\,2\,3)$. The left coset $(e, c)\Delta = \lbrace (g, cg) : g \in G \rbrace$ contains $((1\,2), (1\,2\,3)(1\,2)) = ((1\,2), (1\,3))$, composing right to left. The right coset containing $((1\,2), (1\,3))$ is the set of $(u, v)$ with $u^{-1} v = (1\,2)(1\,3) = (1\,3\,2)$; it contains $(e, (1\,3\,2))$. The left coset contains no pair with first entry $e$ other than $(e, (1\,2\,3))$. So the left coset and that right coset share an element without being equal, and since right cosets partition $G \times G$, the left coset is no right coset.

The left and right cosets of $\Delta$ all agree exactly when $\Delta$ is normal, that is when $G$ is abelian ([[grp.products.diagonal-subgroup]], part 2).

**Techniques.** [[tech.turn-coset-equality-into-membership]]: membership of $(u, v)$ in $(x, y)\Delta$ becomes membership of $(x, y)^{-1}(u, v)$ in $\Delta$.

**Where else.** [[grp.cosets.coset]]; [[grp.products.factors-in-product.proof-cosets-are-rows]], where the cosets of a factor are rows of the grid; here the cosets of the diagonal are the "diagonal lines" $u v^{-1} = c$.

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** How many subgroups does $S_3 \times C_2$ have? How many does $S_3 \times C_3$ have? In each case, how many of them are not of the form $A \times B$?

<details>
<summary>Solution</summary>

**Answer.** $S_3 \times C_2$ has $16$ subgroups, of which $4$ are not products. $S_3 \times C_3$ has $14$, of which $2$ are not products.

By [[grp.products.goursat]], choose a section of each factor with isomorphic quotients, then an isomorphism. The sections of $S_3$, sorted by quotient, are: $6$ with trivial quotient, $4$ with quotient of order $2$, $1$ with quotient $C_3$, $1$ with quotient $S_3$ ([[grp.products.eg-count-subgroups-of-s3-squared]]). The sections of $C_2$ are $1/1$ and $C_2/C_2$ (trivial quotient) and $C_2/1$; those of $C_3$ are $1/1$ and $C_3/C_3$ (trivial) and $C_3/1$.

$S_3 \times C_2$: trivial quotients give $6 \times 2 = 12$ products. Quotient of order $2$: $4$ sections of $S_3$, $1$ of $C_2$, $1$ isomorphism each: $4$ subgroups, namely the three subgroups $\langle (t, a) \rangle$ for a transposition $t$, and the graph of the sign map ([[x.grp.products.goursat.03]]). Total $16$.

$S_3 \times C_3$: trivial quotients give $6 \times 2 = 12$ products. Quotient $C_3$: one section on each side and $2$ isomorphisms $A_3 \to C_3$ (as many as the automorphisms of $C_3$, [[grp.homs.aut-of-cyclic]]), giving $2$ subgroups of order $3$, $\langle ((1\,2\,3), c) \rangle$ and $\langle ((1\,2\,3), c^2) \rangle$ for a generator $c$ of $C_3$. Quotients of orders $2$ and $6$ do not occur in $C_3$. Total $14$.

Since $S_3 \times C_2$ is isomorphic to the symmetry group $D_6$ of a regular hexagon ([[grp.products.eg-s3-times-c2-is-d6]]), $D_6$ has $16$ subgroups.

**Techniques.** [[tech.count-by-successive-choices]]: a section of the first factor, then a matching section of the second, then an isomorphism.

**Where else.** [[grp.products.eg-count-subgroups-of-s3-squared]]; Exercises 15 and 17.

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** The following count of the subgroups of $\mathbb{Z}/3 \times \mathbb{Z}/3$ has exactly one wrong step. Which, and why? What is the right count?

1. By Goursat's lemma the subgroups correspond to the Goursat quintuples.
2. The sections of $\mathbb{Z}/3$ are $0/0$, $(\mathbb{Z}/3)/0$ and $(\mathbb{Z}/3)/(\mathbb{Z}/3)$, with quotients of orders $1$, $3$ and $1$.
3. Pairs of sections with trivial quotients: $2 \times 2 = 4$, giving the four products $A \times B$.
4. Pairs of sections with quotients of order $3$: only $\big((\mathbb{Z}/3)/0,\ (\mathbb{Z}/3)/0\big)$.
5. Each pair of sections with isomorphic quotients gives one subgroup.
6. So there are $4 + 1 = 5$ subgroups.

<details>
<summary>Solution</summary>

**Answer.** Step 5 is wrong. A quintuple includes the isomorphism $\theta$, and a pair of sections with isomorphic quotients $Q$ gives one subgroup for each isomorphism, that is $|\operatorname{Aut}(Q)|$ subgroups. For trivial quotients that is $1$, so step 3 is right; but $\mathbb{Z}/3$ has two automorphisms, $x \mapsto x$ and $x \mapsto -x$ ([[grp.homs.aut-of-cyclic]]), so the pair in step 4 gives two subgroups: $\lbrace (x, x) \rbrace$ and $\lbrace (x, -x) \rbrace$. The right count is $4 + 2 = 6$, as in [[x.grp.products.goursat.01]].

**Techniques.** [[tech.count-by-successive-choices]]: the third choice, of an isomorphism, is the one the faulty count leaves out.

**Where else.** [[grp.products.subgroups-of-cp-squared]], whose Proof B counts the $p - 1$ graphs; [[grp.products.false-subgroup-count-multiplies]].

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.10 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 10.** Let $L \le G \times H$ with projections $A$, $B$ and axis parts $A_0$, $B_0$, and define $\theta : A/A_0 \to B/B_0$ by $\theta(aA_0) = bB_0$ whenever $(a, b) \in L$. Put the lines below in order to prove that $\theta$ is well defined and injective. Two lines do not belong.

(a) Hence $bB_0 = b'B_0$, and $\theta$ is well defined.
(b) Multiplying, $(a, b)(a^{-1} a', e) = (a', b)$ lies in $L$.
(c) So $(a, b)^{-1}(a', b')(e, b^{-1} b')^{-1} = (a^{-1} a', e)$ lies in $L$; thus $a^{-1} a' \in A_0$ and $aA_0 = a'A_0$, so $\theta$ is injective.
(d) Let $a, a' \in A$ with $aA_0 = a'A_0$, and let $b, b'$ be elements with $(a, b) \in L$ and $(a', b') \in L$.
(e) Since $A_0$ is normal in $G$, the element $(a^{-1} a', e)$ commutes with $(a, b)$.
(f) So $(a', b)^{-1}(a', b') = (e, b^{-1} b')$ lies in $L$, that is $b^{-1} b' \in B_0$.
(g) Now let $(a, b), (a', b') \in L$ with $\theta(aA_0) = \theta(a'A_0)$, that is $bB_0 = b'B_0$; then $b^{-1} b' \in B_0$, so $(e, b^{-1} b') \in L$.
(h) Then $a^{-1} a' \in A_0$, so $(a^{-1} a', e) \in L$.
(i) Then $b = b'$, because $L$ is the graph of a function.

<details>
<summary>Solution</summary>

**Answer.** d, h, b, f, a, g, c. Lines e and i do not belong.

Each line uses the one before it: (d) introduces $a, a', b, b'$; (h) turns $aA_0 = a'A_0$ into a membership; (b) multiplies by the element (h) produced; (f) combines (b) with $(a', b') \in L$; (a) turns the membership of (f) back into an equality of cosets. Injectivity needs $\theta$ to be defined, so (g) and (c) come after (a), and (c) uses the element $(e, b^{-1} b')$ that (g) produced. The injectivity is proved directly from equal values, not through the kernel, because the lines do not show that $\theta$ is a homomorphism.

Line (e) is false and not needed. Its inference is wrong: normality of a subgroup never makes its elements commute with anything. Even when $A_0$ is normal in $G$ the line fails: take $G = S_3$, $H = 1$ and $L = G \times 1$, so that $A_0 = S_3$; with $a = (1\,2\,3)$ and $a' = (1\,2\,3)(1\,2)$ the element $(a^{-1} a', e) = ((1\,2), e)$ does not commute with $(a, e) = ((1\,2\,3), e)$. (Besides, $A_0$ is normal in $A$, not in general in $G$.) The proof never commutes the two elements. Line (i) is false: $L$ need not be a graph, since several $b$ can be paired with one $a$ (for example $(0, 0)$ and $(0, 2)$ in the subgroup $U$ of the pair); only their cosets modulo $B_0$ agree.

**Techniques.** [[tech.check-well-definedness]].

**Where else.** [[grp.products.goursat.proof-graph-of-an-isomorphism]]; [[grp.homs.first-isomorphism]], where the map on cosets of a kernel is checked in the same way; [[grp.cosets.quotient-group]].

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.11 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 11.** Here is a proof, with one step missing, that for a normal subgroup $N$ of $G$ the set $L_N = \lbrace (g, h) \in G \times G : g^{-1} h \in N \rbrace$ is a subgroup containing the diagonal.

1. For every $g$, $g^{-1} g = e \in N$, so $(g, g) \in L_N$; in particular $(e, e) \in L_N$.
2. Let $(g, h) \in L_N$. Then $g h^{-1} = g (g^{-1} h)^{-1} g^{-1}$ lies in $N$ because $N$ is normal, so $(g^{-1}, h^{-1}) \in L_N$.
3. Let $(g, h)$ and $(g', h')$ lie in $L_N$. [missing]
4. So $L_N$ is a subgroup of $G \times G$ containing $\Delta$.

Supply step 3, and show by an example that the hypothesis that $N$ is normal cannot be dropped.

<details>
<summary>Solution</summary>

**Step 3.** We need $(gg')^{-1}(hh') \in N$. Write

$$(g g')^{-1} (h h') = g'^{-1} g^{-1} h h' = g'^{-1} (g^{-1} h) g' \cdot g'^{-1} h' .$$

The first factor is a conjugate of $g^{-1} h \in N$, so it lies in $N$ because $N$ is normal; the second factor $g'^{-1} h'$ lies in $N$ by hypothesis. So the product lies in $N$, and $(gg', hh') \in L_N$.

**The hypothesis is needed.** Take $G = S_3$ and $N = \lbrace e, (1\,2) \rbrace$, which is not normal. Then $L_N$ is the set of $(g, h)$ with $h \in \lbrace g, g(1\,2) \rbrace$, which has $12$ elements. It contains $(e, (1\,2))$ and $((1\,3), (1\,3))$, but their product $((1\,3), (1\,2)(1\,3)) = ((1\,3), (1\,3\,2))$ is not in $L_N$, because $(1\,3)^{-1}(1\,3\,2) = (1\,3)(1\,3\,2) = (2\,3) \notin N$. So $L_N$ is not a subgroup.

**Techniques.** None from the registry. One conjugation is inserted to bring the factor $g^{-1}h$ next to its inverse partners.

**Where else.** [[grp.products.diagonal-subgroup.proof-shear-to-a-product]]; [[grp.cosets.normal-subgroup]], whose equivalent descriptions include this closure; [[grp.cosets.quotient-group]], where the same rearrangement shows that multiplication of cosets is well defined.

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.12 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 12.** Find all the normal subgroups of $S_3 \times S_3$, and all the normal subgroups of $A_5 \times A_5$.

<details>
<summary>Solution</summary>

**Answer.** $S_3 \times S_3$ has $10$ normal subgroups: the nine products $M \times N$ with $M, N \in \lbrace 1, A_3, S_3 \rbrace$, and the subgroup $E$ of pairs of equal sign, of order $18$. $A_5 \times A_5$ has $4$: $1$, $A_5 \times 1$, $1 \times A_5$ and $A_5 \times A_5$.

*$S_3 \times S_3$.* Let $L$ be normal, with quintuple $(A, A_0, B, B_0, \theta)$ ([[grp.products.goursat]]). $A = p_1(L)$ is normal in $S_3$, as the image of a normal subgroup under a surjective homomorphism ([[grp.homs.image-of-normal-subgroup]]); and $A_0$ is normal in $S_3$, since $(g, e)(x, e)(g, e)^{-1} = (g x g^{-1}, e) \in L$ for $x \in A_0$. So $A$, $A_0$ and likewise $B$, $B_0$ lie in $\lbrace 1, A_3, S_3 \rbrace$ ([[grp.zoo.s3]]). The possible quotients $A/A_0$ are trivial, $S_3/A_3$ of order $2$, $A_3/1 \cong C_3$ and $S_3/1$.

- Trivial quotient: $L = A \times B$ with $A, B \in \lbrace 1, A_3, S_3 \rbrace$, nine subgroups, all normal as products of normal subgroups.
- Quotient $C_3$ or $S_3$: then $A_0 = B_0 = 1$, so $L$ meets both factors only in the identity, and by part 1 of the proposition on normal subgroups that meet both factors only in the identity (in Statements) $L \le Z(S_3 \times S_3) = 1$, which contradicts $|L| = |A| > 1$. No subgroups.
- Quotient of order $2$: $A = B = S_3$, $A_0 = B_0 = A_3$, and $\theta$ is the only isomorphism between groups of order $2$. This is $E$, which is normal as the kernel of $(g, h) \mapsto \operatorname{sgn}(g)\operatorname{sgn}(h)$ ([[grp.permutations.sign]]).

*$A_5 \times A_5$.* $A_5$ is simple and non-abelian ([[grp.permutations.a5-simple]]), so part 2 of the proposition on normal subgroups that meet both factors only in the identity gives the four subgroups.

**Techniques.** [[tech.project-onto-a-factor]]; [[tech.trap-a-commutator-in-two-normal-subgroups]], through the proposition.

**Where else.** [[grp.products.false-normal-subgroups-are-products]]; [[grp.series.minimal-normal-subgroup]], where the minimal normal subgroups of a product of simple groups are found the same way; [[grp.products.aut-of-power]].

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.13 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 13.** (a) Find a subdirect product of $C_4 \times C_4$ of order $8$, and one of order $4$. Is there one of order $2$?
(b) Find a subdirect product of $Q_8 \times Q_8$ of order $16$.

<details>
<summary>Solution</summary>

**Answer.** (a) Writing $C_4 = \mathbb{Z}/4$: $\lbrace (x, y) : x \equiv y \pmod 2 \rbrace$, of order $8$; the diagonal $\lbrace (x, x) \rbrace$, of order $4$. None of order $2$. (b) $\lbrace (x, y) \in Q_8 \times Q_8 : y = \pm x \rbrace$.

(a) Reduction modulo $2$ is a surjection $\mathbb{Z}/4 \to \mathbb{Z}/2$ with kernel $\lbrace 0, 2 \rbrace$. Its fibre product with itself is the first set; by [[grp.products.fibre-product]] it is subdirect, of order $16/2 = 8$. The diagonal is the fibre product of the identity map with itself (or the graph of the identity), subdirect of order $4$. A subdirect product $L$ has $A = \mathbb{Z}/4$, so $|L| = |A| \cdot |B_0| \ge 4$ by part 4 of [[grp.products.goursat]]; there is none of order $2$.

(b) The centre of $Q_8$ is $Z = \lbrace \pm 1 \rbrace$ and $Q_8/Z$ has order $4$ ([[grp.zoo.q8]]). The fibre product of the quotient map $Q_8 \to Q_8/Z$ with itself is the set of $(x, y)$ with $xZ = yZ$, that is $y = \pm x$. It is subdirect of order $64/4 = 16$.

**Techniques.** [[tech.project-onto-a-factor]]: the bound $|L| \ge 4$ in (a) comes from the projection onto the first factor.

**Where else.** [[grp.products.eg-congruent-pairs-of-integers]]; [[grp.products.eg-equal-sign-pairs]]; [[grp.products.central-product]], which is built from the same kind of identification of central elements.

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** (a) Show that $G$ and $H$ have a subdirect product other than $G \times H$ if and only if $G$ and $H$ have isomorphic non-trivial quotients, that is, $G/M \cong H/N \ne 1$ for some $M \trianglelefteq G$ and $N \trianglelefteq H$.
(b) Decide whether $S_3 \times C_3$, $S_4 \times C_3$ and $A_5 \times A_5$ have a subdirect product other than the whole group.

<details>
<summary>Solution</summary>

(a) If $L \ne G \times H$ is subdirect, [[grp.products.subdirect-is-fibre-product]] gives $G/A_0 \cong H/B_0 \ne 1$. Conversely, let $\varphi : G/M \to H/N$ be an isomorphism with $G/M \ne 1$. Let $\alpha : G \to H/N$ be the quotient map $G \to G/M$ followed by $\varphi$, and $\beta : H \to H/N$ the quotient map; both are surjective. By [[grp.products.fibre-product]] their fibre product $F$ is subdirect, with first axis part $\ker \alpha = M$. Since $M \ne G$, $F \ne G \times H$.

(b) $S_3 \times C_3$: the normal subgroups of $S_3$ are $1$, $A_3$, $S_3$, so its quotients have orders $6$, $2$, $1$; those of $C_3$ have orders $3$, $1$. No non-trivial quotient is shared, so the only subdirect product is $S_3 \times C_3$. $S_4 \times C_3$: the quotients of $S_4$ have orders $24$, $6$, $2$, $1$ (its normal subgroups are $1$, $V_4$, $A_4$, $S_4$, by [[grp.zoo.s4]]), and none has order $3$; again only the whole group. $A_5 \times A_5$: the two factors are isomorphic, so the diagonal is a proper subdirect product (and so is the graph of any automorphism).

**Techniques.** [[tech.project-onto-a-factor]].

**Where else.** [[grp.products.eg-a5-times-a4-no-subdirect]]; [[grp.products.false-subdirect-of-simple-is-everything]]; Exercise 15.

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.15 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 15.** Find the number of subdirect products of $D_4 \times Q_8$ of each order.

<details>
<summary>Solution</summary>

**Answer.** One of order $64$, $9$ of order $32$, $6$ of order $16$, and none of any other order: $16$ in all.

A subdirect product $L$ has quintuple $(D_4, A_0, Q_8, B_0, \theta)$ with $A_0 \trianglelefteq D_4$, $B_0 \trianglelefteq Q_8$ and $\theta : D_4/A_0 \to Q_8/B_0$ an isomorphism, and $|L| = 8\,|B_0|$ by part 4 of [[grp.products.goursat]].

The normal subgroups of $Q_8$ are $1$, its centre $Z = \lbrace \pm 1 \rbrace$, the three subgroups $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ of order $4$, and $Q_8$ ([[grp.zoo.q8]]). Writing $D_4 = \langle r, s \rangle$ with $r$ of order $4$, the normal subgroups of $D_4$ are $1$, its centre $\langle r^2 \rangle$, the three subgroups $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$ of order $4$, and $D_4$ ([[grp.zoo.d4]]); the other four subgroups of order $2$ are not normal. Go through $B_0$:

- $B_0 = Q_8$: the quotient is trivial, so $A_0 = D_4$ and $L = D_4 \times Q_8$. One subgroup, of order $64$.
- $|B_0| = 4$: three choices, each with quotient of order $2$. $A_0$ must have index $2$: three choices. One isomorphism each. Nine subgroups, of order $32$.
- $B_0 = Z$: the quotient $Q_8/Z$ has order $4$ and every element squares into $Z$, so it is $V_4$. $A_0$ must have order $2$ and be normal, so $A_0 = \langle r^2 \rangle$, and $D_4/\langle r^2 \rangle$ is $V_4$ for the same reason. $V_4$ has $6$ automorphisms ([[grp.homs.aut-of-v4]]). Six subgroups, of order $16$.
- $B_0 = 1$: then $D_4/A_0 \cong Q_8$ forces $A_0 = 1$ and $D_4 \cong Q_8$, which is false ($D_4$ has five elements of order $2$, $Q_8$ only one). None.

**Techniques.** [[tech.count-by-successive-choices]]: the axis part in $Q_8$, then a matching axis part in $D_4$, then an isomorphism.

**Where else.** [[x.grp.products.goursat.08]]; [[grp.products.d4-d4-is-q8-q8]], where $D_4$ and $Q_8$ meet again through a common quotient; [[grp.products.central-product]].

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.16 form=compute marking=rule level=3 check=attacked -->
**Exercise 16.** Let $p$ be a prime. For each $k$, find the number of subgroups of order $p^k$ of $C_p \times C_{p^2}$.

<details>
<summary>Solution</summary>

**Answer.** Order $1$: $1$. Order $p$: $p + 1$. Order $p^2$: $p + 1$. Order $p^3$: $1$. In all $2p + 4$.

Write $C_p = \mathbb{Z}/p$ and $C_{p^2} = \mathbb{Z}/p^2$, and let $P = p\mathbb{Z}/p^2$, the subgroup of order $p$ of $\mathbb{Z}/p^2$ ([[grp.foundations.subgroups-of-cyclic]]). The sections of $\mathbb{Z}/p$ are $0/0$ and $(\mathbb{Z}/p)/(\mathbb{Z}/p)$ (trivial quotient) and $(\mathbb{Z}/p)/0$ (quotient $C_p$). The sections of $\mathbb{Z}/p^2$ are $0/0$, $P/P$, $(\mathbb{Z}/p^2)/(\mathbb{Z}/p^2)$ (trivial quotient), $P/0$ and $(\mathbb{Z}/p^2)/P$ (quotient $C_p$), and $(\mathbb{Z}/p^2)/0$ (quotient $C_{p^2}$, which never matches). The order of the subgroup is $|A| \cdot |B_0|$ ([[grp.products.goursat]], part 4).

- Trivial quotients: the six products $A \times B$, of orders $1, p, p^2$ (for $A = 0$) and $p, p^2, p^3$ (for $A = \mathbb{Z}/p$).
- Quotient $C_p$, with $(A, A_0) = (\mathbb{Z}/p, 0)$: with $(B, B_0) = (P, 0)$ the order is $p \cdot 1 = p$; with $(B, B_0) = (\mathbb{Z}/p^2, P)$ it is $p \cdot p = p^2$. Each pair has $p - 1$ isomorphisms ([[grp.homs.aut-of-cyclic]]).

So order $p$ has $2 + (p - 1) = p + 1$ subgroups, order $p^2$ has $2 + (p - 1) = p + 1$, and orders $1$ and $p^3$ have one each.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** [[grp.products.subgroups-of-cp-squared]]; Exercise 17, of which this is the case $m = p$, $n = p^2$; [[grp.abelian.finite-structure]].

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.17 form=prove marking=judged level=3 check=attacked -->
**Exercise 17.** Let $m, n \ge 1$. Show that the number of subgroups of $C_m \times C_n$ is

$$\sum_{a \mid m} \ \sum_{b \mid n} \gcd(a, b) .$$

<details>
<summary>Solution</summary>

By [[grp.products.goursat]] a subgroup is a Goursat quintuple $(A, A_0, B, B_0, \theta)$. A cyclic group of order $m$ has exactly one subgroup of each order $a$ dividing $m$, and it is cyclic ([[grp.foundations.subgroups-of-cyclic]]). So choose $a \mid m$ and $b \mid n$; this fixes $A$ (cyclic of order $a$) and $B$ (cyclic of order $b$). The quotients $A/A_0$ and $B/B_0$ are cyclic, as quotients of cyclic groups, and they must have the same order $d$, which divides both $a$ and $b$, that is $d \mid \gcd(a, b)$. For each such $d$, $A_0$ must be the one subgroup of $A$ of order $a/d$ and $B_0$ the one subgroup of $B$ of order $b/d$, and both quotients are cyclic of order $d$. The isomorphisms between two cyclic groups of order $d$ are as many as the automorphisms of $C_d$, namely $\varphi(d)$ ([[grp.homs.aut-of-cyclic]]). So the number of subgroups is

$$\sum_{a \mid m} \ \sum_{b \mid n} \ \sum_{d \mid \gcd(a, b)} \varphi(d) = \sum_{a \mid m} \ \sum_{b \mid n} \gcd(a, b) ,$$

by the identity $\sum_{d \mid g} \varphi(d) = g$ ([[grp.foundations.totient-sum]]). $\blacksquare$

For $m = n = p$ the sum is $1 + 1 + 1 + p = p + 3$, as in [[grp.products.subgroups-of-cp-squared]]; for $C_2 \times C_4$ it is $1 + 1 + 1 + 1 + 2 + 2 = 8$; for $C_4 \times C_4$ it is $15$.

**Techniques.** [[tech.count-by-successive-choices]]: the orders $a$ and $b$, then the order $d$ of the quotient, then an isomorphism.

**Where else.** [[grp.foundations.totient-sum]]; [[grp.products.crt-general-gcd]], where the same divisors of $m$ and $n$ are compared; Exercise 16.

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.18 form=explore marking=judged level=3 check=attacked -->
**Exercise 18.** When are two subgroups of $G \times H$ conjugate?

(a) Let $L$ have quintuple $(A, A_0, B, B_0, \theta)$ and let $(x, y) \in G \times H$. Find the quintuple of $(x, y) L (x, y)^{-1}$.
(b) In $S_3 \times S_3$, which of the six graphs of automorphisms of $S_3$ are conjugate to the diagonal? Are the two subgroups $\lbrace (c, c) : c \in A_3 \rbrace$ and $\lbrace (c, c^{-1}) : c \in A_3 \rbrace$ conjugate?
(c) Into how many conjugacy classes do the $60$ subgroups of $S_3 \times S_3$ fall? Which classes consist of subdirect products?

<details>
<summary>Solution</summary>

(a) Conjugation by $(x, y)$ is an automorphism of $G \times H$ acting by $c_x(g) = x g x^{-1}$ on the first coordinate and $c_y$ on the second. It carries everything defined from $L$ and the group operation to the same thing for the conjugate. So the conjugate has projections $c_x(A)$, $c_y(B)$, axis parts $c_x(A_0)$, $c_y(B_0)$, and map

$$\theta' = \kappa_y \circ \theta \circ \kappa_x^{-1}, \qquad \kappa_x(aA_0) = c_x(a)\, c_x(A_0), \quad \kappa_y(bB_0) = c_y(b)\, c_y(B_0) ,$$

because $(a, b) \in L$ with $\theta(aA_0) = bB_0$ goes to $(c_x(a), c_y(b))$ in the conjugate. So two subgroups are conjugate exactly when there are $x, y$ that carry the sections of one onto those of the other and turn one isomorphism into the other in this way.

(b) All six. The graphs of automorphisms have quintuples $(S_3, 1, S_3, 1, \alpha)$ with $\alpha \in \operatorname{Aut}(S_3)$, and every automorphism of $S_3$ is $c_z$ for some $z$ ([[grp.homs.aut-of-s3]]). Conjugating the diagonal (with $\theta = \mathrm{id}$) by $(e, z)$ gives $\kappa_z \circ \mathrm{id} = c_z$: the graph of $c_z$. Yes for the second question: conjugation by a transposition $t$ inverts $A_3$, so conjugating $\lbrace (c, c) \rbrace$ by $(t, e)$ gives $\lbrace (t c t^{-1}, c) \rbrace = \lbrace (c^{-1}, c) \rbrace$, the same set as $\lbrace (c, c^{-1}) \rbrace$, although their Goursat maps, the identity and the inversion of $A_3$, differ.

(c) $22$ classes. One line of development: conjugation moves sections of each factor independently, and the classes of sections of $S_3$ are eight: $(1, 1)$, $(C, 1)$, $(C, C)$, $(A_3, 1)$, $(A_3, A_3)$, $(S_3, 1)$, $(S_3, A_3)$, $(S_3, S_3)$, with $C$ a subgroup of order $2$ (the three are conjugate). Then:

- trivial quotient: products $A \times B$, one class for each pair of classes of subgroups, $4 \times 4 = 16$;
- quotient of order $2$: one class for each pair of the classes $(C, 1)$, $(S_3, A_3)$, so $4$ (with $9$, $3$, $3$ and $1$ members);
- quotient $C_3$: the two subgroups in (b) form $1$ class;
- quotient $S_3$: by (b), the six graphs form $1$ class.

That is $16 + 4 + 1 + 1 = 22$. The subdirect products form three classes: $S_3 \times S_3$, the subgroup $E$ of equal-sign pairs, and the six graphs of automorphisms. A reader might go on to ask how many conjugates the diagonal of $G \times G$ has in general. Its conjugate by $(x, y)$ is $\lbrace (x g x^{-1}, y g y^{-1}) : g \in G \rbrace$, which lies in $\Delta$ exactly when $x g x^{-1} = y g y^{-1}$ for every $g$, that is when $y^{-1} x$, or equivalently its inverse $x^{-1} y$, lies in $Z(G)$; and then $x y^{-1} = y (y^{-1} x) y^{-1}$ is central too, so the conjugate by $(x, y)^{-1}$ also lies in $\Delta$ and the conjugate equals $\Delta$. So the normaliser $N_{G \times G}(\Delta)$ is the set of $(x, y)$ with $x^{-1} y \in Z(G)$, which for centreless $G$ is $\Delta$ itself. The number of conjugates of a subgroup is the index of its normaliser ([[grp.actions.conjugation-on-subgroups]]), so for finite centreless $G$ the diagonal has $[G \times G : \Delta] = |G|$ conjugates.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]]: conjugation by $(x, y)$ is an automorphism, so it carries the data of $L$ to the data of the conjugate.

**Where else.** [[grp.actions.stabilisers-conjugate]]; [[grp.products.eg-count-subgroups-of-s3-squared]]; [[grp.homs.inner-automorphisms]].

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.19 form=prove marking=judged level=4 check=attacked -->
**Exercise 19.** Let $A_0 \trianglelefteq A$ and $B_0 \trianglelefteq B$ be subgroups of one group $G$. Prove that $(A \cap B_0) A_0$ is a normal subgroup of $(A \cap B) A_0$, that $(A_0 \cap B) B_0$ is a normal subgroup of $(A \cap B) B_0$, and that

$$\frac{(A \cap B) A_0}{(A \cap B_0) A_0} \cong \frac{(A \cap B) B_0}{(A_0 \cap B) B_0} .$$

<details>
<summary>Solution</summary>

All four products are subgroups: $A \cap B$ and $A \cap B_0$ are subgroups of $A$ and $A_0 \trianglelefteq A$, so $(A \cap B)A_0$ and $(A \cap B_0)A_0$ are subgroups of $A$ containing $A_0$ ([[grp.cosets.subgroup-times-normal]]); likewise on the other side.

Let $\varphi : A \cap B \to (A/A_0) \times (B/B_0)$, $\varphi(x) = (xA_0, xB_0)$. It is a homomorphism, each coordinate being a quotient map restricted to $A \cap B$, so its image $M$ is a subgroup of $(A/A_0) \times (B/B_0)$. Compute the data of $M$ in the sense of [[grp.products.goursat]]:

- first projection: $\lbrace xA_0 : x \in A \cap B \rbrace = (A \cap B)A_0 / A_0$;
- first axis part: the cosets $xA_0$ with $x \in A \cap B$ and $xB_0 = B_0$, that is $x \in A \cap B \cap B_0 = A \cap B_0$; this is $(A \cap B_0)A_0 / A_0$;
- second projection: $(A \cap B)B_0 / B_0$;
- second axis part: $(A_0 \cap B)B_0 / B_0$, in the same way.

By part 1 of Goursat's lemma the first axis part is normal in the first projection and the second in the second, and the two quotients are isomorphic:

$$\frac{(A \cap B)A_0/A_0}{(A \cap B_0)A_0/A_0} \cong \frac{(A \cap B)B_0/B_0}{(A_0 \cap B)B_0/B_0} .$$

By the correspondence theorem for $A \to A/A_0$ ([[grp.homs.correspondence]]), which matches subgroups of $A$ containing $A_0$ with subgroups of $A/A_0$ and preserves normality, $(A \cap B_0)A_0 \trianglelefteq (A \cap B)A_0$; likewise on the other side. By the third isomorphism theorem ([[grp.homs.third-isomorphism]]), each side of the display is isomorphic to the corresponding quotient in the statement. $\blacksquare$

**Techniques.** [[tech.project-onto-a-factor]]: the subgroup $M$ is studied through its projections and axis parts. [[tech.lift-from-a-quotient]]: normality found in $A/A_0$ is carried up to $A$.

**Where else.** [[grp.homs.butterfly]], of which this is the statement; [[grp.series.schreier-refinement]], which uses it; [[grp.series.jordan-holder]].

</details>

<!-- unit: kind=exercise id=x.grp.products.goursat.20 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 20.** True or false? Give a proof or a witness for each.

(a) If $L \le G \times H$ and $L \cong G$, then $L$ is the graph of a homomorphism $G \to H$.
(b) If $G$ is finite, $L \le G \times H$, $L \cong G$ and $L \cap (1 \times H) = \lbrace (e, e) \rbrace$, then $L$ is the graph of a homomorphism $G \to H$.
(c) Statement (b) without the hypothesis that $G$ is finite.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False.

(a) In $C_2 \times C_2$ the subgroup $L = 1 \times C_2$ is isomorphic to $G = C_2$ and is not a graph over $G$, since its first projection is trivial. ($G \times 1$ is the graph of the trivial homomorphism.) This is the smallest witness, because in a product of order less than $4$ one factor is trivial: if $H = 1$, a subgroup of $G \times 1$ isomorphic to the finite group $G$ is $G \times 1$, the graph of the trivial homomorphism; and if $G = 1$, then $L \cong 1$, so $L = 1 \times 1$, which is again that graph. A witness that does project to something non-trivial: in $V_4 \times C_2$, with $V_4 = C_2 \times C_2$, the subgroup $\big(C_2 \times 0\big) \times C_2$ is isomorphic to $V_4$ (it has order $4$ and every element squares to the identity), and it is not a graph over $V_4$, since its first projection is $C_2 \times 0 \ne V_4$.

(b) The second axis part is $B_0 = 1$, so the restriction of $p_1$ to $L$ has trivial kernel $1 \times B_0$ and is injective. Its image $A$ has $|A| = |L| = |G|$, so $A = G$ because $G$ is finite. So $A = G$ and $B_0 = 1$, and by [[grp.products.eg-graph-of-a-homomorphism]] $L$ is the graph of $g \mapsto \theta_L(gA_0)$.

(c) Take $G = \mathbb{Z}$, $H$ trivial, and $L = 2\mathbb{Z} \times 1$. Then $L \cong \mathbb{Z}$ (by $2k \mapsto k$), and $L$ meets $1 \times H$ only in the identity, but its first projection is $2\mathbb{Z} \ne \mathbb{Z}$, so it is not the graph of a map defined on all of $\mathbb{Z}$. The step of (b) that fails is "$|A| = |G|$ forces $A = G$".

**Techniques.** [[tech.project-onto-a-factor]] in (b); [[tech.test-against-infinite-groups]] in (c).

**Where else.** [[grp.products.false-factor-unique-as-subgroup]]; [[grp.homs.false-injective-endo-onto]], where an injective map of an infinite group onto a part of itself breaks a counting argument in the same way; Exercise 4.

</details>

## Techniques in this lesson

**[[tech.project-onto-a-factor]]: study a subgroup of a product through its projections and its intersections with the factors.** This is the move behind the whole lesson: the four sets $A$, $B$, $A_0$, $B_0$ and the isomorphism they carry. Used here in Proof A of [[grp.products.goursat]], in the proofs on fibre products and on the diagonal (Proof B), in Proof B of [[grp.products.subgroups-of-cp-squared]], and in Exercises 1, 3, 5, 6, 12, 13, 14, 19 and 20. Where else: [[grp.abelian.subgroups-of-free-abelian]]; [[grp.products.aut-of-coprime-product]]; [[grp.products.false-subgroups-are-products]].

**[[tech.check-well-definedness]]: take two representatives of the same coset and show that the outputs agree.** Used in Proof A of Goursat's lemma (the equivalence $(\ast)$) and in Exercise 10. Where else: [[grp.cosets.quotient-group]]; [[grp.homs.first-isomorphism]].

**[[tech.identify-a-quotient-by-a-surjection]]: to identify a quotient, build a surjection with that kernel.** Used in Proof B of Goursat's lemma, where $\alpha$ and $\beta$ are two surjections out of $L$ with kernel $A_0 \times B_0$. Where else: [[grp.products.direct-factor-quotient]]; [[grp.homs.second-isomorphism]].

**[[tech.lift-from-a-quotient]]: solve the problem in a quotient and take the full preimage.** Used in Proof B of Goursat's lemma ($L$ is the preimage of a graph) and in Exercise 19 (normality is moved up from $A/A_0$). Where else: [[grp.homs.correspondence]]; [[grp.sylow.existence]].

**[[tech.fibres-are-cosets]]: the fibres of a homomorphism are the cosets of its kernel.** Used in Proof A of part 4 of Goursat's lemma: the fibres of $p_1$ on $L$ are cosets of $1 \times B_0$, so $|L| = |A| \cdot |B_0|$. Where else: [[grp.actions.orbit-stabiliser]]; [[grp.homs.first-isomorphism]].

**[[tech.trap-a-commutator-in-two-normal-subgroups]]: a commutator of elements of two normal subgroups lies in both.** Used in the proof of the proposition on normal subgroups that meet both factors only in the identity: the commutator of $(g, e)$ with $(a, b)$ lies in $N$ and in $G \times 1$. Also in the remark under [[grp.products.false-normal-subgroups-are-products]], and through the proposition in Exercise 12. Where else: [[grp.products.normal-trivial-intersection-commute]]; [[grp.products.aut-of-power]].

**[[tech.count-two-ways]]: count one finite set in two ways.** Used in Proof A of [[grp.products.subgroups-of-cp-squared]] (pairs of a subgroup of order $p$ and a generator). Where else: [[grp.actions.orbit-stabiliser]]; [[grp.cosets.product-formula]].

**[[tech.count-by-successive-choices]]: build the object one choice at a time and multiply.** Used in the count of [[grp.products.eg-count-subgroups-of-s3-squared]] and in Exercises 8, 9, 15, 16 and 17: a section of one factor, a matching section of the other, an isomorphism. Where else: [[grp.products.aut-of-elementary-abelian]]; [[grp.linear.order-of-gl]].

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion and let the count give equality.** Used in Exercise 3 (a) and (b). Where else: [[grp.products.crt]]; [[grp.products.eg-s3-times-c2-is-d6]].

**[[tech.bezout-on-exponents]]: write $1 = u p^i + v q^j$ and raise an element to both sides.** Used in Exercise 5 to split $(x, y)$ into $(x, e)$ and $(e, y)$ inside $L$. Where else: [[grp.products.crt]]; [[grp.products.cyclic-coprime-splitting]].

**[[tech.turn-coset-equality-into-membership]]: rewrite a statement about cosets as a membership.** Used in Exercise 7, and implicitly in Proof A of Goursat's lemma ($aA_0 = a'A_0$ becomes $a^{-1}a' \in A_0$). Where else: [[grp.cosets.coset]]; [[grp.actions.transporter-is-coset]].

**[[tech.transport-structure-along-an-isomorphism]]: carry data across a conjugation.** Used in Exercise 18 (a). Where else: [[grp.actions.stabilisers-conjugate]]; [[grp.products.direct-product]].

**[[tech.test-against-infinite-groups]]: check whether a counting argument survives in $\mathbb{Z}$.** Used in Exercise 20 (c). Where else: [[grp.products.false-cancellation-for-infinite-groups]]; [[grp.homs.false-injective-endo-onto]].

Exercises 2, 4 and 11 use none of these techniques. Each says so in its solution, with what it uses in their place. The move "a subgroup is the graph of a homomorphism exactly when one projection restricts to a bijection" is used in [[grp.products.eg-graph-of-a-homomorphism]], and in Exercises 3 and 20, but it has no id in the registry and is not tagged.

## Connections

- **What Goursat's lemma uses.** Only the definitions of cosets, normal subgroups and quotient groups (Proof A), or the first isomorphism theorem and the correspondence theorem (Proof B, [[grp.homs.first-isomorphism]], [[grp.homs.correspondence]]).
- **What it generalises.** The statement that for coprime orders every subgroup of $G \times H$ is a product, part 2 of [[grp.products.aut-of-coprime-product]], is the case in which the Goursat quotient must be trivial (Exercise 6(c)); so is Exercise 5, for a $p$-group and a $q$-group. The false statement [[grp.products.false-subgroups-are-products]] of the first lesson is explained: its witness, the diagonal of $C_2 \times C_2$, has quintuple $(C_2, 1, C_2, 1, \mathrm{id})$. The theorem on the diagonal ([[grp.products.diagonal-subgroup]]) and the count for $C_p \times C_p$ ([[grp.products.subgroups-of-cp-squared]]) are both special cases, as their Proofs B show.
- **What it illuminates.** The butterfly lemma ([[grp.homs.butterfly]]) is the Goursat isomorphism of the image of $A \cap B$ in $(A/A_0) \times (B/B_0)$ (Exercise 19), and so the Schreier refinement theorem and the Jordan–Hölder theorem rest on it. The fibre products explain the Chinese remainder theorem ([[grp.products.crt]]) from the other side: $k \mapsto (k \bmod m, k \bmod n)$ maps $\mathbb{Z}$ into the fibre product of the reductions $\mathbb{Z}/m \to \mathbb{Z}/d$ and $\mathbb{Z}/n \to \mathbb{Z}/d$, $d = \gcd(m, n)$; its image has order $\operatorname{lcm}(m, n) = mn/d$, which is the order of that fibre product, so the image is the fibre product, and it is all of $\mathbb{Z}/m \times \mathbb{Z}/n$ exactly when $d = 1$.
- **The same idea elsewhere.** The proposition on normal subgroups meeting both factors only in the identity traps a commutator exactly as [[grp.products.normal-trivial-intersection-commute]] does. Its normal subgroups, graphs of isomorphisms between central subgroups, are the subgroups factored out to form a central product ([[grp.products.central-product]]). The same argument, applied factor by factor, finds the normal subgroups of a power of a non-abelian simple group ([[grp.products.aut-of-power]]).
- **What it is easily confused with.** A subgroup that projects onto both factors need not be everything; a normal subgroup need not be a product; the number of subgroups does not multiply; the Goursat quotient is a quotient of subgroups of the factors, not of the factors. Each is a false statement above, with a witness. And the left and right cosets of the diagonal are the level sets of $u v^{-1}$ and of $u^{-1} v$ respectively, not the other way round (Exercise 7).
- **Looked for and not found.** No connection was looked for outside group theory, beyond the remark in the comparison of the proofs of Goursat's lemma that Proof B works for rings and modules.

## Check record

**Attack.** Two rounds. In round 1 an attacker read the whole lesson, re-derived every proof and solution by hand, and recomputed every count with its own brute-force subgroup enumerator (no use of Goursat's lemma); all counts agreed with the lesson. So every unit is marked `attacked`. It raised 17 objections; all were accepted and fixed. In round 2 a fresh attacker examined the 17 units changed in round 1 (which include every unit with an error or gap in round 1) and the front-matter `assumes` list: it re-derived each proof and solution in that scope by hand, checked each round-1 fix against the text (all 17 present and correct), re-ran the brute-force counts, and spot-checked the monoid witness, the axis parts in $\mathbb{Z} \times \mathbb{Z}$, the normaliser of the diagonal of $S_3 \times S_3$ and the conjugacy in Exercise 18(b). It raised 8 objections (1 gap, 7 nits); all were accepted and fixed. In all 25 objections were raised, and none is open or disputed.

*Round 1.*

1. [[grp.products.false-subdirect-of-simple-is-everything]] (error). "Why it is tempting" justified the normality of $A_0$ in $G$ by conjugating by $(g, e)$, which need not lie in $L$. Fixed: the normality now comes from part 1 of Goursat's lemma (conjugate by an element $(g, h)$ of $L$, with $A = G$), the invalid move is named, and "Where the argument fails" says that every step is right and only the case $A_0 = 1$ is missed.
2. [[x.grp.products.goursat.10]] (gap). Lines (g) and (c) showed only that the kernel of $\theta$ is trivial, which gives injectivity only for a homomorphism, and the lines never show that. Fixed: (g) and (c) now prove injectivity directly from $\theta(aA_0) = \theta(a'A_0)$, reaching $(a^{-1}a', e) \in L$; the answer d, h, b, f, a, g, c is unchanged.
3. [[x.grp.products.goursat.05]] (gap). The second route said $|A/A_0|$ divides $|G_1|$, "a power of $p$", which for a group whose elements have $p$-power order needs Cauchy's theorem. Fixed: the second route now argues on orders of elements ($A/A_0$ has elements of $p$-power order, $B/B_0$ of $q$-power order, an isomorphism preserves orders), needs no finiteness, and the comparison with part 2 of [[grp.products.aut-of-coprime-product]] is stated as a neighbouring result.
4. [[grp.products.goursat.proof-two-projections-one-quotient]], the comparison paragraph (error). It claimed that Proof B describes subobjects of products of "any algebras with quotients"; the submonoid $\lbrace (a, b) : a \le b \rbrace$ of $\mathbb{N} \times \mathbb{N}$ is a counterexample. Fixed: the claim is limited to rings, modules and algebras whose congruences permute, and the monoid is given as the witness that it fails beyond them.
5. [[grp.products.eg-subgroups-of-c2-times-c4]] (unclear). "Section" was used before it was defined, and "non-trivial section" in [[grp.products.false-subgroup-count-multiplies]] was ambiguous. Fixed: a section $(A, A_0)$, its quotient and the notation $A/A_0$ are defined in the statement of [[grp.products.goursat]]; the example points there; the example of $S_3 \times S_3$ no longer redefines the word; the false statement says "a section with non-trivial quotient".
6. [[x.grp.products.goursat.05]] (unclear). The solution wrote $A$, $B$ for the axis parts, against the lesson's notation. Fixed: it now writes $A_0 \times B_0$ and derives $A = A_0$, $B = B_0$.
7. [[x.grp.products.goursat.20]] (unclear). In (a), "$L = G \times 1$ or" was redundant, $G \times 1$ being the graph of the trivial homomorphism. Fixed: (a) now reads "then $L$ is the graph of a homomorphism $G \to H$", and the solution says that $G \times 1$ is such a graph.
8. [[x.grp.products.goursat.20]] (nit). The minimality argument treated only $H = 1$. Fixed: the case $G = 1$ is added.
9. Front matter `assumes` (gap). Units used or cited were missing. Fixed: added [[grp.products.internal-direct-product]], [[grp.products.eg-s3-times-c2-is-d6]], [[x.grp.products.direct-product.09]] and [[grp.homs.fibres-of-homomorphism]] (now also cited by id in Proof A, part 4); Cauchy's theorem is no longer used (objection 3).
10. Front matter `assumes` reasons (nit). Several reasons were incomplete. Fixed: the reasons for order-in-product, aut-of-cyclic, subgroups-of-cyclic, lagrange, aut-of-coprime-product and coset now name every use, Exercise 16 is dropped from the Lagrange reason, and Exercise 8 cites [[grp.homs.aut-of-cyclic]] for the two isomorphisms $A_3 \to C_3$.
11. [[grp.products.eg-congruent-pairs-of-integers]] (gap). The subgroups of $\mathbb{Z}$ and $\operatorname{Aut}(\mathbb{Z})$ were used without reason. Fixed: [[grp.foundations.subgroups-of-z]] is cited (and added to `assumes`), the equality of the two axis parts is argued from the orders of the quotients, and $\operatorname{Aut}(\mathbb{Z}) = \lbrace \pm \mathrm{id} \rbrace$ is proved in two sentences.
12. The proof of the proposition on normal subgroups meeting both factors only in the identity (`proof-commutator-falls-on-an-axis`) (nit). In part 2, case $A_0 = G$, only $N \subseteq G \times B_0$ was shown. Fixed: the reverse inclusion is added.
13. Techniques in this lesson, last paragraph (nit). It listed Proof B of the theorem on the diagonal as a use of "graph exactly when a projection is a bijection", which that proof does not use. Fixed: dropped.
14. [[grp.products.diagonal-subgroup.proof-goursat-data-of-an-overgroup]], the comparison paragraph (nit). The shear was called "not a homomorphism"; it is one for abelian $G$. Fixed: "in general not a homomorphism; it is one when $G$ is abelian".
15. [[grp.products.false-subgroup-count-multiplies]] (nit). "is at least a lower bound" was garbled. Fixed: "is a lower bound".
16. [[x.grp.products.goursat.18]] (nit). "$|G|$ conjugates" of the diagonal needs $G$ finite. Fixed: stated for finite centreless $G$, as the index of $\Delta$.
17. [[x.grp.products.goursat.14]] (nit). "$G \times H$ has a subdirect product" should be "$G$ and $H$ have". Fixed.

*Round 2.*

1. [[grp.products.diagonal-subgroup.proof-goursat-data-of-an-overgroup]] (gap). Headed "Proof B of part 1", it proved the bijection but not the other two clauses of part 1: that the inverse is $L \mapsto \lbrace h : (e, h) \in L \rbrace$, and that the bijection preserves inclusion in both directions. Fixed: two sentences added; the $N$ found from $L$ is its axis part $B_0$, which is the stated inverse, and both directions of the inclusion clause are proved.
2. [[grp.products.goursat.proof-two-projections-one-quotient]], the comparison paragraph (nit). "Proof B never names an element of $A/A_0$" was false: its display and the preimage step work with cosets $aA_0$. Fixed: it now says that Proof B does not build $\theta_L$ coset by coset but gets it as the composite $\bar\beta \circ \bar\alpha^{-1}$ of two induced isomorphisms.
3. [[grp.products.goursat.proof-two-projections-one-quotient]], the same paragraph (nit). "More generally it works for algebras whose congruences permute" read as if Proof B applied verbatim, though a general algebra has no identity and so no axis parts. Fixed: the sentence now says that the statement, with congruences on the projections in place of axis parts, holds for such algebras, by a different proof.
4. [[x.grp.products.goursat.10]] (nit). The solution rejected line (e) only because $A_0$ need not be normal in $G$, suggesting the line would be right if it were. Fixed: the solution now says that normality never makes elements commute, and gives the witness $G = S_3$, $H = 1$, $L = G \times 1$, $a = (1\,2\,3)$, $a' = (1\,2\,3)(1\,2)$, where $A_0 = S_3$ is normal in $G$ and $((1\,2), e)$ does not commute with $((1\,2\,3), e)$.
5. [[x.grp.products.goursat.18]] (nit). The closing remark of (c) used that the number of conjugates of a subgroup is the index of its normaliser, which was neither cited nor in `assumes`. Fixed: [[grp.actions.conjugation-on-subgroups]] is cited there and added to `assumes`, with [[grp.cosets.normaliser]]; the remark now also proves that the normaliser of the diagonal is $\lbrace (x, y) : x^{-1} y \in Z(G) \rbrace$.
6. [[x.grp.products.goursat.18]] (nit). In (b), "the two maps $A_3 \to A_3$ differ" did not say which maps. Fixed: "their Goursat maps, the identity and the inversion of $A_3$, differ".
7. [[grp.products.eg-congruent-pairs-of-integers]] (nit). The axis parts were written $a\mathbb{Z}$ and $b\mathbb{Z}$, reusing the letters of an element $(a, b)$ of the subgroup two lines earlier. Fixed: they are now $m\mathbb{Z}$ and $m'\mathbb{Z}$, with $m = m'$ derived, and the `assumes` reason for [[grp.foundations.subgroups-of-z]] follows.
8. Front matter `assumes` reasons (nit). The solution of Exercise 15 uses that $D_4$ has five elements of order 2 and $Q_8$ only one, which the reasons for [[grp.zoo.d4]] and [[grp.zoo.q8]] did not mention. Fixed: both reasons now name these counts.

**Script.** `checks/goursat.py` (plain Python, a few seconds) finds subgroups by brute force, closing up under products one generator at a time, with no use of Goursat's lemma, and checks the enumerator against known counts ($S_3$, $C_4$, $C_2 \times C_2$, $D_4$, $Q_8$, $S_4$). It then enumerates the Goursat quintuples separately, by listing the sections of each factor and every isomorphism between their quotients, and asserts that the map from quintuples to subgroups is injective with image the set of all subgroups (compared as sets, not only counted), that each subgroup recovers its quintuple, that $A_0 \trianglelefteq A$, that the map on cosets is a well-defined bijection, and that $|L| = |A| \cdot |B_0| = |A_0| \cdot |B|$. This is done for $C_2 \times C_2$, $C_2 \times C_4$, $C_3 \times C_3$, $C_4 \times C_4$, $S_3 \times C_2$, $S_3 \times C_3$, $S_3 \times S_3$, $D_4 \times C_2$ and $C_3 \times C_9$; it checks instances of [[grp.products.goursat]] and does not earn that unit the mark `script`.

The units marked `script` have every concrete claim asserted: the pair; the examples of $\mathbb{Z}/2 \times \mathbb{Z}/4$ (the table), of $S_3 \times S_3$ (the sections, the counts $36 + 16 + 2 + 6 = 60$, and the brute-force total), of the equal-sign pairs and of $A_5 \times A_4$ (the quotient orders); the witnesses of the five false statements, and the remark on commutators under the third (on every normal subgroup of $S_3 \times S_3$, $D_4 \times C_2$ and $S_3 \times C_2$); and the answers of Exercises 1, 2, 3, 4, 6, 8, 9, 12, 13, 15 and 20 (for Exercise 20 also the first projections of the two witnesses). For Exercise 12 the normal subgroups of $A_5 \times A_5$ are found as the normal closures of class representatives.

The script also checks instances only, which do not earn the mark: [[grp.products.diagonal-subgroup]] (the three subgroups of $S_3 \times S_3$ containing the diagonal are the $L_N$, and the diagonal of $A_5 \times A_5$ is maximal); [[grp.products.subgroups-of-cp-squared]] for $p = 2, 3, 5, 7$; the graphs of the sign map and of reduction $\mathbb{Z}/4 \to \mathbb{Z}/2$; $L_5$ in $\mathbb{Z} \times \mathbb{Z}$ on a box of integers; Exercise 5 on every subgroup of $D_4 \times C_3$, $Q_8 \times C_9$ and $C_4 \times (C_3 \times C_3)$; the coset description of Exercise 7 for $S_3$, $C_4$ and $A_4$, with its example in $S_3 \times S_3$; the witness for non-normal $N$ in Exercise 11; the application in Exercise 14; Exercise 16 for $p = 2, 3, 5$; the formula of Exercise 17 for $1 \le m, n \le 8$ and $m = n = 12$; in Exercise 18 the count of $22$ classes, the class of the six graphs, the conjugacy of the two subgroups of order $3$, and the rule for conjugating data on every subgroup and element of $S_3 \times S_3$; and in Exercise 19 the normality and the equality of orders for every pair of sections of $S_4$.

Not checked by any script: the proofs, the general statements, and the example of $\mathbb{Z} \times \mathbb{Z}$ beyond the box.
