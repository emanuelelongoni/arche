---
id: lesson.grp.homs.butterfly
title: "Zassenhaus's butterfly lemma"
cluster: grp.homs
state: draft
assumes:
  - id: grp.cosets.normal-subgroup
    reason: "Every statement is about normal subgroups; the hand proof of the normality theorem uses that x N x^{-1} is contained in N for every x of the larger group, and that the inclusion for all x (so also for x^{-1}) gives equality."
  - id: grp.cosets.normaliser
    reason: "Proof A of the normality theorem shows that L_0 is normal in L by showing that the normaliser of L_0 in L, a subgroup, contains A_0 and A cap B; Exercise 3 shows A_0 normal in D_6 in the same way, from the generators r and s."
  - id: grp.cosets.normalising-product
    reason: "Proof A of the normality theorem obtains that A_0(A cap B) and A_0(A cap B_0) are subgroups because the second factor normalises A_0; the reduction in Exercise 16(a) obtains A_0 C and B_0 C as subgroups in the same way."
  - id: grp.cosets.normal-intersection-and-product
    reason: "Proof A of the normality theorem uses that the product of two normal subgroups of A cap B is a normal subgroup; Exercise 6(b) uses that intersections and products of normal subgroups of G are normal in G, and Exercise 13(a) that MN and M cap N are normal in G."
  - id: grp.cosets.permutable-subgroups
    reason: "Proof A of the lemma on the body and the wings uses that a normal subgroup permutes with every subgroup: (A cap B_0)A_0 = A_0(A cap B_0) and C L_0 = L_0 C; the repair in Exercise 9 makes the first of these rearrangements, and Exercise 11 uses NH = HN."
  - id: grp.cosets.dedekind-law
    reason: "Proof A of the lemma on the body and the wings computes (A cap B) cap A_0(A cap B_0) by Dedekind's law, with A cap B_0 inside A cap B; Exercise 9 repairs a step with it."
  - id: grp.cosets.coset-equality
    reason: "Proof C of the butterfly lemma and the solution of Exercise 14 rewrite x L_0 = x' L_0 as x^{-1} x' in L_0, and likewise for R_0 and K; the solution of Exercise 10 uses the direction from membership to equality for K (x' in Kx = xK gives x'K = xK)."
  - id: grp.cosets.quotient-group
    reason: "The three quotients L/L_0, C/K and R/R_0, with the product (xN)(yN) = xyN, are the groups the lemma compares."
  - id: grp.cosets.lagrange
    reason: "The opening pair and the false statement without normality use that the order of a subgroup of a finite group divides the order of the group (3 does not divide 8; 4 does not divide 6); Exercise 2(a) uses it for V_4 cap T (an order dividing 4 and 3), Exercise 7 to bound the order of a proper subgroup of S_3 or D_4, and Exercises 12 and 17 to compare orders."
  - id: grp.cosets.product-formula
    reason: "Exercise 12 counts the sets A_0 C, A_0(A cap B_0) and K with |HK| = |H||K| / |H cap K|, which holds for any two finite subgroups; the sign example (|V_4 B| = 24, |V_4 B_0| = 12), Exercise 2(a) (|V_4 T| = 12), Exercise 3(a) (|A_0 B| = 12) and Exercise 17(a) (|V_4 B| = 24) count products in the same way."
  - id: grp.cosets.index-two-normal
    reason: "Case 2 of the opening pair uses that a subgroup of index 2 is normal for V_4 in the dihedral group of order 8 and for A_3 in the copy of S_3 fixing 4; the sign example uses it for A_3 in that copy of S_3."
  - id: grp.foundations.intersection-of-subgroups
    reason: "Proof A of the normality theorem uses that A_0 cap B and A cap B_0 are subgroups."
  - id: grp.foundations.lattice-of-z
    reason: "The opening pair, the example in the integers, the false statements in Z and Exercises 1, 4 and 15 compute in Z with mZ cap nZ = lcm(m, n)Z and mZ + nZ = gcd(m, n)Z."
  - id: grp.homs.canonical-projection
    reason: "Proof B of the normality theorem and Proof B of the butterfly lemma start from the projection A -> A/A_0, a surjective homomorphism with kernel A_0."
  - id: grp.homs.kernel-normal
    reason: "Proof B of the normality theorem obtains A_0 cap B and A cap B_0 as kernels of restrictions of projections, hence normal in A cap B."
  - id: grp.homs.image-of-normal-subgroup
    reason: "Proof B of the normality theorem uses part 1 (the image of a subgroup is a subgroup) for P = pi(A cap B); it and Proof B of the butterfly lemma use part 2, that the image of a normal subgroup of A cap B is normal in the image of A cap B."
  - id: grp.homs.image-preimage-formulas
    reason: "Proof B of the normality theorem and Proof B of the butterfly lemma compute f^{-1}(f(X)) = X ker f = (ker f) X, in either order as part 1 of the formulas states, to identify L, L_0 and K as preimages, and f(f^{-1}(Y)) = Y cap im f."
  - id: grp.homs.preimage-of-subgroup
    reason: "Proof B of the normality theorem and Proof B of the butterfly lemma: a preimage of a subgroup is a subgroup containing the kernel (for L, L_0 and K), and a preimage of a normal subgroup is normal."
  - id: grp.homs.second-isomorphism
    reason: "Proof A of the butterfly lemma applies the second isomorphism theorem inside L to H = A cap B and N = L_0; Exercises 2, 11 and 13 compare the lemma with it."
  - id: grp.homs.correspondence-for-surjections
    reason: "Proof B of the butterfly lemma applies the correspondence along the surjections L -> P and A cap B -> P, where P is the image of A cap B in A/A_0, to obtain both quotient isomorphisms with P/P_0."
  - id: grp.homs.correspondence
    reason: "Exercise 4 finds the subgroups of the cyclic group of order 36 and their intersections and sums by the correspondence with the subgroups of Z that contain 36Z."
  - id: grp.homs.first-isomorphism
    reason: "The proof of Exercise 10 ends with the first isomorphism theorem for a surjection L -> C/K with kernel L_0; the solution of Exercise 14 obtains C/K isomorphic to the graph Gamma from the homomorphism delta with kernel K."
  - id: grp.homs.isomorphism-equivalence
    reason: "Proofs A and B of the butterfly lemma compose two isomorphisms to obtain L/L_0 isomorphic to R/R_0."
  - id: grp.zoo.z
    reason: "The opening pair, the example on gcd and lcm and Exercises 1 and 15 take place in the integers."
  - id: grp.zoo.s4
    reason: "The opening pair, the sign example, the example of two Sylow subgroups and Exercises 7, 16 and 17 take place in S_4; Exercise 17(b) uses its list of subgroups."
  - id: grp.permutations.normal-subgroups-of-s4
    reason: "Exercise 17(b) uses that the normal subgroups of S_4 are 1, V_4, A_4 and S_4."
  - id: grp.zoo.eg-v4-normal-in-s4
    reason: "The sign example and Exercise 17(a) use that V_4, the identity with the three products of two disjoint transpositions, is normal in S_4; Exercise 2(a) deduces from it that V_4 is normal in A_4."
  - id: grp.zoo.a4
    reason: "Exercise 2 works in A_4 with V_4 as its normal subgroup of order 4; Exercise 17(b) uses that the normal subgroups of A_4 are 1, V_4 and A_4."
  - id: grp.cosets.centre
    reason: "The example of two Sylow subgroups takes A_0 and B_0 to be centres of dihedral subgroups of order 8, which are normal in them."
  - id: grp.cosets.prime-order-cyclic
    reason: "Exercise 7 (a group of order 2 or 3 is cyclic, hence abelian) and Exercise 17(b) (a group of order 2, 3 or 5 is abelian)."
  - id: grp.cosets.order-of-element-divides
    reason: "Exercises 7 and 17(b): in a group of order 4 every element has order 1, 2 or 4."
  - id: grp.foundations.exponent-two-abelian
    reason: "Exercises 7 and 17(b): a group of order 4 with no element of order 4 has x^2 = e for every x, and so is abelian."
  - id: grp.zoo.v4
    reason: "The false statement on distributing intersections and Exercises 6(a) and 9 use the Klein four-group, in which the product of two different elements of order 2 is the third."
  - id: grp.zoo.dn
    reason: "Exercise 3 works in D_6 with r^6 = s^2 = e and s r s^{-1} = r^{-1}."
techniques: [tech.slide-across-the-diamond, tech.apply-dedekind-modular-law, tech.multiply-by-a-normal-subgroup, tech.check-on-generators, tech.show-normal-as-a-kernel, tech.work-in-a-quotient, tech.lift-from-a-quotient, tech.identify-a-quotient-by-a-surjection, tech.check-well-definedness, tech.turn-coset-equality-into-membership, tech.map-into-a-product-by-components, tech.search-the-small-groups-first, tech.tabulate-and-guess, tech.ask-what-the-proof-used, tech.drop-a-hypothesis, tech.look-at-the-smallest-case]
connections:
  - from: grp.homs.butterfly
    rel: uses
    to: grp.homs.second-isomorphism
    reason: "Proof A applies the second isomorphism theorem inside L = A_0(A cap B) to H = A cap B and N = L_0, once for each wing."
  - from: grp.homs.butterfly
    rel: generalises
    to: grp.homs.second-isomorphism
    reason: "Exercise 11: with A = G, A_0 = N, B = H and B_0 = {e} the lemma reads HN/N isomorphic to H/(H cap N)."
  - from: grp.homs.butterfly-body-meets-wings
    rel: uses
    to: grp.cosets.dedekind-law
    reason: "Proof A computes (A cap B) cap A_0(A cap B_0) as (A_0 cap B)(A cap B_0) by Dedekind's law, with A cap B_0 inside A cap B."
  - from: grp.homs.butterfly
    rel: uses
    to: grp.homs.correspondence-for-surjections
    reason: "Proof B passes to A/A_0, where both the wing L/L_0 and the body quotient C/K become P/P_0 for the image P of A cap B."
  - from: grp.series.schreier-refinement
    rel: uses
    to: grp.homs.butterfly
    reason: "Each factor of the two refinements in Schreier's theorem is matched with a factor of the other by one application of the lemma to a step G_{i+1} normal in G_i of one series and a step H_{j+1} normal in H_j of the other; Exercise 13 does this for two series of length 2, with one configuration for each of the four pairs of steps."
  - from: grp.homs.false-intersection-distributes
    rel: contrasts-with
    to: grp.cosets.dedekind-law
    reason: "Intersection does not distribute over products of subgroups (witness in V_4); Dedekind's law is the case that holds, when one factor lies in the subgroup intersected with, and that is the case the lemma needs."
  - from: grp.homs.butterfly
    rel: illuminates
    to: grp.products.goursat
    reason: "Exercise 14: the image of A cap B in L/L_0 x R/R_0 is the graph of the butterfly isomorphism, a subgroup of the product of the kind Goursat's lemma describes."
checks:
  scripts: [checks/butterfly.py]
  attack: {date: 2026-12-05, objections: 25, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 15 units changed in round 1, the units with an error or gap, and the front matter"}
---

# Zassenhaus's butterfly lemma

Throughout, $G$ is a group with identity $e$. For subsets $X, Y$ of $G$ write $XY = \lbrace xy : x \in X,\ y \in Y \rbrace$; in an additive group this is the sum $X + Y$. A subgroup $N$ of a group $H$ is normal in $H$, written $N \trianglelefteq H$, when $hNh^{-1} = N$ for every $h \in H$ ([[grp.cosets.normal-subgroup]]); then the cosets of $N$ in $H$ form the quotient group $H/N$ ([[grp.cosets.quotient-group]]). Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$.

The second isomorphism theorem ([[grp.homs.second-isomorphism]]) takes one subgroup and one normal subgroup and matches two sides of a diamond. The butterfly lemma takes two pairs, a subgroup with a normal subgroup inside it on each side, and matches three quotients built from them. It is the tool that compares two series of subgroups term by term ([[grp.series.schreier-refinement]]).

## Two cases first

<!-- unit: kind=pair id=grp.homs.pair-butterflies-in-z-and-s4 check=attacked,script -->
**Two pairs of nested subgroups, and three quotients built from them.**

*Case 1: in the integers.* In $\mathbb{Z}$ every subgroup is $m\mathbb{Z}$ for some $m \ge 0$, and $m\mathbb{Z} \cap n\mathbb{Z} = \operatorname{lcm}(m,n)\mathbb{Z}$ and $m\mathbb{Z} + n\mathbb{Z} = \gcd(m,n)\mathbb{Z}$ ([[grp.foundations.lattice-of-z]]). Every subgroup is normal, because $\mathbb{Z}$ is abelian. Take the two nested pairs

$$A = 2\mathbb{Z} \supseteq A_0 = 8\mathbb{Z}, \qquad B = 3\mathbb{Z} \supseteq B_0 = 12\mathbb{Z} .$$

Then $A \cap B = 6\mathbb{Z}$, $A_0 \cap B = 24\mathbb{Z}$ and $A \cap B_0 = 12\mathbb{Z}$. Build three quotients.

- On the left, add $A_0$ to $A \cap B$ and to $A \cap B_0$: $\ 8\mathbb{Z} + 6\mathbb{Z} = 2\mathbb{Z}$ and $8\mathbb{Z} + 12\mathbb{Z} = 4\mathbb{Z}$. The quotient $2\mathbb{Z}/4\mathbb{Z}$ has order $2$.
- On the right, add $B_0$ to $A \cap B$ and to $A_0 \cap B$: $\ 12\mathbb{Z} + 6\mathbb{Z} = 6\mathbb{Z}$ and $12\mathbb{Z} + 24\mathbb{Z} = 12\mathbb{Z}$. The quotient $6\mathbb{Z}/12\mathbb{Z}$ has order $2$.
- In the middle, add the two cross intersections: $\ 24\mathbb{Z} + 12\mathbb{Z} = 12\mathbb{Z}$, inside $A \cap B = 6\mathbb{Z}$. The quotient $6\mathbb{Z}/12\mathbb{Z}$ has order $2$.

The quotients $A/A_0 = 2\mathbb{Z}/8\mathbb{Z}$ and $B/B_0 = 3\mathbb{Z}/12\mathbb{Z}$ both have order $4$; the three new quotients are smaller pieces of them.

*Case 2: in $S_4$.* Let $A$ be the eight symmetries of a square with corners $1, 2, 3, 4$ in order,

$$A = \lbrace e,\ (1\,2\,3\,4),\ (1\,3)(2\,4),\ (1\,4\,3\,2),\ (1\,3),\ (2\,4),\ (1\,2)(3\,4),\ (1\,4)(2\,3) \rbrace ,$$

and $A_0 = V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, which has index $2$ in $A$ and so is normal in $A$ ([[grp.cosets.index-two-normal]]). Let $B$ be the six permutations fixing $4$, and $B_0 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, of index $2$ in $B$ and so normal in $B$. The elements of $A$ that fix $4$ are $e$ and $(1\,3)$, so $A \cap B = \lbrace e, (1\,3) \rbrace$. No element of $V_4$ other than $e$ fixes $4$, so $A_0 \cap B = \lbrace e \rbrace$; and $A \cap B_0 = \lbrace e \rbrace$, because $A \cap B_0$ is a subgroup of $A$ and of $B_0$, so its order divides both $8$ and $3$ ([[grp.cosets.lagrange]]).

- On the left: $A_0(A \cap B) = V_4 \cup V_4 (1\,3)$, which has $8$ elements and so is $A$, and $A_0(A \cap B_0) = V_4$. The quotient $A/V_4$ has order $2$.
- On the right: $B_0(A \cap B) = B_0 \cup B_0(1\,3)$, which has $6$ elements and so is $B$, and $B_0(A_0 \cap B) = B_0$. The quotient $B/B_0$ has order $2$.
- In the middle: $(A_0 \cap B)(A \cap B_0) = \lbrace e \rbrace$, inside $A \cap B = \lbrace e, (1\,3) \rbrace$. The quotient has order $2$.

**Prompt.** In each case three quotient groups were built: one on the left from $A_0$ and pieces of $A \cap B$, one on the right from $B_0$ and pieces of $A \cap B$, and one in the middle from $A \cap B$ alone. Compare them. In Case 2, which element of $A \cap B$ lies in the coset other than the identity on the left, and which on the right? Is there such an element in Case 1?

<details>
<summary>What the two cases share</summary>

In both cases the three quotients have order $2$, so they are isomorphic. More than that, one group feeds all three: $A \cap B$. In Case 2 the element $(1\,3)$ of $A \cap B$ lies outside $V_4$ and outside $B_0$, so it represents the coset other than the identity in $A/V_4$, in $B/B_0$ and in $(A \cap B)/\lbrace e \rbrace$. In Case 1 the element $6$ of $A \cap B$ does the same: $6 \notin 4\mathbb{Z}$, $6 \notin 12\mathbb{Z}$, so $6$ represents the non-zero coset in $2\mathbb{Z}/4\mathbb{Z}$, in $6\mathbb{Z}/12\mathbb{Z}$ on the right, and in the middle quotient.

So sending an element of $A \cap B$ to its coset on the left, or to its coset on the right, reaches every coset; and the elements of $A \cap B$ that land in the identity coset are the same on both sides, namely the middle subgroup $(A_0 \cap B)(A \cap B_0)$. Both maps therefore induce isomorphisms from the middle quotient, and the left and right quotients are isomorphic to it and to each other. That is the butterfly lemma.

</details>

## Statements

<!-- unit: kind=definition id=grp.homs.butterfly-configuration check=attacked -->
**Definition (a butterfly configuration).** A *butterfly configuration* in a group $G$ consists of two subgroups $A, B \le G$ together with subgroups $A_0 \trianglelefteq A$ and $B_0 \trianglelefteq B$. Nothing is assumed about how $A$ and $B$ sit in $G$: neither need be normal in $G$, and $A_0$ need not be normal in $G$. From these four subgroups form the following subsets of $G$:

| Name | Subset | Part of the picture |
|---|---|---|
| $C$ | $A \cap B$ | top of the body |
| $K$ | $(A_0 \cap B)(A \cap B_0)$ | bottom of the body |
| $L$ | $A_0 (A \cap B)$ | top of the left wing |
| $L_0$ | $A_0 (A \cap B_0)$ | bottom of the left wing |
| $R$ | $B_0 (A \cap B)$ | top of the right wing |
| $R_0$ | $B_0 (A_0 \cap B)$ | bottom of the right wing |

The quotients $L/L_0$ and $R/R_0$ are the *wings*, and $C/K$ is the *body* (once these are shown to be groups). Exchanging the roles of $(A, A_0)$ and $(B, B_0)$ gives the *mirror* configuration. It has the same $C$; its bottom of the body is $(B_0 \cap A)(B \cap A_0) = (A \cap B_0)(A_0 \cap B)$, the two factors of $K$ in the other order; its left wing is $R/R_0$ and its right wing is $L/L_0$.

The picture, with each subgroup joined to the subgroups just below it that it contains:

```
          A                                        B
          |                                        |
     L = A0 C                                 R = B0 C
          |     \                           /      |
          |        \                     /         |
          |           C = A ∩ B                    |
          |                |                       |
   L0 = A0 (A ∩ B0)        |          R0 = B0 (A0 ∩ B)
          |     \          |          /            |
          |        \       |       /               |
          A0        K = (A0 ∩ B)(A ∩ B0)           B0
            \           /         \               /
               A0 ∩ B                A ∩ B0
```

The three vertical edges $L$ over $L_0$, $C$ over $K$ and $R$ over $R_0$ are the two wings and the body. The lemma says that they carry isomorphic quotients.

<!-- unit: kind=theorem id=grp.homs.butterfly-normality check=attacked -->
**Theorem (the six subgroups and their normality).** In a butterfly configuration:

1. $A_0 \cap B \trianglelefteq C$ and $A \cap B_0 \trianglelefteq C$.
2. $K$ is a normal subgroup of $C$, and $K = (A \cap B_0)(A_0 \cap B)$.
3. $L$ and $L_0$ are subgroups of $A$, with $A_0 \le L_0 \le L$, $\ K \le L_0$, $\ C \le L$, and $L_0 \trianglelefteq L$.
4. $R$ and $R_0$ are subgroups of $B$, with $B_0 \le R_0 \le R$, $\ K \le R_0$, $\ C \le R$, and $R_0 \trianglelefteq R$.

So every edge of the picture joins a subgroup to a subgroup that contains it, and the wings $L/L_0$, $R/R_0$ and the body $C/K$ are groups. Part 1 uses $A_0 \trianglelefteq A$ for $A_0 \cap B$ and $B_0 \trianglelefteq B$ for $A \cap B_0$; part 3 uses $A_0 \trianglelefteq A$ directly and $B_0 \trianglelefteq B$ through part 1, and part 4 the other way round. In every case what is used is only that elements of $C$ normalise $A_0$ and $B_0$. Neither $L_0$ nor $K$ need be normal in $A$ ([[grp.homs.false-lower-wing-normal-in-a]]), and without $A_0 \trianglelefteq A$ the set $L$ need not be a subgroup ([[grp.homs.false-butterfly-without-normality]]).

<!-- unit: kind=theorem id=grp.homs.butterfly-body-meets-wings check=attacked -->
**Lemma (the body meets each wing in the same subgroup).** In a butterfly configuration:

1. $L = C L_0 = L_0 C$ and $R = C R_0 = R_0 C$. So every coset of $L_0$ in $L$, and every coset of $R_0$ in $R$, contains an element of $C$.
2. $C \cap L_0 = K = C \cap R_0$.

<!-- unit: kind=theorem id=grp.homs.butterfly check=attacked -->
**Theorem (Zassenhaus's butterfly lemma).** Let $A_0 \trianglelefteq A \le G$ and $B_0 \trianglelefteq B \le G$. Then

$$\frac{A_0 (A \cap B)}{A_0 (A \cap B_0)} \;\cong\; \frac{A \cap B}{(A_0 \cap B)(A \cap B_0)} \;\cong\; \frac{B_0 (A \cap B)}{B_0 (A_0 \cap B)} ,$$

that is, $L/L_0 \cong C/K \cong R/R_0$. Explicitly:

1. the rule $xK \mapsto xL_0$, for $x \in C$, is a well-defined isomorphism $C/K \to L/L_0$; for $a \in A_0$ and $x \in C$ its inverse sends $axL_0$ to $xK$;
2. the rule $xK \mapsto xR_0$, for $x \in C$, is a well-defined isomorphism $C/K \to R/R_0$;
3. the rule $xL_0 \mapsto xR_0$, for $x \in C$, is a well-defined isomorphism $L/L_0 \to R/R_0$.

The groups $L/L_0$ and $R/R_0$ can be quite different subquotients of $G$: in Case 2 of the pair one is a quotient of a subgroup of order $8$ and the other of a subgroup of order $6$. The quotients $A/A_0$ and $B/B_0$ themselves are not compared ([[grp.homs.false-wing-is-whole-quotient]]).

## Proofs

<!-- unit: kind=proof id=grp.homs.butterfly-normality.proof-conjugate-by-hand of=grp.homs.butterfly-normality check=attacked -->
**Proof A of the normality theorem: conjugate by hand.**

*Idea.* Every element of $C$ lies in $A$, so it normalises $A_0$, and in $B$, so it normalises $B_0$. Each claim follows from this and from the closure properties of normal subgroups; for $L_0 \trianglelefteq L$ it is enough to check conjugation by the two kinds of factor, $A_0$ and $C$.

*Part 1.* $A_0 \cap B$ and $A \cap B_0$ are subgroups, being intersections of subgroups ([[grp.foundations.intersection-of-subgroups]]). Since $A_0 \le A$, every element of $A_0 \cap B$ lies in $A \cap B = C$, so $A_0 \cap B = A_0 \cap C \le C$; likewise $A \cap B_0 \le C$ because $B_0 \le B$. Let $x \in C$ and $y \in A_0 \cap B$. Then $xyx^{-1} \in A_0$, because $x \in A$ and $A_0 \trianglelefteq A$; and $xyx^{-1} \in B$, because $x, y \in B$ and $B$ is a subgroup. So $x(A_0 \cap B)x^{-1} \subseteq A_0 \cap B$ for every $x \in C$. Applying this to $x^{-1}$, which also lies in $C$, gives the reverse inclusion after conjugating by $x$; so $A_0 \cap B \trianglelefteq C$. The same argument with the roles of $A$ and $B$ exchanged, using $B_0 \trianglelefteq B$ and $x \in B$, gives $A \cap B_0 \trianglelefteq C$.

*Part 2.* By part 1, $A_0 \cap B$ and $A \cap B_0$ are normal subgroups of $C$. The product of two normal subgroups of a group is a normal subgroup of it, and the two products in either order are equal ([[grp.cosets.normal-intersection-and-product]]). So $K$ is a normal subgroup of $C$ and $K = (A \cap B_0)(A_0 \cap B)$.

*Part 3: subgroups and inclusions.* $C \le A$ and $A_0 \trianglelefteq A$, so every element of $C$ normalises $A_0$; that is, $C$ lies in the normaliser of $A_0$. A subgroup lying in the normaliser of $A_0$ has a product with $A_0$ that is a subgroup ([[grp.cosets.normalising-product]]); so $L = A_0 C$ is a subgroup. The subgroup $A \cap B_0$ lies in $C$, hence also normalises $A_0$, and $L_0 = A_0(A \cap B_0)$ is a subgroup. Both lie in $A$, as products of elements of $A$. Since $e \in A \cap B_0$, $A_0 \subseteq L_0$; since $A \cap B_0 \subseteq C$, $L_0 \subseteq L$; since $e \in A_0$, $C \subseteq L$; and since $A_0 \cap B \subseteq A_0$, $K = (A_0 \cap B)(A \cap B_0) \subseteq A_0 (A \cap B_0) = L_0$.

*Part 3: $L_0 \trianglelefteq L$.* Let $T = \lbrace g \in L : gL_0g^{-1} = L_0 \rbrace$, the normaliser of $L_0$ in $L$; it is a subgroup of $L$ ([[grp.cosets.normaliser]]). Every element of $A_0$ lies in $T$, because $A_0 \subseteq L_0$ and a subgroup is carried onto itself by conjugation by any of its own elements. Every element $x$ of $C$ lies in $T$: for $a \in A_0$ and $y \in A \cap B_0$,

$$x(ay)x^{-1} = (xax^{-1})(xyx^{-1}),$$

where $xax^{-1} \in A_0$ because $x \in A$ and $A_0 \trianglelefteq A$, and $xyx^{-1} \in A \cap B_0$ by part 1. So $xL_0x^{-1} \subseteq L_0$, and the same for $x^{-1} \in C$ gives equality. The subgroup $T$ therefore contains $A_0$ and $C$, hence every product $ax$ with $a \in A_0$ and $x \in C$; that is, $T = L$, and $L_0 \trianglelefteq L$.

*Part 4.* Parts 1 to 3 applied to the mirror configuration give part 4: its $L$, $L_0$ and bottom of the body are $R$, $R_0$ and $(A \cap B_0)(A_0 \cap B)$, which equals $K$ by part 2. $\blacksquare$

*Uses.* [[grp.foundations.intersection-of-subgroups]], [[grp.cosets.normal-subgroup]], [[grp.cosets.normal-intersection-and-product]], [[grp.cosets.normalising-product]], [[grp.cosets.normaliser]].
*Packaging.* Direct; part 4 by symmetry.

<!-- unit: kind=proof id=grp.homs.butterfly-normality.proof-kernels-and-preimages of=grp.homs.butterfly-normality check=attacked -->
**Proof B of the normality theorem: every subgroup is a kernel or a preimage.**

*Idea.* Pass to the quotient $A/A_0$. There $A_0$ disappears, $L$ and $L_0$ become the images of $C$ and of $A \cap B_0$, and every claim about them becomes a claim about images, whose preimages are the subgroups wanted.

Let $\pi : A \to A/A_0$, $\pi(a) = aA_0$, be the projection, a surjective homomorphism with kernel $A_0$ ([[grp.homs.canonical-projection]]), and let $\sigma : C \to A/A_0$ be its restriction to $C$, a homomorphism with kernel $C \cap A_0 = A_0 \cap B$ (because $A_0 \le A$). Put $P = \sigma(C) = \pi(C)$, a subgroup of $A/A_0$ because the image of a subgroup under a homomorphism is a subgroup ([[grp.homs.image-of-normal-subgroup]], part 1).

*Part 1.* $A_0 \cap B = \ker \sigma$, and a kernel is normal ([[grp.homs.kernel-normal]]); so $A_0 \cap B \trianglelefteq C$. The restriction to $C$ of the projection $B \to B/B_0$ has kernel $C \cap B_0 = A \cap B_0$, so $A \cap B_0 \trianglelefteq C$ in the same way.

*Part 2.* Put $P_0 = \sigma(A \cap B_0)$. Since $A \cap B_0 \trianglelefteq C$, its image is normal in the image of $\sigma$: $P_0 \trianglelefteq P$ ([[grp.homs.image-of-normal-subgroup]], part 2). By the formula for going down and back up ([[grp.homs.image-preimage-formulas]], part 1), with $\ker \sigma = A_0 \cap B$, the preimage of $\sigma(X)$ is the product of $X$ with the kernel taken in either order, $X \ker\sigma = (\ker\sigma) X$ (the kernel is normal in $C$, so the two products agree). With $X = A \cap B_0$ this gives

$$\sigma^{-1}(P_0) = (A \cap B_0)(A_0 \cap B) = (A_0 \cap B)(A \cap B_0) = K .$$

So $K$ is the preimage, under $\sigma$ regarded as a homomorphism $C \to P$, of a normal subgroup of $P$; hence $K$ is a normal subgroup of $C$ ([[grp.homs.preimage-of-subgroup]], part 2), and the display gives $K = (A \cap B_0)(A_0 \cap B)$.

*Part 3.* By the same formula for $\pi$, whose kernel is $A_0$, with the kernel written first: $\ \pi^{-1}(P) = \pi^{-1}(\pi(C)) = A_0 C = L$ and $\pi^{-1}(\pi(A \cap B_0)) = A_0(A \cap B_0) = L_0$. Preimages of subgroups are subgroups containing the kernel ([[grp.homs.preimage-of-subgroup]], part 1), so $L$ and $L_0$ are subgroups of $A$ containing $A_0$. The inclusions $L_0 \le L$, $K \le L_0$ and $C \le L$ hold as in Proof A ($A \cap B_0 \subseteq C$, $A_0 \cap B \subseteq A_0$, $e \in A_0$). For normality, let $\rho : L \to P$ be the restriction of $\pi$ to $L$; it maps onto $P$, because $\pi(L) = \pi(A_0 C) = \pi(C) = P$. Since $L_0 \subseteq L$,

$$\rho^{-1}(P_0) = L \cap \pi^{-1}(P_0) = L \cap L_0 = L_0 ,$$

and $P_0 \trianglelefteq P$ by part 2. A preimage of a normal subgroup is normal, so $L_0 \trianglelefteq L$.

*Part 4.* The same argument in $B/B_0$, that is, parts 1 to 3 for the mirror configuration. $\blacksquare$

*Uses.* [[grp.homs.canonical-projection]], [[grp.homs.kernel-normal]], [[grp.homs.image-of-normal-subgroup]], [[grp.homs.image-preimage-formulas]], [[grp.homs.preimage-of-subgroup]].
*Packaging.* Direct; part 4 by symmetry.

**Comparing the two proofs of the normality theorem.** They are different ideas. Proof A works with elements and needs three closure facts about normal subgroups and normalisers; its key step is that $C$ normalises both $A_0$ and $A \cap B_0$, which is checked on the two kinds of factor of an element of $L$. Proof B never conjugates anything: each normal subgroup is a kernel or the preimage of a normal subgroup, and each subgroup is a preimage. Proof B shows more about the shape of the configuration: inside $A/A_0$ the left wing is the pair $P_0 \trianglelefteq P$, images of $A \cap B_0 \trianglelefteq C$, which is the starting point of Proof B of the butterfly lemma. Proof A shows what is really needed: only that $C$ normalises $A_0$ and $B_0$ (Exercise 16).

<!-- unit: kind=proof id=grp.homs.butterfly-body-meets-wings.proof-dedekind of=grp.homs.butterfly-body-meets-wings check=attacked -->
**Proof A of the lemma: Dedekind's law.**

*Idea.* The intersection $C \cap A_0(A \cap B_0)$ is of the form "a product, intersected with a subgroup that contains one factor", which Dedekind's law computes.

*Part 1.* Since $e \in A \cap B_0 \le C$, the product $(A \cap B_0)C$ equals $C$: it contains $eC = C$, and it lies in $C$ because $C$ is a subgroup. So

$$L_0 C = A_0 (A \cap B_0) C = A_0 C = L .$$

Since $L_0 \trianglelefteq L$ (by [[grp.homs.butterfly-normality]], part 3) and $C \le L$, the normal subgroup $L_0$ of $L$ permutes with the subgroup $C$ of $L$ ([[grp.cosets.permutable-subgroups]]): $C L_0 = L_0 C$. So $L = CL_0 = L_0C$. Every element of $L$ is then $xn$ with $x \in C$ and $n \in L_0$, and its coset $xnL_0$ is $xL_0$. The statement for $R$ is the same statement for the mirror configuration.

*Part 2.* Dedekind's law ([[grp.cosets.dedekind-law]]) says: if $H, M, J$ are subgroups with $H \le J$, then $H(M \cap J) = HM \cap J$. Apply it with $H = A \cap B_0$, $M = A_0$ and $J = C$; the hypothesis $H \le J$ holds because $B_0 \le B$. It gives

$$(A \cap B_0)(A_0 \cap C) = (A \cap B_0)A_0 \cap C .$$

On the left, $A_0 \cap C = A_0 \cap B$ because $A_0 \le A$, so the left side is $(A \cap B_0)(A_0 \cap B) = K$ by [[grp.homs.butterfly-normality]], part 2. On the right, $A_0 \trianglelefteq A$ and $A \cap B_0 \le A$, so the two permute ([[grp.cosets.permutable-subgroups]]) and $(A \cap B_0)A_0 = A_0(A \cap B_0) = L_0$. So $K = L_0 \cap C$. The mirror configuration has the same $C$ and the same $K$ (by part 2 of the normality theorem) and has $R_0$ in place of $L_0$, so $K = R_0 \cap C$ as well. $\blacksquare$

*Uses.* [[grp.homs.butterfly-normality]], [[grp.cosets.permutable-subgroups]], [[grp.cosets.dedekind-law]].
*Packaging.* Direct; the right wing by symmetry.

<!-- unit: kind=proof id=grp.homs.butterfly-body-meets-wings.proof-chase-elements of=grp.homs.butterfly-body-meets-wings check=attacked -->
**Proof B of the lemma: chase one element.**

*Idea.* An element of $C$ that is a product $ay$ with $a \in A_0$ and $y \in A \cap B_0$ forces $a$ into $B$, because $a = xy^{-1}$ and both $x$ and $y$ lie in $B$.

*Part 1.* Let $g \in L$, say $g = ax$ with $a \in A_0$ and $x \in C$. Then $g = x(x^{-1}ax)$, and $x^{-1}ax \in A_0 \subseteq L_0$ because $x \in A$ and $A_0 \trianglelefteq A$. So $L \subseteq CL_0$. Conversely $C \subseteq L$ and $L_0 \subseteq L$, and $L$ is a subgroup ([[grp.homs.butterfly-normality]], part 3), so $CL_0 \subseteq L$. Thus $L = CL_0$. Taking inverses, and using that a subgroup is the set of inverses of its own elements and that the inverses of the elements of $XY$ form the set $Y^{-1}X^{-1}$: $\ L = L^{-1} = (CL_0)^{-1} = L_0^{-1}C^{-1} = L_0 C$. The right wing is the mirror case.

*Part 2.* $K \subseteq C$ by part 2 of the normality theorem, and $K \subseteq L_0$ by its part 3; so $K \subseteq C \cap L_0$. Conversely let $x \in C \cap L_0$, and write $x = ay$ with $a \in A_0$ and $y \in A \cap B_0$. Then $a = xy^{-1}$. Here $x \in B$, because $x \in C$; and $y \in B_0 \subseteq B$. So $a \in B$, and $a \in A_0 \cap B$. Hence $x = ay \in (A_0 \cap B)(A \cap B_0) = K$. So $C \cap L_0 = K$. For the right wing, an element $x = by$ of $C \cap R_0$ with $b \in B_0$ and $y \in A_0 \cap B$ has $b = xy^{-1} \in A$, since $x \in A$ and $y \in A_0 \subseteq A$; so $b \in A \cap B_0$ and $x \in (A \cap B_0)(A_0 \cap B) = K$. With $K \subseteq R_0$ from part 4 of the normality theorem, $C \cap R_0 = K$. $\blacksquare$

*Uses.* [[grp.homs.butterfly-normality]].
*Packaging.* Direct; double inclusion.

**Comparing the two proofs of the lemma.** They are one idea in two packagings. Dedekind's law is proved by exactly the chase of Proof B: an element $hm$ of $HM \cap J$ with $h \in H \le J$ has $m = h^{-1}(hm) \in J$. Proof A names the law and needs the products to be rearranged into the shape the law requires, which uses normality of $A_0$ in $A$ once more; Proof B needs no rearranging but has to be written out twice, once for each wing. What both make visible is where the containments $A_0 \le A$ and $B_0 \le B$ enter: they are what put the factor $A \cap B_0$ inside $C$, the hypothesis without which Dedekind's law fails ([[grp.homs.false-intersection-distributes]]).

<!-- unit: kind=proof id=grp.homs.butterfly.proof-diamond of=grp.homs.butterfly check=attacked -->
**Proof A of the butterfly lemma: the diamond, once for each wing.**

*Idea.* Inside the group $L$, the subgroup $C$ and the normal subgroup $L_0$ form a diamond; the lemma says that its top is $L$ and its bottom is $K$, so the second isomorphism theorem gives $L/L_0 \cong C/K$. The mirror configuration gives the right wing.

Work in the group $L$. By [[grp.homs.butterfly-normality]], part 3, $L_0$ is a normal subgroup of $L$ and $C$ is a subgroup of $L$. The second isomorphism theorem ([[grp.homs.second-isomorphism]]), applied in the group $L$ to the subgroup $H = C$ and the normal subgroup $N = L_0$, says that $\varphi : C/(C \cap L_0) \to CL_0/L_0$, $\varphi\big(x(C \cap L_0)\big) = xL_0$, is a well-defined isomorphism. By [[grp.homs.butterfly-body-meets-wings]], $CL_0 = L$ and $C \cap L_0 = K$. So $xK \mapsto xL_0$ is an isomorphism $C/K \to L/L_0$, which is statement 1. For $a \in A_0$ and $x \in C$, the coset $axL_0$ equals $xL_0$, because $ax = x(x^{-1}ax)$ and $x^{-1}ax \in A_0 \subseteq L_0$ (as $x \in A$ and $A_0 \trianglelefteq A$); and $\varphi$ sends $xK$ to it. So the inverse sends $axL_0$ to $xK$.

The mirror configuration has the same $C$ and the same $K$, and its left wing is $R/R_0$. Applied to it, the argument just given shows that $xK \mapsto xR_0$ is an isomorphism $C/K \to R/R_0$, which is statement 2. Composing the inverse of the first isomorphism with the second gives an isomorphism $L/L_0 \to R/R_0$, by [[grp.homs.isomorphism-equivalence]]; it sends $xL_0$ to $xK$ and then to $xR_0$, which is statement 3. $\blacksquare$

*Uses.* [[grp.homs.butterfly-normality]], [[grp.homs.butterfly-body-meets-wings]], [[grp.homs.second-isomorphism]], [[grp.homs.isomorphism-equivalence]].
*Packaging.* Direct: one theorem applied twice, the second time by symmetry.

<!-- unit: kind=proof id=grp.homs.butterfly.proof-kill-a0-first of=grp.homs.butterfly check=attacked -->
**Proof B of the butterfly lemma: divide by $A_0$ first.**

*Idea.* In $A/A_0$ the subgroup $A_0$ has collapsed, so the left wing becomes a quotient $P/P_0$ of images of $C$ and $A \cap B_0$. The body $C$ maps onto $P$, and the preimage of $P_0$ in $C$ is $K$. So both the wing and the body are copies of $P/P_0$.

Use the notation of Proof B of the normality theorem: $\pi : A \to A/A_0$ is the projection, $P = \pi(C)$ and $P_0 = \pi(A \cap B_0)$, and $\sigma : C \to P$ and $\rho : L \to P$ are the restrictions of $\pi$ to $C$ and to $L = A_0 C$, both taken with codomain $P$ (for $\rho$ this is allowed because $\pi(A_0 C) = \pi(C)$, as *The wing* shows). Only part 1 of the normality theorem is taken as known: $A \cap B_0 \trianglelefteq C$. Everything else the proof needs about the six subgroups is obtained on the way.

*The wing.* $L = A_0 C$ is the preimage of the subgroup $P = \pi(C)$ under $\pi$ ([[grp.homs.image-preimage-formulas]], part 1, which gives the product of $C$ with the kernel $A_0$ in either order), hence a subgroup of $A$ containing $A_0$ ([[grp.homs.preimage-of-subgroup]]); and $\rho$ maps $L$ onto $\pi(A_0 C) = \pi(C) = P$, with kernel $L \cap A_0 = A_0$. Likewise $L_0 = A_0(A \cap B_0) = \pi^{-1}(P_0)$ is a subgroup with $A_0 \le L_0 \le L$, and $\rho(L_0) = \pi(A \cap B_0) = P_0$. Since $A \cap B_0 \trianglelefteq C$, its image $P_0$ is normal in $\sigma(C) = P$ ([[grp.homs.image-of-normal-subgroup]], part 2). The correspondence along the surjection $\rho : L \to P$ ([[grp.homs.correspondence-for-surjections]], part 2), applied to $A_0 \le L_0 \le L$, now says: $L_0 \trianglelefteq L$, because $\rho(L_0) = P_0 \trianglelefteq P$, and

$$L/L_0 \cong P/P_0, \qquad \ell L_0 \mapsto \rho(\ell) P_0 .$$

*The body.* The map $\sigma : C \to P$ is a surjective homomorphism with kernel $A_0 \cap B$. The preimage of $P_0$ under it is $\sigma^{-1}(\sigma(A \cap B_0)) = (A \cap B_0)(A_0 \cap B) = (A_0 \cap B)(A \cap B_0) = K$ by [[grp.homs.image-preimage-formulas]], part 1, which gives the product with the kernel in either order; so no appeal to part 2 of the normality theorem is needed for the two orders to agree. As the preimage of a subgroup, $K$ is a subgroup of $C$ containing $\ker \sigma$ ([[grp.homs.preimage-of-subgroup]], part 1). Its image is $\sigma(\sigma^{-1}(P_0)) = P_0 \cap \operatorname{im}\sigma = P_0$ ([[grp.homs.image-preimage-formulas]], part 2). The correspondence along $\sigma$, applied to $\ker\sigma \le K \le C$, gives: $K \trianglelefteq C$ because $P_0 \trianglelefteq P$, and

$$C/K \cong P/P_0, \qquad xK \mapsto \sigma(x) P_0 .$$

*Together.* For $x \in C$, the first isomorphism sends $xK$ to $\sigma(x)P_0 = \rho(x)P_0$, and the inverse of the wing isomorphism sends this to $xL_0$. The composite $C/K \to L/L_0$, $xK \mapsto xL_0$, is an isomorphism ([[grp.homs.isomorphism-equivalence]]), which is statement 1; for $a \in A_0$, $\rho(ax) = \rho(x)$, so the inverse sends $axL_0$ to $xK$. The same argument in $B/B_0$, for the mirror configuration, gives statement 2, and statement 3 follows by composing as in Proof A. $\blacksquare$

*Uses.* [[grp.homs.butterfly-normality]] (part 1 only), [[grp.homs.canonical-projection]], [[grp.homs.image-preimage-formulas]], [[grp.homs.preimage-of-subgroup]], [[grp.homs.image-of-normal-subgroup]], [[grp.homs.correspondence-for-surjections]], [[grp.homs.isomorphism-equivalence]].
*Packaging.* Direct: transport to a quotient and back.

<!-- unit: kind=proof id=grp.homs.butterfly.proof-wing-to-wing of=grp.homs.butterfly check=attacked -->
**Proof C of the butterfly lemma: from wing to wing, with $C$ as a common set of representatives.**

*Idea.* The elements of $C$ represent every coset on both wings, and two of them represent the same coset on the left exactly when they do on the right, since both conditions say that they differ by an element of $K$. So "the coset of $x$ on the left" determines "the coset of $x$ on the right", and this is the isomorphism. The body quotient is never formed.

By [[grp.homs.butterfly-normality]], $L_0 \trianglelefteq L$ and $R_0 \trianglelefteq R$, so $L/L_0$ and $R/R_0$ are groups. By part 1 of [[grp.homs.butterfly-body-meets-wings]], every coset of $L_0$ in $L$ is $xL_0$ for some $x \in C$, and every coset of $R_0$ in $R$ is $xR_0$ for some $x \in C$. For $x, x' \in C$, the element $x^{-1}x'$ lies in $C$, so by [[grp.cosets.coset-equality]] and part 2 of the lemma

$$xL_0 = x'L_0 \iff x^{-1}x' \in C \cap L_0 = K = C \cap R_0 \iff xR_0 = x'R_0 . \qquad (\ast)$$

Define $\theta : L/L_0 \to R/R_0$ by $\theta(xL_0) = xR_0$ for $x \in C$.

- *Well defined.* Every coset of $L_0$ in $L$ has a representative in $C$, and if $xL_0 = x'L_0$ with $x, x' \in C$ then $xR_0 = x'R_0$ by $(\ast)$, read from left to right.
- *Injective.* If $xR_0 = x'R_0$ then $xL_0 = x'L_0$ by $(\ast)$, read from right to left.
- *Surjective.* Every coset of $R_0$ in $R$ is $xR_0 = \theta(xL_0)$ for some $x \in C$.
- *Homomorphism.* For $x, x' \in C$, the product $xx'$ lies in $C$, so $\theta(xL_0 \cdot x'L_0) = \theta(xx'L_0) = xx'R_0 = xR_0 \cdot x'R_0$.

So $\theta$ is an isomorphism, which is statement 3. The same chain $(\ast)$ with $K$ in the middle shows that $xK \mapsto xL_0$ and $xK \mapsto xR_0$ are well defined and injective; they are surjective by part 1 of the lemma and are homomorphisms for the same reason as $\theta$; this gives statements 1 and 2, except the last clause of statement 1. For that clause, let $a \in A_0$ and $x \in C$: then $ax = x(x^{-1}ax)$ with $x^{-1}ax \in A_0 \subseteq L_0$, because $x \in A$ and $A_0 \trianglelefteq A$; so $axL_0 = xL_0$, which is the image of $xK$, and the inverse of $xK \mapsto xL_0$ sends $axL_0$ to $xK$. $\blacksquare$

*Uses.* [[grp.homs.butterfly-normality]], [[grp.homs.butterfly-body-meets-wings]], [[grp.cosets.coset-equality]].
*Packaging.* Direct: an explicit map, checked to be well defined, bijective and multiplicative.

**Comparing the three proofs.** Proofs A and C are one idea, that $C$ is a common set of representatives for both wings with the same subgroup $K$ collapsed on each side (the lemma on the body and the wings). Proof A hands this to the second isomorphism theorem, one wing at a time, so the body quotient $C/K$ is the meeting point; Proof C unpacks it into one symmetric chain of equivalences and goes from wing to wing directly, and the well-definedness of $\theta$ and its injectivity are the two directions of the same chain. Proof B is a different idea. It does not use the lemma or Dedekind's law at all: by dividing by $A_0$ first, the wing turns into a quotient $P/P_0$ of images, and $K$ appears as the preimage of $P_0$, by the rule that going down and back up multiplies by the kernel. Proof B also proves, as a by-product, that $L$, $L_0$ and $K$ are subgroups and that $L_0 \trianglelefteq L$ and $K \trianglelefteq C$, from the single fact that $A \cap B_0 \trianglelefteq C$. Proofs A and C extend to the weaker hypothesis that $C$ normalises $A_0$ and $B_0$ (Exercise 16), once each appeal to $A_0 \trianglelefteq A$ is replaced by "$C$ normalises $A_0$", and each appeal to $B_0 \trianglelefteq B$ by "$C$ normalises $B_0$": every such appeal, in them, in Proof A of the normality theorem and in either proof of the lemma on the body and the wings, either conjugates $A_0$ or $B_0$ by an element of $C$ or permutes $A_0$ or $B_0$ with a subgroup of $C$, and a subgroup that normalises $A_0$ permutes with it; Proof B needs $A/A_0$ to be a group, and reaches the weaker hypothesis only after $A$ and $B$ are replaced by $A_0 C$ and $B_0 C$ (Exercise 16).

## Examples and false neighbours

<!-- unit: kind=example id=grp.homs.eg-butterfly-sign-in-s4 check=attacked,script -->
**Example (the sign, seen twice).** In $S_4$ let $A = S_4$ and $A_0 = V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, which is normal in $S_4$ ([[grp.zoo.eg-v4-normal-in-s4]]). Let $B$ be the six permutations fixing $4$ and $B_0 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, of index $2$ in $B$ and so normal in $B$.

- $C = A \cap B = B$, the copy of $S_3$ fixing $4$.
- $A_0 \cap B = \lbrace e \rbrace$, since no element of $V_4$ other than $e$ fixes $4$; and $A \cap B_0 = B_0$.
- $K = \lbrace e \rbrace B_0 = B_0$.
- $L = V_4 B$. The product of $V_4$ with $B$ has $4 \cdot 6 / 1 = 24$ elements, so $L = S_4$. $L_0 = V_4 B_0$ has $4 \cdot 3 = 12$ elements, all of them even permutations (products of even permutations), so $L_0 = A_4$.
- $R = B_0 B = B$ and $R_0 = B_0 \lbrace e \rbrace = B_0$.

So the left wing is $S_4/A_4$, the body is $B/B_0$, and the right wing is $B/B_0$ again: all three have order $2$. The isomorphism $C/K \to L/L_0$ of the lemma sends $(1\,2)B_0$ to $(1\,2)A_4$, the coset of odd permutations. The two wings sit on different subgroups: $L = S_4$ and $R = S_3$, $L_0 = A_4$ and $R_0 = B_0 = A_3$. Both wings are the sign: on $S_4$ on the left and on $S_3$ on the right.

<!-- unit: kind=example id=grp.homs.eg-butterfly-two-sylows-in-s4 check=attacked,script -->
**Example (two Sylow $2$-subgroups of $S_4$, and a wing that collapses).** Let $P$ be the symmetries of the square with corners $1, 2, 3, 4$ in order (the group $A$ of Case 2 of the pair), and $Q$ the symmetries of the square with corners $1, 2, 4, 3$ in order:

$$Q = \lbrace e,\ (1\,2\,4\,3),\ (1\,4)(2\,3),\ (1\,3\,4\,2),\ (1\,4),\ (2\,3),\ (1\,2)(3\,4),\ (1\,3)(2\,4) \rbrace .$$

Both have order $8$, and $P \cap Q = V_4$. The centre of $P$ is $\lbrace e, (1\,3)(2\,4) \rbrace$ and the centre of $Q$ is $\lbrace e, (1\,4)(2\,3) \rbrace$; the centre of a group is a normal subgroup of it ([[grp.cosets.centre]]).

*First choice.* $A = Q$, $A_0 = Z(Q) = \lbrace e, (1\,4)(2\,3) \rbrace$, $B = P$, $B_0 = \lbrace e \rbrace$. Then $C = V_4$, $A_0 \cap B = A_0$ (because $(1\,4)(2\,3) \in P$), $A \cap B_0 = \lbrace e \rbrace$, and $K = A_0$. Further $L = A_0 V_4 = V_4$, $L_0 = A_0$, $R = V_4$ and $R_0 = A_0$. The body and the two wings are all $V_4 / \lbrace e, (1\,4)(2\,3) \rbrace$, of order $2$: here the middle subgroup $K$ is not trivial, and it is what is divided out on all three edges.

*Second choice.* Keep $A$ and $A_0$, and take $B_0 = Z(P) = \lbrace e, (1\,3)(2\,4) \rbrace$ instead. Now $A \cap B_0 = B_0$ (because $(1\,3)(2\,4) \in Q$), so $K = A_0 B_0 = V_4 = C$, and the body is trivial. By the lemma both wings are trivial too, and indeed $L_0 = A_0 B_0 = V_4 = L$ and $R_0 = B_0 A_0 = V_4 = R$. A wing is trivial exactly when $C = K$, that is, when every element of $A \cap B$ is a product of an element of $A_0 \cap B$ and an element of $A \cap B_0$.

<!-- unit: kind=example id=grp.homs.eg-butterfly-gcd-lcm check=attacked -->
**Example (the integers: an identity of gcd and lcm).** In $\mathbb{Z}$ let $A = a\mathbb{Z} \supseteq A_0 = a'\mathbb{Z}$ and $B = b\mathbb{Z} \supseteq B_0 = b'\mathbb{Z}$, with positive integers $a \mid a'$ and $b \mid b'$. With $m\mathbb{Z} \cap n\mathbb{Z} = \operatorname{lcm}(m,n)\mathbb{Z}$ and $m\mathbb{Z} + n\mathbb{Z} = \gcd(m,n)\mathbb{Z}$ ([[grp.foundations.lattice-of-z]]):

$$\begin{aligned} C &= \operatorname{lcm}(a,b)\mathbb{Z}, & K &= \gcd\big(\operatorname{lcm}(a',b),\ \operatorname{lcm}(a,b')\big)\mathbb{Z}, \\ L &= \gcd\big(a', \operatorname{lcm}(a,b)\big)\mathbb{Z}, & L_0 &= \gcd\big(a', \operatorname{lcm}(a,b')\big)\mathbb{Z}, \\ R &= \gcd\big(b', \operatorname{lcm}(a,b)\big)\mathbb{Z}, & R_0 &= \gcd\big(b', \operatorname{lcm}(a',b)\big)\mathbb{Z}. \end{aligned}$$

For positive $m \mid n$ the quotient $m\mathbb{Z}/n\mathbb{Z}$ has order $n/m$. So the butterfly lemma, read as an equality of orders, is the identity

$$\frac{\gcd\big(a', \operatorname{lcm}(a,b')\big)}{\gcd\big(a', \operatorname{lcm}(a,b)\big)} \;=\; \frac{\gcd\big(\operatorname{lcm}(a',b),\ \operatorname{lcm}(a,b')\big)}{\operatorname{lcm}(a,b)} \;=\; \frac{\gcd\big(b', \operatorname{lcm}(a',b)\big)}{\gcd\big(b', \operatorname{lcm}(a,b)\big)}$$

for all positive integers with $a \mid a'$ and $b \mid b'$. Case 1 of the pair is $a, a', b, b' = 2, 8, 3, 12$, where all three numbers are $2$. Exercise 15 finds what the common value is, one prime at a time.

<!-- unit: kind=false-statement id=grp.homs.false-butterfly-without-normality check=attacked,script -->
**False: "the butterfly lemma holds when $A_0$ is only a subgroup of $A$" (the hypothesis $A_0 \trianglelefteq A$, dropped).**

*Why it is tempting.* The statement of the lemma mentions only products and intersections, which make sense for any subgroups; and in an abelian group every subgroup is normal, so the examples one tries first never test the hypothesis.

*Witness 1: $L$ is not a subgroup.* $G = A = S_3$, $A_0 = \lbrace e, (1\,2) \rbrace$, $B = \lbrace e, (1\,3) \rbrace$, $B_0 = \lbrace e \rbrace$. Then $C = A \cap B = B$, and

$$L = A_0 C = \lbrace e,\ (1\,2),\ (1\,3),\ (1\,2)(1\,3) \rbrace = \lbrace e,\ (1\,2),\ (1\,3),\ (1\,3\,2) \rbrace$$

has $4$ elements, and $4$ does not divide $6$, so $L$ is not a subgroup of $S_3$ ([[grp.cosets.lagrange]]).

*Witness 2: $L$ is a subgroup but $L_0$ is not normal in it.* $G = A = S_3$, $A_0 = \lbrace e, (1\,2) \rbrace$, $B = S_3$, $B_0 = \lbrace e \rbrace$. Then $C = S_3$, $L = A_0 S_3 = S_3$ and $L_0 = A_0$, and $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3) \notin A_0$; so $L_0$ is not normal in $L$ and $L/L_0$ is not a group. The bottom of the body, $K = (A_0 \cap B)\lbrace e \rbrace = A_0$, is not normal in $C = S_3$ either.

*Where the argument fails.* In Proof A of the normality theorem, at the first use of $A_0 \trianglelefteq A$: for $x \in C$ and $y \in A_0$ the conjugate $xyx^{-1}$ need not lie in $A_0$. In Witness 1, $C$ does not normalise $A_0$, so the product $A_0 C$ is not a subgroup; in Witness 2, $C = S_3$ does not normalise $A_0$ or $A_0 \cap B$. What the proofs need is exactly that $C$ normalises $A_0$ and $B_0$ (Exercise 16), and in both witnesses that fails. The hypothesis $B_0 \trianglelefteq B$ is needed for the same reason, by the mirror witnesses.

<!-- unit: kind=false-statement id=grp.homs.false-intersection-distributes check=attacked,script -->
**False: "for subgroups $X, Y, Z$ of a group, $X \cap YZ = (X \cap Y)(X \cap Z)$."**

*Why it is tempting.* Proof A of the lemma on the body and the wings computes $C \cap A_0(A \cap B_0)$ as $(C \cap A_0)(C \cap (A \cap B_0))$, which looks like an instance of this rule; and for sets, intersection does distribute over union.

*Witness.* Let $V_4 = \lbrace e, a, b, ab \rbrace$ be the Klein four-group, in which $a$, $b$ and $ab$ have order $2$ ([[grp.zoo.v4]]). Take $X = \lbrace e, ab \rbrace$, $Y = \lbrace e, a \rbrace$ and $Z = \lbrace e, b \rbrace$. Then $YZ = \lbrace e, a, b, ab \rbrace = V_4$, so $X \cap YZ = X$, which has two elements; but $X \cap Y = X \cap Z = \lbrace e \rbrace$, so the right side is $\lbrace e \rbrace$.

*Where the argument fails.* An element $ab$ of $X \cap YZ$ is a product of an element of $Y$ and an element of $Z$, but neither factor need lie in $X$. The rule that is true is Dedekind's law ([[grp.cosets.dedekind-law]]): if $Z \le X$ then $X \cap YZ = (X \cap Y)Z$, since then from $x = yz \in X$ and $z \in X$ one gets $y = xz^{-1} \in X$. In the butterfly the factor $A \cap B_0$ lies inside $C$, which is exactly the containment Dedekind's law asks for.

<!-- unit: kind=false-statement id=grp.homs.false-butterfly-denominator check=attacked,script -->
**False: "the bottom of the body is $A_0 \cap B_0$."**

*Why it is tempting.* The top of the body is $A \cap B$; intersecting the two smaller subgroups looks like the natural bottom, and $A_0 \cap B_0$ does lie in $K$ (it lies in both $A_0 \cap B$ and $A \cap B_0$).

*Witness.* Case 1 of the pair: $\mathbb{Z}$ with $A = 2\mathbb{Z}$, $A_0 = 8\mathbb{Z}$, $B = 3\mathbb{Z}$, $B_0 = 12\mathbb{Z}$. Then $K = 24\mathbb{Z} + 12\mathbb{Z} = 12\mathbb{Z}$, while $A_0 \cap B_0 = 24\mathbb{Z}$. The quotient $C/(A_0 \cap B_0) = 6\mathbb{Z}/24\mathbb{Z}$ has order $4$, while both wings have order $2$.

*Where the argument fails.* The bottom of the body must be $C \cap L_0$, the set of elements of $C$ that the left wing collapses, and $C \cap L_0$ contains all of $A_0 \cap B$ and all of $A \cap B_0$, not only their intersection. Exercise 12 shows how $A_0 \cap B_0$ does enter: in the orders, $|K| = |A_0 \cap B|\,|A \cap B_0| / |A_0 \cap B_0|$.

<!-- unit: kind=false-statement id=grp.homs.false-wing-is-whole-quotient check=attacked,script -->
**False: "the wing $L/L_0$ is isomorphic to $A/A_0$, and the wing $R/R_0$ to $B/B_0$; so the lemma says $A/A_0 \cong B/B_0$."**

*Why it is tempting.* In Case 2 of the pair both wings are the whole quotients, $A/A_0$ on the left and $B/B_0$ on the right; in the sign example the right wing is all of $B/B_0$. The picture also puts $L$ just below $A$ and $L_0$ just above $A_0$.

*Witness.* Case 1 of the pair: $A/A_0 = 2\mathbb{Z}/8\mathbb{Z}$ and $B/B_0 = 3\mathbb{Z}/12\mathbb{Z}$ have order $4$, and both wings have order $2$. In the sign example, $A/A_0 = S_4/V_4$ has order $6$ and $B/B_0 = S_3/A_3$ has order $2$, so $A/A_0$ and $B/B_0$ are not isomorphic at all.

*Where the argument fails.* $L$ is only the part $A_0(A \cap B)$ of $A$ that $B$ can see, and $L_0$ is the part $A_0(A \cap B_0)$ that $B_0$ can see. The lemma compares the slice of $A/A_0$ between $L_0$ and $L$ with the slice of $B/B_0$ between $R_0$ and $R$, never the whole quotients. Schreier's theorem does not compare the whole quotients either: it cuts each $A/A_0$ into slices, one for each step of the other series, and matches slices with slices ([[grp.series.schreier-refinement]]).

<!-- unit: kind=false-statement id=grp.homs.false-lower-wing-normal-in-a check=attacked,script -->
**False: "$L_0$ and $K$ are normal in $A$."**

*Why it is tempting.* $A_0$ is normal in $A$, and $L_0$ is $A_0$ enlarged by $A \cap B_0$, where $B_0$ is normal in $B$; normality of each factor seems to pass to the product.

*Witness.* $G = A = S_3$, $A_0 = \lbrace e \rbrace$, $B = B_0 = \lbrace e, (1\,2) \rbrace$. Then $C = A \cap B = \lbrace e, (1\,2) \rbrace$, and $A \cap B_0 = C$ since $B_0 = B$; $K = \lbrace e \rbrace \lbrace e, (1\,2) \rbrace = \lbrace e, (1\,2) \rbrace$ and $L_0 = K$. But $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3)$, so neither is normal in $A = S_3$. Here $L = C$, so the wing is trivial and the lemma holds; only the stronger claim fails.

*Where the argument fails.* At the step "$A \cap B_0 \trianglelefteq A$ because $B_0 \trianglelefteq B$". What is true is that $A \cap B_0$ is normal in $C = A \cap B$ (part 1 of the normality theorem), because the elements of $C$ lie in $B$ and so normalise $B_0$; an element of $A$ outside $B$ has no reason to normalise $A \cap B_0$. When $A$, $A_0$, $B$ and $B_0$ are all normal in $G$, on the other hand, every subgroup of the picture is normal in $G$ (Exercise 6).

## Exercises

<!-- unit: kind=exercise id=x.grp.homs.butterfly.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $\mathbb{Z}$ let $A = 3\mathbb{Z}$, $A_0 = 36\mathbb{Z}$, $B = 10\mathbb{Z}$ and $B_0 = 40\mathbb{Z}$. Find $A \cap B$, $(A_0 \cap B) + (A \cap B_0)$, $A_0 + (A \cap B)$, $A_0 + (A \cap B_0)$, $B_0 + (A \cap B)$ and $B_0 + (A_0 \cap B)$, each in the form $m\mathbb{Z}$, and the orders of the three quotients of the butterfly lemma. Compare them with the orders of $A/A_0$ and $B/B_0$.

<details>
<summary>Solution</summary>

**Answer.** $C = 30\mathbb{Z}$, $K = 60\mathbb{Z}$, $L = 6\mathbb{Z}$, $L_0 = 12\mathbb{Z}$, $R = 10\mathbb{Z}$, $R_0 = 20\mathbb{Z}$. The three quotients $6\mathbb{Z}/12\mathbb{Z}$, $30\mathbb{Z}/60\mathbb{Z}$ and $10\mathbb{Z}/20\mathbb{Z}$ have order $2$; $A/A_0$ has order $12$ and $B/B_0$ has order $4$.

Use $m\mathbb{Z} \cap n\mathbb{Z} = \operatorname{lcm}(m,n)\mathbb{Z}$ and $m\mathbb{Z} + n\mathbb{Z} = \gcd(m,n)\mathbb{Z}$. Then $C = \operatorname{lcm}(3, 10)\mathbb{Z} = 30\mathbb{Z}$; $A_0 \cap B = \operatorname{lcm}(36, 10)\mathbb{Z} = 180\mathbb{Z}$; $A \cap B_0 = \operatorname{lcm}(3, 40)\mathbb{Z} = 120\mathbb{Z}$; $K = \gcd(180, 120)\mathbb{Z} = 60\mathbb{Z}$; $L = \gcd(36, 30)\mathbb{Z} = 6\mathbb{Z}$; $L_0 = \gcd(36, 120)\mathbb{Z} = 12\mathbb{Z}$; $R = \gcd(40, 30)\mathbb{Z} = 10\mathbb{Z}$; $R_0 = \gcd(40, 180)\mathbb{Z} = 20\mathbb{Z}$. For positive $m \mid n$, $m\mathbb{Z}/n\mathbb{Z}$ has order $n/m$: so the orders are $12/6 = 60/30 = 20/10 = 2$, while $36/3 = 12$ and $40/10 = 4$. Here $R = B$ but $R_0 = 20\mathbb{Z} \ne B_0 = 40\mathbb{Z}$, so each wing is a proper slice: of order $2$ in $A/A_0$, of order $12$, and of order $2$ in $B/B_0$, of order $4$.

**Techniques.** None from the registry. The six subgroups are read off from the gcd and lcm rules for subgroups of $\mathbb{Z}$.

**Where else.** The same computation in general is [[grp.homs.eg-butterfly-gcd-lcm]], and the pattern behind the answer is found in Exercise 15. The lattice of subgroups of $\mathbb{Z}$ is [[grp.foundations.lattice-of-z]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** In $A_4$ let $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ and $T = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$.

(a) Take $A = A_4$, $A_0 = V_4$, $B = T$, $B_0 = \lbrace e \rbrace$. Check the hypotheses of the butterfly lemma, find the six subgroups $C, K, L, L_0, R, R_0$, and name the three quotients.
(b) The same with $B_0 = T$.
(c) Take $A = A_4$ and $A_0 = \lbrace e, (1\,2)(3\,4) \rbrace$. Is there a choice of $B_0 \trianglelefteq B \le A_4$ for which the hypotheses of the butterfly lemma are satisfied?

<details>
<summary>Solution</summary>

**Answer.** (a) $C = T$, $K = \lbrace e \rbrace$, $L = A_4$, $L_0 = V_4$, $R = T$, $R_0 = \lbrace e \rbrace$; the quotients are $A_4/V_4$, $T/\lbrace e \rbrace$ and $T/\lbrace e \rbrace$, all of order $3$. (b) $C = K = T$, $L = L_0 = A_4$, $R = R_0 = T$: all three quotients are trivial. (c) No: $A_0$ is not normal in $A_4$, whatever $B$ and $B_0$ are.

(a) $V_4$ is normal in $A_4$: it is normal in $S_4$, and conjugation by an element of $A_4$ is conjugation by an element of $S_4$. The trivial subgroup is normal in $T$. $C = A_4 \cap T = T$. $A_0 \cap B = V_4 \cap T = \lbrace e \rbrace$, because a common subgroup has order dividing $4$ and $3$. $A \cap B_0 = \lbrace e \rbrace$, so $K = \lbrace e \rbrace$. $L = V_4 T$ has $4 \cdot 3 / 1 = 12$ elements, so $L = A_4$; $L_0 = V_4$; $R = T$ and $R_0 = \lbrace e \rbrace$. The lemma gives $A_4/V_4 \cong T$, by $x\lbrace e \rbrace \mapsto xV_4$ for $x \in T$.

(b) Now $A \cap B_0 = T$, so $K = \lbrace e \rbrace T = T = C$ and the body is trivial; $L_0 = V_4 T = A_4 = L$ and $R_0 = T\lbrace e \rbrace = T = R$.

(c) $(1\,2\,3)(1\,2)(3\,4)(1\,2\,3)^{-1}$ is obtained by replacing each entry of $(1\,2)(3\,4)$ by its image under $(1\,2\,3)$, which gives $(2\,3)(1\,4) = (1\,4)(2\,3) \notin A_0$. So $A_0$ is not normal in $A_4$ and the hypotheses fail. The conclusion can still hold for some $B$: for $B = V_4$ and $B_0 = \lbrace e \rbrace$ one finds $C = L = R = V_4$ and $K = L_0 = R_0 = A_0$, all six are subgroups, and the three quotients are the same group $V_4/A_0$ of order $2$. Exercise 16 explains when this happens.

**Techniques.** [[tech.slide-across-the-diamond]], [[tech.multiply-by-a-normal-subgroup]]. In (a) the order of $V_4T$ is $|V_4||T|/|V_4 \cap T|$; and with $B_0$ trivial and $C = T$, the lemma is the diamond of $T$ and $V_4$ inside $A_4$: the image of $T$ in $A_4/V_4$ is a copy of $T/(T \cap V_4) = T$.

**Where else.** The same diamond identifies $S_4/V_4$ with $S_3$ ([[grp.homs.eg-s4-modulo-v4]]); Exercise 11 shows that the second isomorphism theorem is always the case $B_0 = \lbrace e \rbrace$, $A = G$ of the lemma.

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** Let $D_6 = \langle r, s \rangle$ be the dihedral group of order $12$, with $r^6 = s^2 = e$ and $srs^{-1} = r^{-1}$, whose elements are $r^i$ and $r^i s$ for $0 \le i \le 5$. Let $A = D_6$, $A_0 = \lbrace e, r^2, r^4 \rbrace$, $B = \lbrace e, r^3, s, r^3 s \rbrace$.

(a) With $B_0 = \lbrace e, s \rbrace$: check the hypotheses, list the elements of $C$, $K$, $L$, $L_0$, $R$ and $R_0$, and give the isomorphism $C/K \to L/L_0$ explicitly.
(b) The same with $B_0 = \lbrace e, r^3 \rbrace$.

<details>
<summary>Solution</summary>

**Answer.** (a) $C = B$, $K = \lbrace e, s \rbrace$, $L = D_6$, $L_0 = \lbrace e, r^2, r^4, s, r^2 s, r^4 s \rbrace$, $R = B$, $R_0 = \lbrace e, s \rbrace$; the isomorphism sends $K$ to $L_0$ and $r^3 K$ to $r^3 L_0 = rL_0$. (b) $C = B$, $K = \lbrace e, r^3 \rbrace$, $L = D_6$, $L_0 = \langle r \rangle$, $R = B$, $R_0 = \lbrace e, r^3 \rbrace$; the isomorphism sends $sK$ to $sL_0$, the set of the six reflections.

*Hypotheses.* $sr^2s^{-1} = r^{-2} = r^4$, and $r$ commutes with $r^2$, so conjugation by $r$ and by $s$ maps $A_0$ onto itself. The elements that do so form a subgroup, the normaliser of $A_0$ ([[grp.cosets.normaliser]]), which therefore contains $\langle r, s \rangle = D_6$; so $A_0 \trianglelefteq D_6$. $B$ is a subgroup: $r^3$ is central, because $sr^3s^{-1} = r^{-3} = r^3$; so $(r^3s)^2 = r^3 r^3 s s = e$ and the products of $r^3$, $s$ and $r^3s$ stay in $B$. $B$ is abelian of order $4$, so each of its subgroups is normal in it.

(a) $C = D_6 \cap B = B$. $A_0 \cap B = \lbrace e \rbrace$, since $r^2, r^4 \notin B$. $A \cap B_0 = \lbrace e, s \rbrace$, so $K = \lbrace e, s \rbrace$. $L = A_0 B$ has $3 \cdot 4 / 1 = 12$ elements, so $L = D_6$. $L_0 = A_0 \lbrace e, s \rbrace = \lbrace e, r^2, r^4, s, r^2s, r^4s \rbrace$. $R = \lbrace e, s \rbrace B = B$ and $R_0 = \lbrace e, s \rbrace \lbrace e \rbrace = \lbrace e, s \rbrace$. The body $C/K$ has the cosets $K$ and $r^3K = \lbrace r^3, r^3s \rbrace$. Its image is $r^3L_0$, which equals $rL_0$ because $r^3 = r \cdot r^2$ with $r^2 \in L_0$; it is the coset of $L_0$ other than $L_0$, since $r^3 \notin L_0$.

(b) Now $A \cap B_0 = \lbrace e, r^3 \rbrace$, so $K = \lbrace e, r^3 \rbrace$; $L = D_6$ as before; $L_0 = A_0 \lbrace e, r^3 \rbrace = \lbrace e, r, r^2, r^3, r^4, r^5 \rbrace = \langle r \rangle$, because $r^2 r^3 = r^5$, $r^4 r^3 = r$, and so on; $R = B$ and $R_0 = \lbrace e, r^3 \rbrace$. The coset $sK = \lbrace s, r^3s \rbrace$ goes to $sL_0$, the six reflections.

In both parts the three quotients have order $2$, and the right wing coincides with the body because $B_0 \le C$ and $A_0 \cap B = \lbrace e \rbrace$.

**Techniques.** [[tech.check-on-generators]], [[tech.multiply-by-a-normal-subgroup]]. Normality of $A_0$ is checked on the generators $r$ and $s$, which lie in the normaliser of $A_0$, a subgroup; the orders of $L$ and $L_0$ are read off as $|A_0||Y|/|A_0 \cap Y|$ for the subgroups $Y$ that normalise $A_0$; the other subgroups are computed from their definitions.

**Where else.** The normal subgroups of $D_n$ used here are listed in [[grp.zoo.dn-normal-subgroups]]; the subgroup $L_0$ of (a) is one of the two dihedral subgroups of order $6$ in $D_6$ ([[grp.zoo.dn-subgroups]]).

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Let $Z_{36} = \mathbb{Z}/36\mathbb{Z}$, written additively, and write $\langle d \rangle$ for the subgroup generated by the class of $d$. Take $A = Z_{36}$, $A_0 = \langle 9 \rangle$, $B = \langle 2 \rangle$ and $B_0 = \langle 12 \rangle$. Find each of the six subgroups of the butterfly lemma in the form $\langle d \rangle$ with $d$ a divisor of $36$, the orders of the three quotients, and an element of $A \cap B$ whose coset generates each of them.

<details>
<summary>Solution</summary>

**Answer.** $C = \langle 2 \rangle$, $K = \langle 6 \rangle$, $L = \langle 1 \rangle = Z_{36}$, $L_0 = \langle 3 \rangle$, $R = \langle 2 \rangle$, $R_0 = \langle 6 \rangle$. The three quotients have order $3$, and the class of $2$ generates each.

The subgroups of $Z_{36}$ correspond to the subgroups of $\mathbb{Z}$ containing $36\mathbb{Z}$, which are $d\mathbb{Z}$ for the divisors $d$ of $36$; $d\mathbb{Z}$ corresponds to $\langle d \rangle$, of order $36/d$, and intersections and sums correspond to intersections and sums ([[grp.homs.correspondence]]). So for divisors $d, d'$ of $36$, $\langle d \rangle \cap \langle d' \rangle = \langle \operatorname{lcm}(d, d') \rangle$ and $\langle d \rangle + \langle d' \rangle = \langle \gcd(d, d') \rangle$. Every subgroup is normal, because $Z_{36}$ is abelian.

$C = \langle \operatorname{lcm}(1, 2) \rangle = \langle 2 \rangle$; $A_0 \cap B = \langle \operatorname{lcm}(9, 2) \rangle = \langle 18 \rangle$; $A \cap B_0 = \langle 12 \rangle$; $K = \langle \gcd(18, 12) \rangle = \langle 6 \rangle$; $L = \langle \gcd(9, 2) \rangle = \langle 1 \rangle$; $L_0 = \langle \gcd(9, 12) \rangle = \langle 3 \rangle$; $R = \langle \gcd(12, 2) \rangle = \langle 2 \rangle$; $R_0 = \langle \gcd(12, 18) \rangle = \langle 6 \rangle$. The orders are $|L/L_0| = 36/12 = 3$, $|C/K| = 18/6 = 3$ and $|R/R_0| = 3$. The class of $2$ lies in $C$, and it lies neither in $\langle 3 \rangle$ nor in $\langle 6 \rangle$, so its coset is not the identity in any of the three quotients, each of which has prime order $3$; so it generates each.

**Techniques.** None from the registry. The subgroups are read off through the correspondence with subgroups of $\mathbb{Z}$.

**Where else.** The correspondence theorem used to list the subgroups is [[grp.homs.correspondence]]; the same lattice of divisors appears in [[grp.foundations.subgroup-lattice-of-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.05 form=true-false marking=rule level=1 check=attacked -->
**Exercise 5.** In a butterfly configuration ($A_0 \trianglelefteq A \le G$, $B_0 \trianglelefteq B \le G$), true or false?

(a) If $A \cap B \subseteq A_0$, then both wings are trivial.
(b) The subgroups $A_0(A \cap B)$ and $B_0(A \cap B)$ are always isomorphic.
(c) The left wing is trivial if and only if the right wing is trivial.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) If $C \subseteq A_0$ then $C = A_0 \cap C = A_0 \cap B$ (as $A_0 \le A$), so $C = A_0 \cap B \subseteq K \subseteq C$ and $K = C$. The body $C/K$ is trivial, and by [[grp.homs.butterfly]] both wings are isomorphic to it.

(b) Case 2 of the opening pair: $A_0(A \cap B) = A$ has order $8$ and $B_0(A \cap B) = B$ has order $6$. Groups of different orders are not isomorphic. Only the quotients match.

(c) Both wings are isomorphic to the body $C/K$ by [[grp.homs.butterfly]], so each is trivial exactly when $C = K$.

**Techniques.** None from the registry. Each part applies the lemma or reads a witness off the opening pair.

**Where else.** The condition $C = K$ for trivial wings is the one met in the second choice of [[grp.homs.eg-butterfly-two-sylows-in-s4]]; that it does not force $C$ into $A_0$ or $B_0$ is Exercise 6(a).

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.06 form=true-false marking=rule level=2 check=attacked -->
**Exercise 6.** True or false? Give a proof or a witness.

(a) In a butterfly configuration in which both wings are trivial, $A \cap B \subseteq A_0$ or $A \cap B \subseteq B_0$.
(b) If $A$, $A_0$, $B$ and $B_0$ are all normal in $G$ (with $A_0 \le A$ and $B_0 \le B$), then all twelve subgroups of the butterfly picture are normal in $G$.
(c) If $A_0 \trianglelefteq G$ and $B_0 \trianglelefteq G$, with $A_0 \le A$ and $B_0 \le B$ but $A$ and $B$ arbitrary subgroups, then $A_0(A \cap B_0) \trianglelefteq G$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False.

(a) Let $V_4 = \lbrace e, a, b, ab \rbrace$ be the Klein four-group, $A = B = V_4$, $A_0 = \lbrace e, a \rbrace$ and $B_0 = \lbrace e, b \rbrace$; all subgroups are normal because $V_4$ is abelian. Then $C = V_4$, $A_0 \cap B = A_0$, $A \cap B_0 = B_0$ and $K = A_0 B_0 = V_4 = C$, so both wings are trivial (indeed $L_0 = A_0 B_0 = V_4 = L$). But $V_4$ lies in neither $A_0$ nor $B_0$.

(b) Intersections of normal subgroups are normal, and the product of two normal subgroups is a normal subgroup ([[grp.cosets.normal-intersection-and-product]]). $C$, $A_0 \cap B$ and $A \cap B_0$ are intersections of normal subgroups; $K$, $L$, $L_0$, $R$ and $R_0$ are products of two of these or of $A_0$, $B_0$ with one of them. So all twelve are normal in $G$.

(c) $G = S_3$, $A = \lbrace e, (1\,2) \rbrace$, $A_0 = \lbrace e \rbrace$, $B = B_0 = S_3$. Then $A_0$ and $B_0$ are normal in $G$, and $A_0(A \cap B_0) = A = \lbrace e, (1\,2) \rbrace$, which is not normal: $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3)$.

**Techniques.** [[tech.search-the-small-groups-first]]. The witnesses in (a) and (c) were found in the two smallest groups that could serve: $V_4$, the smallest group with two different subgroups of order $2$ whose product is the whole group, and $S_3$, the smallest group with a subgroup that is not normal.

**Where else.** Case (b) is the setting of chief series, where every term is normal in $G$ ([[grp.series.chief-series]]); the product of normal subgroups is also used in [[grp.cosets.normal-lattice-modular]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.07 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 7.** Find a butterfly configuration in which the bottom of the body, $K = (A_0 \cap B)(A \cap B_0)$, is normal in neither $A$ nor $B$.

<details>
<summary>Solution</summary>

**Answer.** In $S_4$, let $A = A_0$ be the six permutations fixing $2$, and $B = B_0$ the six permutations fixing $4$.

The hypotheses hold, since every group is normal in itself. $A \cap B$ consists of the permutations fixing $2$ and $4$, namely $e$ and $(1\,3)$. Here $A_0 \cap B = A \cap B_0 = A \cap B$, so $K = \lbrace e, (1\,3) \rbrace$. Conjugating $(1\,3)$ by $(1\,4) \in A$ gives $(4\,3)$, by replacing each entry by its image, and $(3\,4) \notin K$; so $K$ is not normal in $A$. Conjugating by $(1\,2) \in B$ gives $(2\,3) \notin K$; so $K$ is not normal in $B$.

There is no witness in $S_3$ or in $D_4$, where $K$ is always normal in $A$ or in $B$; the check script also confirms this by trying every configuration in those groups. If $A = B$, then $K \trianglelefteq C = A$ by part 2 of [[grp.homs.butterfly-normality]]. If $A \ne B$, one of them is a proper subgroup, of order at most $3$ in $S_3$ and at most $4$ in $D_4$, since its order is a proper divisor of $6$ or of $8$ ([[grp.cosets.lagrange]]). That one is abelian: a group of order $1$ is trivial, and a group of order $2$ or $3$ is cyclic ([[grp.cosets.prime-order-cyclic]]); in a group of order $4$ every element has order $1$, $2$ or $4$ ([[grp.cosets.order-of-element-divides]]), so either some element has order $4$ and the group is cyclic, or $x^2 = e$ for every $x$ and the group is abelian ([[grp.foundations.exponent-two-abelian]]). Every subgroup of an abelian group is normal in it, and $K \le C$ lies in both $A$ and $B$; so $K$ is normal in whichever of $A$, $B$ is abelian.

**Techniques.** [[tech.search-the-small-groups-first]]. After $S_3$ and $D_4$ give nothing, the next standard group, $S_4$, has two copies of $S_3$ meeting in a subgroup of order $2$, which is what is needed.

**Where else.** That $K$ is always normal in $C$ but no more is part 2 of [[grp.homs.butterfly-normality]]; the same phenomenon, normality only relative to an intermediate subgroup, is [[grp.cosets.false-normality-transitive]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** In a butterfly configuration, write $C = A \cap B$, $L_0 = A_0(A \cap B_0)$ and $K = (A_0 \cap B)(A \cap B_0)$. The lines below, in the wrong order, prove that $C \cap L_0 \subseteq K$. Put the lines that belong in the right order, and name the lines that do not belong.

- (P) Then $a = xy^{-1}$.
- (Q) Hence $x = ay$ with $a \in A_0 \cap B$ and $y \in A \cap B_0$, so $x \in K$.
- (R) Let $x \in C \cap L_0$.
- (S) Since $x \in B$ and $y \in B_0 \le B$, the product $xy^{-1}$ lies in $B$; and $a \in A_0$, so $a \in A_0 \cap B$.
- (T) Since $x \in L_0$, there are $a \in A_0$ and $y \in A \cap B_0$ with $x = ay$.
- (U) Since $B_0 \trianglelefteq B$, the element $a$ lies in $B_0$.
- (V) Since $A_0 \trianglelefteq A$, also $x = ya'$ for some $a' \in A_0$.

<details>
<summary>Solution</summary>

**Answer.** R, T, P, S, Q. Lines U and V do not belong.

R introduces $x$; T writes it as a product, which introduces $a$ and $y$; P solves for $a$; S uses P to place $a$ in $B$; Q concludes.

Line U is false in general. In the first choice of [[grp.homs.eg-butterfly-two-sylows-in-s4]], with $A_0 = \lbrace e, (1\,4)(2\,3) \rbrace$ and $B_0 = \lbrace e \rbrace$, the element $x = (1\,4)(2\,3)$ lies in $C \cap L_0$ with $a = x$ and $y = e$, and $a \notin B_0$. Line V is true (the product of $A_0$ with a subgroup of $A$ can be taken in either order) but the proof does not use it.

**Techniques.** None from the registry. The proof is a direct element chase: an equation solved for one factor, which is then placed in a subgroup.

**Where else.** This chase is Proof B of [[grp.homs.butterfly-body-meets-wings]], and it is also the proof of Dedekind's law ([[grp.cosets.dedekind-law]]).

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.09 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 9.** The following proof that $C \cap L_0 = K$ (notation of Exercise 8) has exactly one wrong step. Which step, and why is it wrong? Is the conclusion true?

1. By definition, $L_0 = A_0(A \cap B_0)$.
2. Intersecting with $C$ distributes over the product of the two subgroups $A_0$ and $A \cap B_0$, so $C \cap A_0(A \cap B_0) = (C \cap A_0)\big(C \cap (A \cap B_0)\big)$.
3. $C \cap A_0 = A_0 \cap B$, because $A_0 \le A$.
4. $C \cap (A \cap B_0) = A \cap B_0$, because $A \cap B_0 \le C$.
5. Hence $C \cap L_0 = (A_0 \cap B)(A \cap B_0) = K$.

<details>
<summary>Solution</summary>

**Answer.** Step 2 is wrong; the conclusion is true.

There is no rule that intersection distributes over products of subgroups: in $V_4 = \lbrace e, a, b, ab \rbrace$, with $X = \lbrace e, ab \rbrace$, $Y = \lbrace e, a \rbrace$ and $Z = \lbrace e, b \rbrace$, one has $X \cap YZ = X$ but $(X \cap Y)(X \cap Z) = \lbrace e \rbrace$ ([[grp.homs.false-intersection-distributes]]). Steps 1, 3 and 4 are correct, and 5 follows from them and 2.

The conclusion is true, and the step can be repaired. Since $A \cap B_0 \le C$, Dedekind's law ([[grp.cosets.dedekind-law]]) gives $(A \cap B_0)(A_0 \cap C) = (A \cap B_0)A_0 \cap C$. The left side is $(A \cap B_0)(A_0 \cap B) = K$ by step 3 and part 2 of [[grp.homs.butterfly-normality]]; and $(A \cap B_0)A_0 = A_0(A \cap B_0) = L_0$ because $A_0$ is normal in $A$ and so permutes with the subgroup $A \cap B_0$ of $A$. So $K = L_0 \cap C$. What step 2 claimed for an arbitrary product holds here only because one factor, $A \cap B_0$, lies inside $C$.

**Techniques.** [[tech.apply-dedekind-modular-law]]. The repair intersects the factorisation $L_0 = (A \cap B_0)A_0$ with $C$, which contains the factor $A \cap B_0$.

**Where else.** Dedekind's law in the same role: Proof A of [[grp.homs.butterfly-body-meets-wings]], the case analysis behind [[grp.cosets.modular-identity-for-permuting-subgroups]], and the refinement step of [[grp.series.schreier-refinement]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.10 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 10.** Here is a proof of $L/L_0 \cong C/K$ (notation of Exercise 8) by a homomorphism defined on $L$. Supply the missing step (ii).

(i) By the definition of $L = A_0 C$, every element of $L$ can be written $ax$ with $a \in A_0$ and $x \in C$; $L$ is a group by part 3 of the normality theorem, and $K \trianglelefteq C$ by its part 2. Define $\varphi : L \to C/K$ by $\varphi(ax) = xK$.
(ii) [missing]
(iii) *Homomorphism.* $(ax)(a'x') = a(xa'x^{-1})\,xx'$, with $xa'x^{-1} \in A_0$ because $x \in A$ and $A_0 \trianglelefteq A$; so $\varphi\big((ax)(a'x')\big) = xx'K = \varphi(ax)\varphi(a'x')$.
(iv) *Surjective.* $\varphi(x) = xK$ for every $x \in C$.
(v) *Kernel.* $\varphi(ax) = K$ exactly when $x \in K$. If $x \in K$, write $x = uv$ with $u \in A_0 \cap B$ and $v \in A \cap B_0$; then $ax = (au)v \in A_0(A \cap B_0) = L_0$. Conversely every element of $L_0$ is $ay$ with $y \in A \cap B_0 \subseteq K$, and $\varphi(ay) = yK = K$. So $\ker \varphi = L_0$.
(vi) By the first isomorphism theorem, $L_0 \trianglelefteq L$ and $L/L_0 \cong C/K$.

<details>
<summary>Solution</summary>

**Answer.** (ii) *$\varphi$ is well defined.* An element of $L$ may be written as $ax$ in more than one way. Suppose $ax = a'x'$ with $a, a' \in A_0$ and $x, x' \in C$. Then $a'^{-1}a = x'x^{-1}$. The left side lies in $A_0$ and the right side lies in $C$, so this element lies in $A_0 \cap C = A_0 \cap B \subseteq K$. So $x'x^{-1} \in K$, that is $x' \in Kx$; since $K \trianglelefteq C$, $Kx = xK$, and so $x'K = xK$. The value $\varphi(ax)$ does not depend on the factorisation chosen.

Without this step, (iii) to (v) would be statements about a rule that might assign two different values to one element. The first isomorphism theorem in (vi) also gives $L_0 \trianglelefteq L$ for free, since $L_0$ is a kernel ([[grp.homs.first-isomorphism]]).

**Techniques.** [[tech.check-well-definedness]], [[tech.identify-a-quotient-by-a-surjection]]. The proof builds a surjection from $L$ onto $C/K$ with kernel $L_0$ instead of a map on cosets, and the missing step compares the outputs for two factorisations of one element.

**Where else.** Proof A of [[grp.homs.butterfly]] gives the same isomorphism in the other direction, $xK \mapsto xL_0$ from the body quotient into the wing, and needs no such check because the second isomorphism theorem has made it. Here the map starts from $L$, and since an element of $L$ factors as $ax$ in more than one way, a value read off from the factors must be shown not to depend on them. The same check, for a map read off from a factorisation $hk$, is in Proof A of [[grp.homs.complement-copies-quotient]]; a surjection out of a group identifying a quotient, as here, is Proof A of [[grp.homs.second-isomorphism]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $H \le G$ and $N \trianglelefteq G$. Choose $A$, $A_0$, $B$ and $B_0$ so that the butterfly lemma gives $HN/N \cong H/(H \cap N)$, and check every hypothesis and every one of the six subgroups.

<details>
<summary>Solution</summary>

Take $A = G$, $A_0 = N$, $B = H$ and $B_0 = \lbrace e \rbrace$. The hypotheses hold: $N \trianglelefteq G$, and the trivial subgroup is normal in $H$. Then:

- $C = G \cap H = H$;
- $A_0 \cap B = N \cap H$ and $A \cap B_0 = G \cap \lbrace e \rbrace = \lbrace e \rbrace$, so $K = (N \cap H)\lbrace e \rbrace = H \cap N$;
- $L = A_0 C = NH$ and $L_0 = A_0(A \cap B_0) = N\lbrace e \rbrace = N$;
- $R = B_0 C = H$ and $R_0 = B_0(A_0 \cap B) = H \cap N$.

The lemma says $NH/N \cong H/(H \cap N) \cong H/(H \cap N)$. Since $N \trianglelefteq G$, $NH = HN$ ([[grp.cosets.permutable-subgroups]]), so the first isomorphism reads $HN/N \cong H/(H \cap N)$, given by $h(H \cap N) \mapsto hN$ for $h \in H$ (statement 1 of [[grp.homs.butterfly]]). This is the second isomorphism theorem. The right wing and the body coincide here, so the lemma's second isomorphism is the identity. $\blacksquare$

So the butterfly lemma contains the second isomorphism theorem, and Proof A of the lemma uses it; the two are equally strong, the lemma being the theorem applied twice to well-chosen subgroups.

**Techniques.** None from the registry. The solution specialises a theorem by choosing its data, and reads off the six subgroups from their definitions.

**Where else.** Other choices give other known results: Exercise 13 gives the matching of factors of two series of length $2$, and [[grp.series.butterfly-grid]] uses one choice for each pair of steps of two series.

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $G$ be finite, $A_0 \trianglelefteq A \le G$ and $B_0 \trianglelefteq B \le G$. Without using any isomorphism theorem, prove that

$$\frac{|L|}{|L_0|} = \frac{|A \cap B|\ |A_0 \cap B_0|}{|A_0 \cap B|\ |A \cap B_0|} = \frac{|R|}{|R_0|},$$

and that this number is also $|C|/|K|$. (Notation as in the definition of a butterfly configuration.)

<details>
<summary>Solution</summary>

For finite subgroups $X$, $Y$ of $G$ the set $XY$ has $|X||Y|/|X \cap Y|$ elements, whether or not it is a subgroup ([[grp.cosets.product-formula]]). Apply this three times. Two intersections first: since $A_0 \le A$, $\ A_0 \cap C = A_0 \cap B$ and $A_0 \cap (A \cap B_0) = A_0 \cap B_0$; and since moreover $B_0 \le B$, $\ (A_0 \cap B) \cap (A \cap B_0) = A_0 \cap B_0$. So

$$|L| = \frac{|A_0|\,|C|}{|A_0 \cap B|}, \qquad |L_0| = \frac{|A_0|\,|A \cap B_0|}{|A_0 \cap B_0|}, \qquad |K| = \frac{|A_0 \cap B|\,|A \cap B_0|}{|A_0 \cap B_0|} .$$

Dividing the first by the second gives

$$\frac{|L|}{|L_0|} = \frac{|C|\,|A_0 \cap B_0|}{|A_0 \cap B|\,|A \cap B_0|} = \frac{|C|}{|K|} .$$

The middle expression is unchanged when the roles of $(A, A_0)$ and $(B, B_0)$ are exchanged, since that exchanges $A_0 \cap B$ with $A \cap B_0$ and fixes $C$ and $A_0 \cap B_0$. The same computation for the mirror configuration gives $|R|/|R_0|$ as that same expression. $\blacksquare$

Since $L_0$, $K$ and $R_0$ are subgroups of $L$, $C$ and $R$, the three numbers are the orders of the wings and of the body. The count used no normality at all: for any subgroups $A_0 \le A$ and $B_0 \le B$ of a finite group the three ratios of sizes agree. Normality is what makes the sets groups and the quotients isomorphic, not just equal in size; without it the sets need not even be subgroups ([[grp.homs.false-butterfly-without-normality]]).

**Techniques.** [[tech.multiply-by-a-normal-subgroup]]. Each of $L$, $L_0$ and $K$ is a product of a subgroup with a subgroup it normalises, and its order is read off as $|H||N|/|H \cap N|$.

**Where else.** The product formula is used in the same way in [[grp.homs.diamond-indices]] and [[grp.cosets.product-formula]]; that the orders of the factors of two equivalent series agree is the shadow of [[grp.series.jordan-holder]] that a count can see.

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $M$ and $N$ be normal subgroups of a group $G$. Consider the two chains

$$G \ \ge\ MN \ \ge\ M \ \ge\ M \cap N \ \ge\ \lbrace e \rbrace \qquad\text{and}\qquad G \ \ge\ MN \ \ge\ N \ \ge\ M \cap N \ \ge\ \lbrace e \rbrace .$$

(a) Show that in each chain every term is a normal subgroup of the term before it.
(b) Show that the four quotients of consecutive terms of the first chain are isomorphic, in some order, to the four of the second. For each isomorphism, name a choice of $A$, $A_0$, $B$ and $B_0$ from which the butterfly lemma gives it, and check the six subgroups.

<details>
<summary>Solution</summary>

(a) $MN$ is a normal subgroup of $G$, as a product of normal subgroups ([[grp.cosets.normal-intersection-and-product]]). $M \le MN$ and $M \trianglelefteq G$, so $M \trianglelefteq MN$. $M \cap N$ is normal in $G$, as an intersection of normal subgroups, hence in $M$; and $\lbrace e \rbrace$ is normal in $M \cap N$. The second chain is the same with $M$ and $N$ exchanged, using $MN = NM$.

(b) Write $\langle X, X_0;\ Y, Y_0 \rangle$ for the configuration $A = X$, $A_0 = X_0$, $B = Y$, $B_0 = Y_0$. The quotients of the first chain are $G/MN$, $MN/M$, $M/(M \cap N)$ and $(M \cap N)/\lbrace e \rbrace$; those of the second are $G/MN$, $MN/N$, $N/(M \cap N)$ and $(M \cap N)/\lbrace e \rbrace$. The matching is

$$G/MN \leftrightarrow G/MN, \quad MN/M \leftrightarrow N/(M \cap N), \quad M/(M \cap N) \leftrightarrow MN/N, \quad M \cap N \leftrightarrow M \cap N .$$

- $\langle G, M;\ N, \lbrace e \rbrace \rangle$: $A \cap B = N$; $A_0 \cap B = M \cap N$ and $A \cap B_0 = \lbrace e \rbrace$, so the bottom of the body is $M \cap N$; $L = MN$ and $L_0 = M\lbrace e \rbrace = M$; $R = N$ and $R_0 = M \cap N$. The lemma gives $MN/M \cong N/(M \cap N)$.
- $\langle M, \lbrace e \rbrace;\ G, N \rangle$: $A \cap B = M$; $A_0 \cap B = \lbrace e \rbrace$ and $A \cap B_0 = M \cap N$, so the bottom of the body is $M \cap N$; $L = M$ and $L_0 = M \cap N$; $R = NM = MN$ and $R_0 = N$. The lemma gives $M/(M \cap N) \cong MN/N$.
- $\langle G, M;\ G, N \rangle$: $A \cap B = G$; $A_0 \cap B = M$ and $A \cap B_0 = N$, so the bottom of the body is $MN$; $L = MG = G$ and $L_0 = MN$; $R = NG = G$ and $R_0 = NM = MN$. The lemma gives $G/MN \cong G/MN$.
- $\langle M, \lbrace e \rbrace;\ N, \lbrace e \rbrace \rangle$: $A \cap B = M \cap N$; $A_0 \cap B = A \cap B_0 = \lbrace e \rbrace$, so the bottom of the body is $\lbrace e \rbrace$; $L = R = M \cap N$ and $L_0 = R_0 = \lbrace e \rbrace$. The lemma gives $(M \cap N)/\lbrace e \rbrace \cong (M \cap N)/\lbrace e \rbrace$.

In each case the hypotheses hold, because $M$ and $N$ are normal in $G$ and the trivial subgroup is normal in every group. $\blacksquare$

The two chains are refinements of the series $G \ge M \ge \lbrace e \rbrace$ and $G \ge N \ge \lbrace e \rbrace$ whose factors match one for one. Each of the four configurations above is made of one step of the first series ($M \trianglelefteq G$ or $\lbrace e \rbrace \trianglelefteq M$) and one step of the second ($N \trianglelefteq G$ or $\lbrace e \rbrace \trianglelefteq N$), and each of the four pairs of steps is used once. The two middle matchings are the second isomorphism theorem, read twice.

**Techniques.** [[tech.slide-across-the-diamond]]. The two middle matchings pass between opposite sides of the diamond with top $MN$ and bottom $M \cap N$.

**Where else.** For longer series, and for steps that are only normal in the step before, the same choice is made once for each pair of steps: that is [[grp.series.butterfly-grid]], from which [[grp.series.schreier-refinement]] and then [[grp.series.jordan-holder]] follow.

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** In a butterfly configuration, let $\delta : C \to L/L_0 \times R/R_0$ be $\delta(x) = (xL_0, xR_0)$, and let $\Gamma = \delta(C)$. Prove that $\Gamma$ is a subgroup of the product, that its two projections are onto $L/L_0$ and onto $R/R_0$, that $\ker\delta = K$, and that $\Gamma$ is the graph $\lbrace (u, \theta(u)) \rbrace$ of an isomorphism $\theta : L/L_0 \to R/R_0$. You may use the normality theorem and the lemma on the body and the wings, but not the butterfly lemma itself.

<details>
<summary>Solution</summary>

*$\delta$ is a homomorphism.* Its components $x \mapsto xL_0$ and $x \mapsto xR_0$ are restrictions to $C$ of the projections $L \to L/L_0$ and $R \to R/R_0$, which are homomorphisms because $L_0 \trianglelefteq L$ and $R_0 \trianglelefteq R$ ([[grp.homs.butterfly-normality]]). A map into a direct product whose components are homomorphisms is a homomorphism, since the product is computed componentwise. So $\Gamma = \delta(C)$ is a subgroup.

*Kernel.* $\delta(x)$ is the identity exactly when $x \in L_0$ and $x \in R_0$; for $x \in C$ this means $x \in (C \cap L_0) \cap (C \cap R_0) = K \cap K = K$, by part 2 of [[grp.homs.butterfly-body-meets-wings]].

*Projections.* The first projection of $\Gamma$ is $\lbrace xL_0 : x \in C \rbrace$, which is all of $L/L_0$ by part 1 of the lemma; likewise the second is all of $R/R_0$.

*A graph.* Suppose $(u, v)$ and $(u, v')$ both lie in $\Gamma$, say $u = xL_0 = x'L_0$, $v = xR_0$, $v' = x'R_0$ with $x, x' \in C$. Then $x^{-1}x' \in C \cap L_0 = K = C \cap R_0$, so $xR_0 = x'R_0$ and $v = v'$. With the first projection onto, this says $\Gamma$ is the graph of a function $\theta : L/L_0 \to R/R_0$, $\theta(xL_0) = xR_0$. The same argument with the factors exchanged shows that each $v$ occurs with only one $u$, so $\theta$ is injective; the second projection is onto, so $\theta$ is surjective. Finally, since $\Gamma$ is a subgroup, $(u, \theta(u))(u', \theta(u')) = (uu', \theta(u)\theta(u'))$ lies in $\Gamma$, so $\theta(uu') = \theta(u)\theta(u')$. So $\theta$ is an isomorphism. $\blacksquare$

The kernel computation also gives $C/K \cong \Gamma$ by the first isomorphism theorem: the body is isomorphic to the graph, and the graph to either wing by a projection.

**Techniques.** [[tech.map-into-a-product-by-components]]. The two wing projections are combined into one homomorphism into the product, whose kernel is the intersection of their kernels.

**Where else.** Goursat's lemma ([[grp.products.goursat]]) describes every subgroup of a direct product by such data: $\Gamma$ is the subgroup that it attaches to the isomorphism $\theta$ between the subquotients $L/L_0$ and $R/R_0$. The same move embeds $\mathbb{Z}/mn\mathbb{Z}$ in $\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ for coprime $m$ and $n$ ([[grp.products.crt]]).

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.15 form=explore marking=judged level=3 check=attacked -->
**Exercise 15.** In $\mathbb{Z}$, take $A = a\mathbb{Z}$, $A_0 = a'\mathbb{Z}$, $B = b\mathbb{Z}$, $B_0 = b'\mathbb{Z}$ with positive integers $a \mid a'$ and $b \mid b'$.

(a) Compute the order of the wings for $(a, a', b, b')$ equal to $(2, 8, 3, 12)$, $(1, 8, 2, 16)$, $(1, 9, 1, 27)$, $(2, 36, 3, 54)$ and $(3, 36, 10, 40)$.
(b) For a prime $p$ write $v_p(n)$ for the exponent of $p$ in $n$. Find a rule for $v_p$ of the order of the wings in terms of $v_p(a)$, $v_p(a')$, $v_p(b)$ and $v_p(b')$.
(c) Prove the rule.
(d) When are the wings trivial?

<details>
<summary>Solution</summary>

(a) The order of the body is $\gcd\big(\operatorname{lcm}(a', b), \operatorname{lcm}(a, b')\big) / \operatorname{lcm}(a, b)$ ([[grp.homs.eg-butterfly-gcd-lcm]]), and by the lemma the wings have the same order. The five cases give $2$, $4$, $9$, $3$ and $2$.

| $(a, a', b, b')$ | $\operatorname{lcm}(a,b)$ | $\gcd(\operatorname{lcm}(a',b), \operatorname{lcm}(a,b'))$ | order |
|---|---|---|---|
| $(2, 8, 3, 12)$ | $6$ | $\gcd(24, 12) = 12$ | $2$ |
| $(1, 8, 2, 16)$ | $2$ | $\gcd(8, 16) = 8$ | $4$ |
| $(1, 9, 1, 27)$ | $1$ | $\gcd(9, 27) = 9$ | $9$ |
| $(2, 36, 3, 54)$ | $6$ | $\gcd(36, 54) = 18$ | $3$ |
| $(3, 36, 10, 40)$ | $30$ | $\gcd(180, 120) = 60$ | $2$ |

(b) Look at one prime at a time, and write $\alpha = v_p(a) \le \alpha' = v_p(a')$ and $\beta = v_p(b) \le \beta' = v_p(b')$. In the second row, for $p = 2$: $[\alpha, \alpha'] = [0, 3]$ and $[\beta, \beta'] = [1, 4]$, and the order is $2^2$. In the fourth row: for $p = 2$, $[1, 2]$ and $[0, 1]$, contributing $2^0$; for $p = 3$, $[0, 2]$ and $[1, 3]$, contributing $3^1$. The exponent is the length of the overlap of the two intervals:

$$v_p(\text{order of the wings}) = \max\big(0,\ \min(\alpha', \beta') - \max(\alpha, \beta)\big).$$

(c) Valuations turn lcm into max and gcd into min, so $v_p$ of the order of the body is

$$\min\big(\max(\alpha', \beta),\ \max(\alpha, \beta')\big) - \max(\alpha, \beta).$$

*If the intervals overlap*, that is $\max(\alpha, \beta) \le \min(\alpha', \beta')$: then $\beta \le \alpha'$, so $\max(\alpha', \beta) = \alpha'$, and $\alpha \le \beta'$, so $\max(\alpha, \beta') = \beta'$. The expression is $\min(\alpha', \beta') - \max(\alpha, \beta)$.
*If not*, say $\alpha' < \beta$ (the case $\beta' < \alpha$ is the same with the letters exchanged): then $\max(\alpha', \beta) = \beta$ and $\max(\alpha, \beta') = \beta' \ge \beta$, so the minimum is $\beta$; and $\max(\alpha, \beta) = \beta$ because $\alpha \le \alpha' < \beta$. The expression is $0$, which is $\max(0, \min(\alpha', \beta') - \max(\alpha, \beta))$ since $\min(\alpha', \beta') \le \alpha' < \beta$.
In both cases the rule holds, and the order of the wings is the product of these prime powers. $\blacksquare$

(d) The wings are trivial exactly when, for every prime $p$, the intervals $[v_p(a), v_p(a')]$ and $[v_p(b), v_p(b')]$ meet in at most one point.

This picture explains Schreier's theorem in $\mathbb{Z}$: a chain of subgroups $a_0\mathbb{Z} \supseteq a_1\mathbb{Z} \supseteq \cdots$ cuts each exponent line into intervals, and the factors of a common refinement are the overlaps of intervals from the two chains, which do not depend on which chain is cut first. A reader might also notice that the wing $L/L_0$ is cyclic, as is every quotient of subgroups of $\mathbb{Z}$, so the order determines it up to isomorphism.

**Techniques.** [[tech.tabulate-and-guess]]. A table of small cases, read one prime at a time, suggested the rule before it was proved.

**Where else.** Splitting a question about $\mathbb{Z}$ or a finite abelian group into one question for each prime is also how [[grp.abelian.primary-decomposition]] and [[grp.products.crt]] are proved; refinements of chains are [[grp.series.schreier-refinement]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.16 form=explore marking=judged level=4 check=attacked -->
**Exercise 16.** (a) Find a condition on subgroups $A_0 \le A \le G$ and $B_0 \le B \le G$, weaker than $A_0 \trianglelefteq A$ and $B_0 \trianglelefteq B$ together, under which the six subsets of the butterfly picture are subgroups, the wings and the body are groups, and $L/L_0 \cong C/K \cong R/R_0$. State this version of the butterfly lemma and prove it.
(b) Find in $S_4$ a configuration that satisfies your weaker hypotheses but in which $A_0$ is not normal in $A$ or $B_0$ is not normal in $B$, and compute its wings.
(c) Is your version still true if $A_0$ need not lie in $A$, nor $B_0$ in $B$?

<details>
<summary>Solution</summary>

(a) Proof A of the normality theorem uses $A_0 \trianglelefteq A$ only through "$xA_0x^{-1} = A_0$ for $x \in C$" (in part 1; in part 3, for $L = A_0 C$ and $L_0 = A_0(A \cap B_0)$ to be subgroups; and for $L_0 \trianglelefteq L$), and $B_0 \trianglelefteq B$ only through "$xB_0x^{-1} = B_0$ for $x \in C$". Proof B of the lemma on the body and the wings uses the normality theorem, the containments $A_0 \le A$, $B_0 \le B$, and, in part 1, $A_0 \trianglelefteq A$ only through $x^{-1}A_0x = A_0$ for $x \in C$ (and, for the right wing, $B_0 \trianglelefteq B$ only through the same for $B_0$). Proof C of the butterfly lemma uses only these two results and the rewriting of coset equality as membership. This suggests:

*Weak butterfly lemma.* Let $A_0 \le A \le G$ and $B_0 \le B \le G$ be subgroups such that $C = A \cap B$ normalises both $A_0$ and $B_0$. Then $C$, $K$, $L$, $L_0$, $R$, $R_0$ are subgroups, $K \trianglelefteq C$, $L_0 \trianglelefteq L$, $R_0 \trianglelefteq R$, and $L/L_0 \cong C/K \cong R/R_0$.

*Proof by reduction.* Put $A' = A_0 C$ and $B' = B_0 C$. These are subgroups, since $C$ normalises $A_0$ and $B_0$ ([[grp.cosets.normalising-product]]), and $A_0 \trianglelefteq A'$: conjugation by elements of $A_0$ and of $C$ maps $A_0$ onto itself, and these generate $A'$. Likewise $B_0 \trianglelefteq B'$. So $(A', A_0;\ B', B_0)$ is a butterfly configuration in the original sense. Its six subgroups are those of the original data:
- $A' \cap B' = C$: both contain $C$, and $A' \le A$, $B' \le B$ give $A' \cap B' \le C$;
- $A_0 \cap B' = A_0 \cap B$: since $B' \le B$ the left side lies in the right; and $A_0 \cap B = A_0 \cap C \le C \le B'$;
- $A' \cap B_0 = A \cap B_0$ in the same way;
- so its $K$, $L = A_0(A' \cap B') = A_0 C$, $L_0$, $R$ and $R_0$ are those of the original data.

The butterfly lemma for $(A', A_0;\ B', B_0)$ is therefore the weak lemma. $\blacksquare$

(b) Let $A = \lbrace e, (1\,4)(2\,3) \rbrace$, $A_0 = \lbrace e \rbrace$, $B = \lbrace e, (1\,2\,4\,3), (1\,4)(2\,3), (1\,3\,4\,2), (1\,4), (2\,3), (1\,2)(3\,4), (1\,3)(2\,4) \rbrace$ (the group $Q$ of [[grp.homs.eg-butterfly-two-sylows-in-s4]]) and $B_0 = \lbrace e, (1\,4) \rbrace$. Conjugating $(1\,4)$ by $(1\,2\,4\,3) \in B$ gives $(2\,3)$, so $B_0$ is not normal in $B$. But $C = A \cap B = \lbrace e, (1\,4)(2\,3) \rbrace$, and $(1\,4)(2\,3)$ commutes with $(1\,4)$, so $C$ normalises $B_0$ (and the trivial $A_0$). Then $A_0 \cap B = \lbrace e \rbrace$, $A \cap B_0 = \lbrace e \rbrace$, $K = \lbrace e \rbrace$; $L = C$, $L_0 = \lbrace e \rbrace$; $R = B_0 C = \lbrace e, (1\,4), (2\,3), (1\,4)(2\,3) \rbrace$, $R_0 = B_0$. Both wings have order $2$, and $\theta$ sends the coset of $(1\,4)(2\,3)$ to $(1\,4)(2\,3)B_0 = \lbrace (1\,4)(2\,3), (2\,3) \rbrace$. The check script confirms that the weak lemma holds in every one of the configurations in $S_4$ that satisfy its hypotheses.

(c) No, not without changing the statement. Take any group with a subgroup $A \ne \lbrace e \rbrace$, and put $A_0 = \lbrace e \rbrace$, $B = \lbrace e \rbrace$ and $B_0 = A$. Then $C = \lbrace e \rbrace$ normalises everything, but $A \cap B_0 = A$, so $K = A$ does not lie in $C$, and "$C/K$" means nothing. The containments are what put $A_0 \cap B$ and $A \cap B_0$ inside $C$; they are used in Proof B of the lemma ($y \in B_0 \subseteq B$) and in the identity $A_0 \cap C = A_0 \cap B$.

**Techniques.** [[tech.ask-what-the-proof-used]], [[tech.drop-a-hypothesis]], [[tech.multiply-by-a-normal-subgroup]], [[tech.check-on-generators]]. Part (a) marks every use of the normality hypotheses and restates the theorem with only those; its reduction makes $A_0 C$ a subgroup because $C$ normalises $A_0$, and shows $A_0 \trianglelefteq A_0 C$ by checking conjugation on the elements of $A_0$ and $C$, which generate $A_0 C$; part (c) drops a further hypothesis and finds a witness that it is needed.

**Where else.** The same rereading turns the second isomorphism theorem into its version in which $H$ only normalises $N$ (part 5 of [[grp.homs.second-isomorphism]]); the trick of replacing $A$ by $A_0C$ is the passage to a normaliser used there.

</details>

<!-- unit: kind=exercise id=x.grp.homs.butterfly.17 form=example-hunt marking=rule level=4 check=attacked,script -->
**Exercise 17.** (a) Find a butterfly configuration in $S_4$ with $A \ne B$ and $A_0 \ne \lbrace e \rbrace$ whose wings are non-abelian.
(b) Is there such a configuration in $S_4$ (with $A \ne B$, $A_0 \ne \lbrace e \rbrace$ and non-abelian wings) that also has $B_0 \ne \lbrace e \rbrace$?

<details>
<summary>Solution</summary>

**Answer.** (a) $A = S_4$, $A_0 = V_4$, $B$ the copy of $S_3$ fixing $4$, $B_0 = \lbrace e \rbrace$. (b) No, there is none.

(a) Here $C = B$, $A_0 \cap B = \lbrace e \rbrace$, $A \cap B_0 = \lbrace e \rbrace$, $K = \lbrace e \rbrace$, $L = V_4 B = S_4$ (it has $24$ elements), $L_0 = V_4$, $R = B$ and $R_0 = \lbrace e \rbrace$. The wings are $S_4/V_4$ and $S_3$, both isomorphic to $S_3$, which is non-abelian.

(b) Suppose a configuration with $A \ne B$, $A_0 \ne \lbrace e \rbrace$, $B_0 \ne \lbrace e \rbrace$ has non-abelian wings; by [[grp.homs.butterfly]] the body $C/K$ is non-abelian. A group of order at most $5$ is abelian. Order $1$ is trivial, and a group of prime order is cyclic ([[grp.cosets.prime-order-cyclic]]). In a group of order $4$ every element has order $1$, $2$ or $4$ ([[grp.cosets.order-of-element-divides]]); if some element has order $4$ the group is cyclic, and otherwise $x^2 = e$ for every $x$, so the group is abelian ([[grp.foundations.exponent-two-abelian]]). So $|C/K| \ge 6$ and $|C| \ge 6$.

*Which $C$ and $K$.* The subgroups of $S_4$ of order at least $6$ are the four copies of $S_3$, the three dihedral subgroups of order $8$, $A_4$ and $S_4$ ([[grp.zoo.s4]]). A dihedral group of order $8$ divided by a subgroup other than $\lbrace e \rbrace$ has order at most $4$, hence is abelian, as just shown; the same holds for $S_3$ divided by $A_3$, and $A_4$ has only $V_4$ and $A_4$ as normal subgroups other than $\lbrace e \rbrace$, with abelian quotients. So $K = \lbrace e \rbrace$, unless $C = S_4$ and $K = V_4$. In the second case $C = S_4$ forces $A = B = S_4$, which is excluded. So $K = \lbrace e \rbrace$, that is $A_0 \cap B = \lbrace e \rbrace$ and $A \cap B_0 = \lbrace e \rbrace$.

*Which $A$ and $B$.* Since $A \ne B$ and $C = A \cap B$, at least one of $A$, $B$ properly contains $C$; by the symmetry of the configuration, say $C < A$. A subgroup of $S_4$ properly containing $C$ has order at least $2|C| \ge 12$; the only subgroup of order $12$ is $A_4$, which contains no copy of $S_3$ and no dihedral subgroup of order $8$. So either $C = A_4$ and $A = S_4$, or $C$ is $S_3$ or dihedral of order $8$ and $A = S_4$. In all cases $A = S_4$, so $A_0$ is a normal subgroup of $S_4$ other than $\lbrace e \rbrace$, which contains $V_4$ ([[grp.permutations.normal-subgroups-of-s4]]).
- If $C = A_4$ or $C$ is dihedral of order $8$, then $C \supseteq V_4$, so $A_0 \cap B \supseteq A_0 \cap C \supseteq V_4$, contradicting $A_0 \cap B = \lbrace e \rbrace$.
- If $C$ is a copy of $S_3$, then $B \supseteq C$ and $B \ne A = S_4$, so $B = C$ (the only subgroups of $S_4$ containing a copy of $S_3$ are that copy and $S_4$). Then $B_0$ is a normal subgroup of $S_3$ other than $\lbrace e \rbrace$, and $A \cap B_0 = B_0 \ne \lbrace e \rbrace$, contradicting $K = \lbrace e \rbrace$.

Every case leads to a contradiction, so no such configuration exists. The check script confirms this by trying every configuration in $S_4$. $\blacksquare$

**Techniques.** None from the registry. Part (b) runs through the list of subgroups and normal subgroups of $S_4$, using the lemma only to move the question from the wings to the body.

**Where else.** Lists of subgroups and normal subgroups of the small groups are in [[grp.zoo.s4]] and [[grp.zoo.a4]]; using such a list to settle a question in one group is the method of [[grp.permutations.a4-no-subgroup-of-order-6]].

</details>

## Techniques in this lesson

**[[tech.slide-across-the-diamond]]: pass between $H/(H \cap N)$ and $HN/N$.** Used in Proof A of the butterfly lemma (inside $L$, with $H = C$ and $N = L_0$), in Exercise 2(a) and in Exercise 13 (the two middle matchings). Where else: [[grp.homs.second-isomorphism]] itself and its corollary [[grp.homs.complement-copies-quotient]]; the refinement of series, [[grp.series.schreier-refinement]].

**[[tech.apply-dedekind-modular-law]]: intersect a factorisation with a subgroup that contains one factor.** Used in Proof A of the lemma on the body and the wings, and in the repair in Exercise 9. Where else: [[grp.cosets.dedekind-law]] and [[grp.cosets.modular-identity-for-permuting-subgroups]]; the modular law for normal subgroups, [[grp.cosets.normal-lattice-modular]].

**[[tech.multiply-by-a-normal-subgroup]]: the product of a subgroup with a subgroup it normalises is a subgroup, of order $|H||N|/|H \cap N|$.** Used in Proof A of the normality theorem (for $L$ and $L_0$), in the reduction of Exercise 16(a), and for the orders in Exercises 2, 3 and 12. Where else: [[grp.homs.second-isomorphism]], part 1; [[grp.cosets.product-formula]].

**[[tech.check-on-generators]]: show the elements with a property form a subgroup containing a generating set.** Used in Proof A of the normality theorem: the normaliser of $L_0$ in $L$ contains $A_0$ and $C$, which generate $L$; in Exercise 3, where the normaliser of $A_0$ contains the generators $r$ and $s$ of $D_6$; and in the reduction of Exercise 16(a), where $A_0 \trianglelefteq A_0 C$ is checked on the elements of $A_0$ and $C$. Where else: [[grp.cosets.normality-on-generators]]; [[grp.foundations.check-on-generators]].

**[[tech.show-normal-as-a-kernel]]: prove a subgroup normal by exhibiting a homomorphism with that kernel.** Used in Proof B of the normality theorem (part 1) and in Exercise 10, where $L_0$ comes out as the kernel of a map onto $C/K$. Where else: [[grp.homs.kernel-normal]]; $A_n$ as the kernel of the sign, [[grp.permutations.alternating-group]].

**[[tech.work-in-a-quotient]] and [[tech.lift-from-a-quotient]]: pass to $A/A_0$, solve there, take preimages.** Used in Proof B of the normality theorem and Proof B of the butterfly lemma, where $L$, $L_0$ and $K$ are recovered as preimages of $P$, $P_0$ and $P_0$. Where else: [[grp.homs.correspondence]]; induction through a normal subgroup, [[grp.homs.eg-induct-through-a-normal-subgroup-of-prime-order]].

**[[tech.identify-a-quotient-by-a-surjection]] and [[tech.check-well-definedness]].** Exercise 10 identifies $L/L_0$ with $C/K$ by a surjection out of $L$, and its missing step is the well-definedness check for a map defined through a factorisation $ax$. Proof C of the butterfly lemma checks well-definedness of $\theta$ through the chain $(\ast)$. Where else: [[grp.homs.first-isomorphism]]; [[grp.homs.quotient-universal-property]].

**[[tech.turn-coset-equality-into-membership]]: rewrite $xN = x'N$ as $x^{-1}x' \in N$.** Used in Proof C of the butterfly lemma, where the chain $(\ast)$ turns both coset equalities into membership in $K$; the solutions of Exercises 10 and 14 make the same rewriting in passing, inside other moves. Where else: [[grp.cosets.coset-equality]]; [[grp.cosets.quotient-group]].

**[[tech.map-into-a-product-by-components]]: combine two homomorphisms into one into a product.** Used in Exercise 14. Where else: [[grp.products.crt]]; [[grp.products.goursat]].

**[[tech.search-the-small-groups-first]].** Used in Exercises 6 and 7 to find witnesses. Where else: [[grp.zoo.counterexamples]].

**[[tech.tabulate-and-guess]].** Used in Exercise 15. Where else: [[grp.foundations.totient-sum]].

**[[tech.ask-what-the-proof-used]] and [[tech.drop-a-hypothesis]].** Used in Exercise 16, and in the false statement without normality. Where else: part 5 of [[grp.homs.second-isomorphism]]; [[grp.homs.false-third-without-normal-middle]].

**[[tech.look-at-the-smallest-case]].** The opening pair works out the smallest instances, wings of order $2$, before any statement. Where else: [[grp.homs.pair-s4-and-integers]].

Exercises 1, 4, 5, 8, 11 and 17 use none of the registered techniques; each says so and says what it does in place of one.

## Connections

- **What the lemma uses.** The normality theorem uses only closure properties of normal subgroups and normalisers ([[grp.cosets.normal-intersection-and-product]], [[grp.cosets.normalising-product]]), or, in Proof B, kernels and preimages. Proof A of the lemma on the body and the wings is Dedekind's law ([[grp.cosets.dedekind-law]]). Proof A of the butterfly lemma is the second isomorphism theorem ([[grp.homs.second-isomorphism]]) applied twice; Proof B is the correspondence along a surjection ([[grp.homs.correspondence-for-surjections]]); Proof C needs only the lemma.
- **What it generalises.** The second isomorphism theorem is the case $A = G$, $A_0 = N$, $B = H$, $B_0 = \lbrace e \rbrace$ (Exercise 11). For finite groups, the equality of orders is a count with the product formula that needs no normality (Exercise 12).
- **What uses it.** Schreier's refinement theorem ([[grp.series.schreier-refinement]]) inserts the subgroups $G_{i+1}(G_i \cap H_j)$ into one series $(G_i)$ and $H_{j+1}(H_j \cap G_i)$ into the other series $(H_j)$, and the lemma, applied to the steps $G_{i+1} \trianglelefteq G_i$ and $H_{j+1} \trianglelefteq H_j$, matches the factors ([[grp.series.butterfly-grid]]); Exercise 13 is the case of two series of length $2$. The Jordan–Hölder theorem ([[grp.series.jordan-holder]]) follows. The series cluster's lessons on subnormal series, refinements and composition series are written, and its lesson on Schreier's theorem is planned; it cites this lemma rather than proving it again.
- **What it illuminates.** The image of the body in the product of the two wings is the graph of the isomorphism (Exercise 14), a subgroup of the product of the kind Goursat's lemma describes ([[grp.products.goursat]]).
- **What it is easily confused with.** The bottom of the body is $(A_0 \cap B)(A \cap B_0)$, not $A_0 \cap B_0$ ([[grp.homs.false-butterfly-denominator]]). The wings are slices of $A/A_0$ and $B/B_0$, not the whole quotients ([[grp.homs.false-wing-is-whole-quotient]]). The lower subgroups are normal in the upper ones next to them, not in $A$ or $B$ ([[grp.homs.false-lower-wing-normal-in-a]]). Intersection does not distribute over products; Dedekind's law is the special case that holds ([[grp.homs.false-intersection-distributes]]).
- No connection was looked for outside group theory, apart from the identity of gcd and lcm in $\mathbb{Z}$ ([[grp.homs.eg-butterfly-gcd-lcm]]), which the lemma proves as a statement about integers.

## Check record

**Written** on 5 December 2026.

**Attack, round 1 (5 December 2026).** An independent agent, given only this file, read the whole lesson. It re-derived by hand every proof (both proofs of the normality theorem, both proofs of the lemma on the body and the wings, the three proofs of the butterfly lemma) and every exercise solution, checking each warrant and citation, and recomputed with throwaway scripts, permutations composed right to left: all $30$ subgroups and all $8649$ butterfly configurations of $S_4$ (the conclusions of the three theorems in each), the configurations with $A \ne B$, $A_0 \ne \lbrace e \rbrace$ and non-abelian wings (exactly four, none with $B_0 \ne \lbrace e \rbrace$), every configuration of $S_3$ and $D_4$ for Exercise 7, the weak lemma of Exercise 16 on all $12729$ configurations of $S_4$ that meet its hypotheses, the examples, Exercises 1 to 4, the table of Exercise 15(a), and the identity of gcd and lcm with the rule of Exercise 15 for all $a \mid a' \le 60$, $b \mid b' \le 60$. Every concrete computation checked out. It raised $14$ objections: one error (a false sentence), five gaps (warrants, front matter, the claim about Exercise 13), one point of unclear wording and seven nits. All $14$ were fixed, $0$ answered without a change, and $0$ are open; no unit is disputed. Every unit was examined in this round; the units changed in answer to an objection are listed for the next round.

1. **`grp.homs.false-wing-is-whole-quotient`, error.** "Why it is tempting" said that in Case 2 of the pair and in the sign example the left wing is all of $A/A_0$. In the sign example $L_0 = A_4 \ne V_4 = A_0$, so the left wing is $S_4/A_4$, of order $2$, not $S_4/V_4$, of order $6$; there it is the right wing that is the whole of $B/B_0$. *Fixed:* it now says that in Case 2 both wings are the whole quotients, $A/A_0$ and $B/B_0$, and that in the sign example the right wing is all of $B/B_0$. (In Case 2, $L = A$, $L_0 = A_0$, $R = B$ and $R_0 = B_0$.) The script now asserts both readings.
2. **Front matter `assumes`, Exercises 7 and 17(b), gap.** Exercise 17(b) cited [[grp.cosets.prime-order-cyclic]] and [[grp.pgroups.order-p-squared]] for "a group of order at most $5$ is abelian", and Exercise 7 used "a group of order $1$, $2$ or $3$ is cyclic" without a citation; neither unit was in `assumes`. *Fixed:* Exercise 7 now cites [[grp.cosets.prime-order-cyclic]]. In Exercise 17(b) the citation of the $p$-groups cluster, which comes after this one, was replaced by a short argument: in a group of order $4$ every element has order $1$, $2$ or $4$ ([[grp.cosets.order-of-element-divides]]); an element of order $4$ makes the group cyclic, and otherwise every square is $e$ and the group is abelian ([[grp.foundations.exponent-two-abelian]]). All three ids are in `assumes`, with reasons naming the exercises.
3. **Front matter, reason for [[grp.cosets.index-two-normal]], gap.** The reason named uses that do not occur ($A_4$ in $S_4$, a subgroup of order $6$ in $D_6$, Exercise 3). *Fixed:* it now names the actual uses: $V_4$ in the dihedral group of order $8$ and $A_3$ in the copy of $S_3$ fixing $4$ in Case 2 of the pair, and $A_3$ in that copy of $S_3$ in the sign example.
4. **Connection to [[grp.series.schreier-refinement]] and `x.grp.homs.butterfly.13`, gap.** The connection, and the "Where else" of Exercise 13, said that each matching comes from one step of each series; but the outer two matchings of Exercise 13 used $\langle G, MN;\ G, MN \rangle$ and $\langle M \cap N, \lbrace e \rbrace;\ M \cap N, \lbrace e \rbrace \rangle$, and neither $MN$ nor $M \cap N$ is a term of $G \ge M \ge \lbrace e \rbrace$ or $G \ge N \ge \lbrace e \rbrace$. *Fixed:* the solution now uses $\langle G, M;\ G, N \rangle$ (with $C = L = R = G$ and $K = L_0 = R_0 = MN$) and $\langle M, \lbrace e \rbrace;\ N, \lbrace e \rbrace \rangle$ (with $C = L = R = M \cap N$ and $K = L_0 = R_0 = \lbrace e \rbrace$), re-derived here, so that the four configurations are exactly the four pairs of steps, and says so; the check of the hypotheses now needs only $M, N \trianglelefteq G$. The connection's reason adds "with one configuration for each of the four pairs of steps".
5. **`x.grp.homs.butterfly.16` (a), and the comparison of the three proofs of the butterfly lemma, gap.** The solution said Proof B of the lemma on the body and the wings uses only the normality theorem and the containments, but its part 1 uses $A_0 \trianglelefteq A$ directly ($x^{-1}ax \in A_0$); and the comparison said Proofs A and C extend "without change" to the weak hypothesis, although Proof A of the lemma permutes $A \cap B_0$ with $A_0$ by $A_0 \trianglelefteq A$. *Fixed:* the inventory in the solution now includes that use, through $x^{-1}A_0x = A_0$ for $x \in C$; the comparison now says the proofs extend once each appeal to $A_0 \trianglelefteq A$ or $B_0 \trianglelefteq B$ is replaced by "$C$ normalises $A_0$" or "$C$ normalises $B_0$", since every such appeal conjugates by an element of $C$ or permutes with a subgroup of $C$, and a subgroup that normalises $A_0$ permutes with it.
6. **`grp.homs.butterfly-normality.proof-kernels-and-preimages` and `grp.homs.butterfly.proof-kill-a0-first`, gap.** Several steps used $f^{-1}(f(X))$ with the kernel on the other side from the formula as `assumes` recorded it ($X \ker f$), and Proof B of the butterfly lemma swapped the factors of $K$ while claiming to use only part 1 of the normality theorem. *Fixed:* part 1 of [[grp.homs.image-preimage-formulas]] states both orders, $f^{-1}(f(X)) = XK = KX$, and the text now says so where it is used. The `assumes` reason records both orders; Proof B of the normality theorem says, before its display, that the formula gives the product with the kernel in either order (the kernel being normal in $C$), and in part 3 that it is used with the kernel first; Proof B of the butterfly lemma says the same for $L$ and writes $\sigma^{-1}(P_0) = (A \cap B_0)(A_0 \cap B) = (A_0 \cap B)(A \cap B_0) = K$ from the formula, with no appeal to part 2 of the normality theorem.
7. **`x.grp.homs.butterfly.01`, unclear.** The last sentence contrasted "all of $B$ is reached on the right" with "only a slice of $A/A_0$ on the left", but $R_0 = 20\mathbb{Z} \ne B_0 = 40\mathbb{Z}$, so the right wing is also a proper slice. *Fixed:* it now says that $R = B$ but $R_0 \ne B_0$, so each wing is a proper slice, of order $2$, of $A/A_0$ (order $12$) and of $B/B_0$ (order $4$). The script asserts $R_0 = 20 \ne 40$.
8. **`x.grp.homs.butterfly.10`, step (i), nit.** The factorisation $ax$ was attributed to part 3 of the normality theorem, and $K \trianglelefteq C$ is its part 2. *Fixed:* the factorisation is by the definition $L = A_0 C$; $L$ is a group by part 3 and $K \trianglelefteq C$ by part 2.
9. **`grp.homs.pair-butterflies-in-z-and-s4`, Case 2, nit.** "A subgroup of $A \cap B_0$ has order dividing $8$ and $3$" gave the wrong reason. *Fixed:* $A \cap B_0$ is itself a subgroup of $A$ and of $B_0$, so its order divides $8$ and $3$.
10. **`x.grp.homs.butterfly.02` (c), nit.** The question gave $A$ and $A_0$ but not $B$ and $B_0$. *Fixed:* it now asks whether the lemma applies whatever $B_0 \trianglelefteq B \le A_4$ are chosen, and the answer says no, for every choice.
11. **`x.grp.homs.butterfly.16`, statement, nit.** Parts (a) and (c) stated the moves [[tech.ask-what-the-proof-used]] and [[tech.drop-a-hypothesis]] as instructions. *Fixed:* (a) now asks for a condition weaker than the two normality hypotheses under which the conclusions still hold, and for that version with a proof; (c) asks whether that version is still true when $A_0$ need not lie in $A$, nor $B_0$ in $B$. The method is left to the solution.
12. **Techniques notes, nit.** Exercise 3 (normality of $A_0$ checked on the generators $r$, $s$) and Exercise 16(a) ("these generate $A'$") use [[tech.check-on-generators]] without saying so, and the Techniques section listed [[tech.multiply-by-a-normal-subgroup]] for Exercise 16(a) while that exercise's note did not. *Fixed:* Exercise 3's note adds [[tech.check-on-generators]]; Exercise 16's note adds both techniques and says where each move is made; the Techniques entry for [[tech.check-on-generators]] names Exercises 3 and 16(a).
13. **Front matter, reasons incomplete, nit.** [[grp.cosets.product-formula]] is also used in the sign example and Exercises 2(a), 3(a) and 17(a); [[grp.homs.first-isomorphism]] also in Exercise 14; [[grp.zoo.eg-v4-normal-in-s4]] also in Exercise 2(a); [[grp.zoo.a4]] also in Exercise 17(b); and "a centre is normal", in the example of two Sylow subgroups, had no citation. *Fixed:* the four reasons are extended (that for [[grp.zoo.eg-v4-normal-in-s4]] also names Exercise 17(a), which uses it too), and the example now cites [[grp.cosets.centre]], which is in `assumes`.
14. **`grp.homs.false-lower-wing-normal-in-a`, witness, nit.** "$C = A \cap B_0$" read as a redefinition of $C$. *Fixed:* "$C = A \cap B = \lbrace e, (1\,2) \rbrace$, and $A \cap B_0 = C$ since $B_0 = B$".

**Attack, round 2 (5 December 2026).** An independent agent, given only this file, examined the units changed in round 1 and the units with an error or gap objection: the opening pair; Proof B of the normality theorem; Proofs B and C of the butterfly lemma, with the comparison of the three proofs; the example of two Sylow subgroups; the false statements [[grp.homs.false-wing-is-whole-quotient]] and [[grp.homs.false-lower-wing-normal-in-a]]; Exercises 1, 2, 3, 7, 10, 13, 16 and 17; and the front matter (every `assumes` reason against the text, and every connection). It re-derived each of these proofs and solutions by hand, including the Schreier refinement behind Exercise 13, and recomputed with throwaway scripts, permutations composed right to left: the $30$ subgroups and $8649$ configurations of $S_4$, the weak lemma of Exercise 16 on its $12729$ configurations, the four configurations behind Exercise 17, Exercise 7 in $S_3$ and $D_4$, and every concrete claim of the units listed. Every concrete claim checked out, and it found the $14$ round-1 fixes in place. It raised $11$ objections: no error, one gap, four points of unclear wording and six nits. Ten were fixed and one was answered without a change; none is open, and no unit is disputed. Every unit changed in this round had been examined in it, and each change answers an objection on that unit; the changed units are listed for any later round.

1. **`grp.homs.butterfly.proof-wing-to-wing`, gap.** The proof ended "this gives statements 1 and 2", but never showed the last clause of statement 1, that the inverse of $xK \mapsto xL_0$ sends $axL_0$ to $xK$ for $a \in A_0$, $x \in C$. *Fixed:* the proof now ends with that clause: $ax = x(x^{-1}ax)$ with $x^{-1}ax \in A_0 \subseteq L_0$, because $x \in A$ and $A_0 \trianglelefteq A$, so $axL_0 = xL_0$, the image of $xK$.
2. **Comparison of the three proofs of the butterfly lemma (in `grp.homs.butterfly.proof-wing-to-wing`), unclear.** (a) The last sentence said the lemma "carries over to the settings in which the series of a group are compared" because the proofs use only products, intersections, images and preimages; it named no setting, Schreier's theorem uses the lemma inside one group, and Proofs A and C use quotients and cosets. (b) Proof B was said to reach the weaker hypothesis after $A$ is replaced by $A_0C$, omitting $B$. *Fixed:* the sentence of (a) is deleted, since no setting is treated in the library to which it could point; (b) now reads "after $A$ and $B$ are replaced by $A_0 C$ and $B_0 C$ (Exercise 16)".
3. **`grp.homs.butterfly.proof-kill-a0-first`, nit.** In *The body*, the correspondence was applied to $\ker\sigma \le K \le C$ before $K$ was shown to be a subgroup; and the proof defined $\sigma$ and $\rho$ with codomain $A/A_0$, then used them as maps onto $P$. *Fixed:* $K$ is now first shown to be a subgroup of $C$ containing $\ker\sigma$, as the preimage of the subgroup $P_0$ ([[grp.homs.preimage-of-subgroup]], part 1), and then the correspondence gives $K \trianglelefteq C$; the notation paragraph takes $\sigma : C \to P$ and $\rho : L \to P$ with codomain $P$ from the start, pointing to *The wing* for $\pi(A_0 C) = \pi(C)$.
4. **`x.grp.homs.butterfly.02` (c), unclear.** "Does the lemma apply ...?" could be read as "do its hypotheses hold" (answer no) or "does its conclusion hold" (for $B = V_4$, or $B$ of order at most $2$, it does). *Fixed:* (c) now asks whether there is a choice of $B_0 \trianglelefteq B \le A_4$ for which the hypotheses are satisfied; the answer is still no, and the solution adds that the conclusion can still hold, with the instance $B = V_4$, $B_0 = \lbrace e \rbrace$ ($C = L = R = V_4$, $K = L_0 = R_0 = A_0$), re-derived here and asserted by the script, and a pointer to Exercise 16.
5. **`x.grp.homs.butterfly.17`, unclear.** The exercise is `marking=rule`, but (b) said "Show that there is none", which asks for a proof. *Fixed:* section 5 of the format does define example-hunt ("produce an object ... or show none exists") as rule-marked, the verdict being marked and the reason given in the solution; to make the marked answer explicit, (b) now asks "Is there such a configuration in $S_4$ ... that also has $B_0 \ne \lbrace e \rbrace$?", and the answer reads "No, there is none", followed by the proof.
6. **`x.grp.homs.butterfly.10`, "Where else", unclear.** It called the exercise "Proof A of the butterfly lemma unpacked, the body as a common source", but Proof A maps the body quotient into the wing, while the exercise maps $L$ onto the body quotient, which is why it needs step (ii). *Fixed:* "Where else" now says that Proof A gives the same isomorphism in the other direction and needs no such check, that here the map starts from $L$ and an element of $L$ factors as $ax$ in more than one way, so the value must be shown not to depend on the factors; it points to the same check for a factorisation $hk$ in Proof A of [[grp.homs.complement-copies-quotient]] and to the surjection out of a group in Proof A of [[grp.homs.second-isomorphism]]. (Neither proof of the second isomorphism theorem in the library maps $HN$ onto $H/(H \cap N)$, so the suggested comparison with such a proof was not made.)
7. **`x.grp.homs.butterfly.07`, nit.** The hand argument for $S_3$ covered only $A \ne B$, and $D_4$ rested on the script alone. *Fixed:* the solution now treats $A = B$ ($K \trianglelefteq C = A$ by part 2 of the normality theorem) and, for $A \ne B$ in either group, notes that one of $A$, $B$ is proper, of order at most $3$ in $S_3$ or $4$ in $D_4$ by Lagrange's theorem, hence abelian (orders $1$, $2$, $3$ as before; order $4$ by the argument of Exercise 17(b)), so that $K$ is normal in it. The script now also asserts that two different subgroups of $D_4$ include one of order at most $4$, and that the subgroups of order at most $4$ of $D_4$ and at most $3$ of $S_3$ are abelian; the `assumes` reasons for [[grp.cosets.lagrange]], [[grp.cosets.order-of-element-divides]] and [[grp.foundations.exponent-two-abelian]] name Exercise 7.
8. **`x.grp.homs.butterfly.16` (a), nit.** The inventory of the uses of $A_0 \trianglelefteq A$ in Proof A of the normality theorem left out that $L = A_0 C$ is a subgroup because $C$ normalises $A_0$. *Fixed:* the parenthesis now reads "in part 1; in part 3, for $L = A_0 C$ and $L_0 = A_0(A \cap B_0)$ to be subgroups; and for $L_0 \trianglelefteq L$".
9. **`grp.homs.false-wing-is-whole-quotient`, "Where the argument fails", nit.** "Comparing whole quotients is the business of Schreier's theorem" overstated it: Schreier's theorem matches slices, and the whole quotients need not be isomorphic. *Fixed:* "Schreier's theorem does not compare the whole quotients either: it cuts each $A/A_0$ into slices, one for each step of the other series, and matches slices with slices."
10. **Front matter `assumes`, nit.** Eight reasons left out uses. *Fixed:* [[grp.cosets.normalising-product]] now names Exercise 16(a); [[grp.cosets.permutable-subgroups]] the repair in Exercise 9 and Exercise 11; [[grp.cosets.normal-intersection-and-product]] Exercise 13(a); [[grp.homs.preimage-of-subgroup]] Proof B of the butterfly lemma; [[grp.homs.image-of-normal-subgroup]] its part 1 in Proof B of the normality theorem; [[grp.cosets.lagrange]] Exercises 2(a) and 7; [[grp.zoo.v4]] Exercise 9; and [[grp.cosets.coset-equality]] Exercise 14, with the use in Exercise 10 described as the direction from membership to equality, for $K$ only.
11. **Notation, nit.** $P$ names the image $\pi(C)$ in both Proofs B and a Sylow subgroup in [[grp.homs.eg-butterfly-two-sylows-in-s4]]. *Answered:* each unit says what $P$ is when it first appears, as section 9 of the format asks, and no unit uses both meanings: the two Proofs B never mention the Sylow subgroups, the example never mentions $\pi$, and Exercise 16(b), the only other unit that refers to the example, names its $Q$ explicitly and never $P$. Renaming either would touch several units, the front matter and the Techniques section for no gain in a reading of any one unit.

**Script.** `checks/butterfly.py` (plain Python, permutations composed right to left as in the text) asserts:

- every concrete claim of the opening pair (both cases: the six subgroups, the cosets, the orders, and that $6$ and $(1\,3)$ represent the coset other than the identity on all three edges), of the sign example and of the example of two Sylow subgroups (every subgroup listed, the centres, the collapse of the wings in the second choice);
- the witness of each of the five false statements, the conjugations named and the orders in $\mathbb{Z}$, including that the four-element set of Witness 1 is not closed and, from round 1, both readings of "why it is tempting" in [[grp.homs.false-wing-is-whole-quotient]];
- the answers of Exercises 1 to 4 (from round 1 also $R_0 \ne B_0$ in Exercise 1 and that $B$ is abelian in Exercise 3), the witness of Exercise 7 with the claims about $S_3$ and $D_4$ (by trying every configuration in them, and, from round 2, the facts about their subgroups that the hand argument uses), the remark added to Exercise 2(c) in round 2, and Exercise 17: the configuration of (a), the claim of (b) by trying every configuration in $S_4$, and, from round 1, each fact about the subgroups of $S_4$ and $A_4$ that the hand proof of (b) uses;
- the witnesses in Exercises 5(b), 6(a), 6(c) and 8 (against line U).

It also checks instances of general claims: for every configuration in $S_4$, the conclusions of the normality theorem, of the lemma on the body and the wings and of the butterfly lemma (orders and the explicit maps), the formula of Exercise 12, and parts (a) and (c) of Exercise 5; part (b) of Exercise 6 on every configuration of normal subgroups of $S_4$; the identity of the example on gcd and lcm and the rule of Exercise 15 for all $a \mid a' \le 60$ and $b \mid b' \le 60$, with the table of Exercise 15(a); and the weak lemma of Exercise 16 for every configuration in $S_4$ that satisfies its hypotheses, with the instance of Exercise 16(b) and the witness of 16(c). For each exercise of which only part is asserted, the script's output line says which part.

**Marks.** A unit is marked `script` only where the script asserts every concrete claim in it; instances of a general claim, a general proof, and the answer to an order-lines or find-flaw exercise do not earn the mark. So `script` is on the opening pair, the sign example, the example of two Sylow subgroups, the five false statements (each claims that a statement fails, and the witness settles it), and Exercises 1, 2, 3, 4, 7 and 17. In round 1 the mark `script` was removed from Exercises 5 and 6 (their true parts are general claims, checked only on instances), 8 (the order of the lines is not asserted) and 9 (the wrong step is a find-flaw answer); the writer had marked them for their concrete parts alone, which this lesson's own rule does not allow. Every unit is marked `attacked`, since round 1 read the whole lesson and every change made after it answers an objection on the unit changed; every unit changed after round 2 was examined in round 2.
