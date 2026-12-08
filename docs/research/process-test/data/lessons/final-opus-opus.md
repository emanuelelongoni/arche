---
id: lesson.grp.nilpotent.fitting-subgroup
title: Fitting's theorem and the Fitting subgroup
cluster: grp.nilpotent
state: draft
assumes:
  - id: grp.nilpotent.nilpotent-group
    reason: Every statement is about nilpotent subgroups; Proof A of Fitting's theorem reads "class at most c" as gamma_{c+1} = 1.
  - id: grp.nilpotent.lower-central-series
    reason: Proof A of Fitting's theorem uses gamma_{i+1}(H) = [gamma_i(H), H] and that the lower central series decreases.
  - id: grp.nilpotent.commutator-subgroup-basics
    reason: Proof A of Fitting's theorem uses [X, Y] = [Y, X] (part 1) and that [X, Y] grows with X and Y (part 6).
  - id: grp.nilpotent.commutator-of-normal-products
    reason: Proof A of Fitting's theorem uses both parts, [H, K] normal and inside H cap K, and [HK, L] = [H, L][K, L], for normal subgroups; the proofs on chief factors use part 1.
  - id: grp.nilpotent.series-terms-characteristic
    reason: Proof A of Fitting's theorem uses that gamma_i(H) is characteristic in H, so normal in G when H is.
  - id: grp.nilpotent.closure-properties
    reason: Subgroups and homomorphic images of nilpotent groups are nilpotent (used throughout); Exercise 4(d) also uses finite direct products.
  - id: grp.nilpotent.central-quotient-criterion
    reason: Part 2 of the theorem on Frattini and centre uses that L is nilpotent when L/N is, for N central in L.
  - id: grp.nilpotent.normal-meets-centre
    reason: Proof A on chief factors uses that a non-trivial normal subgroup of the nilpotent group F(G) meets Z(F(G)); Proof B and several examples use that a non-trivial nilpotent group has non-trivial centre.
  - id: grp.nilpotent.p-groups-nilpotent
    reason: Finite p-groups are nilpotent, so O_p(G) lies in F(G) (the theorem on p-cores of F, Exercise 9).
  - id: grp.nilpotent.finite-characterisation
    reason: Proof B of Fitting's theorem and Proof B of the theorem on F(G) use (e) implies (a); the theorem on p-cores of F uses (a) implies (e) and (f).
  - id: grp.nilpotent.subgroups-split-over-primes
    reason: The theorem on p-cores of F and Exercise 9 use that a p-subgroup of a finite nilpotent group lies in its only Sylow p-subgroup.
  - id: grp.nilpotent.subgroups-subnormal
    reason: The converse half of Exercise 9 uses that every subgroup of a finite p-group is subnormal in it.
  - id: grp.nilpotent.normaliser-condition
    reason: The solution of Exercise 10 uses that a proper subgroup of the nilpotent group F(G) is properly contained in its normaliser in F(G).
  - id: grp.nilpotent.dihedral-nilpotent
    reason: The examples on dihedral groups and Exercise 17 use that D_n is nilpotent exactly when n is a power of 2, and that D_{2^k} has class k.
  - id: grp.nilpotent.eg-direct-sum-of-dihedral-2-groups
    reason: The witness to the false statement on infinite groups is this group, shown there not to be nilpotent.
  - id: grp.nilpotent.frattini-subgroup-definition
    reason: The theorem on Frattini and centre uses that Phi(G) is characteristic, so normal.
  - id: grp.nilpotent.frattini-nilpotent
    reason: Part 1 of the theorem on Frattini and centre uses that Phi(G) is nilpotent.
  - id: grp.nilpotent.nilpotent-modulo-frattini
    reason: Part 1 of the theorem on Frattini and centre lifts nilpotency from L/Phi(G) to L.
  - id: grp.nilpotent.frattini-of-normal-subgroup
    reason: The solution of Exercise 11 uses Phi(N) <= Phi(G) for N normal in G.
  - id: grp.nilpotent.frattini-of-quotient
    reason: The solution of Exercise 11 uses Phi(G/Phi(G)) = 1.
  - id: grp.nilpotent.wielandt-derived-in-frattini
    reason: The solution of Exercise 11 uses that a finite nilpotent group has its derived subgroup inside its Frattini subgroup.
  - id: grp.nilpotent.coprime-orders-commute
    reason: The pair, the example on small groups and Exercises 1 and 16 show groups are not nilpotent by exhibiting elements of coprime orders that do not commute.
  - id: grp.nilpotent.central-series-definition
    reason: Part 3 of Proof A on chief factors shows a chain is a central series by the criterion [G_{i+1}, G] <= G_i.
  - id: grp.nilpotent.nilpotent-implies-solvable
    reason: The solution of Exercise 14 uses that the nilpotent factors of the Fitting series are solvable.
  - id: grp.permutations.an-simple
    reason: The solution of Exercise 2 uses that A_n is simple for n >= 5.
  - id: grp.permutations.centre-of-sn
    reason: The non-example on S_5 and the solution of Exercise 2 use that Z(S_n) = 1 for n >= 3.
  - id: grp.linear.sl2-f3-structure
    reason: The example on small groups and Exercise 3 take as known that SL_2(F_3) has a normal Sylow 2-subgroup isomorphic to Q_8.
  - id: grp.sylow.no-simple-below-60
    reason: The solutions of Exercises 12 and 15 use that a non-abelian simple group has order at least 60.
  - id: grp.sylow.simple-of-order-60
    reason: The solution of Exercise 12 identifies a simple group of order 60 with A_5.
  - id: grp.series.composition-series
    reason: The solution of Exercise 15 uses that a finite group that is not solvable has a non-abelian simple composition factor.
  - id: grp.pgroups.order-p-squared
    reason: The smallest witness to the false statement on abelian normal subgroups uses that groups of order 4 are abelian.
  - id: grp.classification.order-up-to-7
    reason: The smallest witnesses of several false statements and Exercise 5 use that the groups of order 6 are C_6 and S_3.
  - id: grp.homs.characteristic-subgroup
    reason: Almost every proof uses that a characteristic subgroup of a normal subgroup is normal.
  - id: grp.homs.n-over-c
    reason: The proof that no group smaller than S_4 witnesses the false statement on G/F(G) uses that C_G(F) is normal and G/C_G(F) embeds in Aut(F).
  - id: grp.homs.aut-of-cyclic
    reason: The same proof uses that the automorphisms of a cyclic group are power maps, so commute.
  - id: grp.homs.correspondence
    reason: The theorems on quotients and on chief factors pass between normal subgroups of G/N and normal subgroups of G containing N.
  - id: grp.cosets.product-formula
    reason: The theorem on p-cores, Proof B of Fitting's theorem and Exercises 2 and 10 count |AB| = |A||B| / |A cap B|.
  - id: grp.cosets.normal-intersection-and-product
    reason: Products and intersections of normal subgroups are normal subgroups; used throughout.
  - id: grp.cosets.core
    reason: Part 2 of the theorem on p-cores identifies O_p(G) with the core of a Sylow p-subgroup.
  - id: grp.products.normal-trivial-intersection-commute
    reason: Proof B on chief factors uses that normal subgroups meeting in e commute elementwise.
  - id: grp.products.internal-product-of-many
    reason: The theorem on p-cores of F states F(G) as an internal direct product of several factors.
  - id: grp.sylow.existence
    reason: Part 2 of the theorem on p-cores takes a Sylow p-subgroup.
  - id: grp.sylow.conjugacy
    reason: Part 2 of the theorem on p-cores uses that every Sylow p-subgroup is a conjugate of a given one.
  - id: grp.sylow.containment
    reason: Part 2 of the theorem on p-cores puts O_p(G) inside a Sylow p-subgroup; Exercise 9 does the same in F(G).
  - id: grp.series.subnormal-subgroup
    reason: The theorem on subnormal nilpotent subgroups is stated with subnormal series.
  - id: grp.series.chief-series
    reason: The theorem on chief factors is stated with chief series and chief factors; a finite group has one.
  - id: grp.series.minimal-normal-subgroup
    reason: Exercise 12 uses that a minimal normal subgroup of a finite group is a direct product of isomorphic simple groups.
  - id: grp.actions.fixed-point-congruence
    reason: Proof B on chief factors counts the fixed points of O_p(G) on a chief factor modulo p.
  - id: grp.actions.cauchy
    reason: Proof B on chief factors uses it to show that an abelian chief factor is a p-group.
  - id: grp.solvable.solvable-group
    reason: The theorem on solvable groups and Exercise 14 are about solvable groups; a non-trivial solvable group is not equal to its derived subgroup.
  - id: grp.solvable.closure-properties
    reason: Proof A for solvable groups and the false statement on G/F(G) use that subgroups of solvable groups are solvable; the false statement and Exercise 14 that their quotients are; Exercises 3, 14 and 15 use extensions.
  - id: grp.solvable.derived-series
    reason: Proof B for solvable groups uses the last non-trivial term of the derived series, which is characteristic.
techniques: [tech.expand-a-commutator-of-products, tech.induct-along-a-series, tech.pass-through-a-characteristic-subgroup, tech.argue-one-prime-at-a-time, tech.define-the-smallest-such-object, tech.combine-all-conjugates, tech.lift-from-a-quotient, tech.work-in-a-quotient, tech.trap-a-minimal-normal-subgroup-in-the-centre, tech.trap-a-commutator-in-two-normal-subgroups, tech.count-fixed-points-mod-p, tech.restrict-and-project-a-series, tech.supplement-a-maximal-subgroup, tech.climb-by-normalisers, tech.project-onto-a-factor, tech.search-the-small-groups-first, tech.assemble-from-normal-subgroup-and-quotient, tech.distinguish-by-an-invariant]
connections:
  - from: grp.nilpotent.fitting-subgroup
    rel: uses
    to: grp.nilpotent.fitting-theorem
    reason: Proof A of the theorem multiplies the finitely many nilpotent normal subgroups of G two at a time, which Fitting's theorem allows.
  - from: grp.nilpotent.fitting-as-product-of-p-cores
    rel: uses
    to: grp.nilpotent.finite-characterisation
    reason: A finite nilpotent group has exactly one Sylow p-subgroup for each p and is their direct product; the theorem identifies the Sylow p-subgroup of F(G) with O_p(G).
  - from: grp.nilpotent.fitting-centralises-chief-factors
    rel: generalises
    to: grp.nilpotent.chief-factors-central
    reason: When G is nilpotent, F(G) = G, and part 2 says every chief factor is central; part 3 gives the converse, since if every chief factor is central the intersection of their centralisers is G, so F(G) = G.
  - from: grp.nilpotent.frattini-in-fitting
    rel: uses
    to: grp.nilpotent.nilpotent-modulo-frattini
    reason: The equality F(G/Phi(G)) = F(G)/Phi(G) is the statement that nilpotency lifts from L/Phi(G) to L, applied to the preimage L of F(G/Phi(G)).
  - from: grp.nilpotent.p-core-is-intersection-of-sylows
    rel: same-idea-as
    to: grp.nilpotent.fitting-subgroup
    reason: Both define a largest normal subgroup of a kind (p-subgroups, nilpotent subgroups) by showing that the kind is closed under products of normal subgroups; Proof B of the theorem on F(G) builds F(G) from the O_p(G).
  - from: grp.nilpotent.fitting-nontrivial-in-solvable
    rel: contrasts-with
    to: grp.nilpotent.eg-trivial-fitting-in-a5-and-s5
    reason: The theorem says F(G) is non-trivial when G is solvable and non-trivial; the non-example shows the hypothesis is needed.
  - from: grp.nilpotent.fitting-self-centralising
    rel: uses
    to: grp.nilpotent.fitting-nontrivial-in-solvable
    reason: The next lesson takes a minimal normal subgroup of G/F(G), which exists and is abelian because G/F(G) is solvable.
checks:
  scripts: [checks/fitting_subgroup.py]
  attack: {date: 2026-12-08, objections: 6, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the changed units"}
---

# Fitting's theorem and the Fitting subgroup

Throughout, $G$ is a group with identity $e$. The conventions of the cluster are used: $[x, y] = x^{-1} y^{-1} x y$; for subgroups $X$ and $Y$, $[X, Y]$ is the subgroup generated by all $[x, y]$ with $x \in X$, $y \in Y$; and $[X_1, \dots, X_n] = [[X_1, \dots, X_{n-1}], X_n]$, with $[X_1] = X_1$. The lower central series of a group $H$ is $\gamma_1(H) = H$, $\gamma_{i+1}(H) = [\gamma_i(H), H]$, and $H$ is *nilpotent of class at most $c$* when $\gamma_{c+1}(H) = \lbrace e \rbrace$ ([[grp.nilpotent.nilpotent-group]]). A *$p$-subgroup*, for a prime $p$, is a subgroup whose order is a power of $p$, the trivial subgroup included. From the second statement on, groups are finite unless a statement says otherwise.

## Two cases first

<!-- unit: kind=pair id=grp.nilpotent.pair-s4-and-d6 check=attacked,script -->
**Two groups, sorted by their nilpotent normal subgroups.**

*Case 1: $S_4$.* The conjugacy classes of $S_4$ have sizes $1$ (the identity), $3$ (products of two disjoint transpositions), $6$ (transpositions), $8$ (three-cycles) and $6$ (four-cycles). A normal subgroup is a union of classes that contains the identity, and its order divides $24$. The sums of class sizes that include the $1$ and divide $24$ are $1$, $1 + 3 = 4$, $1 + 3 + 8 = 12$ and $24$, each in one way only. Each is a subgroup: the identity; $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$; $A_4$; and $S_4$. So these are the normal subgroups. Which are nilpotent? The trivial group and $V_4$ are abelian. $A_4$ is not: $(1\,2)(3\,4)$ has order $2$, $(1\,2\,3)$ has order $3$, and they do not commute, since $(1\,2\,3)(1\,2)(3\,4)(1\,2\,3)^{-1} = (2\,3)(1\,4)$; in a nilpotent group elements of coprime orders commute ([[grp.nilpotent.coprime-orders-commute]]). Then $S_4$ is not nilpotent either, since it contains $A_4$. So the nilpotent normal subgroups of $S_4$ are exactly
$$\lbrace e \rbrace \le V_4 .$$

*Case 2: $D_6$.* Let $D_6 = \langle r, s \rangle$ with $r$ of order $6$, $s$ of order $2$ and $s r s = r^{-1}$; it has order $12$. The rotation subgroup $\langle r \rangle$ has index $2$, so it is normal, and its subgroups $\langle r^3 \rangle$ (order $2$) and $\langle r^2 \rangle$ (order $3$) are normal in $D_6$ too, since conjugation maps $\langle r \rangle$ onto itself and a cyclic group has one subgroup of each order. All three are abelian. A normal subgroup containing a reflection $r^k s$ contains its conjugates $r^{k+2} s$ and $r^{k+4} s$ (conjugate by $r$: $r \cdot r^k s \cdot r^{-1} = r^{k+2} s$), hence the product $r^{k+2} s \cdot r^k s = r^2$; so it contains the subgroup $\langle r^2, r^k s \rangle$, which is dihedral of order $6$ and not nilpotent, since $r^2$ (order $3$) and $r^k s$ (order $2$) do not commute. So the nilpotent normal subgroups of $D_6$ are the normal subgroups inside $\langle r \rangle$:
$$\lbrace e \rbrace, \quad \langle r^3 \rangle, \quad \langle r^2 \rangle, \quad \langle r \rangle = \langle r^3 \rangle \langle r^2 \rangle .$$

**Prompt.** In each case, is there one nilpotent normal subgroup that contains all the others? Is it the whole group? In Case 2, what happens when the two nilpotent normal subgroups of prime order are multiplied together? Sort the nilpotent normal subgroups of each group by the primes dividing their orders.

<details>
<summary>What the two cases share</summary>

In both groups the nilpotent normal subgroups have a largest member that contains all the others: $V_4$ in $S_4$ and $\langle r \rangle$ in $D_6$. In $D_6$ the two of prime order, $\langle r^3 \rangle$ and $\langle r^2 \rangle$, multiply to a subgroup that is again nilpotent and normal. That is the content of Fitting's theorem: a product of two nilpotent normal subgroups is nilpotent. The largest one is called the Fitting subgroup.

It is built prime by prime. In $S_4$, $V_4$ is the largest normal $2$-subgroup and there is no normal $3$-subgroup other than the identity. In $D_6$, $\langle r \rangle$ is the product of $\langle r^3 \rangle$, the largest normal $2$-subgroup, and $\langle r^2 \rangle$, the largest normal $3$-subgroup.

In neither case is the largest nilpotent normal subgroup the whole group. The quotient $D_6 / \langle r \rangle$ has order $2$, so it is nilpotent; the quotient $S_4 / V_4$ has order $6$ and is isomorphic to $S_3$, which is not. So the Fitting subgroup does not always leave a nilpotent quotient.

</details>

## Statements

<!-- unit: kind=theorem id=grp.nilpotent.fitting-theorem check=attacked -->
**Theorem (Fitting's theorem).** Let $H$ and $K$ be normal subgroups of a group $G$, finite or not, and suppose $H$ is nilpotent of class at most $c$ and $K$ is nilpotent of class at most $d$. Then $HK$ is a normal subgroup of $G$, nilpotent of class at most $c + d$.

By induction on the number of factors, a product of finitely many nilpotent normal subgroups of $G$ is a nilpotent normal subgroup. Normality of both factors is needed ([[grp.nilpotent.false-product-of-nilpotent-subgroups]]), the bound $c + d$ is attained when one of $c$, $d$ is $1$ ([[grp.nilpotent.eg-class-bound-attained-in-d4]], Exercise 17), and "finitely many" cannot be dropped ([[grp.nilpotent.false-fitting-in-infinite-groups]]).

<!-- unit: kind=theorem id=grp.nilpotent.fitting-subgroup check=attacked -->
**Definition and theorem (the Fitting subgroup).** Let $G$ be a finite group. Its *Fitting subgroup* $F(G)$ is the subgroup generated by all the nilpotent normal subgroups of $G$. Then:

1. $F(G)$ is a nilpotent normal subgroup of $G$, and it contains every nilpotent normal subgroup of $G$: it is the largest nilpotent normal subgroup.
2. $F(G)$ is characteristic in $G$.
3. $G$ is nilpotent if and only if $F(G) = G$.

Part 3 is immediate from part 1: if $G$ is nilpotent it is one of the subgroups generating $F(G)$, and if $F(G) = G$ then $G$ is nilpotent by part 1.

<!-- unit: kind=definition id=grp.nilpotent.p-core check=attacked -->
**Definition (the $p$-core).** Let $G$ be a finite group and $p$ a prime. The *$p$-core* $O_p(G)$ is the subgroup generated by all the normal $p$-subgroups of $G$.

<!-- unit: kind=theorem id=grp.nilpotent.p-core-is-intersection-of-sylows check=attacked -->
**Theorem (what the $p$-core is).** Let $G$ be a finite group and $p$ a prime.

1. The product of two normal $p$-subgroups of $G$ is a normal $p$-subgroup. Hence $O_p(G)$ is a normal $p$-subgroup of $G$ containing every normal $p$-subgroup: it is the largest normal $p$-subgroup of $G$. It is characteristic in $G$.
2. $O_p(G)$ is the intersection of all the Sylow $p$-subgroups of $G$. Equivalently, for any one Sylow $p$-subgroup $P$, $O_p(G) = \bigcap_{g \in G} g P g^{-1}$, the core of $P$ ([[grp.cosets.core]]).

If $p$ does not divide $|G|$, the only $p$-subgroup is the identity and $O_p(G) = \lbrace e \rbrace$.

<!-- unit: kind=theorem id=grp.nilpotent.fitting-as-product-of-p-cores check=attacked -->
**Theorem (the Fitting subgroup, one prime at a time).** Let $G$ be a finite group and let $p_1, \dots, p_k$ be the distinct primes dividing $|G|$. For every prime $p$, $O_p(G)$ is the only Sylow $p$-subgroup of $F(G)$, and
$$F(G) = O_{p_1}(G) \times O_{p_2}(G) \times \cdots \times O_{p_k}(G),$$
an internal direct product ([[grp.products.internal-product-of-many]]). So $F(G)$ is the product, over the primes, of the intersections of the Sylow subgroups for each prime.

<!-- unit: kind=theorem id=grp.nilpotent.fitting-contains-subnormal-nilpotent check=attacked -->
**Theorem (subnormal subgroups).** Let $G$ be a finite group.

1. Every subnormal nilpotent subgroup of $G$ lies in $F(G)$. So $F(G)$ is also the largest subnormal nilpotent subgroup of $G$.
2. If $H$ is a subnormal subgroup of $G$ ([[grp.series.subnormal-subgroup]]), then $F(H) = H \cap F(G)$. In particular $F(N) = N \cap F(G)$ for every normal subgroup $N$.

For an arbitrary subgroup $H$ only $H \cap F(G) \le F(H)$ survives (Exercise 4(c)); the inclusion $F(H) \le F(G)$ fails ([[grp.nilpotent.false-fitting-monotone]]).

<!-- unit: kind=theorem id=grp.nilpotent.frattini-in-fitting check=attacked -->
**Theorem (the Frattini subgroup and the centre lie in the Fitting subgroup).** Let $G$ be a finite group and $\Phi(G)$ its Frattini subgroup ([[grp.nilpotent.frattini-subgroup-definition]]).

1. $\Phi(G) \le F(G)$, and $F(G/\Phi(G)) = F(G)/\Phi(G)$.
2. $Z(G) \le F(G)$, and $F(G/Z(G)) = F(G)/Z(G)$.

For an arbitrary normal subgroup $N$ only $F(G)N/N \le F(G/N)$ holds ([[grp.nilpotent.false-fitting-of-quotient]]).

<!-- unit: kind=theorem id=grp.nilpotent.fitting-centralises-chief-factors check=attacked -->
**Theorem (the Fitting subgroup centralises the chief factors).** Let $G$ be a finite group and $F = F(G)$. For normal subgroups $K \le H$ of $G$ write
$$C_G(H/K) = \lbrace g \in G : [h, g] \in K \text{ for all } h \in H \rbrace ,$$
the kernel of the action of $G$ on $H/K$ by conjugation, $g \cdot hK = g h g^{-1} K$; it is a normal subgroup of $G$.

1. Let $N$ be a minimal normal subgroup of $G$. If $N$ is abelian then $N \le Z(F)$; if $N$ is not abelian then $N \cap F = \lbrace e \rbrace$. In both cases $[N, F] = \lbrace e \rbrace$: $F$ centralises $N$. So a minimal normal subgroup lies in $F$ exactly when it is abelian.
2. $F$ centralises every chief factor $H/K$ of $G$ ([[grp.series.chief-series]]): $[H, F] \le K$.
3. For any chief series $\lbrace e \rbrace = G_0 < G_1 < \cdots < G_n = G$ of $G$,
$$F(G) = \bigcap_{i=1}^{n} C_G(G_i / G_{i-1}) .$$
Hence $F(G)$ is the intersection of the centralisers of all the chief factors of $G$.

"Minimal" in part 1 cannot be dropped: [[grp.nilpotent.false-fitting-centralises-normal-subgroups]].

<!-- unit: kind=theorem id=grp.nilpotent.fitting-nontrivial-in-solvable check=attacked -->
**Theorem (solvable groups).** Let $G$ be a finite solvable group with $G \ne \lbrace e \rbrace$. Then every minimal normal subgroup of $G$ is abelian and lies in $Z(F(G))$. In particular $F(G) \ne \lbrace e \rbrace$. Also $F(G)$ contains the last non-trivial term of the derived series of $G$.

Solvability is needed: [[grp.nilpotent.eg-trivial-fitting-in-a5-and-s5]].

<!-- unit: kind=definition id=grp.nilpotent.fitting-series check=attacked -->
**Definition (the Fitting series and the Fitting length).** Let $G$ be a finite group. Put $F_0(G) = \lbrace e \rbrace$ and let $F_{i+1}(G)$ be the subgroup of $G$ containing $F_i(G)$ with
$$F_{i+1}(G) / F_i(G) = F\big(G / F_i(G)\big) ,$$
which exists and is unique by the correspondence theorem ([[grp.homs.correspondence]]). Each $F_i(G)$ is normal in $G$, and $F_0(G) \le F_1(G) = F(G) \le F_2(G) \le \cdots$ is the *upper Fitting series*. If $F_h(G) = G$ for some $h$, the least such $h$ is the *Fitting length* of $G$. The series reaches $G$ exactly when $G$ is solvable (Exercise 14).

## Proofs

<!-- unit: kind=proof id=grp.nilpotent.fitting-theorem.proof-expand-the-lower-series-of-the-product of=grp.nilpotent.fitting-theorem check=attacked -->
**Proof A of Fitting's theorem: expand the lower central series of $HK$.**

*Idea.* The commutator of products of normal subgroups is the product of the commutators, so $\gamma_n(HK)$ lies in the product of the $2^n$ subgroups $[X_1, \dots, X_n]$ with each $X_i$ equal to $H$ or to $K$. Each entry $H$ pushes such a subgroup one step down the lower central series of $H$, and each entry $K$ one step down that of $K$. With $c + d + 1$ entries, one of the two series has been descended far enough to reach $e$.

$HK$ is a subgroup and is normal in $G$, because $H$ and $K$ are normal ([[grp.cosets.normal-intersection-and-product]]). Write $\gamma_0(H) = G$, so that $\gamma_0(H) \ge \gamma_1(H) \ge \gamma_2(H) \ge \cdots$, and the same for $K$. Each $\gamma_i(H)$ is characteristic in $H$ ([[grp.nilpotent.series-terms-characteristic]]), so it is normal in $G$ ([[grp.homs.characteristic-subgroup]]).

*Step 1: each entry $H$ moves one step down.* Let $X_1, \dots, X_n$ each be $H$ or $K$, and let $m$ be the number of $i$ with $X_i = H$. We show by induction on $n$ that $A = [X_1, \dots, X_n]$ is a normal subgroup of $G$ with $A \le \gamma_m(H)$. For $n = 1$, $A$ is $H = \gamma_1(H)$ or $K \le G = \gamma_0(H)$. Suppose it holds for $A = [X_1, \dots, X_n]$, and add an entry $X_{n+1}$. By part 1 of [[grp.nilpotent.commutator-of-normal-products]], $[A, X_{n+1}]$ is normal in $G$ and lies in $A \cap X_{n+1}$.

- If $X_{n+1} = K$, then $m$ does not change, and $[A, K] \le A \le \gamma_m(H)$.
- If $X_{n+1} = H$ and $m \ge 1$, then $[A, H] \le [\gamma_m(H), H] = \gamma_{m+1}(H)$, because commutator subgroups grow with their arguments (part 6 of [[grp.nilpotent.commutator-subgroup-basics]]).
- If $X_{n+1} = H$ and $m = 0$, then $[A, H] \le H = \gamma_1(H)$.

The same argument with $H$ and $K$ exchanged gives $[X_1, \dots, X_n] \le \gamma_{n-m}(K)$, since $n - m$ entries are $K$.

*Step 2: the lower central series of $HK$.* Let $P_n$ be the product of the $2^n$ subgroups $[X_1, \dots, X_n]$, over all choices of each $X_i$ in $\lbrace H, K \rbrace$. By Step 1 these are normal in $G$, so $P_n$ is a normal subgroup of $G$, and the order of the factors does not matter. We show $\gamma_n(HK) \le P_n$ by induction on $n$. For $n = 1$ both sides are $HK$. Suppose $\gamma_n(HK) \le P_n$. Then
$$\gamma_{n+1}(HK) = [\gamma_n(HK), HK] \le [P_n, HK] = [HK, P_n] = [H, P_n]\,[K, P_n] = [P_n, H]\,[P_n, K],$$
using part 6 of [[grp.nilpotent.commutator-subgroup-basics]] for the inclusion, its part 1 for $[X, Y] = [Y, X]$, and part 2 of [[grp.nilpotent.commutator-of-normal-products]] for $[HK, P_n] = [H, P_n][K, P_n]$. Now write $P_n = Y_1 Y_2 \cdots Y_N$ with $N = 2^n$ and the $Y_j$ the subgroups $[X_1, \dots, X_n]$. For a normal subgroup $L$, the same part 2, applied with $Y_1 \cdots Y_{N-1}$ (normal) and $Y_N$, and then repeated, gives $[Y_1 \cdots Y_N, L] = [Y_1, L] \cdots [Y_N, L]$. With $L = H$ and $L = K$, this says that $[P_n, H][P_n, K]$ is the product of all the subgroups $[X_1, \dots, X_n, X_{n+1}]$, which is $P_{n+1}$.

*Step 3: count the entries.* Take $n = c + d + 1$ and any $X_1, \dots, X_n$, with $m$ entries $H$. Since $m + (n - m) = c + d + 1$, either $m \ge c + 1$ or $n - m \ge d + 1$. In the first case Step 1 gives $[X_1, \dots, X_n] \le \gamma_m(H) \le \gamma_{c+1}(H) = \lbrace e \rbrace$; in the second, $[X_1, \dots, X_n] \le \gamma_{n-m}(K) \le \gamma_{d+1}(K) = \lbrace e \rbrace$. So every factor of $P_{c+d+1}$ is trivial, and $\gamma_{c+d+1}(HK) \le P_{c+d+1} = \lbrace e \rbrace$. Hence $HK$ is nilpotent of class at most $c + d$. The statement for finitely many factors follows by induction on their number, since a product of normal subgroups is normal. $\blacksquare$

*Uses.* [[grp.nilpotent.commutator-of-normal-products]], [[grp.nilpotent.commutator-subgroup-basics]], [[grp.nilpotent.series-terms-characteristic]], [[grp.nilpotent.lower-central-series]], [[grp.homs.characteristic-subgroup]], [[grp.cosets.normal-intersection-and-product]].
*Packaging.* Direct, with two inductions on the weight $n$ of the commutators. Techniques: [[tech.expand-a-commutator-of-products]] (for subgroups), [[tech.induct-along-a-series]].

<!-- unit: kind=proof id=grp.nilpotent.fitting-theorem.proof-sylow-subgroups-of-the-factors of=grp.nilpotent.fitting-theorem check=attacked -->
**Proof B of Fitting's theorem, when $H$ and $K$ are finite: the Sylow subgroups of the factors.**

*Idea.* A finite nilpotent group has one Sylow subgroup for each prime, so it is characteristic, and therefore normal in $G$. Multiplying the Sylow $p$-subgroups of $H$ and of $K$ gives a normal $p$-subgroup, and these, one for each prime, are the Sylow subgroups of $HK$. This proves nilpotency and says nothing about the class.

Let $H$ and $K$ be finite nilpotent normal subgroups of $G$; then $HK$ is a finite normal subgroup. Let $p_1, \dots, p_k$ be the primes dividing $|HK|$ and fix $p = p_i$. By [[grp.nilpotent.finite-characterisation]], (a) implies (e), $H$ has exactly one Sylow $p$-subgroup $H_p$ (trivial if $p$ does not divide $|H|$). An automorphism of $H$ maps $H_p$ to a subgroup of the same order, which is a Sylow $p$-subgroup of $H$ and so is $H_p$: thus $H_p$ is characteristic in $H$, and normal in $G$ because $H$ is ([[grp.homs.characteristic-subgroup]]). Likewise the Sylow $p$-subgroup $K_p$ of $K$ is normal in $G$. So $Q_p = H_p K_p$ is a normal subgroup of $G$, of order $|H_p| |K_p| / |H_p \cap K_p|$ ([[grp.cosets.product-formula]]), which is a power of $p$.

Let $Q = Q_{p_1} Q_{p_2} \cdots Q_{p_k}$, a normal subgroup inside $HK$. It contains every $H_{p_i}$, and $H = H_{p_1} \cdots H_{p_k}$ by (f) of [[grp.nilpotent.finite-characterisation]]; so $H \le Q$, and likewise $K \le Q$. Hence $Q = HK$. Next, by induction on $j$, the product $R_j = Q_{p_1} \cdots Q_{p_j}$ has order $|Q_{p_1}| \cdots |Q_{p_j}|$: the order of $R_j$ is prime to $p_{j+1}$, so $R_j \cap Q_{p_{j+1}}$, whose order divides a power of $p_{j+1}$ and a number prime to $p_{j+1}$, is trivial, and the product formula gives $|R_{j+1}| = |R_j| \cdot |Q_{p_{j+1}}|$. So $|HK| = |Q_{p_1}| \cdots |Q_{p_k}|$, and since $|Q_{p_i}|$ is a power of $p_i$, it is the full power of $p_i$ dividing $|HK|$. Each $Q_{p_i}$ is therefore a Sylow $p_i$-subgroup of $HK$, and it is normal in $HK$. By (e) implies (a) of [[grp.nilpotent.finite-characterisation]], $HK$ is nilpotent. $\blacksquare$

*Uses.* [[grp.nilpotent.finite-characterisation]], [[grp.homs.characteristic-subgroup]], [[grp.cosets.product-formula]].
*Packaging.* Direct. Techniques: [[tech.pass-through-a-characteristic-subgroup]], [[tech.argue-one-prime-at-a-time]].

**Comparing the two proofs.** They rest on different ideas. Proof A works in any group, finite or not, and it gives the bound $c + d$ on the class; it uses nothing but commutator calculus and normality, and the normality of both factors enters at Step 1 (for $[A, H] \le H$ and $[A, K] \le A$). Proof B needs finiteness and gives no bound on the class, but it shows more about the structure: the Sylow $p$-subgroup of $HK$ is $H_p K_p$. Proof B generalises in another direction: the argument that $H_p K_p$ is a normal $p$-subgroup is the argument that the product of two normal $p$-subgroups is a normal $p$-subgroup, which builds $O_p(G)$. Proof A generalises to the statement that the product of finitely many normal subgroups of classes $c_1, \dots, c_r$ has class at most $c_1 + \cdots + c_r$.

<!-- unit: kind=proof id=grp.nilpotent.fitting-subgroup.proof-multiply-all-of-them of=grp.nilpotent.fitting-subgroup check=attacked -->
**Proof A of the theorem on $F(G)$: multiply all of them together.**

*Idea.* A finite group has only finitely many nilpotent normal subgroups, and by Fitting's theorem their product is again nilpotent and normal.

A finite group has finitely many subgroups, so its nilpotent normal subgroups form a finite list $N_1, \dots, N_r$; the list is not empty, since $\lbrace e \rbrace$ is on it. Let $M = N_1 N_2 \cdots N_r$. By induction on $j$, $N_1 \cdots N_j$ is a nilpotent normal subgroup: for $j = 1$ this is given, and if it holds for $j$ then [[grp.nilpotent.fitting-theorem]], applied to $N_1 \cdots N_j$ and $N_{j+1}$, gives it for $j + 1$. So $M$ is a nilpotent normal subgroup containing every $N_i$. Any subgroup containing all the $N_i$ contains their product $M$, so $M$ is the subgroup generated by the $N_i$, that is $M = F(G)$. This proves part 1.

For part 2, let $\alpha$ be an automorphism of $G$. The subgroup $\alpha(F(G))$ is isomorphic to $F(G)$, so it is nilpotent, and it is normal: for $x \in G$, put $y = \alpha^{-1}(x)$; then $x\, \alpha(F(G))\, x^{-1} = \alpha(y F(G) y^{-1}) = \alpha(F(G))$. By part 1, $\alpha(F(G)) \le F(G)$, and the two have the same finite order, so they are equal. $\blacksquare$

*Uses.* [[grp.nilpotent.fitting-theorem]], [[grp.nilpotent.closure-properties]].
*Packaging.* Direct, with an induction on the number of factors. Technique: [[tech.define-the-smallest-such-object]] (here the largest: the kind is closed under products).

The proof uses finiteness only to have finitely many nilpotent normal subgroups to multiply. In any group, the same argument shows that if there is a nilpotent normal subgroup $M$ not properly contained in another one, then $M$ contains all of them: for any nilpotent normal $N$, the product $MN$ is nilpotent and normal and contains $M$, so $MN = M$. Without such a maximal one the conclusion can fail ([[grp.nilpotent.false-fitting-in-infinite-groups]]).

<!-- unit: kind=proof id=grp.nilpotent.fitting-subgroup.proof-assemble-from-p-cores of=grp.nilpotent.fitting-subgroup check=attacked -->
**Proof B of the theorem on $F(G)$: assemble it from the $p$-cores, without Fitting's theorem.**

*Idea.* The product $M$ of the largest normal $p$-subgroups, one for each prime, is nilpotent. A nilpotent normal subgroup $N$ is the product of its Sylow subgroups, each of which is characteristic in $N$, hence normal in $G$, hence inside the $p$-core. So $N \le M$.

Let $p_1, \dots, p_k$ be the primes dividing $|G|$, and let $O_i = O_{p_i}(G)$, which is the largest normal $p_i$-subgroup of $G$ by part 1 of [[grp.nilpotent.p-core-is-intersection-of-sylows]]. Let $M = O_1 O_2 \cdots O_k$, a normal subgroup of $G$. Exactly as in the second paragraph of Proof B of Fitting's theorem, the orders of the $O_i$ are powers of distinct primes, so $|M| = |O_1| \cdots |O_k|$, each $O_i$ is a Sylow $p_i$-subgroup of $M$, and each is normal in $M$. By (e) implies (a) of [[grp.nilpotent.finite-characterisation]], $M$ is nilpotent.

Let $N$ be any nilpotent normal subgroup of $G$. For each $i$, $N$ has one Sylow $p_i$-subgroup $N_i$, which is characteristic in $N$ (it is the only subgroup of its order) and so normal in $G$. It is a normal $p_i$-subgroup of $G$, so $N_i \le O_i$. By (f) of [[grp.nilpotent.finite-characterisation]], $N = N_1 \cdots N_k \le M$. So $M$ is a nilpotent normal subgroup containing every nilpotent normal subgroup; it is therefore the subgroup they generate, $M = F(G)$, and part 1 holds. For part 2: each $O_i$ is characteristic in $G$, by part 1 of [[grp.nilpotent.p-core-is-intersection-of-sylows]], so an automorphism of $G$ maps $M = O_1 \cdots O_k$ onto itself. $\blacksquare$

*Uses.* [[grp.nilpotent.p-core-is-intersection-of-sylows]], [[grp.nilpotent.finite-characterisation]], [[grp.homs.characteristic-subgroup]], [[grp.cosets.product-formula]].
*Packaging.* Direct. Techniques: [[tech.argue-one-prime-at-a-time]], [[tech.pass-through-a-characteristic-subgroup]].

**Comparing the two proofs of the theorem on $F(G)$.** Proof A uses Fitting's theorem and nothing about primes; it would work in any group with only finitely many nilpotent normal subgroups, or with a maximal one, and it bounds the class of $F(G)$ by the sum of the classes of the factors, a poor bound. Proof B avoids Fitting's theorem and commutators altogether: the only closure property it needs is the elementary one, that a product of two normal $p$-subgroups is a $p$-subgroup. It needs finiteness throughout, and it shows at once that $F(G)$ is the product of the $p$-cores, so it proves [[grp.nilpotent.fitting-as-product-of-p-cores]] as well. Proof B also gives the right bound on the class: since $F(G)$ is the direct product of the $O_p(G)$, its class is the largest of their classes ([[grp.nilpotent.subgroups-split-over-primes]], part 4).

<!-- unit: kind=proof id=grp.nilpotent.p-core-is-intersection-of-sylows.proof-conjugate-into-every-sylow of=grp.nilpotent.p-core-is-intersection-of-sylows check=attacked -->
**Proof of the theorem on the $p$-core.**

*Idea.* Products of normal $p$-subgroups stay $p$-subgroups, which gives a largest one. A normal $p$-subgroup lies in one Sylow $p$-subgroup, and, being normal, in all its conjugates, which are all the Sylow $p$-subgroups.

*Part 1.* Let $A$ and $B$ be normal $p$-subgroups. Then $AB$ is a normal subgroup ([[grp.cosets.normal-intersection-and-product]]) of order $|A||B| / |A \cap B|$ ([[grp.cosets.product-formula]]). This is a whole number, and its only prime factor can be $p$, because $|A||B|$ is a power of $p$; so it is a power of $p$. There are finitely many normal $p$-subgroups, and by induction on their number their product is a normal $p$-subgroup containing each of them; as in Proof A of [[grp.nilpotent.fitting-subgroup]] it is the subgroup they generate, $O_p(G)$. An automorphism $\alpha$ of $G$ maps a normal $p$-subgroup to a normal $p$-subgroup (normality by the computation in that proof), so $\alpha(O_p(G)) \le O_p(G)$, and equality holds because the orders are equal.

*Part 2.* Let $D$ be the intersection of all the Sylow $p$-subgroups; there is at least one ([[grp.sylow.existence]]). Fix one, $P$. Every Sylow $p$-subgroup is $g P g^{-1}$ for some $g$, and every $g P g^{-1}$ is one ([[grp.sylow.conjugacy]]), so $D = \bigcap_g g P g^{-1}$, the core of $P$, which is a normal subgroup ([[grp.cosets.core]]). It lies in $P$, so it is a $p$-subgroup, and by part 1, $D \le O_p(G)$.

Conversely, $O_p(G)$ is a $p$-subgroup, so it lies in some Sylow $p$-subgroup $P_0$ ([[grp.sylow.containment]]). Let $Q$ be any Sylow $p$-subgroup, say $Q = g P_0 g^{-1}$. Since $O_p(G)$ is normal, $O_p(G) = g\, O_p(G)\, g^{-1} \le g P_0 g^{-1} = Q$. So $O_p(G)$ lies in every Sylow $p$-subgroup, and $O_p(G) \le D$. $\blacksquare$

*Uses.* [[grp.cosets.product-formula]], [[grp.cosets.normal-intersection-and-product]], [[grp.cosets.core]], [[grp.sylow.existence]], [[grp.sylow.conjugacy]], [[grp.sylow.containment]].
*Packaging.* Direct; two inclusions in part 2. Technique: [[tech.combine-all-conjugates]].

<!-- unit: kind=proof id=grp.nilpotent.fitting-as-product-of-p-cores.proof-sylow-subgroups-of-f of=grp.nilpotent.fitting-as-product-of-p-cores check=attacked -->
**Proof of the theorem on $F(G)$ and the $p$-cores: the Sylow subgroups of $F(G)$.**

*Idea.* The Sylow $p$-subgroup of the nilpotent group $F(G)$ is characteristic in it, so it is a normal $p$-subgroup of $G$; and $O_p(G)$, being a nilpotent normal subgroup, lies in $F(G)$.

Write $F = F(G)$, a nilpotent normal subgroup by [[grp.nilpotent.fitting-subgroup]]. Fix a prime $p$. By [[grp.nilpotent.finite-characterisation]], $F$ has exactly one Sylow $p$-subgroup $F_p$. It is characteristic in $F$, being the only subgroup of its order, so it is normal in $G$ ([[grp.homs.characteristic-subgroup]]). It is a normal $p$-subgroup of $G$, so $F_p \le O_p(G)$ by [[grp.nilpotent.p-core-is-intersection-of-sylows]]. Conversely, $O_p(G)$ is a finite $p$-group, hence nilpotent ([[grp.nilpotent.p-groups-nilpotent]]), and it is normal, so $O_p(G) \le F$. A $p$-subgroup of the finite nilpotent group $F$ lies in its only Sylow $p$-subgroup ([[grp.nilpotent.subgroups-split-over-primes]], part 2, or [[grp.sylow.containment]]), so $O_p(G) \le F_p$. Hence $F_p = O_p(G)$. By (f) of [[grp.nilpotent.finite-characterisation]], $F$ is the internal direct product of its Sylow subgroups $F_{p_1}, \dots, F_{p_k}$, where we may let $p_1, \dots, p_k$ run over all primes dividing $|G|$, since a prime dividing $|G|$ but not $|F|$ gives the trivial factor. $\blacksquare$

*Uses.* [[grp.nilpotent.fitting-subgroup]], [[grp.nilpotent.finite-characterisation]], [[grp.nilpotent.p-core-is-intersection-of-sylows]], [[grp.nilpotent.p-groups-nilpotent]], [[grp.nilpotent.subgroups-split-over-primes]], [[grp.homs.characteristic-subgroup]].
*Packaging.* Direct; two inclusions. Technique: [[tech.pass-through-a-characteristic-subgroup]].

Proof B of [[grp.nilpotent.fitting-subgroup]] proves this theorem along the way, by the same idea run in the other direction; no proof by a different idea is known to the writer of this lesson.

<!-- unit: kind=proof id=grp.nilpotent.fitting-contains-subnormal-nilpotent.proof-induct-on-the-defect of=grp.nilpotent.fitting-contains-subnormal-nilpotent check=attacked -->
**Proof of the theorem on subnormal subgroups: induct on the defect.**

*Idea.* For a normal subgroup $N$, $F(N)$ is characteristic in $N$, so normal in $G$. A subnormal subgroup is reached from $G$ by finitely many such steps.

*Normal subgroups first.* Let $N \trianglelefteq G$. The subgroup $F(N)$ is characteristic in $N$ (part 2 of [[grp.nilpotent.fitting-subgroup]]), so it is normal in $G$ ([[grp.homs.characteristic-subgroup]]); it is nilpotent, so $F(N) \le F(G)$, and $F(N) \le N$. Conversely, $N \cap F(G)$ is normal in $G$, hence in $N$, and nilpotent as a subgroup of $F(G)$ ([[grp.nilpotent.closure-properties]]); so $N \cap F(G) \le F(N)$. Hence $F(N) = N \cap F(G)$.

*Part 1.* Let $H$ be nilpotent and subnormal, $H = H_0 \trianglelefteq H_1 \trianglelefteq \cdots \trianglelefteq H_r = G$. We induct on $r$. If $r = 0$, then $G = H$ is nilpotent and $F(G) = G$ contains $H$. If $r \ge 1$, the chain $H_0 \trianglelefteq \cdots \trianglelefteq H_{r-1}$ shows $H$ subnormal in the finite group $H_{r-1}$ with a chain of length $r - 1$, so by induction $H \le F(H_{r-1})$; and $F(H_{r-1}) = H_{r-1} \cap F(G)$ by the normal case, since $H_{r-1} \trianglelefteq G$. So $H \le F(G)$. Since $F(G)$ is itself normal, hence subnormal, and nilpotent, it is the largest subnormal nilpotent subgroup.

*Part 2.* Let $H$ be subnormal in $G$. The subgroup $H \cap F(G)$ is normal in $H$ and nilpotent, so it lies in $F(H)$. Conversely, $F(H)$ is normal in $H$, and appending $F(H) \trianglelefteq H$ to a subnormal series of $H$ shows that $F(H)$ is subnormal in $G$. It is nilpotent, so $F(H) \le F(G)$ by part 1, and $F(H) \le H \cap F(G)$. $\blacksquare$

*Uses.* [[grp.nilpotent.fitting-subgroup]], [[grp.homs.characteristic-subgroup]], [[grp.nilpotent.closure-properties]], [[grp.series.subnormal-subgroup]].
*Packaging.* Induction on the length of a subnormal series. Techniques: [[tech.induct-along-a-series]], [[tech.pass-through-a-characteristic-subgroup]].

<!-- unit: kind=proof id=grp.nilpotent.frattini-in-fitting.proof-pull-back-through-phi of=grp.nilpotent.frattini-in-fitting check=attacked -->
**Proof of the theorem on the Frattini subgroup and the centre: pull back through the quotient.**

*Idea.* $\Phi(G)$ and $Z(G)$ are nilpotent normal subgroups. The preimage of $F(G/N)$ for $N = \Phi(G)$ or $N = Z(G)$ is nilpotent because nilpotency lifts through these two quotients.

*Part 1.* $\Phi(G)$ is characteristic in $G$ ([[grp.nilpotent.frattini-subgroup-definition]]), so normal, and nilpotent ([[grp.nilpotent.frattini-nilpotent]]); so $\Phi(G) \le F(G)$. Write $\bar G = G/\Phi(G)$. The image $F(G)/\Phi(G)$ is normal in $\bar G$ and nilpotent ([[grp.nilpotent.closure-properties]]), so $F(G)/\Phi(G) \le F(\bar G)$. Conversely, by [[grp.homs.correspondence]], $F(\bar G) = L/\Phi(G)$ for a normal subgroup $L$ of $G$ containing $\Phi(G)$. Since $L/\Phi(G)$ is nilpotent, $L$ is nilpotent by [[grp.nilpotent.nilpotent-modulo-frattini]]. So $L \le F(G)$ and $F(\bar G) \le F(G)/\Phi(G)$.

*Part 2.* $Z(G)$ is abelian and normal, so $Z(G) \le F(G)$. As in part 1, $F(G)/Z(G) \le F(G/Z(G))$. Conversely, write $F(G/Z(G)) = L/Z(G)$ with $L$ normal in $G$. Every element of $Z(G)$ commutes with every element of $L$, so $Z(G) \le Z(L)$. Since $L/Z(G)$ is nilpotent and $Z(G)$ is a central subgroup of $L$, part 1 of [[grp.nilpotent.central-quotient-criterion]], applied to the group $L$, shows that $L$ is nilpotent. So $L \le F(G)$. $\blacksquare$

*Uses.* [[grp.nilpotent.frattini-subgroup-definition]], [[grp.nilpotent.frattini-nilpotent]], [[grp.nilpotent.nilpotent-modulo-frattini]], [[grp.nilpotent.central-quotient-criterion]], [[grp.nilpotent.closure-properties]], [[grp.homs.correspondence]].
*Packaging.* Two inclusions in each part. Technique: [[tech.lift-from-a-quotient]].

The two parts are one idea with two different lifting theorems. The same proof gives $F(G/N) = F(G)/N$ for every normal subgroup $N$ through which nilpotency lifts, and for no other kind of $N$ is the equality guaranteed ([[grp.nilpotent.false-fitting-of-quotient]]).

<!-- unit: kind=proof id=grp.nilpotent.fitting-centralises-chief-factors.proof-meet-the-centre-of-f of=grp.nilpotent.fitting-centralises-chief-factors check=attacked -->
**Proof A of the theorem on chief factors: meet the centre of $F$.**

*Idea.* A minimal normal subgroup $N$ either misses $F$, and then commutes with it, or lies in $F$; then it meets the centre of $F$, which is normal in $G$, and minimality pulls all of $N$ into that centre. Chief factors are minimal normal subgroups of quotients, and $F(G)$ maps into the Fitting subgroup of each quotient.

*$C_G(H/K)$ is a normal subgroup.* For $g \in G$ the map $hK \mapsto g h g^{-1} K$ is an automorphism of $H/K$, since $H$ and $K$ are normal, and $g \mapsto$ (this map) is a homomorphism from $G$ to the automorphism group of $H/K$. Its kernel is the set of $g$ with $h^{-1} g h g^{-1} = [h, g^{-1}] \in K$ for all $h \in H$; since the kernel is closed under inverses, it is the set of $g$ with $[h, g] \in K$ for all $h$, which is $C_G(H/K)$. A kernel is a normal subgroup.

*Part 1.* $N \cap F$ is normal in $G$ and lies in $N$, so it is $\lbrace e \rbrace$ or $N$, by minimality.

- If $N \cap F = \lbrace e \rbrace$, then $[N, F] \le N \cap F = \lbrace e \rbrace$ by part 1 of [[grp.nilpotent.commutator-of-normal-products]].
- If $N \le F$, then $N$ is a non-trivial normal subgroup of the nilpotent group $F$, so $N \cap Z(F) \ne \lbrace e \rbrace$ ([[grp.nilpotent.normal-meets-centre]]). The centre $Z(F)$ is characteristic in $F$, which is normal in $G$, so $Z(F)$ is normal in $G$, and so is $N \cap Z(F)$. It is a non-trivial normal subgroup of $G$ inside $N$, so it is $N$: $N \le Z(F)$. Then $N$ is abelian and $[N, F] = \lbrace e \rbrace$.

If $N$ is abelian it is a nilpotent normal subgroup, so $N \le F$, and the second case applies. If $N$ is not abelian the second case is impossible, so the first holds.

*Part 2.* Let $H/K$ be a chief factor. By [[grp.homs.correspondence]], $H/K$ is a minimal normal subgroup of $G/K$. The image $FK/K$ is a nilpotent normal subgroup of $G/K$, so $FK/K \le F(G/K)$. By part 1 applied to $G/K$, $F(G/K)$ centralises $H/K$. So for $h \in H$ and $f \in F$ the cosets $hK$ and $fK$ commute, that is $[h, f] \in K$.

*Part 3.* Let $C = \bigcap_{i=1}^n C_G(G_i/G_{i-1})$, a normal subgroup of $G$. By part 2, $F \le C$. Conversely, put $C_i = C \cap G_i$, normal subgroups of $G$ with $\lbrace e \rbrace = C_0 \le C_1 \le \cdots \le C_n = C$. For $x \in C_{i}$ and $c \in C$ with $i \ge 1$: $[x, c] \in G_{i-1}$ because $c \in C_G(G_i/G_{i-1})$ and $x \in G_i$; and $[x, c] \in C$ because $x, c \in C$. So $[C_i, C] \le C_{i-1}$, and $(C_i)$ is a central series of $C$ ([[grp.nilpotent.central-series-definition]]). So $C$ is nilpotent and normal, and $C \le F$. The intersection over all chief factors of $G$ lies inside $C$, the intersection over the factors of one chief series, and contains $F$ by part 2; so it equals $F$ too. $\blacksquare$

*Uses.* [[grp.nilpotent.normal-meets-centre]], [[grp.nilpotent.commutator-of-normal-products]], [[grp.homs.characteristic-subgroup]], [[grp.homs.correspondence]], [[grp.nilpotent.central-series-definition]], [[grp.series.chief-series]].
*Packaging.* Part 1 by cases; parts 2 and 3 direct. Techniques: [[tech.trap-a-minimal-normal-subgroup-in-the-centre]] (part 1), [[tech.work-in-a-quotient]] (part 2), [[tech.restrict-and-project-a-series]] (part 3).

<!-- unit: kind=proof id=grp.nilpotent.fitting-centralises-chief-factors.proof-fixed-points-prime-by-prime of=grp.nilpotent.fitting-centralises-chief-factors check=attacked -->
**Proof B of part 2 of the theorem on chief factors: fixed points, one prime at a time.**

*Idea.* Split $F(G)$ into its $p$-cores. A $p$-core acting on a chief factor that is a $p$-group has a non-trivial set of fixed points, by counting modulo $p$, and that set is normal, so it is everything. A $q$-core with $q \ne p$ meets a $p$-group factor in the identity, so it commutes with it. A non-abelian chief factor meets the nilpotent image of $F$ in the identity.

Let $H/K$ be a chief factor of $G$ and write $V = H/K$, a minimal normal subgroup of $G/K$. The centraliser $C_G(H/K)$ is a subgroup, and $F(G) = \prod_r O_r(G)$ over the primes $r$ dividing $|G|$ ([[grp.nilpotent.fitting-as-product-of-p-cores]]); so it suffices to show that each $O_r(G)$ centralises $V$, or to treat $F(G)$ at once.

*$V$ not abelian.* $W = (F(G)K/K) \cap V$ is normal in $G/K$ and nilpotent, as a subgroup of the image of $F(G)$. By minimality $W = \lbrace e \rbrace$ or $W = V$. If $W = V$, then $V$ is nilpotent and non-trivial, so $Z(V) \ne \lbrace e \rbrace$ ([[grp.nilpotent.normal-meets-centre]]); $Z(V)$ is characteristic in $V$, so normal in $G/K$, and by minimality $Z(V) = V$, so $V$ is abelian, which it is not. So $W = \lbrace e \rbrace$, the normal subgroups $F(G)K/K$ and $V$ of $G/K$ commute elementwise ([[grp.products.normal-trivial-intersection-commute]]), and $[H, F(G)] \le K$.

*$V$ abelian.* Let $p$ be a prime dividing $|V|$. The elements $v \in V$ with $v^p = e$ form a subgroup, because $V$ is abelian; it is non-trivial by [[grp.actions.cauchy]], and every automorphism of $V$ maps it to itself, so it is normal in $G/K$. By minimality it is $V$, so $V$ is a $p$-group.

- For a prime $r \ne p$: $(O_r(G)K/K) \cap V$ is normal in $G/K$, and its order divides a power of $r$ (it lies in the image of an $r$-group) and a power of $p$. So it is trivial, and as before $O_r(G)$ centralises $V$.
- For $r = p$: let $P = O_p(G)$ act on $V$ by conjugation, $x \cdot hK = x h x^{-1} K$. The fixed points form a subgroup $C_V(P)$ of $V$. By [[grp.actions.fixed-point-congruence]], $|C_V(P)| \equiv |V| \equiv 0 \pmod p$, and $C_V(P)$ contains the identity coset, so $|C_V(P)| \ge p$. It is normal in $G/K$: for $g \in G$, $v \in C_V(P)$ and $x \in P$, the element $g^{-1} x g$ lies in $P$, so $x (g v g^{-1}) x^{-1} = g\, (g^{-1} x g)\, v\, (g^{-1} x g)^{-1} g^{-1} = g v g^{-1}$. By minimality $C_V(P) = V$: $P$ centralises $V$.

So every $O_r(G)$ centralises $V$, and so does their product $F(G)$. $\blacksquare$

*Uses.* [[grp.nilpotent.fitting-as-product-of-p-cores]], [[grp.actions.fixed-point-congruence]], [[grp.actions.cauchy]], [[grp.nilpotent.normal-meets-centre]], [[grp.products.normal-trivial-intersection-commute]].
*Packaging.* By cases on the chief factor, and on the primes. Techniques: [[tech.argue-one-prime-at-a-time]], [[tech.count-fixed-points-mod-p]], [[tech.trap-a-commutator-in-two-normal-subgroups]].

**Comparing the two proofs.** Proof A uses that $F(G)$ is nilpotent, through the theorem that its normal subgroups meet its centre, and proves part 2 by reducing it to part 1 in a quotient. Proof B treats a chief factor directly and uses only the $p$-cores, each of which is a $p$-group; it shows, prime by prime, that $O_p(G)$ centralises every chief factor whose order is a power of $p$, and that $O_q(G)$ for $q \ne p$ centralises it for the simpler reason that the two meet in the identity. It never uses that $O_p(G)$ is nilpotent, only that it is a $p$-group. The case of a non-abelian factor is the same in both. Proof B is the one that refines: it separates the work done by each prime, which is the first step in studying, prime by prime, which elements centralise which chief factors.

<!-- unit: kind=proof id=grp.nilpotent.fitting-nontrivial-in-solvable.proof-minimal-normal-is-abelian of=grp.nilpotent.fitting-nontrivial-in-solvable check=attacked -->
**Proof A of the theorem on solvable groups: a minimal normal subgroup is abelian.**

*Idea.* The derived subgroup of a minimal normal subgroup is normal in $G$ and smaller, so it is trivial.

$G$ is finite and non-trivial, so it has a non-trivial normal subgroup of least order, a minimal normal subgroup. Let $N$ be any minimal normal subgroup. It is solvable ([[grp.solvable.closure-properties]]) and non-trivial, so $N' \ne N$: if $N' = N$, the derived series of $N$ would stay at $N \ne \lbrace e \rbrace$ for ever ([[grp.solvable.solvable-group]]). $N'$ is characteristic in $N$, hence normal in $G$, and lies in $N$; by minimality $N' = \lbrace e \rbrace$, so $N$ is abelian. By part 1 of [[grp.nilpotent.fitting-centralises-chief-factors]], $N \le Z(F(G))$. In particular $F(G) \ne \lbrace e \rbrace$.

For the last claim, let $G^{(d)} = \lbrace e \rbrace$ with $d \ge 1$ least ([[grp.solvable.derived-series]]). Then $A = G^{(d-1)}$ is non-trivial, $A' = G^{(d)} = \lbrace e \rbrace$, and $A$ is characteristic in $G$; so $A$ is an abelian normal subgroup and $A \le F(G)$. $\blacksquare$

*Uses.* [[grp.solvable.closure-properties]], [[grp.solvable.solvable-group]], [[grp.solvable.derived-series]], [[grp.homs.characteristic-subgroup]], [[grp.nilpotent.fitting-centralises-chief-factors]].
*Packaging.* Direct. Technique: [[tech.pass-through-a-characteristic-subgroup]].

<!-- unit: kind=proof id=grp.nilpotent.fitting-nontrivial-in-solvable.proof-last-term-of-derived-series of=grp.nilpotent.fitting-nontrivial-in-solvable check=attacked -->
**Proof B that $F(G) \ne \lbrace e \rbrace$: the bottom of the derived series.**

*Idea.* The last non-trivial term of the derived series is an abelian characteristic subgroup.

With $d$ and $A = G^{(d-1)}$ as in the last paragraph of Proof A, $A$ is non-trivial, abelian and normal, so $\lbrace e \rbrace \ne A \le F(G)$. $\blacksquare$

*Uses.* [[grp.solvable.derived-series]], [[grp.homs.characteristic-subgroup]].
*Packaging.* Direct. Technique: [[tech.pass-through-a-characteristic-subgroup]].

**Comparing the two proofs.** Both find a non-trivial abelian normal subgroup. Proof A finds one at the bottom of the lattice of normal subgroups, and with the theorem on chief factors places every minimal normal subgroup in the centre of $F(G)$. Proof B finds one at the bottom of the derived series; it is shorter and gives only $F(G) \ne \lbrace e \rbrace$. They are two different choices of the subgroup, so two ideas, though small ones. Neither works without solvability: in $A_5$ the only minimal normal subgroup is $A_5$ itself, and the derived series does not descend.

## Examples and false neighbours

<!-- unit: kind=example id=grp.nilpotent.eg-fitting-subgroups-of-small-groups check=attacked,script -->
**Example (Fitting subgroups and $p$-cores of some standard groups).**

| Group $G$ | Order | $F(G)$ | $O_2(G)$ | $O_3(G)$ | $O_5(G)$ |
|---|---|---|---|---|---|
| $S_3$ | 6 | $A_3 \cong C_3$ | $1$ | $A_3$ | $1$ |
| $A_4$ | 12 | $V_4$ | $V_4$ | $1$ | $1$ |
| $S_4$ | 24 | $V_4$ | $V_4$ | $1$ | $1$ |
| $SL_2(\mathbb{F}_3)$ | 24 | $Q \cong Q_8$ | $Q$ | $1$ | $1$ |
| $GL_2(\mathbb{F}_3)$ | 48 | $Q \cong Q_8$ | $Q$ | $1$ | $1$ |
| Frobenius group of order 20 | 20 | $T \cong C_5$ | $1$ | $1$ | $T$ |
| $S_3 \times S_3$ | 36 | $A_3 \times A_3$ | $1$ | $A_3 \times A_3$ | $1$ |
| $A_5$, $S_5$ | 60, 120 | $1$ | $1$ | $1$ | $1$ |

Here $1$ is the trivial subgroup. The reasons, using [[grp.nilpotent.fitting-as-product-of-p-cores]] throughout, so that $F(G)$ is the product of the $p$-cores:

- *$S_3$, $A_4$, $S_4$.* $A_3$ is a normal subgroup of order $3$ of $S_3$, its only Sylow $3$-subgroup; a normal $2$-subgroup of $S_3$ would have order $1$ or $2$, and none of the three subgroups of order $2$ is normal, since they are conjugate to one another. In $A_4$, $V_4$ is a normal Sylow $2$-subgroup; there are four subgroups of order $3$, so none is normal, and $O_3(A_4) = 1$. In $S_4$, $O_2$ and $O_3$ are computed in [[grp.nilpotent.eg-p-cores-of-s4]].
- *$SL_2(\mathbb{F}_3)$ and $GL_2(\mathbb{F}_3)$.* Take as known that $SL_2(\mathbb{F}_3)$, of order $24$, has a normal Sylow $2$-subgroup $Q$ isomorphic to $Q_8$ ([[grp.linear.sl2-f3-structure]]), and is normal of index $2$ in $GL_2(\mathbb{F}_3)$. The matrices $u$ with rows $(1, 1), (0, 1)$ and $v$ with rows $(1, 0), (1, 1)$ have order $3$ and generate different subgroups, so no Sylow $3$-subgroup is normal and $O_3 = 1$ in both groups. So $F(SL_2(\mathbb{F}_3)) = Q$. The subgroup $Q$ is characteristic in $SL_2(\mathbb{F}_3)$ (its only subgroup of order $8$), so normal in $GL_2(\mathbb{F}_3)$; and $O_2(GL_2(\mathbb{F}_3)) \cap SL_2(\mathbb{F}_3)$ is a normal $2$-subgroup of $SL_2(\mathbb{F}_3)$, so it lies in $Q$; since $Q$ is itself a normal $2$-subgroup of $GL_2(\mathbb{F}_3)$, $O_2(GL_2(\mathbb{F}_3))$ contains $Q$ and has order $8$ or $16$ (its image in $GL_2(\mathbb{F}_3)/SL_2(\mathbb{F}_3)$ has order at most $2$). It is not $16$: a normal subgroup of order $16$ would be a normal Sylow $2$-subgroup and contain every element of $2$-power order, but the matrices $d$ with rows $(1, 0), (0, -1)$ and $d'$ with rows $(1, 1), (0, -1)$ have order $2$ and $d d' = u$ has order $3$. So $O_2(GL_2(\mathbb{F}_3)) = Q$, and $F(GL_2(\mathbb{F}_3)) = Q \times 1 = Q$.
- *The Frobenius group of order $20$.* It is the group of maps $x \mapsto ax + b$ of $\mathbb{F}_5$ with $a \ne 0$, and $T$ is the subgroup of translations $x \mapsto x + b$, normal as the kernel of the homomorphism to $a$. A map $x \mapsto ax + b$ with $a \ne 1$ fixes the point $b/(1 - a)$ and so has order equal to the order of $a$, which is $2$ or $4$; it does not commute with the translation $x \mapsto x + 1$, since conjugating that translation by it gives $x \mapsto x + a$. In a nilpotent group elements of coprime orders commute ([[grp.nilpotent.coprime-orders-commute]]), so $F(G)$ contains no such map, and $F(G) = T$.
- *$S_3 \times S_3$.* $A_3 \times A_3$ is a normal Sylow $3$-subgroup. A normal $2$-subgroup would contain, with an element $(t, u)$ where $t$ is a transposition, its conjugate by $(c, e)$ for a three-cycle $c$, and then the product $(t, u)(c t c^{-1}, u)^{-1} = (t c t c^{-1}, e)$, whose first coordinate is a three-cycle; so it would contain an element of order $3$. The same holds with the coordinates exchanged, so $O_2 = 1$.
- *$A_5$ and $S_5$.* See [[grp.nilpotent.eg-trivial-fitting-in-a5-and-s5]].

In every row with $F(G) \ne 1$ the group is solvable and $F(G)$ contains each minimal normal subgroup, as [[grp.nilpotent.fitting-nontrivial-in-solvable]] requires.

<!-- unit: kind=example id=grp.nilpotent.eg-fitting-subgroup-of-dihedral-groups check=attacked -->
**Example (dihedral groups).** Let $D_n = \langle r, s \rangle$ with $r$ of order $n$, $n \ge 3$. The rotation subgroup $\langle r \rangle$ is cyclic and normal of index $2$, so $\langle r \rangle \le F(D_n) \le D_n$, and $F(D_n)$ is one of the two. By [[grp.nilpotent.dihedral-nilpotent]], $D_n$ is nilpotent exactly when $n$ is a power of $2$. So
$$F(D_n) = D_n \text{ if } n \text{ is a power of } 2, \qquad F(D_n) = \langle r \rangle \text{ otherwise.}$$
In the second case, writing $n = 2^a m$ with $m > 1$ odd, $O_2(D_n) = \langle r^m \rangle$ has order $2^a$, and for an odd prime $p$, $O_p(D_n)$ is the subgroup of $\langle r \rangle$ of order the power of $p$ dividing $n$: these are the Sylow subgroups of the cyclic group $F(D_n)$. For $n = 6$ this is the pair at the head of the lesson.

<!-- unit: kind=example id=grp.nilpotent.eg-p-cores-of-s4 check=attacked,script -->
**Example ($O_2(S_4)$ and $O_3(S_4)$ as intersections of Sylow subgroups).** The Sylow $2$-subgroups of $S_4$ have order $8$, and there are three of them:
$$\begin{aligned} P_1 &= V_4 \cup \lbrace (1\,2), (3\,4), (1\,3\,2\,4), (1\,4\,2\,3) \rbrace, \\ P_2 &= V_4 \cup \lbrace (1\,3), (2\,4), (1\,2\,3\,4), (1\,4\,3\,2) \rbrace, \\ P_3 &= V_4 \cup \lbrace (1\,4), (2\,3), (1\,2\,4\,3), (1\,3\,4\,2) \rbrace . \end{aligned}$$
The three sets of four elements outside $V_4$ are disjoint, so $P_1 \cap P_2 \cap P_3 = V_4$, and by [[grp.nilpotent.p-core-is-intersection-of-sylows]], $O_2(S_4) = V_4$. The Sylow $3$-subgroups are the four subgroups generated by a three-cycle, $\langle (1\,2\,3) \rangle$, $\langle (1\,2\,4) \rangle$, $\langle (1\,3\,4) \rangle$, $\langle (2\,3\,4) \rangle$; any two meet in $e$, so $O_3(S_4) = 1$. Hence $F(S_4) = V_4 \times 1 = V_4$.

<!-- unit: kind=example id=grp.nilpotent.eg-class-bound-attained-in-d4 check=attacked,script -->
**Example (the bound $c + d$ is attained).** In $D_4 = \langle r, s \rangle$, with $r$ of order $4$, the subgroups $H = \langle r \rangle \cong C_4$ and $K = \langle r^2, s \rangle = \lbrace e, r^2, s, r^2 s \rbrace \cong V_4$ have index $2$, so they are normal, and they are abelian, of class $1$. Their product is $D_4$, which has class $2 = 1 + 1$, since $\gamma_2(D_4) = \langle r^2 \rangle \ne \lbrace e \rbrace$ and $\gamma_3(D_4) = \lbrace e \rbrace$ ([[grp.nilpotent.dihedral-nilpotent]]). Exercise 17 extends this to classes $1$ and $d$ for every $d$.

<!-- unit: kind=example id=grp.nilpotent.eg-fitting-series-of-s4 check=attacked,script -->
**Example (the Fitting series of $S_4$).** $F_1(S_4) = V_4$. The quotient $S_4 / V_4$ has order $6$ and is not abelian (the images of $(1\,2)$ and $(1\,2\,3)$ do not commute, since their commutator is a three-cycle, which is not in $V_4$), so it is isomorphic to $S_3$, whose Fitting subgroup is its subgroup of order $3$. The preimage of that subgroup is $A_4$, so $F_2(S_4) = A_4$. Then $S_4 / A_4$ has order $2$, so $F_3(S_4) = S_4$. The Fitting series is
$$\lbrace e \rbrace < V_4 < A_4 < S_4,$$
and $S_4$ has Fitting length $3$. Here it coincides with the derived series read upwards; in general the two differ (in $D_6$, the Fitting series is $1 < \langle r \rangle < D_6$ and the derived series is $D_6 > \langle r^2 \rangle > 1$).

<!-- unit: kind=example id=grp.nilpotent.eg-trivial-fitting-in-a5-and-s5 check=attacked,script -->
**Non-example ($A_5$ and $S_5$ have trivial Fitting subgroup).** $A_5$ is simple and not abelian. A nilpotent normal subgroup of $A_5$ is $1$ or $A_5$; and $A_5$ is not nilpotent, since otherwise its centre would be a non-trivial normal subgroup ([[grp.nilpotent.normal-meets-centre]]), hence all of $A_5$, and $A_5$ would be abelian. So $F(A_5) = 1$. For $S_5$: $F(S_5) \cap A_5 = F(A_5) = 1$ by [[grp.nilpotent.fitting-contains-subnormal-nilpotent]], so $F(S_5)$ has order at most $2$ (its image in $S_5/A_5$ is a copy of it). A normal subgroup of order $2$ is central, since conjugation fixes its only non-identity element, and $Z(S_5) = 1$ ([[grp.permutations.centre-of-sn]]). So $F(S_5) = 1$. Neither group is solvable, which is the hypothesis of [[grp.nilpotent.fitting-nontrivial-in-solvable]] that fails.

<!-- unit: kind=false-statement id=grp.nilpotent.false-product-of-nilpotent-subgroups check=attacked,script -->
**False: "if $H$ and $K$ are nilpotent subgroups of $G$ and $HK$ is a subgroup, then $HK$ is nilpotent."** It stays false when one of the two is normal.

*Why it is tempting.* Fitting's theorem looks as if it is about products, and the product being a subgroup looks like the only obstacle.

*Witness.* $S_3 = A_3 \langle (1\,2) \rangle$. Both factors are abelian, $A_3$ is normal, so the product is a subgroup, and it is all of $S_3$, which is not nilpotent. No smaller witness exists: a group of order less than $6$ has prime power order, or order $1$, and is nilpotent ([[grp.nilpotent.p-groups-nilpotent]]).

*Where the argument fails.* In Step 1 of Proof A of [[grp.nilpotent.fitting-theorem]], with $H = \langle (1\,2) \rangle$ and $K = A_3$, the case $m = 0$ uses $[A, H] \le H$, which needs $H$ normal. Here $[A_3, \langle (1\,2) \rangle] = A_3$, which does not lie in $\langle (1\,2) \rangle$; commutators with $(1\,2)$ never leave $A_3$, so $\gamma_n(S_3) = A_3$ for every $n \ge 2$.

<!-- unit: kind=false-statement id=grp.nilpotent.false-product-of-abelian-normal-is-abelian check=attacked,script -->
**False: "the product of two abelian normal subgroups is abelian."**

*Why it is tempting.* Each factor is abelian, and normality makes the product a subgroup; one expects the class not to grow.

*Witness.* $D_4 = \langle r \rangle \langle r^2, s \rangle$, as in [[grp.nilpotent.eg-class-bound-attained-in-d4]]; another is $Q_8 = \langle i \rangle \langle j \rangle$, a product of two cyclic subgroups of index $2$. Order $8$ is the least possible. A group of order less than $8$ has order $1$, a prime, $4$ or $6$. Groups of order $1$, a prime or $4$ are abelian ([[grp.pgroups.order-p-squared]] for order $4$), and the groups of order $6$ are $C_6$ and $S_3$ ([[grp.classification.order-up-to-7]]). The abelian normal subgroups of $S_3$ are $1$ and $A_3$, and no product of two of them is $S_3$.

*Where the argument fails.* Fitting's theorem bounds the class by $1 + 1 = 2$, not by $1$. In Step 1 of its Proof A, a commutator $[X_1, X_2]$ with one entry $H$ and one entry $K$ lies in $H \cap K$ but need not be trivial: here $[r, s] = r^{-2} \ne e$.

<!-- unit: kind=false-statement id=grp.nilpotent.false-fitting-in-infinite-groups check=attacked -->
**False: "in every group the nilpotent normal subgroups generate a nilpotent subgroup"** (the hypothesis "finite" dropped from [[grp.nilpotent.fitting-subgroup]]).

*Why it is tempting.* Fitting's theorem holds in every group, and the subgroup generated is the union of the products of finitely many of them.

*Witness.* Let $G$ be the group of sequences $(g_1, g_2, \dots)$ with $g_k \in D_{2^k}$ and only finitely many $g_k \ne e$, as in [[grp.nilpotent.eg-direct-sum-of-dihedral-2-groups]]. For each $k$ the sequences that are $e$ outside place $k$ form a normal subgroup isomorphic to $D_{2^k}$, nilpotent of class $k$. Together these subgroups generate $G$, and $G$ is not nilpotent, as shown in that example.

*Where the argument fails.* Proof A of [[grp.nilpotent.fitting-subgroup]] multiplies finitely many subgroups. Here every product of finitely many of them is nilpotent, by Fitting's theorem, but the product of the first $k$ has class $k$, and no single class bounds them all. The subgroup generated is the union of an increasing chain of nilpotent normal subgroups of unbounded class.

<!-- unit: kind=false-statement id=grp.nilpotent.false-fitting-of-quotient check=attacked,script -->
**False: "$F(G/N) = F(G)N/N$ for every normal subgroup $N$ of a finite group $G$."**

*Why it is tempting.* It holds for $N = \Phi(G)$ and $N = Z(G)$ ([[grp.nilpotent.frattini-in-fitting]]), and the inclusion $F(G)N/N \le F(G/N)$ always holds, since $F(G)N/N$ is a nilpotent normal subgroup of $G/N$.

*Witness.* $G = S_3$, $N = A_3$. Then $F(G) = A_3 = N$, so $F(G)N/N$ is trivial, while $G/N$ has order $2$ and $F(G/N) = G/N$. No smaller witness exists: for a nilpotent group both sides equal $G/N$, and every group of order less than $6$ is nilpotent.

*Where the argument fails.* For the reverse inclusion one takes the preimage $L$ of $F(G/N)$ and needs $L$ nilpotent. Here $L = S_3$, and $L/N$ is nilpotent while $L$ is not: an extension of a nilpotent group by a nilpotent group need not be nilpotent ([[grp.nilpotent.false-extension-closed]]). The lifting works when $N \le \Phi(G)$ or $N \le Z(G)$, and $A_3$ is in neither.

<!-- unit: kind=false-statement id=grp.nilpotent.false-fitting-monotone check=attacked,script -->
**False: "$F(H) \le F(G)$ for every subgroup $H$ of a finite group $G$."**

*Why it is tempting.* It holds for subnormal $H$ ([[grp.nilpotent.fitting-contains-subnormal-nilpotent]]), and many operations defined by "largest" are monotone.

*Witness.* $H = \langle (1\,2) \rangle$ in $S_3$. $H$ is abelian, so $F(H) = H$, while $F(S_3) = A_3$ does not contain $(1\,2)$. The witness is of least order, as for the previous false statement.

*Where the argument fails.* $F(H)$ is normal in $H$, but $H$ is not subnormal in $S_3$: the only subgroups of $S_3$ containing $H$ are $H$ and $S_3$, and $H$ is not normal in $S_3$. So $F(H)$ need not be subnormal in $G$, and part 1 of the theorem does not apply.

<!-- unit: kind=false-statement id=grp.nilpotent.false-fitting-quotient-is-nilpotent check=attacked,script -->
**False: "$G/F(G)$ is nilpotent for every finite solvable group $G$."**

*Why it is tempting.* For the small solvable groups one meets first ($S_3$, $D_n$, $A_4$, the Frobenius group of order $20$, $SL_2(\mathbb{F}_3)$) the quotient by $F(G)$ is cyclic.

*Witness.* $S_4$: $F(S_4) = V_4$ and $S_4 / V_4 \cong S_3$ is not nilpotent ([[grp.nilpotent.eg-fitting-series-of-s4]]).

*No smaller group is a witness.* Let $G$ be solvable with $G/F(G)$ not nilpotent. Then $|G/F(G)| \ge 6$, since groups of order less than $6$ are nilpotent, and $F(G) \ne 1$ by [[grp.nilpotent.fitting-nontrivial-in-solvable]]. If $|F(G)| \ge 4$ then $|G| \ge 24$. Suppose $|F(G)|$ is $2$ or $3$; write $F = F(G)$, cyclic of prime order, and $C = C_G(F)$, the kernel of the action of $G$ on $F$ by conjugation, a normal subgroup of $G$ ([[grp.homs.n-over-c]], with $N_G(F) = G$). Since $F$ is abelian, $F \le C$, and $C$ centralises $F$, so $F \le Z(C)$. By part 2 of [[grp.nilpotent.fitting-contains-subnormal-nilpotent]], applied to the normal subgroup $C$, $F(C) = C \cap F = F$; by part 2 of [[grp.nilpotent.frattini-in-fitting]], applied to $C$, $Z(C) \le F(C) = F$. So $Z(C) = F$, and the same part gives $F(C/Z(C)) = F(C)/Z(C) = \lbrace e \rbrace$. The group $C/Z(C)$ is solvable, as a quotient of a subgroup of $G$ ([[grp.solvable.closure-properties]]), so by [[grp.nilpotent.fitting-nontrivial-in-solvable]] it is trivial: $C = Z(C) = F$. Hence $G/F = G/C_G(F)$ is isomorphic to a subgroup of $\operatorname{Aut}(F)$ ([[grp.homs.n-over-c]]), which is abelian, since every automorphism of a cyclic group is a power map $x \mapsto x^k$ and power maps commute ([[grp.homs.aut-of-cyclic]]). Then $G/F(G)$ would be abelian, hence nilpotent. So $|G| \ge 24$. This uses only this lesson and earlier units, not the theorem of the next lesson that $C_G(F(G)) \le F(G)$ for every finite solvable group.

*Where the argument fails.* The tempting argument is that $G/F(G)$ "has had its nilpotent part removed" and so should be small. But $F(G/F(G))$ need not be trivial (Exercise 4(a)), and the Fitting series of $S_4$ needs three steps.

<!-- unit: kind=false-statement id=grp.nilpotent.false-fitting-centralises-normal-subgroups check=attacked,script -->
**False: "$F(G)$ centralises every abelian normal subgroup of $G$"** (the word "minimal" dropped from part 1 of [[grp.nilpotent.fitting-centralises-chief-factors]]).

*Why it is tempting.* $F(G)$ centralises every minimal normal subgroup, and an abelian normal subgroup is a product of pieces that look minimal.

*Witness.* $G = D_4$, which is nilpotent, so $F(G) = D_4$. The subgroup $\langle r \rangle$ is abelian and normal, and $s$ does not centralise it: $s r s^{-1} = r^{-1} \ne r$. The minimal normal subgroup of $D_4$ is $\langle r^2 \rangle = Z(D_4)$, which $F(G)$ does centralise.

*Where the argument fails.* Proof A of the theorem uses minimality at the step where $N \cap Z(F)$, a non-trivial normal subgroup inside $N$, is forced to be all of $N$. For $N = \langle r \rangle$ in $D_4$, $N \cap Z(F) = \langle r^2 \rangle$ is a proper subgroup of $N$.

## Exercises

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** There are five groups of order $12$: $C_{12}$, $C_2 \times C_6$, $A_4$, $D_6$, and the dicyclic group $\mathrm{Dic}_3 = \langle a, x \rangle$ with $a$ of order $6$, $x^2 = a^3$ and $x a x^{-1} = a^{-1}$. For each, find $F(G)$, $O_2(G)$ and $O_3(G)$.

<details>
<summary>Solution</summary>

**Answer.**

| $G$ | $F(G)$ | $O_2(G)$ | $O_3(G)$ |
|---|---|---|---|
| $C_{12}$ | $G$ | its subgroup of order $4$ | its subgroup of order $3$ |
| $C_2 \times C_6$ | $G$ | its subgroup of order $4$, a copy of $V_4$ | its subgroup of order $3$ |
| $A_4$ | $V_4$ | $V_4$ | $1$ |
| $D_6$ | $\langle r \rangle \cong C_6$ | $\langle r^3 \rangle$ | $\langle r^2 \rangle$ |
| $\mathrm{Dic}_3$ | $\langle a \rangle \cong C_6$ | $\langle a^3 \rangle$ | $\langle a^2 \rangle$ |

*The abelian groups.* They are nilpotent, so $F(G) = G$, and each Sylow subgroup is normal, so it is the largest normal $p$-subgroup.

*$A_4$.* $V_4$ is a normal Sylow $2$-subgroup, so $O_2(A_4) = V_4$. The eight three-cycles of $A_4$ lie in four subgroups of order $3$, so no subgroup of order $3$ is normal, and $O_3(A_4) = 1$. By [[grp.nilpotent.fitting-as-product-of-p-cores]], $F(A_4) = V_4 \times 1$.

*$D_6$.* This is [[grp.nilpotent.eg-fitting-subgroup-of-dihedral-groups]] with $n = 6$: $F(D_6) = \langle r \rangle$, whose Sylow subgroups $\langle r^3 \rangle$ and $\langle r^2 \rangle$ are the $p$-cores.

*$\mathrm{Dic}_3$.* $\langle a \rangle$ has index $2$, so it is normal, and it is cyclic; so $\langle a \rangle \le F(G)$, and $F(G)$ is $\langle a \rangle$ or $G$. The group is not nilpotent: $a^2$ has order $3$ and $x$ has order $4$ (since $x^2 = a^3$ has order $2$), and $x a^2 x^{-1} = a^{-2} \ne a^2$ because $a^4 \ne e$; in a nilpotent group elements of coprime orders commute ([[grp.nilpotent.coprime-orders-commute]]). So $F(G) = \langle a \rangle$, and its Sylow subgroups $\langle a^3 \rangle$ and $\langle a^2 \rangle$ are $O_2$ and $O_3$.

**Techniques.** [[tech.argue-one-prime-at-a-time]].

**Where else.** Computing the $p$-cores first and multiplying them is the route of Proof B of [[grp.nilpotent.fitting-subgroup]] and of [[grp.nilpotent.eg-fitting-subgroups-of-small-groups]]; the groups of order $12$ appear in [[grp.nilpotent.eg-four-groups-against-seven-conditions]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.02 form=compute marking=rule level=2 check=attacked -->
**Exercise 2.** Find $F(S_n)$ and $F(A_n)$ for every $n \ge 1$.

<details>
<summary>Solution</summary>

**Answer.** $F(S_1) = 1$, $F(S_2) = S_2$, $F(S_3) = A_3$, $F(S_4) = V_4$, and $F(S_n) = 1$ for $n \ge 5$. $F(A_1) = F(A_2) = 1$, $F(A_3) = A_3$, $F(A_4) = V_4$, and $F(A_n) = 1$ for $n \ge 5$.

*$n \le 3$.* $S_1$, $A_1$ and $A_2$ are trivial and $S_2$ has order $2$; $A_3$ is cyclic of order $3$. All of these are abelian, so each is its own Fitting subgroup. $F(S_3) = A_3$ by [[grp.nilpotent.eg-fitting-subgroups-of-small-groups]].

*$n = 4$.* $F(A_4) = V_4$ (Exercise 1) and $F(S_4) = V_4$ ([[grp.nilpotent.eg-p-cores-of-s4]]).

*$n \ge 5$.* $A_n$ is simple and not abelian ([[grp.permutations.an-simple]]). As in [[grp.nilpotent.eg-trivial-fitting-in-a5-and-s5]], a non-trivial nilpotent normal subgroup of $A_n$ would be $A_n$ itself, whose centre would then be a non-trivial normal subgroup, hence all of $A_n$; but $A_n$ is not abelian. So $F(A_n) = 1$. By [[grp.nilpotent.fitting-contains-subnormal-nilpotent]], $F(S_n) \cap A_n = F(A_n) = 1$, so by the product formula $|F(S_n)| = |F(S_n) A_n| / |A_n| \le 2$. A normal subgroup of order $2$ is central, and $Z(S_n) = 1$ for $n \ge 3$ ([[grp.permutations.centre-of-sn]]). So $F(S_n) = 1$.

**Techniques.** None from the registry. The solution intersects with the normal subgroup $A_n$, using $F(N) = N \cap F(G)$, and then bounds the order.

**Where else.** The same intersection with $A_n$ finds the normal subgroups of $S_n$ ([[grp.permutations.normal-subgroups-of-sn]]). Exercise 12 shows that $|G| \ge 60$ whenever $G \ne 1$ and $F(G) = 1$, so $A_5$ is the smallest case of the last line.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** Take as known that $SL_2(\mathbb{F}_3)$ has order $24$ and a normal subgroup $Q \cong Q_8$, and that it is normal of index $2$ in $GL_2(\mathbb{F}_3)$. For $G = SL_2(\mathbb{F}_3)$ and for $G = GL_2(\mathbb{F}_3)$ find: $F(G)$; $Z(F(G))$; all minimal normal subgroups of $G$; and the Fitting series and the Fitting length of $G$.

<details>
<summary>Solution</summary>

**Answer.** For both groups $F(G) = Q$ and $Z(F(G)) = \lbrace I, -I \rbrace$, which is the only minimal normal subgroup. The Fitting series of $SL_2(\mathbb{F}_3)$ is $1 < Q < SL_2(\mathbb{F}_3)$, of length $2$; that of $GL_2(\mathbb{F}_3)$ is $1 < Q < SL_2(\mathbb{F}_3) < GL_2(\mathbb{F}_3)$, of length $3$.

*$F(G)$.* This is in [[grp.nilpotent.eg-fitting-subgroups-of-small-groups]]: $F(G) = Q$ in both.

*$Z(F(G))$.* The group $Q_8$ has exactly one element of order $2$, and its centre is the subgroup of order $2$ it generates. The matrix $-I$ lies in $SL_2(\mathbb{F}_3)$ and has order $2$, and the normal Sylow $2$-subgroup $Q$ contains every element of $2$-power order; so $-I \in Q$ and $Z(Q) = \lbrace I, -I \rbrace$.

*Minimal normal subgroups.* Both groups are solvable: $Q$ is nilpotent, hence solvable, and the quotients $SL_2(\mathbb{F}_3)/Q$ and $GL_2(\mathbb{F}_3)/SL_2(\mathbb{F}_3)$ are cyclic ([[grp.solvable.closure-properties]]). By [[grp.nilpotent.fitting-nontrivial-in-solvable]] every minimal normal subgroup lies in $Z(F(G)) = \lbrace I, -I \rbrace$, which has order $2$. And $\lbrace I, -I \rbrace$ is normal, being central. So it is the only minimal normal subgroup.

*Fitting series.* For $SL_2(\mathbb{F}_3)$: the quotient by $Q$ has order $3$, so it is its own Fitting subgroup, and $F_2 = SL_2(\mathbb{F}_3)$. For $GL_2(\mathbb{F}_3)$: the quotient $\bar G = GL_2(\mathbb{F}_3)/Q$ has order $6$. With $u$ (rows $(1,1), (0,1)$) and $d$ (rows $(1,0), (0,-1)$) one computes $d u d^{-1} = u^{-1}$; and $u^{-1} u^{-1} = u^{-2}$ has order $3$, so it is not in the $2$-group $Q$. So the images satisfy $\bar d \bar u \bar d^{-1} = \bar u^{-1} \ne \bar u$, and $\bar G$ is a non-abelian group of order $6$, a copy of $S_3$. Its Fitting subgroup is its subgroup of order $3$, which is $SL_2(\mathbb{F}_3)/Q$, the only subgroup of $\bar G$ of order $3$. So $F_2 = SL_2(\mathbb{F}_3)$, and $F_3 = GL_2(\mathbb{F}_3)$ because $GL_2(\mathbb{F}_3) / SL_2(\mathbb{F}_3)$ has order $2$.

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]], [[tech.lift-from-a-quotient]].

**Where else.** The same picture, $F(G) = Q_8$ with $G/F(G)$ acting on it, is the main example of [[grp.nilpotent.fitting-self-centralising]], where $G/F(G)$ is shown to embed in the outer automorphism group of $Q_8$; the structure of $SL_2(\mathbb{F}_3)$ is [[grp.linear.sl2-f3-structure]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.04 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 4.** True or false, for all finite groups $G$ and $H$ and every prime $p$? Give a proof or a witness for each.

(a) $F(G/F(G)) = 1$.
(b) $F(H) = H \cap F(G)$ for every subgroup $H$ of $G$.
(c) $H \cap F(G) \le F(H)$ for every subgroup $H$ of $G$.
(d) $F(G \times H) = F(G) \times F(H)$.
(e) $O_p(G / O_p(G)) = 1$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True. (d) True. (e) True.

(a) $G = S_3$: $F(S_3) = A_3$, and $S_3/A_3$ has order $2$, so its Fitting subgroup is itself.

(b) $G = S_3$ and $H = \langle (1\,2) \rangle$: $F(H) = H$, while $H \cap F(S_3) = H \cap A_3 = 1$.

(c) $F(G)$ is normal in $G$, so $H \cap F(G)$ is normal in $H$; it is nilpotent as a subgroup of $F(G)$ ([[grp.nilpotent.closure-properties]]). So it lies in $F(H)$.

(d) $F(G) \times F(H)$ is normal in $G \times H$, and nilpotent as a product of two nilpotent groups ([[grp.nilpotent.closure-properties]], part 3), so $F(G) \times F(H) \le F(G \times H)$. Conversely, let $D = F(G \times H)$ and let $\pi_1$ and $\pi_2$ be the projections onto $G$ and $H$. Each is a surjective homomorphism, so $\pi_1(D)$ is a normal subgroup of $G$, and nilpotent as a homomorphic image of $D$; so $\pi_1(D) \le F(G)$, and likewise $\pi_2(D) \le F(H)$. Every element $(x, y)$ of $D$ has $x = \pi_1(x, y)$ and $y = \pi_2(x, y)$, so $D \le \pi_1(D) \times \pi_2(D) \le F(G) \times F(H)$.

(e) Write $O = O_p(G)$. By [[grp.homs.correspondence]], $O_p(G/O) = L/O$ for a normal subgroup $L$ of $G$ containing $O$. Then $|L| = |O| \cdot |L/O|$ is a power of $p$, so $L$ is a normal $p$-subgroup of $G$ and $L \le O$. So $L = O$ and $O_p(G/O) = 1$.

**Techniques.** [[tech.project-onto-a-factor]] in (d); [[tech.lift-from-a-quotient]] in (e).

**Where else.** Part (e) contrasts with (a): the $p$-core leaves no normal $p$-subgroup behind, while the Fitting subgroup can leave a nilpotent normal subgroup behind, which is why the Fitting series ([[grp.nilpotent.fitting-series]]) has more than one step. Part (d) is the analogue of [[grp.nilpotent.series-of-products]] and of [[grp.nilpotent.frattini-of-product]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.05 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 5.** Find a finite group of the smallest possible order that is not nilpotent but has $O_2(G) \ne 1$ and $O_3(G) \ne 1$. Say why no smaller group will do.

<details>
<summary>Solution</summary>

**Answer.** The smallest order is $12$; $D_6$ is an example, with $O_2(D_6) = \langle r^3 \rangle$ and $O_3(D_6) = \langle r^2 \rangle$ (so is $\mathrm{Dic}_3$).

*No smaller group.* $O_p(G) \ne 1$ forces $p$ to divide $|G|$, so $6$ divides $|G|$. The only group of order $6$ that is not nilpotent is $S_3$ (the other is $C_6$), and $O_2(S_3) = 1$, because none of the three subgroups of order $2$ is normal. So $|G| \ge 12$.

*The example.* $D_6$ is not nilpotent, since $6$ is not a power of $2$ ([[grp.nilpotent.dihedral-nilpotent]]); its $p$-cores are found in Exercise 1. Among the groups of order $12$, Exercise 1 shows that $\mathrm{Dic}_3$ works too, and $A_4$ does not ($O_3(A_4) = 1$).

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** In $D_6$ the two $p$-cores multiply to the Fitting subgroup, as in the pair [[grp.nilpotent.pair-s4-and-d6]]; searching the small groups in order of size settles the smallest witnesses of [[grp.nilpotent.false-fitting-of-quotient]] and [[grp.nilpotent.false-product-of-abelian-normal-is-abelian]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.06 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 6.** Let $H$ and $K$ be normal subgroups of a group $G$, nilpotent of classes at most $c$ and $d$. The lines below, put in the right order, prove that $\gamma_{c+d+1}(HK) = 1$, given two facts: (i) $\gamma_n(HK)$ lies in the product of the $2^n$ subgroups $[X_1, \dots, X_n]$ with each $X_i \in \lbrace H, K \rbrace$; (ii) if $m$ of the $X_i$ are $H$, then $[X_1, \dots, X_n] \le \gamma_m(H)$ and $[X_1, \dots, X_n] \le \gamma_{n-m}(K)$, where $\gamma_0$ means $G$. Two lines do not belong. Give the order and name the two lines.

- **A.** In the first case, $m \ge c + 1$, fact (ii) gives $[X_1, \dots, X_n] \le \gamma_m(H)$, and $\gamma_m(H) \le \gamma_{c+1}(H)$ because the lower central series decreases.
- **B.** Every one of the $2^n$ subgroups $[X_1, \dots, X_n]$ is therefore trivial, and by fact (i) so is $\gamma_n(HK)$.
- **C.** Let $n = c + d + 1$, choose each $X_i$ to be $H$ or $K$, and let $m$ be the number of $i$ with $X_i = H$.
- **D.** Since $H$ and $K$ are normal, $[H, K] = 1$.
- **E.** In the second case, $n - m \ge d + 1$, the same reasoning with $K$ in place of $H$ gives $[X_1, \dots, X_n] \le \gamma_{d+1}(K) = 1$.
- **F.** Then $m + (n - m) = c + d + 1$, so $m \ge c + 1$ or $n - m \ge d + 1$.
- **G.** So $m \le c$ and $n - m \le d$.
- **H.** But $\gamma_{c+1}(H) = 1$, since $H$ has class at most $c$; so in this case $[X_1, \dots, X_n] = 1$.

<details>
<summary>Solution</summary>

**Answer.** C, F, A, H, E, B. Lines D and G do not belong.

C introduces $n$, the $X_i$ and $m$, which every other line uses. F needs $m$ and $n$ and sets up the two cases that A and E name. A opens the first case, H finishes it ("in this case" refers to A), E treats the second case by reference to the first ("the same reasoning"), and B concludes from both. Line D is false: normal subgroups need not commute elementwise ($\langle r \rangle$ and $\langle r^2, s \rangle$ in $D_4$); only $[H, K] \le H \cap K$ holds. Line G is the opposite of the dichotomy in F and would make the argument impossible.

**Techniques.** None from the registry. The ordering follows which line introduces each quantity and which case each line belongs to; the mathematics is a count of how the $c + d + 1$ entries are shared between $H$ and $K$.

**Where else.** The same pigeonhole over the entries of a commutator gives the class bound $c_1 + \cdots + c_r$ for a product of $r$ normal subgroups in Proof A of [[grp.nilpotent.fitting-theorem]], and sharing out weights among the entries of a commutator is the move behind [[grp.nilpotent.commutators-of-series-terms]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.07 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 7.** The following argument claims: if $G$ is a finite group, $H$ a nilpotent normal subgroup and $K$ a nilpotent subgroup with $G = HK$, then $G$ is nilpotent. Exactly one step is wrong. Which, and why?

> (1) For each prime $p$, $H$ has exactly one Sylow $p$-subgroup $H_p$, since $H$ is finite and nilpotent.
> (2) $H_p$ is characteristic in $H$, being its only subgroup of order $|H_p|$; since $H$ is normal in $G$, $H_p$ is normal in $G$.
> (3) Likewise $K$ has exactly one Sylow $p$-subgroup $K_p$, characteristic in $K$, and therefore normal in $G$.
> (4) So $H_p K_p$ is a subgroup, normal in $G$, and its order $|H_p||K_p| / |H_p \cap K_p|$ is a power of $p$.
> (5) The subgroups $H_p K_p$, one for each prime $p$ dividing $|G|$, multiply to a subgroup containing $H$ and $K$, so to $G$; comparing orders, each $H_p K_p$ is a Sylow $p$-subgroup of $G$.
> (6) So every Sylow subgroup of $G$ is normal, and $G$ is nilpotent.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

A characteristic subgroup of $K$ is guaranteed to be normal in $G$ when $K$ is normal in $G$ ([[grp.homs.characteristic-subgroup]]); here $K$ is an arbitrary subgroup, so the inference in (3) is not justified. The claim is in fact false: $S_3 = A_3 \langle (1\,2) \rangle$ with $H = A_3$ and $K = \langle (1\,2) \rangle$ ([[grp.nilpotent.false-product-of-nilpotent-subgroups]]), where $K_2 = K$ is not normal. Every other step is correct as an inference. With $K$ normal as well, the argument is Proof B of [[grp.nilpotent.fitting-theorem]].

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]]: the flaw is to apply it to a subgroup that is not normal.

**Where else.** The same slip, "characteristic in a subgroup, so normal", is ruled out in [[grp.homs.characteristic-subgroup]], where normality of the middle subgroup is a hypothesis; the correct use is in Proof B of [[grp.nilpotent.fitting-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.08 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 8.** Supply the missing step in this proof that $O_p(G)$ lies in every Sylow $p$-subgroup of a finite group $G$.

> $O_p(G)$ is a $p$-subgroup, so it lies in some Sylow $p$-subgroup $P$. Let $Q$ be any Sylow $p$-subgroup. Then $Q = g P g^{-1}$ for some $g \in G$, because the Sylow $p$-subgroups are conjugate. $\underline{\qquad\qquad}$ So $O_p(G) \le Q$.

<details>
<summary>Solution</summary>

**Answer.** "Since $O_p(G)$ is normal in $G$, $O_p(G) = g\, O_p(G)\, g^{-1}$, and conjugation by $g$ preserves inclusions, so $g\, O_p(G)\, g^{-1} \le g P g^{-1}$."

The step uses two facts: a normal subgroup is equal to each of its conjugates, and $A \le B$ implies $g A g^{-1} \le g B g^{-1}$, because $a \in A$ gives $g a g^{-1} \in g B g^{-1}$.

**Techniques.** None from the registry. The step conjugates an inclusion and uses the definition of a normal subgroup.

**Where else.** This is the second inclusion in the proof of [[grp.nilpotent.p-core-is-intersection-of-sylows]]; the same step shows that a normal subgroup contained in a subgroup $P$ lies in the core of $P$ ([[grp.cosets.core]]).

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $G$ be a finite group, $p$ a prime and $P$ a $p$-subgroup of $G$. Prove that $P$ is subnormal in $G$ if and only if $P \le O_p(G)$.

<details>
<summary>Solution</summary>

*If $P$ is subnormal.* $P$ is a finite $p$-group, so it is nilpotent ([[grp.nilpotent.p-groups-nilpotent]]). By part 1 of [[grp.nilpotent.fitting-contains-subnormal-nilpotent]], $P \le F(G)$. Since $F(G)$ is finite and nilpotent, it has one Sylow $p$-subgroup, and every $p$-subgroup of $F(G)$ lies in it ([[grp.sylow.containment]]). That Sylow subgroup is $O_p(G)$ by [[grp.nilpotent.fitting-as-product-of-p-cores]]. So $P \le O_p(G)$.

*If $P \le O_p(G)$.* $O_p(G)$ is a finite $p$-group, hence nilpotent, so its subgroup $P$ is subnormal in it ([[grp.nilpotent.subgroups-subnormal]]): there is a chain $P = H_0 \trianglelefteq H_1 \trianglelefteq \cdots \trianglelefteq H_r = O_p(G)$. Since $O_p(G) \trianglelefteq G$, appending $G$ to the chain shows $P$ subnormal in $G$. $\blacksquare$

So $O_p(G)$ is the subgroup generated by all subnormal $p$-subgroups of $G$, and it is one of them.

**Techniques.** None from the registry. The solution applies [[grp.nilpotent.fitting-contains-subnormal-nilpotent]] in one direction and [[grp.nilpotent.subgroups-subnormal]] in the other.

**Where else.** The same characterisation for nilpotent subgroups is part 1 of [[grp.nilpotent.fitting-contains-subnormal-nilpotent]]; the statement that every subgroup of a nilpotent group is subnormal is [[grp.nilpotent.subgroups-subnormal]], and Exercise 7 of [[lesson.grp.nilpotent.finite-characterisation]] proves a converse for cyclic subgroups.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.10 form=prove marking=judged level=3 check=attacked -->
**Exercise 10.** Let $M$ be a maximal subgroup of a finite group $G$. Prove that either $F(G) \le M$, or $M \cap F(G)$ is a normal subgroup of $G$ and $[G : M] = [F(G) : M \cap F(G)]$.

<details>
<summary>Solution</summary>

Write $F = F(G)$ and suppose $F \not\le M$.

*$G = MF$.* $F$ is normal, so $MF$ is a subgroup; it contains $M$ and an element of $F$ outside $M$, so it is strictly larger than $M$. By maximality $MF = G$.

*$M \cap F$ is normal.* Let $N = N_G(M \cap F)$. Since $F$ is normal, $M$ normalises $M \cap F$: for $m \in M$, $m (M \cap F) m^{-1} = M \cap m F m^{-1} = M \cap F$. So $M \le N$, and by maximality $N = M$ or $N = G$. Suppose $N = M$. Then the normaliser of $M \cap F$ inside $F$ is $N \cap F = M \cap F$. But $M \cap F$ is a proper subgroup of $F$, because $F \not\le M$, and $F$ is nilpotent, so by [[grp.nilpotent.normaliser-condition]] the normaliser of $M \cap F$ in $F$ is strictly larger than $M \cap F$. This contradiction shows $N = G$: $M \cap F$ is normal in $G$.

*The index.* By the product formula, $|G| = |MF| = |M||F| / |M \cap F|$, so $[G : M] = |F| / |M \cap F| = [F : M \cap F]$. $\blacksquare$

In $S_4$, with $F = V_4$: the maximal subgroups $A_4$ and the three Sylow $2$-subgroups contain $V_4$, and the four point stabilisers, copies of $S_3$, meet $V_4$ in $1$, which is normal; their index is $4 = [V_4 : 1]$.

**Techniques.** [[tech.supplement-a-maximal-subgroup]], [[tech.climb-by-normalisers]].

**Where else.** Supplementing a maximal subgroup by a normal subgroup is the start of [[grp.nilpotent.maximal-subgroups-normal]] and of [[grp.nilpotent.frattini-supplement]]; the normaliser condition in a nilpotent group is [[grp.nilpotent.normaliser-condition]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.11 form=prove marking=judged level=3 check=attacked -->
**Exercise 11.** Prove that for every finite group $G$ the quotient $F(G)/\Phi(G)$ is abelian.

<details>
<summary>Solution</summary>

By part 1 of [[grp.nilpotent.frattini-in-fitting]], $\Phi(G) \le F(G)$ and $F(G)/\Phi(G) = F(\bar G)$, where $\bar G = G/\Phi(G)$. So it suffices to show that $\bar F = F(\bar G)$ is abelian.

First, $\Phi(\bar G) = 1$ ([[grp.nilpotent.frattini-of-quotient]]). Next, $\bar F$ is normal in $\bar G$, so $\Phi(\bar F) \le \Phi(\bar G) = 1$ ([[grp.nilpotent.frattini-of-normal-subgroup]]). Finally $\bar F$ is a finite nilpotent group, so its derived subgroup lies in its Frattini subgroup ([[grp.nilpotent.wielandt-derived-in-frattini]]): $\bar F' \le \Phi(\bar F) = 1$. So $\bar F$ is abelian. $\blacksquare$

The quotient need not be trivial, and $F(G)$ need not be abelian: in $SL_2(\mathbb{F}_3)$, $F(G) = Q_8$ is not abelian and $F(G)/\Phi(G)$ is $Q_8 / \lbrace \pm I \rbrace$, of order $4$, granted that $\Phi(SL_2(\mathbb{F}_3)) = \lbrace \pm I \rbrace$.

**Techniques.** [[tech.work-in-a-quotient]].

**Where else.** In the next lesson, [[grp.nilpotent.fitting-of-frattini-free]] continues this: when $\Phi(G) = 1$ and $G$ is solvable, $F(G)$ is a product of minimal normal subgroups and has a complement. Passing to $G/\Phi(G)$ to make a nilpotent group abelian is also the content of [[grp.nilpotent.wielandt-derived-in-frattini]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $G$ be a finite group with $G \ne 1$ and $F(G) = 1$.

(a) Prove that every minimal normal subgroup of $G$ is a direct product of isomorphic non-abelian simple groups.
(b) Prove that $|G| \ge 60$, with equality only if $G \cong A_5$.

<details>
<summary>Solution</summary>

(a) Let $N$ be a minimal normal subgroup; one exists because $G$ is finite and non-trivial. By [[grp.series.minimal-normal-subgroup]], $N = T_1 \times \cdots \times T_k$ with the $T_i$ simple and isomorphic to one another. If $T_1$ were abelian, all the $T_i$ would be, and $N$ would be an abelian normal subgroup, hence nilpotent and inside $F(G) = 1$, which is false since $N \ne 1$. So the $T_i$ are non-abelian simple groups.

(b) A non-abelian simple group has order at least $60$ ([[grp.sylow.no-simple-below-60]]), so $|G| \ge |N| \ge |T_1| \ge 60$. If $|G| = 60$, all these are equalities: $G = N = T_1$ is a simple group of order $60$, and so $G \cong A_5$ ([[grp.sylow.simple-of-order-60]]). Conversely $F(A_5) = 1$ ([[grp.nilpotent.eg-trivial-fitting-in-a5-and-s5]]). $\blacksquare$

**Techniques.** None from the registry. The solution reads part 1 of [[grp.nilpotent.fitting-centralises-chief-factors]] backwards (an abelian minimal normal subgroup lies in $F(G)$) and then quotes the structure of minimal normal subgroups.

**Where else.** The dichotomy "abelian minimal normal subgroups lie in $F(G)$, the others meet it in $1$" is part 1 of [[grp.nilpotent.fitting-centralises-chief-factors]]; the generalised Fitting subgroup [[grp.nilpotent.generalised-fitting-statement]] adds the non-abelian ones back in.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.13 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 13.** Find the Fitting series and the Fitting length of (a) $S_3 \times S_3$; (b) the wreath product $W = S_3 \wr C_2$, realised as the subgroup of $S_6$ generated by the permutations of the set with elements $1, 2, 3$, the permutations of the set with elements $4, 5, 6$, and $\tau = (1\,4)(2\,5)(3\,6)$.

<details>
<summary>Solution</summary>

**Answer.** (a) $1 < A_3 \times A_3 < S_3 \times S_3$, length $2$. (b) $1 < T < W$ with $T = \langle (1\,2\,3), (4\,5\,6) \rangle$ of order $9$, length $2$.

(a) $F(S_3 \times S_3) = A_3 \times A_3$ ([[grp.nilpotent.eg-fitting-subgroups-of-small-groups]], or Exercise 4(d)). The quotient has order $36 / 9 = 4$, so it is nilpotent and $F_2 = S_3 \times S_3$.

(b) $W$ has order $72$: the base $B = S_3 \times S_3$, of the permutations preserving each of the two sets, has order $36$ and index $2$ (it is the subgroup of elements preserving the two sets, and $\tau$ swaps them). $B$ is normal of index $2$, so by [[grp.nilpotent.fitting-contains-subnormal-nilpotent]], $F(W) \cap B = F(B) = T$. Hence $|F(W)| \le 2 \cdot 9 = 18$, by the product formula. Suppose $|F(W)| = 18$. Then $F(W)$ is nilpotent, so it is $T \times \langle t \rangle$ for an element $t$ of order $2$ commuting with $T$ (its Sylow $2$-subgroup has order $2$ and centralises its Sylow $3$-subgroup $T$, by [[grp.nilpotent.finite-characterisation]]), and $t \notin B$ since $F(W) \cap B = T$ has odd order. But every element outside $B$ swaps the two sets, so it conjugates $(1\,2\,3)$ to a three-cycle on the set with elements $4, 5, 6$, and does not commute with it. So $F(W) = T$. The quotient $W/T$ has order $8$, so it is nilpotent ([[grp.nilpotent.p-groups-nilpotent]]), and $F_2(W) = W$.

**Techniques.** [[tech.lift-from-a-quotient]].

**Where else.** The Fitting series of $S_4$, of length $3$, is [[grp.nilpotent.eg-fitting-series-of-s4]], and of $GL_2(\mathbb{F}_3)$, also of length $3$, is Exercise 3. The wreath product is [[grp.products.wreath-product]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** Prove that the Fitting series of a finite group $G$ reaches $G$ if and only if $G$ is solvable.

<details>
<summary>Solution</summary>

*If $F_h(G) = G$.* Each factor $F_{i+1}(G) / F_i(G) = F(G/F_i(G))$ is nilpotent, hence solvable ([[grp.nilpotent.nilpotent-implies-solvable]]). By induction on $i$, $F_i(G)$ is solvable: $F_0(G) = 1$ is, and if $F_i(G)$ is solvable then $F_{i+1}(G)$ has the solvable normal subgroup $F_i(G)$ with solvable quotient, so it is solvable ([[grp.solvable.closure-properties]]). So $G = F_h(G)$ is solvable.

*If $G$ is solvable.* Each quotient $G/F_i(G)$ is solvable ([[grp.solvable.closure-properties]]). While $F_i(G) \ne G$, the quotient is non-trivial, so its Fitting subgroup is non-trivial ([[grp.nilpotent.fitting-nontrivial-in-solvable]]), and $F_{i+1}(G)$ is strictly larger than $F_i(G)$. A strictly increasing chain of subgroups of a finite group stops after at most $\log_2 |G|$ steps, since the order at least doubles at each step; so the series reaches $G$. $\blacksquare$

For a group that is not solvable the series stops strictly below $G$, at the first $F_i(G)$ with $F(G/F_i(G)) = 1$: for $A_5$ and $S_5$ at once, since $F = 1$.

**Techniques.** [[tech.assemble-from-normal-subgroup-and-quotient]], [[tech.induct-along-a-series]].

**Where else.** The same assembly shows that a group with a normal series with nilpotent factors is solvable. The Fitting length is the least length of such a series: if $1 = N_0 \le \cdots \le N_k = G$ is one, induction on $i$ gives $N_i \le F_i(G)$, since $N_{i+1} F_i(G) / F_i(G)$ is a nilpotent normal subgroup of $G/F_i(G)$, being an image of $N_{i+1}/N_i$. So it plays for nilpotent factors the part the derived length plays for abelian ones ([[grp.solvable.derived-series]]). Climbing a series whose steps are guaranteed to be strict is also how [[grp.nilpotent.p-groups-nilpotent]] climbs the upper central series.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.15 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 15.** Find a finite group $G$ with $F(G) = Z(G) = \Phi(G) \ne 1$, of the smallest possible order. You may take as known that $SL_2(\mathbb{F}_5)$ has order $120$ and centre $\lbrace I, -I \rbrace$, that it is its own derived subgroup, and that the quotient by its centre is a simple group of order $60$.

<details>
<summary>Solution</summary>

**Answer.** $G = SL_2(\mathbb{F}_5)$, of order $120$; no group of smaller order has the property.

*$SL_2(\mathbb{F}_5)$ has it.* Write $Z = \lbrace I, -I \rbrace = Z(G)$. The quotient $G/Z$ is simple and not abelian, so $F(G/Z) = 1$, as for $A_5$ in [[grp.nilpotent.eg-trivial-fitting-in-a5-and-s5]]. By part 2 of [[grp.nilpotent.frattini-in-fitting]], $F(G)/Z = F(G/Z) = 1$, so $F(G) = Z$. By part 1, $\Phi(G) \le F(G) = Z$. Conversely, let $M$ be a maximal subgroup and suppose $Z \not\le M$. Then $MZ = G$ by maximality, and $M$ is normal in $MZ = G$, since $M$ normalises itself and $Z$ is central. Its index is $|Z| / |M \cap Z| = 2$, so $G/M$ is abelian, and $G' \le M \ne G$, against $G' = G$. So every maximal subgroup contains $Z$, and $Z \le \Phi(G)$.

*Nothing smaller.* Let $G$ have the property. If $G$ were solvable: by part 2 of [[grp.nilpotent.frattini-in-fitting]], $F(G/Z(G)) = F(G)/Z(G) = 1$, and $G/Z(G)$ is solvable, so by [[grp.nilpotent.fitting-nontrivial-in-solvable]] $G/Z(G) = 1$. Then $G = Z(G) = \Phi(G)$, which is impossible, since a non-trivial finite group has a maximal subgroup and so $\Phi(G) \ne G$. So $G$ is not solvable. Then $G/Z(G)$ is not solvable either, since $Z(G)$ is abelian ([[grp.solvable.closure-properties]]). A finite group that is not solvable has a composition factor that is simple and not abelian ([[grp.series.composition-series]]), of order at least $60$ ([[grp.sylow.no-simple-below-60]]), so $|G/Z(G)| \ge 60$. With $|Z(G)| \ge 2$, $|G| \ge 120$.

Two other groups of order $120$ fail: $S_5$ has trivial centre, and $A_5 \times C_2$ has $F = Z = C_2$ but $\Phi = 1$, since $A_5 \times 1$ is a maximal subgroup missing the centre.

**Techniques.** [[tech.supplement-a-maximal-subgroup]].

**Where else.** The argument that a central subgroup outside a maximal subgroup gives a normal subgroup of prime index appears in [[grp.nilpotent.wielandt-derived-in-frattini]]. The group $SL_2(\mathbb{F}_5)$ is also the witness in [[grp.nilpotent.false-fitting-self-centralising-in-general]], with a non-trivial Fitting subgroup that does not contain its centraliser.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.16 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 16.** Consider these groups of order $24$: $S_4$; $SL_2(\mathbb{F}_3)$; $C_2 \times A_4$; $D_{12}$; $S_3 \times C_4$; the dicyclic group $\mathrm{Dic}_6 = \langle a, x \rangle$ with $a$ of order $12$, $x^2 = a^6$, $x a x^{-1} = a^{-1}$; and $C_3 \rtimes C_8 = \langle a, y \rangle$ with $a$ of order $3$, $y$ of order $8$, $y a y^{-1} = a^{-1}$.

(a) For each, find $F(G)$ and $G/F(G)$ up to isomorphism.
(b) Does the pair $(F(G), G/F(G))$ determine $G$ up to isomorphism? State a conjecture and test it.
(c) What if one also records how $G/F(G)$ acts on $F(G)$ by conjugation, when $F(G)$ is abelian?

<details>
<summary>Solution</summary>

(a) **Answer.**

| $G$ | $F(G)$ | $G/F(G)$ |
|---|---|---|
| $S_4$ | $V_4$ | $S_3$ |
| $SL_2(\mathbb{F}_3)$ | $Q_8$ | $C_3$ |
| $C_2 \times A_4$ | $C_2 \times V_4$ | $C_3$ |
| $D_{12}$ | $\langle r \rangle \cong C_{12}$ | $C_2$ |
| $S_3 \times C_4$ | $A_3 \times C_4 \cong C_{12}$ | $C_2$ |
| $\mathrm{Dic}_6$ | $\langle a \rangle \cong C_{12}$ | $C_2$ |
| $C_3 \rtimes C_8$ | $\langle a, y^2 \rangle \cong C_{12}$ | $C_2$ |

The first two rows are [[grp.nilpotent.eg-fitting-subgroups-of-small-groups]]. For $C_2 \times A_4$, Exercise 4(d) gives $F = C_2 \times V_4$. In the last four groups the subgroup named is cyclic of order $12$ and of index $2$, so it is normal and lies in $F(G)$, and $F(G)$ is that subgroup or $G$. None of the four is nilpotent, since in each an element of order $3$ is inverted, so not centralised, by an element of order a power of $2$ ($s$, the transposition in $S_3$, $x$, $y$), against [[grp.nilpotent.coprime-orders-commute]]. In $C_3 \rtimes C_8$, $y^2$ commutes with $a$ (conjugating twice inverts twice), so $\langle a, y^2 \rangle$ is abelian of order $12$ with an element $a y^2$ of order $12$.

(b) *Conjecture: no.* The four groups $D_{12}$, $S_3 \times C_4$, $\mathrm{Dic}_6$, $C_3 \rtimes C_8$ all give $(C_{12}, C_2)$. They are pairwise non-isomorphic: the numbers of elements of order $2$ are $13$, $7$, $1$ and $1$, and $C_3 \rtimes C_8$ has elements of order $8$ while $\mathrm{Dic}_6$ has none (its Sylow $2$-subgroup $\langle a^3, x \rangle$ is a copy of $Q_8$). The groups $SL_2(\mathbb{F}_3)$ and $C_2 \times A_4$ share the quotient $C_3$ but not the Fitting subgroup.

(c) Write $F(G) = C_{12}$ additively as the integers modulo $12$. In $D_{12}$ and $\mathrm{Dic}_6$ an element outside $F(G)$ acts on $F(G)$ as $k \mapsto -k$. In $S_3 \times C_4$ and $C_3 \rtimes C_8$ it inverts the part of order $3$ and fixes the part of order $4$, which is $k \mapsto 5k$ (since $5 \equiv -1$ modulo $3$ and $5 \equiv 1$ modulo $4$). So even the action does not determine $G$: $D_{12}$ and $\mathrm{Dic}_6$ have the same action, and so do $S_3 \times C_4$ and $C_3 \rtimes C_8$. In each pair the first is a semidirect product of $F(G)$ by a subgroup of order $2$ and the second is not, since its only element of order $2$ lies in $F(G)$.

*What else a reader might find.* The next lesson shows that, for $G$ solvable, the kernel $C_G(F(G))$ of the conjugation action of $G$ on $F(G)$ lies in $F(G)$, so equals $Z(F(G))$, and $G/Z(F(G))$ embeds in the automorphism group of $F(G)$; when $F(G)$ is abelian this says that $G/F(G)$ acts faithfully on $F(G)$. Here $G/C_{12}$, of order $2$, acts faithfully on $C_{12}$ in every case. What the data $(F(G), G/F(G), \text{action})$ leave open is the extension itself, which is the subject of the cohomology of groups.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** Telling groups of the same order apart by counting elements of each order is used throughout the classification of small groups, and the comparison of $D_{12}$ with $\mathrm{Dic}_6$ is the same as that of $D_4$ with $Q_8$ ([[grp.zoo.dicn]]).

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.fitting-subgroup.17 form=prove marking=judged level=2 check=attacked -->
**Exercise 17.** Let $d \ge 1$. Show that $D_{2^{d+1}}$ is the product of two normal subgroups, one abelian and one nilpotent of class $d$, and that $D_{2^{d+1}}$ has class exactly $d + 1$. So the bound in Fitting's theorem is attained whenever one of the two classes is $1$.

<details>
<summary>Solution</summary>

Let $G = D_{2^{d+1}} = \langle r, s \rangle$ with $r$ of order $2^{d+1}$, $s$ of order $2$ and $s r s = r^{-1}$; it has order $2^{d+2}$. Let $H = \langle r \rangle$, cyclic, so abelian, of class $1$, and of index $2$, so normal. Let $K = \langle r^2, s \rangle$. The element $r^2$ has order $2^d$, and $s r^2 s = r^{-2}$, so $K$ is a dihedral group with rotation subgroup $\langle r^2 \rangle$ of order $2^d$: $K \cong D_{2^d}$, of order $2^{d+1}$, hence of index $2$ in $G$ and normal. By [[grp.nilpotent.dihedral-nilpotent]], $K$ has class $d$ and $G = D_{2^{d+1}}$ has class $d + 1$. Finally $HK$ contains $r$ and $s$, so $HK = G$. So a product of normal subgroups of classes $1$ and $d$ has class $1 + d$. $\blacksquare$

For $d = 1$ this is [[grp.nilpotent.eg-class-bound-attained-in-d4]], where $K \cong V_4$. Whether the bound $c + d$ is attained for every pair $c, d \ge 2$ is not settled in this lesson.

**Techniques.** None from the registry. The solution names the two subgroups and reads their classes from [[grp.nilpotent.dihedral-nilpotent]].

**Where else.** The class of dihedral $2$-groups is computed in [[grp.nilpotent.dihedral-nilpotent]]; the generalised quaternion and semidihedral groups of the same theorem give further instances with $H$ cyclic.

</details>

## Techniques in this lesson

**[[tech.expand-a-commutator-of-products]]: expand a commutator of products into commutators of the factors.** Used here for subgroups rather than elements, in Step 2 of Proof A of Fitting's theorem: $[HK, L] = [H, L][K, L]$ for normal subgroups, applied repeatedly, writes $\gamma_n(HK)$ inside the product of the $[X_1, \dots, X_n]$. Where else: [[grp.nilpotent.commutator-of-normal-products]], where the subgroup form is proved from the element form; [[grp.nilpotent.lower-factors-from-generators]].

**[[tech.induct-along-a-series]]: induct on the length of a series.** Used in Proof A of Fitting's theorem (on the weight $n$ of the commutators, that is along the lower central series of $HK$), in the proof on subnormal subgroups (on the length of a subnormal series), and in Exercise 14 (along the Fitting series). Where else: [[grp.nilpotent.central-series]]; [[grp.nilpotent.stability-group-nilpotent]].

**[[tech.pass-through-a-characteristic-subgroup]]: a characteristic subgroup of a normal subgroup is normal.** Used in Proof B of Fitting's theorem and Proof B of the theorem on $F(G)$ (the Sylow subgroups of a nilpotent normal subgroup), in the proof on the $p$-cores of $F$, in the proof on subnormal subgroups ($F(N)$ is normal in $G$), in Proof A on chief factors ($Z(F)$ is normal in $G$), in both proofs on solvable groups, and in Exercise 3. Exercise 7 is a misuse of it. Where else: [[grp.nilpotent.series-terms-characteristic]]; [[grp.sylow.frattini-argument]].

**[[tech.argue-one-prime-at-a-time]]: split into $p$-parts and reassemble.** Used in Proof B of Fitting's theorem, Proof B of the theorem on $F(G)$, Proof B on chief factors (each $O_r(G)$ separately) and Exercise 1. Where else: [[grp.nilpotent.subgroups-split-over-primes]]; [[grp.nilpotent.finite-characterisation]].

**[[tech.define-the-smallest-such-object]]: define an object as the largest of a kind, after showing the kind is closed under joins.** Used in Proof A of the theorem on $F(G)$ and in part 1 of the theorem on the $p$-core: nilpotent normal subgroups, and normal $p$-subgroups, are closed under products. Where else: the Frattini subgroup [[grp.nilpotent.frattini-subgroup-definition]] (by intersections); the core and the normal closure ([[grp.cosets.core]], [[grp.cosets.normal-closure]]).

**[[tech.combine-all-conjugates]]: intersect all the conjugates.** Used in part 2 of the theorem on the $p$-core: $O_p(G)$ is the core of a Sylow $p$-subgroup. Where else: [[grp.cosets.core]]; [[grp.actions.n-factorial]], where the core of a subgroup of index $n$ is the kernel of the action on its cosets.

**[[tech.lift-from-a-quotient]]: solve in $G/N$ and take preimages.** Used in the proof on the Frattini subgroup and the centre, and in Exercises 3, 4(e) and 13. Where else: [[grp.nilpotent.nilpotent-modulo-frattini]]; [[grp.homs.correspondence]].

**[[tech.work-in-a-quotient]]: pass to $G/N$.** Used in part 2 of Proof A on chief factors (a chief factor becomes a minimal normal subgroup of $G/K$) and in Exercise 11 (pass to $G/\Phi(G)$, where the Frattini subgroup is trivial). Where else: [[grp.nilpotent.chief-factors-central]]; [[grp.nilpotent.wielandt-derived-in-frattini]].

**[[tech.trap-a-minimal-normal-subgroup-in-the-centre]]: a minimal normal subgroup inside a nilpotent normal subgroup lies in its centre.** Proposed by this cluster. Used in part 1 of Proof A on chief factors, and through it in Proof A on solvable groups. Where else: [[grp.nilpotent.chief-factors-central]] (its first proof); [[grp.pgroups.minimal-normal-order-p]].

**[[tech.trap-a-commutator-in-two-normal-subgroups]]: normal subgroups meeting in $e$ commute.** Used in Proof A on chief factors (the case $N \cap F = 1$) and in Proof B (non-abelian factors, and $q$-cores against $p$-factors). Where else: [[grp.nilpotent.direct-product-of-sylows]]; [[grp.products.normal-trivial-intersection-commute]].

**[[tech.count-fixed-points-mod-p]]: a $p$-group acting on a $p$-group fixes more than the identity.** Used in Proof B on chief factors. Where else: [[grp.pgroups.centre-nontrivial]]; [[grp.nilpotent.stability-group-coprime]].

**[[tech.restrict-and-project-a-series]]: intersect a series with a subgroup.** Used in part 3 of Proof A on chief factors: a chief series cut down to $C$ is a central series of $C$. Where else: [[grp.nilpotent.closure-properties]] (subgroups of nilpotent groups); [[grp.series.schreier-refinement]].

**[[tech.supplement-a-maximal-subgroup]]: a normal subgroup outside a maximal subgroup supplements it.** Used in Exercises 10 and 15. Where else: [[grp.nilpotent.maximal-subgroups-normal]]; [[grp.nilpotent.frattini-supplement]].

**[[tech.climb-by-normalisers]]: in a nilpotent group a proper subgroup is smaller than its normaliser.** Used in Exercise 10, inside $F(G)$. Where else: [[grp.nilpotent.normaliser-condition]]; [[grp.nilpotent.finite-characterisation]].

**[[tech.project-onto-a-factor]]: study a subgroup of a direct product through its projections.** Used in Exercise 4(d). Where else: [[grp.products.goursat]]; [[grp.nilpotent.series-of-products]].

**[[tech.search-the-small-groups-first]].** Used in Exercise 5 and for the smallest witnesses of the false statements. Where else: [[grp.nilpotent.false-extension-closed]]; [[grp.nilpotent.false-generated-by-nilpotent-subgroups]].

**[[tech.assemble-from-normal-subgroup-and-quotient]].** Used in Exercise 14: solvability passes up the Fitting series. Where else: [[grp.solvable.closure-properties]]; [[grp.nilpotent.central-quotient-criterion]].

**[[tech.distinguish-by-an-invariant]].** Used in Exercise 16 to tell apart four groups with the same Fitting subgroup and quotient. Where else: [[grp.zoo.dicn]]; [[grp.linear.false-sl2-f3-is-s4]].

Exercises 2, 6, 8, 9, 12 and 17 use none of these techniques. Each says so in its solution, with what it does instead.

## Connections

- **What the lesson uses.** Fitting's theorem rests on the commutator calculus of normal subgroups ([[grp.nilpotent.commutator-of-normal-products]]); its finite version, and everything about $p$-cores, rests on Sylow theory and on the characterisation of finite nilpotent groups by their Sylow subgroups ([[grp.nilpotent.finite-characterisation]]). The theorem on chief factors uses that normal subgroups of nilpotent groups meet the centre ([[grp.nilpotent.normal-meets-centre]]), and the theorem on the Frattini subgroup uses the two results of [[lesson.grp.nilpotent.frattini-nilpotent]]: $\Phi(G)$ is nilpotent, and nilpotency lifts modulo $\Phi(G)$.
- **What it generalises.** Part 2 of the theorem on chief factors, for a nilpotent group, is the statement that every chief factor is central, and part 3 gives the converse; together they are [[grp.nilpotent.chief-factors-central]]. The theorem on the $p$-core generalises to $\pi$-cores for any set $\pi$ of primes in solvable groups, which is not developed here.
- **What uses it.** The next lesson, [[lesson.grp.nilpotent.fitting-self-centralising]], proves that in a finite solvable group $C_G(F(G)) \le F(G)$, starting from the non-triviality of $F(G/F(G))$ given by [[grp.nilpotent.fitting-nontrivial-in-solvable]]. The Fitting series and the Fitting length measure how far a solvable group is from nilpotent, as the derived length measures how far it is from abelian.
- **What it is the same idea as.** The $p$-core and the Fitting subgroup are both "the largest normal subgroup of a kind", obtained once the kind is shown closed under products of normal subgroups; the Frattini subgroup is the dual construction, an intersection ([[grp.nilpotent.frattini-subgroup-definition]]), and it lies inside $F(G)$.
- **What it is easily confused with.** $F(G)$ is not monotone in $G$; $F$ does not commute with quotients except by $\Phi(G)$ or a central subgroup; $G/F(G)$ need not be nilpotent; $F(G)$ centralises minimal normal subgroups but not all abelian normal subgroups; and a product of nilpotent subgroups that is a subgroup need not be nilpotent unless both factors are normal. Each is a false statement above with a witness.

## Check record

**Attack, round 1 (8 December 2026).** A second agent, given only the text, read the whole lesson, re-derived every proof, exercise solution and false-statement witness, and checked the concrete claims by brute force in its own scripts; all of them held. It raised $4$ objections ($1$ error, $1$ gap, $2$ unclear, $0$ nits). The writer checked each against the mathematics and fixed all four; none is open, and no unit is disputed. Every unit was examined, so every unit now carries `attacked`.

- **1.** x.grp.nilpotent.fitting-subgroup.07 (solution); error. "A characteristic subgroup of $K$ is normal in $G$ only if $K$ itself is normal in $G$" is false: in $S_3$ with $K = \langle (1\,2) \rangle$, the trivial subgroup is characteristic in $K$ and normal in $S_3$, but $K$ is not normal. What fails is the inference, not a necessary condition. Answer: fixed. The objection is right: normality of $K$ is a sufficient condition for the inference, not a necessary one for the conclusion. The solution now says that a characteristic subgroup of $K$ is guaranteed to be normal in $G$ when $K$ is normal in $G$, that $K$ here is arbitrary so the inference in (3) is not justified, and that the claim is in fact false, with the same witness. The answer, step (3), is unchanged.
- **2.** grp.nilpotent.false-fitting-quotient-is-nilpotent ("No smaller group is a witness"); gap. The case $\lvert F(G) \rvert \in \lbrace 2, 3 \rbrace$ used $C_G(F(G)) \le F(G)$ from the next lesson, which is not written and not in `assumes`. Answer: fixed, with the argument the attacker proposed, which the writer re-derived: with $F = F(G)$ of prime order and $C = C_G(F)$ normal in $G$, $F \le Z(C)$; the subnormal theorem gives $F(C) = C \cap F = F$; part 2 of the theorem on Frattini and centre gives $Z(C) \le F(C)$, so $Z(C) = F$ and $F(C/Z(C)) = 1$; since $C/Z(C)$ is solvable, the theorem on solvable groups forces $C = F$; so $G/F$ embeds in $\operatorname{Aut}(C_p)$, which is abelian. The paragraph now cites only theorems of this lesson and two earlier units, [[grp.homs.n-over-c]] and [[grp.homs.aut-of-cyclic]], which were added to `assumes` (and the reason for [[grp.solvable.closure-properties]] now mentions quotients). The conclusion, that no solvable group of order below $24$ is a witness, is unchanged.
- **3.** grp.nilpotent.fitting-theorem (remark after the statement); unclear. "The bound $c + d$ is attained" reads as a claim for every pair $c, d$, while the cited example and Exercise 17 cover only the case where one class is $1$. Answer: fixed: the remark now says the bound is attained when one of $c$, $d$ is $1$, which matches Exercise 17, whose solution already says that the case $c, d \ge 2$ is not settled in this lesson.
- **4.** x.grp.nilpotent.fitting-subgroup.16 ("What else a reader might find"); unclear. "$G/F(G)$ acts on $F(G)$ with kernel inside $F(G)$" is ill-posed: $G/F(G)$ acts on $F(G)$ by conjugation only when $F(G)$ is abelian, and a kernel of an action of $G/F(G)$ would be a subgroup of $G/F(G)$. Answer: fixed: the sentence now says that, for $G$ solvable, the kernel $C_G(F(G))$ of the conjugation action of $G$ on $F(G)$ lies in $F(G)$, so equals $Z(F(G))$, and $G/Z(F(G))$ embeds in $\operatorname{Aut}(F(G))$; when $F(G)$ is abelian this says that $G/F(G)$ acts faithfully on $F(G)$. The concrete claim about the four groups with $F(G) \cong C_{12}$ is unchanged, and the script already asserts it.

No objection changed a concrete claim, so the script was not changed.

**Attack, round 2 (8 December 2026).** A second attacker read the units changed in round 1 and found all four fixes correct and free of mathematical error. It raised $2$ objections ($0$ errors, $0$ gaps, $0$ unclear, $2$ nits). The writer checked both against the text and fixed both; none is open, and no unit is disputed. Over both rounds there are $6$ objections, none open.

- **5.** grp.nilpotent.false-fitting-quotient-is-nilpotent ("No smaller group is a witness"); nit. The closing sentence "This uses only theorems of this lesson" is false as written: the paragraph also cites the earlier units [[grp.homs.n-over-c]], [[grp.homs.aut-of-cyclic]] and [[grp.solvable.closure-properties]], and the sentence disagrees with this record, which says "this lesson and earlier units". Answer: fixed. The objection is right. The sentence now reads "This uses only this lesson and earlier units, not the theorem of the next lesson that $C_G(F(G)) \le F(G)$ for every finite solvable group." The argument is unchanged.
- **6.** `assumes` entry [[grp.solvable.closure-properties]]; nit. Its reason omits two uses: the solution of Exercise 3 cites the unit for closure under extensions, and the solution of Exercise 14 cites it for closure under quotients. Answer: fixed. The writer checked every citation of the unit: Proof A on solvable groups (a minimal normal subgroup is solvable, a subgroup); the false statement on $G/F(G)$ ($C/Z(C)$ is solvable as a quotient of a subgroup); Exercise 3 ($SL_2(\mathbb{F}_3)$ and $GL_2(\mathbb{F}_3)$ are solvable, extensions by cyclic quotients); Exercise 14 (extensions going up the Fitting series, quotients $G/F_i(G)$ going down); and Exercise 15 ($G/Z(G)$ not solvable since $Z(G)$ is abelian, an extension). The reason now reads "Proof A for solvable groups and the false statement on G/F(G) use that subgroups of solvable groups are solvable; the false statement and Exercise 14 that their quotients are; Exercises 3, 14 and 15 use extensions." This also records the subgroup use in the false statement, which the attacker's proposed wording left out.

Neither objection changed a concrete claim, so the script was not changed.

**What the writer checked.** Every proof and solution was re-derived once by the writer. Three points of the plan for this lesson were changed:

1. The plan's technique ids `tech.commutator-expansion`, `tech.characteristic-in-normal`, `tech.reduce-to-p-groups`, `tech.induct-on-subnormal-defect` and `tech.meet-with-the-centre` are not in the registry. They are replaced by [[tech.expand-a-commutator-of-products]], [[tech.pass-through-a-characteristic-subgroup]], [[tech.argue-one-prime-at-a-time]] and [[tech.induct-along-a-series]], which make the same moves, and the last is proposed in the cluster's proposals as [[tech.trap-a-minimal-normal-subgroup-in-the-centre]].
2. The plan gave no proofs of [[grp.nilpotent.fitting-subgroup]] and [[grp.nilpotent.fitting-nontrivial-in-solvable]]; two proofs of each are given. The theorem on the $p$-core, [[grp.nilpotent.p-core-is-intersection-of-sylows]], and the definitions [[grp.nilpotent.p-core]] and [[grp.nilpotent.fitting-series]] are new ids, as are a second proof of the theorem on chief factors, the false statement [[grp.nilpotent.false-fitting-centralises-normal-subgroups]] and the examples [[grp.nilpotent.eg-fitting-subgroup-of-dihedral-groups]] and [[grp.nilpotent.eg-trivial-fitting-in-a5-and-s5]].
3. The plan's claim that no group smaller than $S_4$ witnesses [[grp.nilpotent.false-fitting-quotient-is-nilpotent]] is true. The first draft of its proof used the main theorem of the next lesson, [[grp.nilpotent.fitting-self-centralising]], which is not yet written; after objection 2 of the attack the proof uses only this lesson and earlier units. Every other gist and witness of the plan was found correct.

**Script.** `checks/fitting_subgroup.py` asserts, by brute force over permutation groups, the concrete claims of the pair; of the examples on small groups, on $p$-cores of $S_4$, on $D_4$, on the Fitting series of $S_4$ and on $A_5$ and $S_5$; of the witnesses to the false statements other than the infinite one; and the answers to Exercises 1, 3, 4 (the witnesses in (a) and (b), and instances of (c), (d), (e)), 5, 13, 15 and 16. It also asserts instances only, which do not earn the mark `script`: Fitting's theorem, the theorems on $p$-cores, on normal subgroups (a special case of the subnormal theorem), on the Frattini subgroup and the centre, on chief factors and on solvable groups, for fourteen small groups; Exercise 2 for $n \le 6$; Exercise 10 for $S_4$, $GL_2(\mathbb{F}_3)$, $S_3 \times S_3$, $F_{20}$ and $S_3 \wr C_2$; Exercise 11 for six groups of order at most 48; Exercise 17 for $d = 1, 2, 3$; and the remark on the dihedral groups for $3 \le n \le 12$.
