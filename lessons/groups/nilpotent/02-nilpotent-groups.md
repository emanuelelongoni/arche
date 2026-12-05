---
id: lesson.grp.nilpotent.nilpotent-groups
title: Nilpotent groups and their class
cluster: grp.nilpotent
state: draft
assumes:
  - id: grp.nilpotent.central-series-definition
    reason: The definition of a nilpotent group asks for a central series, and every proof here checks the condition [G_{i+1}, G] <= G_i term by term.
  - id: grp.nilpotent.upper-central-series
    reason: Proof B of the theorem on normal subgroups meeting the centre uses that x lies in Z_i exactly when [x, g] lies in Z_{i-1} for every g; Exercise 3 uses Z_{i+1}/Z_i = Z(G/Z_i).
  - id: grp.nilpotent.lower-central-series
    reason: The class is read off the lower central series throughout, and Proof A of the closure theorem, Proof B of the criterion and Proof A of the theorem on normal subgroups compare other chains with it.
  - id: grp.nilpotent.central-series
    reason: It gives the equivalence of the three forms of the definition (a central series, Z_c = G, gamma_{c+1} = 1) and the equality of their least lengths.
  - id: grp.nilpotent.series-terms-characteristic
    reason: Proof A of the closure theorem, both proofs of the criterion, Proof A that nilpotent groups are solvable, Proof A on inner automorphisms and Exercises 8 and 12 use f(gamma_i(G)) = gamma_i(f(G)) for a homomorphism f, in particular gamma_i(G/N) = gamma_i(G)N/N; the comparison after the closure proofs uses Z_i(G)N/N <= Z_i(G/N); Exercise 3 uses that each Z_i is characteristic, so normal.
  - id: grp.nilpotent.series-of-products
    reason: Proof A of the closure theorem computes the lower central series of a direct product factor by factor.
  - id: grp.solvable.commutator
    reason: Commutators [x, y] = x^-1 y^-1 x y and commutator subgroups [A, B] are used in every proof; so is [A, B] = [B, A].
  - id: grp.solvable.derived-subgroup
    reason: The class-two case of the theorem on inner automorphisms uses that G/N is abelian exactly when G' <= N.
  - id: grp.solvable.derived-series
    reason: The theorem that nilpotent groups are solvable compares the derived series with the lower central series.
  - id: grp.solvable.solvable-group
    reason: The same theorem concludes that a nilpotent group is solvable, through the definition by a series with abelian factors.
  - id: grp.products.direct-product
    reason: Part 3 of the closure theorem and both proofs of it work in a finite direct product, Exercise 4(b) in an unrestricted infinite one, and the non-example of an infinite direct sum uses the restricted product.
  - id: grp.homs.first-isomorphism
    reason: The closure theorem passes from quotients to homomorphic images, and Exercise 11 embeds G/(N cap M) in a product by it.
  - id: grp.homs.correspondence
    reason: Proof A of the central-quotient criterion pulls a central series of G/N back to G through the correspondence of subgroups.
  - id: grp.homs.third-isomorphism
    reason: Exercise 3 identifies (G/Z_{i-1})/(Z_i/Z_{i-1}) with G/Z_i, and Exercises 2 and 8 identify quotients of quotients.
  - id: grp.homs.inner-automorphisms
    reason: Proof A of the theorem on inner automorphisms uses that Inn(G) is isomorphic to G/Z(G).
  - id: grp.cosets.centre
    reason: The centre and its normality are used throughout; a subgroup inside the centre is normal.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: Exercises 7, 8 and 15 use that a group whose quotient by its centre is cyclic is abelian.
  - id: grp.cosets.lagrange
    reason: Exercise 2(b) bounds the orders of the proper subgroups of D_8 by Lagrange's theorem.
  - id: grp.pgroups.order-p-squared
    reason: The example of groups of order 8 and 16, the false statement that solvable implies nilpotent, Exercise 2(b) and (c) (groups of order 4, and D_8/<r^2> of order 4, are abelian), and Exercises 6 and 16 use that a group of order p^2 (here 4 or 9) is abelian.
  - id: grp.classification.order-up-to-7
    reason: Exercises 1(d) and 6 use that a non-abelian group of order 6 is isomorphic to S_3.
  - id: grp.classification.order-8
    reason: Exercises 2(b) and 6 use that a group of order 8 is abelian, D_4 or Q_8.
  - id: grp.classification.order-2p
    reason: Exercise 6 uses that a group of order 10 is C_10 or D_5.
  - id: grp.classification.order-12
    reason: Exercise 6 uses the list of the five groups of order 12.
  - id: grp.zoo.dn
    reason: Exercise 7(a) recognises D_4 from a generator of order 4 and an involution that inverts it; Exercise 6 points to it for the data on D_5 and D_6.
  - id: grp.actions.cauchy
    reason: Exercise 15 takes an element of each prime order dividing |G|, and Exercise 16 (Steps 3 and 4) a subgroup of order q and an element of order 2.
  - id: grp.cosets.product-formula
    reason: Exercise 16, Step 3, counts the product set of two subgroups of order q meeting in e.
  - id: grp.cosets.product-is-subgroup
    reason: Exercise 14 uses that HK is a subgroup when H is normal.
  - id: grp.products.internal-direct-product
    reason: Exercise 14 recognises HK as the internal direct product of H and K.
  - id: grp.foundations.no-proper-subgroups
    reason: Exercise 5(a) concludes that a group with no subgroups other than itself and the trivial one has prime order.
  - id: grp.foundations.exponent-two-abelian
    reason: Exercise 12(b) uses that a group in which every element squares to the identity is abelian.
  - id: grp.foundations.commuting-coprime-orders
    reason: Exercise 15 multiplies commuting elements of coprime orders to get an element whose order is the product.
techniques: [tech.restrict-and-project-a-series, tech.lift-from-a-quotient, tech.commute-down-a-normal-subgroup, tech.choose-an-extremal-object, tech.drop-a-hypothesis, tech.ask-for-the-converse, tech.test-against-infinite-groups, tech.search-the-small-groups-first, tech.induct-along-a-series, tech.rule-out-cyclic-central-quotient, tech.induct-on-nilpotency-class, tech.subdirect-embedding, tech.define-the-smallest-such-object, tech.tabulate-and-guess, tech.trap-a-commutator-in-two-normal-subgroups, tech.recognise-a-product-from-inside, tech.pass-to-quotient-by-centre, tech.induct-on-the-order, tech.pass-through-a-characteristic-subgroup]
connections:
  - from: grp.nilpotent.nilpotent-implies-solvable
    rel: specialises
    to: grp.solvable.solvable-group
    reason: A central series is a normal series whose factors are abelian, so every nilpotent group is solvable; S_3 shows the inclusion of classes is strict.
  - from: grp.nilpotent.normal-meets-centre
    rel: generalises
    to: grp.pgroups.normal-meets-centre
    reason: Finite p-groups are nilpotent (grp.nilpotent.p-groups-nilpotent), so the statement for p-groups is the case of a nilpotent group of prime power order; the proof here uses a series, not the class equation.
  - from: grp.nilpotent.central-quotient-criterion
    rel: contrasts-with
    to: grp.solvable.closure-properties
    reason: Solvability passes from N and G/N to G for every normal N; nilpotency passes up only when N is central (or lies in some Z_i), and S_3 with N = A_3 shows the difference.
  - from: grp.nilpotent.class-via-inner-automorphisms
    rel: uses
    to: grp.homs.inner-automorphisms
    reason: Proof A transports the class through the isomorphism Inn(G) = G/Z(G) and the central-quotient criterion.
  - from: grp.nilpotent.closure-properties
    rel: same-idea-as
    to: grp.solvable.closure-properties
    reason: Both pass a series to a subgroup by intersecting and to a quotient by taking images; for solvable groups the factors must stay abelian, here they must stay central.
checks:
  scripts: [checks/nilpotent_groups.py]
  attack: {date: 2026-12-05, objections: 22, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 14 changed units and those with an error or gap"}
---

# Nilpotent groups and their class

Throughout, $G$ is a group with identity $e$. The conventions are those of [[lesson.grp.nilpotent.central-series]]:

- the commutator of $x, y \in G$ is $[x, y] = x^{-1} y^{-1} x y$, so $xy = yx [x, y]$, and $[x, y] = e$ exactly when $x$ and $y$ commute;
- for subgroups $A, B$ of $G$, the subgroup $[A, B]$ is generated by all $[a, b]$ with $a \in A$, $b \in B$; since $[a, b]^{-1} = [b, a]$, we have $[A, B] = [B, A]$, and $A \le A'$ implies $[A, B] \le [A', B]$;
- a *central series* of length $n$ is a chain $\lbrace e \rbrace = G_0 \le G_1 \le \dots \le G_n = G$ of subgroups with $[G_{i+1}, G] \le G_i$ for each $i < n$ ([[grp.nilpotent.central-series-definition]]); each $G_i$ is then normal, because for $x \in G_{i+1}$ and $g \in G$ the conjugate $g^{-1} x g = x [x, g]$ lies in $G_{i+1}$;
- the *upper central series* is $Z_0 = \lbrace e \rbrace$ and $Z_{i+1}/Z_i = Z(G/Z_i)$, so that $x \in Z_{i+1}$ exactly when $[x, g] \in Z_i$ for every $g \in G$ ([[grp.nilpotent.upper-central-series]]); $Z_1 = Z(G)$;
- the *lower central series* is $\gamma_1 = G$ and $\gamma_{i+1} = [\gamma_i, G]$ ([[grp.nilpotent.lower-central-series]]); $\gamma_2 = G'$, the derived subgroup.

Two facts from that lesson are used again and again. First ([[grp.nilpotent.central-series]]): if $G$ has a central series of length $n$, its terms satisfy $G_i \le Z_i$ and $\gamma_{i+1} \le G_{n-i}$; consequently $Z_c = G$ if and only if $\gamma_{c+1} = \lbrace e \rbrace$. Second ([[grp.nilpotent.series-terms-characteristic]]): for a homomorphism $f$ out of $G$, $f(\gamma_i(G)) = \gamma_i(f(G))$, which is that theorem applied to $f$ as a surjection onto its image; in particular, for $N \trianglelefteq G$, $\gamma_i(G/N) = \gamma_i(G) N / N$. Finally, for $N \trianglelefteq G$ and $x \in N$, $g \in G$, the commutator $[x, g] = x^{-1} (g^{-1} x g)$ lies in $N$.

$D_n$ is the dihedral group of order $2n$, with $D_n = \langle r, s \rangle$, $r^n = s^2 = e$, $s r s = r^{-1}$. Permutations compose right to left.

## Two cases first

<!-- unit: kind=pair id=grp.nilpotent.pair-q8-and-s3 check=attacked,script -->
**Two non-abelian groups, each with an abelian normal subgroup and an abelian quotient.**

*Case 1: the quaternion group.* $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ with $i^2 = j^2 = k^2 = -1$, $ij = k = -ji$, $jk = i = -kj$, $ki = j = -ik$, and $-1$ commuting with everything. The centre is $Z(Q_8) = \lbrace \pm 1 \rbrace$: each of $\pm i, \pm j, \pm k$ fails to commute with one of $i, j$. The quotient $Q_8 / \lbrace \pm 1 \rbrace$ has four elements, the cosets $\lbrace \pm 1 \rbrace, \lbrace \pm i \rbrace, \lbrace \pm j \rbrace, \lbrace \pm k \rbrace$, and each squares to the identity coset, so it is the Klein four-group $V_4$, which is abelian.

- *Climbing up.* $Z_1 = \lbrace \pm 1 \rbrace$. The quotient $Q_8/Z_1$ is abelian, so its centre is all of it, and $Z_2 = Q_8$.
- *Coming down.* $[i, j] = i^{-1} j^{-1} i j = (-i)(-j)(ij) = (ij)(ij) = k^2 = -1$. Every commutator lies in $\lbrace \pm 1 \rbrace$, because the quotient by it is abelian; so $\gamma_2 = \lbrace \pm 1 \rbrace$. Then $\gamma_3 = [\lbrace \pm 1 \rbrace, Q_8] = \lbrace 1 \rbrace$, because $-1$ is central.

So $\lbrace 1 \rbrace < \lbrace \pm 1 \rbrace < Q_8$ is a central series of length $2$, and it is both the upper and the lower series.

*Case 2: the symmetric group on three points.* $S_3$ has the normal subgroup $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, which is abelian, and $S_3/A_3$ has order $2$, so it is abelian. The centre is trivial: a transposition commutes only with $e$ and itself, and a $3$-cycle only with its powers.

- *Climbing up.* $Z_1 = Z(S_3) = \lbrace e \rbrace$, so $Z_2/Z_1 = Z(S_3/\lbrace e \rbrace)$ is trivial again, and the upper series never leaves $\lbrace e \rbrace$. In fact no central series starts: if $G_0 = \lbrace e \rbrace$ and $[G_1, S_3] \le G_0$ then every element of $G_1$ is central, so $G_1 = \lbrace e \rbrace$; the same argument gives $G_2 = \lbrace e \rbrace$, and so on.
- *Coming down.* $[(1\,2), (1\,2\,3)] = (1\,2)(1\,3\,2)(1\,2)(1\,2\,3) = (1\,3\,2)$, so $\gamma_2$ contains a $3$-cycle, and $\gamma_2 \le A_3$ because $S_3/A_3$ is abelian; so $\gamma_2 = A_3$. Then $\gamma_3 = [A_3, S_3]$ contains $[(1\,2\,3), (1\,2)] = (1\,2\,3)$, so $\gamma_3 = A_3$, and the lower series stays at $A_3$ for ever.

**Prompt.** Both groups have an abelian normal subgroup with abelian quotient: $\lbrace \pm 1 \rbrace$ in $Q_8$, $A_3$ in $S_3$. Yet in one the two series meet in two steps and in the other they never move past $\lbrace e \rbrace$ and $A_3$. What does $\lbrace \pm 1 \rbrace$ have, as a subgroup of $Q_8$, that $A_3$ lacks as a subgroup of $S_3$? What does that suggest a definition should ask of each layer of a series?

<details>
<summary>What the two cases share, and where they part</summary>

Both groups are built from two abelian layers, so both are solvable. The difference is the position of the lower layer. In $Q_8$ the subgroup $\lbrace \pm 1 \rbrace$ is *central*: it commutes with the whole group, so commutators with it vanish, and both series pass through it in one step. In $S_3$ the subgroup $A_3$ is abelian but not central: commuting it with $S_3$ gives $A_3$ back, and the centre, where an upper series must start, is trivial.

So the useful demand on a layer $G_{i+1}/G_i$ is not that it be abelian but that it be central in $G/G_i$, which is the definition of a central series. A group with such a series is called nilpotent. $Q_8$ is nilpotent of class $2$; $S_3$ is solvable and not nilpotent.

</details>

## Statements

<!-- unit: kind=definition id=grp.nilpotent.nilpotent-group check=attacked -->
**Definition (nilpotent group, class).** A group $G$ is *nilpotent* if it has a central series. Its *class* is the least length of a central series of $G$.

By [[grp.nilpotent.central-series]], the following are equivalent for an integer $c \ge 0$: $G$ has a central series of length $c$; $Z_c(G) = G$; $\gamma_{c+1}(G) = \lbrace e \rbrace$. So $G$ is nilpotent exactly when its upper central series reaches $G$ after finitely many steps, exactly when its lower central series reaches $\lbrace e \rbrace$ after finitely many steps, and the class is the least $c$ with $Z_c = G$, which is also the least $c$ with $\gamma_{c+1} = \lbrace e \rbrace$.

- Class $0$: $\gamma_1 = G = \lbrace e \rbrace$, so only the trivial group has class $0$.
- Class at most $1$: $\gamma_2 = [G, G] = \lbrace e \rbrace$, that is, every two elements commute. So *the groups of class at most $1$ are exactly the abelian groups*, and the non-trivial abelian groups are those of class exactly $1$.
- "Nilpotent of class at most $c$" means $\gamma_{c+1} = \lbrace e \rbrace$, and is used when the exact class is not known.

Nothing here assumes $G$ finite. For an infinite group the upper series can climb for ever without reaching $G$, or stop strictly below it; either way the group is not nilpotent.

<!-- unit: kind=theorem id=grp.nilpotent.closure-properties check=attacked -->
**Theorem (subgroups, quotients and finite products).** Let $G$ be nilpotent of class $c$.

1. Every subgroup $H$ of $G$ is nilpotent, of class at most $c$.
2. For every normal subgroup $N$ of $G$, the quotient $G/N$ is nilpotent, of class at most $c$. Equivalently, by [[grp.homs.first-isomorphism]], every homomorphic image of $G$ is nilpotent of class at most $c$.
3. If $K_1, \dots, K_k$ are finitely many nilpotent groups of classes $c_1, \dots, c_k$, then $K_1 \times \dots \times K_k$ is nilpotent of class $\max(c_1, \dots, c_k)$.

No finiteness of the groups is assumed. What part 3 needs is a bound on the classes of the factors, which finitely many factors always have: a product of any number of groups, all of class at most $c$, is nilpotent of class at most $c$ (Exercise 4(b)). Without the bound the conclusion fails: [[grp.nilpotent.eg-direct-sum-of-dihedral-2-groups]] is an infinite direct sum of nilpotent groups, of unbounded classes, that is not nilpotent.

<!-- unit: kind=theorem id=grp.nilpotent.central-quotient-criterion check=attacked -->
**Theorem (central quotients).** Let $N$ be a subgroup of $Z(G)$; it is normal, because conjugation fixes central elements.

1. If $G/N$ is nilpotent of class $c$, then $G$ is nilpotent of class at most $c + 1$.
2. Consequently $G$ is nilpotent if and only if $G/Z(G)$ is nilpotent. If $G$ is nilpotent of class $c \ge 1$, then $G/Z(G)$ has class exactly $c - 1$.

The condition $c \ge 1$ in part 2 only excludes the trivial group, for which $G/Z(G)$ is trivial too. Without the hypothesis $N \le Z(G)$ part 1 is false: see [[grp.nilpotent.false-extension-closed]].

<!-- unit: kind=theorem id=grp.nilpotent.normal-meets-centre check=attacked -->
**Theorem (normal subgroups meet the centre).** Let $G$ be nilpotent and let $N$ be a normal subgroup of $G$ with $N \ne \lbrace e \rbrace$. Then $N \cap Z(G) \ne \lbrace e \rbrace$. In particular:

1. if $G \ne \lbrace e \rbrace$ then $Z(G) \ne \lbrace e \rbrace$ (take $N = G$);
2. a normal subgroup $N$ of prime order $p$ lies in $Z(G)$, because $N \cap Z(G)$ is a non-trivial subgroup of $N$, so its order is a divisor of $p$ other than $1$, and it is all of $N$.

$G$ may be infinite. Each hypothesis is needed: [[grp.nilpotent.false-every-subgroup-meets-centre]] drops normality, and in $S_3$ the normal subgroup $A_3$ misses the trivial centre. The converse is false: [[grp.nilpotent.false-normal-meets-centre-converse]].

<!-- unit: kind=theorem id=grp.nilpotent.nilpotent-implies-solvable check=attacked -->
**Theorem (nilpotent groups are solvable).** Write $G^{(0)} = G$ and $G^{(i+1)} = [G^{(i)}, G^{(i)}]$ for the derived series ([[grp.solvable.derived-series]]). For every group $G$ and every $i \ge 0$,

$$G^{(i)} \le \gamma_{i+1}(G) .$$

Hence if $G$ is nilpotent of class $c$ then $G^{(c)} = \lbrace e \rbrace$: $G$ is solvable, of derived length at most $c$.

The bound is not sharp: [[grp.nilpotent.false-class-equals-derived-length]], and a better bound is [[grp.nilpotent.derived-length-bound]]. The converse fails: [[grp.nilpotent.false-solvable-implies-nilpotent]].

<!-- unit: kind=theorem id=grp.nilpotent.class-via-inner-automorphisms check=attacked -->
**Theorem (the class and the inner automorphisms).** Let $\mathrm{Inn}(G)$ be the group of inner automorphisms $c_x \colon g \mapsto x g x^{-1}$. For every integer $c \ge 0$:

$$G \text{ is nilpotent of class at most } c + 1 \iff \mathrm{Inn}(G) \text{ is nilpotent of class at most } c .$$

In particular $G$ is nilpotent if and only if $\mathrm{Inn}(G)$ is, and the following are equivalent: $G$ has class at most $2$; $\mathrm{Inn}(G)$ is abelian; $G' \le Z(G)$.

For $c = 0$ the statement reads: $G$ is abelian if and only if every inner automorphism is the identity.

## Proofs

<!-- unit: kind=proof id=grp.nilpotent.closure-properties.proof-lower-series-is-functorial of=grp.nilpotent.closure-properties check=attacked -->
**Proof A of the closure theorem: follow the lower central series.**

*Idea.* The lower central series of a subgroup sits inside that of $G$, the lower central series of a quotient is the image of that of $G$, and the lower central series of a product is the product of those of the factors. So when $\gamma_{c+1}(G)$ is trivial, so are the corresponding terms for subgroups and quotients.

*Part 1.* Let $H \le G$. We show $\gamma_i(H) \le \gamma_i(G)$ for every $i \ge 1$, by induction on $i$. For $i = 1$ this is $H \le G$. Suppose $\gamma_i(H) \le \gamma_i(G)$. Every generator $[a, b]$ of $\gamma_{i+1}(H) = [\gamma_i(H), H]$ has $a \in \gamma_i(H) \subseteq \gamma_i(G)$ and $b \in H \subseteq G$, so it is a generator of $[\gamma_i(G), G] = \gamma_{i+1}(G)$; hence $\gamma_{i+1}(H) \le \gamma_{i+1}(G)$. In particular $\gamma_{c+1}(H) \le \gamma_{c+1}(G) = \lbrace e \rbrace$, so $H$ is nilpotent of class at most $c$.

*Part 2.* Let $N \trianglelefteq G$. By [[grp.nilpotent.series-terms-characteristic]], $\gamma_{c+1}(G/N) = \gamma_{c+1}(G) N / N = N/N$, the trivial subgroup of $G/N$. So $G/N$ has class at most $c$. For a homomorphism $f$ out of $G$ the same fact gives $\gamma_{c+1}(f(G)) = f(\gamma_{c+1}(G)) = \lbrace e \rbrace$ directly.

*Part 3.* Let $P = K_1 \times \dots \times K_k$. For two factors, [[grp.nilpotent.series-of-products]] gives $\gamma_i(K_1 \times K_2) = \gamma_i(K_1) \times \gamma_i(K_2)$; writing $P$ as $(K_1 \times \dots \times K_{k-1}) \times K_k$ and inducting on $k$ gives

$$\gamma_i(P) = \gamma_i(K_1) \times \dots \times \gamma_i(K_k) \quad \text{for every } i \ge 1 .$$

This is trivial exactly when every $\gamma_i(K_j)$ is trivial, that is, when $i \ge c_j + 1$ for every $j$, that is, when $i \ge \max_j c_j + 1$. So the least $m$ with $\gamma_{m+1}(P) = \lbrace e \rbrace$ is $\max_j c_j$, and that is the class of $P$. $\blacksquare$

*Uses.* [[grp.nilpotent.lower-central-series]], [[grp.nilpotent.series-terms-characteristic]], [[grp.nilpotent.series-of-products]], [[grp.nilpotent.nilpotent-group]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct; part 1 by induction on the index $i$, part 3 by induction on the number of factors.

<!-- unit: kind=proof id=grp.nilpotent.closure-properties.proof-intersect-and-push-a-central-series of=grp.nilpotent.closure-properties check=attacked -->
**Proof B of the closure theorem: carry a central series across.**

*Idea.* Take any central series of $G$. Intersecting its terms with $H$ gives a central series of $H$; taking their images in $G/N$ gives a central series of $G/N$; and the terms of central series of the factors, multiplied together, give one of the product. In each case the condition $[G_{i+1}, G] \le G_i$ survives.

Let $\lbrace e \rbrace = G_0 \le G_1 \le \dots \le G_c = G$ be a central series of $G$ of length $c$.

*Part 1.* Put $H_i = G_i \cap H$. Then $H_0 = \lbrace e \rbrace$, $H_c = H$ and $H_i \le H_{i+1}$. For $x \in H_{i+1}$ and $h \in H$, the commutator $[x, h]$ lies in $[G_{i+1}, G] \le G_i$, and it lies in $H$ because $x$ and $h$ do. So every generator of $[H_{i+1}, H]$ lies in the subgroup $H_i$, and $[H_{i+1}, H] \le H_i$. Thus the $H_i$ form a central series of $H$ of length $c$.

*Part 2.* Let $\pi \colon G \to G/N$ be the quotient map and put $\bar G_i = \pi(G_i)$. Then $\bar G_0$ is trivial, $\bar G_c = G/N$ and $\bar G_i \le \bar G_{i+1}$. Every element of $G/N$ is $\pi(g)$ for some $g$, and $[\pi(x), \pi(g)] = \pi([x, g])$ because $\pi$ is a homomorphism. So the generators of $[\bar G_{i+1}, G/N]$ are the elements $\pi([x, g])$ with $x \in G_{i+1}$ and $g \in G$, and these lie in $\pi(G_i) = \bar G_i$. Thus the $\bar G_i$ form a central series of $G/N$ of length $c$.

*Part 3.* Let $m = \max_j c_j$. For each $j$ choose a central series of $K_j$ of length $c_j$ and lengthen it to length $m$ by repeating $K_j$ at the top; the added steps satisfy the condition because $[K_j, K_j] \le K_j$. Write $K_{j,i}$ for its terms and put $P_i = K_{1,i} \times \dots \times K_{k,i}$, a subgroup of $P = K_1 \times \dots \times K_k$. Products and inverses in $P$ are taken component by component, so commutators are too:

$$[(x_1, \dots, x_k), (g_1, \dots, g_k)] = ([x_1, g_1], \dots, [x_k, g_k]) .$$

If $(x_1, \dots, x_k) \in P_{i+1}$ then each $[x_j, g_j]$ lies in $K_{j,i}$, so the commutator lies in $P_i$. Thus the $P_i$ form a central series of $P$ of length $m$, and the class of $P$ is at most $m$. Conversely, each $K_j$ is isomorphic to the subgroup of $P$ whose elements have every other component equal to $e$; an isomorphism carries central series to central series, so by part 1, $c_j \le$ the class of $P$ for each $j$. So the class of $P$ is exactly $m$. $\blacksquare$

*Uses.* [[grp.nilpotent.central-series-definition]], [[grp.nilpotent.nilpotent-group]], [[grp.products.direct-product]].
*Packaging.* Direct: an explicit central series in each case.

**Comparing the two proofs.** They differ in which series they move. Proof A moves one canonical series, the lower one, and so needs two facts proved in [[lesson.grp.nilpotent.central-series]]: images of the $\gamma_i$ and the $\gamma_i$ of a product. In return it proves more: $\gamma_i(H) \le \gamma_i(G)$ for every $i$, not just for $i = c + 1$. Proof B moves an arbitrary central series and needs only the definition; it is the move [[tech.restrict-and-project-a-series]], and it applies unchanged to any property defined by a series with a condition on the factors that survives intersection and images, such as solvability ([[grp.solvable.closure-properties]]). The upper central series can be used too. Proof B runs on it word for word, since it is a central series: $Z_i(G) \cap H$ is a central series of $H$. A version of Proof A with the upper series also works, because the upper series is carried *into* the upper series, though not *onto* it. By induction on $i$, $Z_i(G) \cap H \le Z_i(H)$: if $x \in Z_{i+1}(G) \cap H$ and $h \in H$, then $[x, h] \in Z_i(G) \cap H \le Z_i(H)$, so $x \in Z_{i+1}(H)$. And $Z_i(G) N/N \le Z_i(G/N)$ ([[grp.nilpotent.series-terms-characteristic]], part 3). So $Z_c(G) = G$ gives $Z_c(H) = H$ and $Z_c(G/N) = G/N$. The inclusions can be strict: $Z(H)$ may be much larger than $Z(G) \cap H$ (an abelian subgroup of a group with trivial centre), and $Z(G/N)$ larger than the image of $Z(G)$. Proof A uses the lower series because for quotients and products its statements are equalities, which also give the exact class of a product.

<!-- unit: kind=proof id=grp.nilpotent.central-quotient-criterion.proof-pull-back-a-central-series of=grp.nilpotent.central-quotient-criterion check=attacked -->
**Proof A of the criterion: pull a central series back.**

*Idea.* The preimages in $G$ of a central series of $G/N$ form a chain from $N$ to $G$ whose steps are central. Since $N$ is central, one more step from $\lbrace e \rbrace$ to $N$ completes a central series of $G$.

*Part 1.* Let $\pi \colon G \to G/N$ be the quotient map and let $\bar G_0 \le \bar G_1 \le \dots \le \bar G_c = G/N$ be a central series of $G/N$ of length $c$, so $\bar G_0$ is trivial. Put $M_j = \pi^{-1}(\bar G_j)$. By [[grp.homs.correspondence]] these are subgroups of $G$ containing $N$, with $M_0 = N$, $M_c = G$ and $M_j \le M_{j+1}$. Consider the chain

$$\lbrace e \rbrace \le N = M_0 \le M_1 \le \dots \le M_c = G ,$$

of length $c + 1$. The first step is central: $[N, G] = \lbrace e \rbrace$ because $N \le Z(G)$. For $j < c$, let $x \in M_{j+1}$ and $g \in G$. Then $\pi([x, g]) = [\pi(x), \pi(g)]$ lies in $[\bar G_{j+1}, G/N] \le \bar G_j$, so $[x, g] \in \pi^{-1}(\bar G_j) = M_j$. Hence $[M_{j+1}, G] \le M_j$. The chain is a central series of length $c + 1$, and $G$ is nilpotent of class at most $c + 1$. (If $N$ is trivial the first two terms coincide; a central series may repeat a term, and the bound still holds.)

*Part 2.* If $G$ is nilpotent, so is $G/Z(G)$, by [[grp.nilpotent.closure-properties]]. If $G/Z(G)$ is nilpotent, part 1 with $N = Z(G)$ shows that $G$ is. Now let $G$ have class $c \ge 1$ and let $d$ be the class of $G/Z(G)$. Part 1 gives $c \le d + 1$, so $d \ge c - 1$. On the other side, $[\gamma_c(G), G] = \gamma_{c+1}(G) = \lbrace e \rbrace$, so every element of $\gamma_c(G)$ is central: $\gamma_c(G) \le Z(G)$. By [[grp.nilpotent.series-terms-characteristic]], $\gamma_c(G/Z(G)) = \gamma_c(G) Z(G)/Z(G)$, which is trivial, so $d \le c - 1$. Hence $d = c - 1$. $\blacksquare$

*Uses.* [[grp.homs.correspondence]], [[grp.nilpotent.central-series-definition]], [[grp.nilpotent.closure-properties]], [[grp.nilpotent.series-terms-characteristic]], [[grp.nilpotent.nilpotent-group]].
*Packaging.* Direct: an explicit central series.

<!-- unit: kind=proof id=grp.nilpotent.central-quotient-criterion.proof-push-the-lower-series-into-n of=grp.nilpotent.central-quotient-criterion check=attacked -->
**Proof B of the criterion: the lower series falls into $N$.**

*Idea.* If $G/N$ has class $c$, the term $\gamma_{c+1}(G)$ is invisible modulo $N$, so it lies in $N$, which is central; one more commutator kills it.

*Part 1.* By [[grp.nilpotent.series-terms-characteristic]], $\gamma_{c+1}(G) N / N = \gamma_{c+1}(G/N)$, which is trivial because $G/N$ has class $c$. So $\gamma_{c+1}(G) \le N \le Z(G)$. Then

$$\gamma_{c+2}(G) = [\gamma_{c+1}(G), G] \le [Z(G), G] = \lbrace e \rbrace ,$$

and $G$ has class at most $c + 1$.

*Part 2.* As in Proof A: one direction is [[grp.nilpotent.closure-properties]]; the other is part 1 with $N = Z(G)$; and for $G$ of class $c \ge 1$, part 1 gives that the class of $G/Z(G)$ is at least $c - 1$, while $\gamma_c(G) \le Z(G)$ gives $\gamma_c(G/Z(G)) = \gamma_c(G) Z(G)/Z(G)$ trivial, so it is at most $c - 1$. $\blacksquare$

*Uses.* [[grp.nilpotent.series-terms-characteristic]], [[grp.nilpotent.closure-properties]], [[grp.nilpotent.nilpotent-group]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof A builds a central series and works for any central series of $G/N$; it is the move [[tech.lift-from-a-quotient]]. It also shows what is really needed of $N$: not that $N$ be central, but that $N$ have a chain $\lbrace e \rbrace = N_0 \le \dots \le N_a = N$ with $[N_{k+1}, G] \le N_k$. Put that chain below the $M_j$ and the same argument goes through. That is the correct replacement for the false statement [[grp.nilpotent.false-extension-closed]]. Proof B uses one canonical series and is shorter, and it shows exactly where the extra step goes: $\gamma_{c+1}(G)$ lands in $N$. It generalises in a different direction. If $N \le Z_i(G)$ instead of $N \le Z(G)$, then $\gamma_{c+1}(G) \le Z_i(G)$, and since $[Z_k(G), G] \le Z_{k-1}(G)$ for each $k \ge 1$, $i$ further commutators give $\gamma_{c+1+i}(G) \le Z_0(G) = \lbrace e \rbrace$. Exercise 3 reaches the same conclusion by another road.

<!-- unit: kind=proof id=grp.nilpotent.normal-meets-centre.proof-commute-down-with-g of=grp.nilpotent.normal-meets-centre check=attacked -->
**Proof A that normal subgroups meet the centre: commute $N$ down.**

*Idea.* Commute $N$ with $G$ again and again. The chain stays inside $N$, because $N$ is normal, and it stays inside the lower central series, so it reaches $\lbrace e \rbrace$. Its last non-trivial term commutes with everything.

Let $G$ have class $c$, so $\gamma_{c+1}(G) = \lbrace e \rbrace$. Put $N_1 = N$ and $N_{k+1} = [N_k, G]$ for $k \ge 1$.

*The chain stays in $N$.* $N_1 = N$. If $N_k \le N$, each generator $[x, g]$ of $N_{k+1}$ has $x \in N$, so $[x, g] \in N$ because $N$ is normal; hence $N_{k+1} \le N$.

*The chain lies under the lower central series.* $N_1 \le G = \gamma_1(G)$. If $N_k \le \gamma_k(G)$, then $N_{k+1} = [N_k, G] \le [\gamma_k(G), G] = \gamma_{k+1}(G)$.

So $N_{c+1} \le \gamma_{c+1}(G) = \lbrace e \rbrace$. Since $N_1 = N$ is not trivial, there is a largest index $m$ with $N_m \ne \lbrace e \rbrace$, and $1 \le m \le c$. Then $[N_m, G] = N_{m+1} = \lbrace e \rbrace$, so every element of $N_m$ commutes with every element of $G$: $N_m \le Z(G)$. Together with $N_m \le N$ this gives $\lbrace e \rbrace \ne N_m \le N \cap Z(G)$. $\blacksquare$

*Uses.* [[grp.nilpotent.lower-central-series]], [[grp.nilpotent.nilpotent-group]].
*Packaging.* Direct: two inductions on $k$, then the last non-trivial term of a chain that ends at $\lbrace e \rbrace$.

<!-- unit: kind=proof id=grp.nilpotent.normal-meets-centre.proof-first-upper-term-meeting-n of=grp.nilpotent.normal-meets-centre check=attacked -->
**Proof B that normal subgroups meet the centre: the first term of the upper series that meets $N$.**

*Idea.* Climb the upper central series until it first meets $N$. The elements of $N$ found there have their commutators in $N$ and in the previous term, which $N$ misses, so those commutators are trivial.

Let $G$ have class $c$, so $Z_c(G) = G$. Then $N \cap Z_0 = \lbrace e \rbrace$ and $N \cap Z_c = N \ne \lbrace e \rbrace$, so there is a least index $i$ with $N \cap Z_i \ne \lbrace e \rbrace$, and $1 \le i \le c$. Let $x \in N \cap Z_i$ and $g \in G$. Then $[x, g] \in N$ because $N$ is normal, and $[x, g] \in Z_{i-1}$ because $x \in Z_i$ ([[grp.nilpotent.upper-central-series]]). So $[x, g] \in N \cap Z_{i-1}$, which is trivial by the choice of $i$. Thus $x$ commutes with every $g$, and $N \cap Z_i \le N \cap Z(G)$. The left side is not trivial, so neither is the right. (In fact this forces $i = 1$.) $\blacksquare$

*Uses.* [[grp.nilpotent.upper-central-series]], [[grp.nilpotent.nilpotent-group]].
*Packaging.* Direct, through an extremal choice: the least index at which the upper series meets $N$.

**Comparing the two proofs.** Both pick an extreme term of a chain, which is [[tech.choose-an-extremal-object]]; they differ in the chain. Proof A walks down from $N$ through commutators with $G$ and uses that the lower series reaches $\lbrace e \rbrace$; it is the move [[tech.commute-down-a-normal-subgroup]], and it proves a little more: $[N, G] \ne N$ for every non-trivial normal $N$ (Exercise 10), and the non-trivial central subgroup found is $N_m = [\,[\dots[N, G], \dots], G]$, with $m - 1$ brackets, a commutator subgroup with an explicit description. Proof B walks up the upper series and uses only that some term of it meets $N$ and that the least such term has a predecessor. That second form is what survives for some infinite groups whose upper series is continued past its finite terms; such groups are not treated in this lesson. Neither proof needs $G$ to be finite.

<!-- unit: kind=proof id=grp.nilpotent.nilpotent-implies-solvable.proof-central-factors-are-abelian of=grp.nilpotent.nilpotent-implies-solvable check=attacked -->
**Proof A that nilpotent groups are solvable: central factors are abelian.**

*Idea.* A central series is in particular a normal series whose factors are abelian, and a normal series of length $c$ with abelian factors forces the $c$-th derived subgroup to be trivial. For the inclusion in an arbitrary group, apply this to the nilpotent quotient $G/\gamma_{i+1}(G)$.

Let $\lbrace e \rbrace = G_0 \le \dots \le G_c = G$ be a central series of length $c$. For each $i < c$,

$$[G_{i+1}, G_{i+1}] \le [G_{i+1}, G] \le G_i ,$$

so $G_{i+1}/G_i$ is abelian. We show $G^{(k)} \le G_{c-k}$ for $0 \le k \le c$, by induction on $k$. For $k = 0$, $G^{(0)} = G = G_c$. If $G^{(k)} \le G_{c-k}$ and $k < c$, then $G^{(k+1)} = [G^{(k)}, G^{(k)}] \le [G_{c-k}, G_{c-k}] \le G_{c-k-1}$. For $k = c$ this gives $G^{(c)} \le G_0 = \lbrace e \rbrace$, so $G$ is solvable ([[grp.solvable.solvable-group]]) of derived length at most $c$.

This proves the second sentence of the theorem. For the displayed inclusion, let $G$ be any group, nilpotent or not, let $i \ge 0$, and let $\pi \colon G \to Q = G/\gamma_{i+1}(G)$ be the quotient map. By [[grp.nilpotent.series-terms-characteristic]], $\gamma_j(Q) = \pi(\gamma_j(G))$ for every $j$, so $\gamma_{i+1}(Q)$ is trivial, and $\lbrace e \rbrace = \gamma_{i+1}(Q) \le \gamma_i(Q) \le \dots \le \gamma_1(Q) = Q$ is a central series of $Q$ of length $i$, since $[\gamma_j(Q), Q] = \gamma_{j+1}(Q)$. What was just shown, with $c = i$, gives $Q^{(i)} = \lbrace e \rbrace$. A surjective homomorphism carries the derived series onto the derived series: $\pi(G^{(0)}) = Q = Q^{(0)}$, and if $\pi(G^{(k)}) = Q^{(k)}$ then $\pi$ maps the generators $[x, y]$ of $G^{(k+1)}$, with $x, y \in G^{(k)}$, onto the elements $[\pi(x), \pi(y)]$, which are all the generators of $Q^{(k+1)}$; so $\pi(G^{(k+1)}) = Q^{(k+1)}$. Hence $\pi(G^{(i)}) = Q^{(i)} = \lbrace e \rbrace$, that is, $G^{(i)} \le \ker \pi = \gamma_{i+1}(G)$. $\blacksquare$

*Uses.* [[grp.nilpotent.central-series-definition]], [[grp.nilpotent.lower-central-series]], [[grp.nilpotent.series-terms-characteristic]], [[grp.solvable.derived-series]], [[grp.solvable.solvable-group]].
*Packaging.* Induction on $k$, first for a central series and then along the derived series of the quotient.

<!-- unit: kind=proof id=grp.nilpotent.nilpotent-implies-solvable.proof-compare-derived-and-lower-series of=grp.nilpotent.nilpotent-implies-solvable check=attacked -->
**Proof B: compare the two series term by term.**

*Idea.* The derived series brackets a term with itself; the lower central series brackets it with all of $G$. The second bracket is larger, so the lower series falls more slowly.

Let $G$ be any group. For $i = 0$, $G^{(0)} = G = \gamma_1(G)$. Suppose $G^{(i)} \le \gamma_{i+1}(G)$. Since also $G^{(i)} \le G$,

$$G^{(i+1)} = [G^{(i)}, G^{(i)}] \le [\gamma_{i+1}(G), G] = \gamma_{i+2}(G) .$$

So $G^{(i)} \le \gamma_{i+1}(G)$ for every $i \ge 0$, in every group. If $G$ is nilpotent of class $c$, then $G^{(c)} \le \gamma_{c+1}(G) = \lbrace e \rbrace$. $\blacksquare$

*Uses.* [[grp.nilpotent.lower-central-series]], [[grp.solvable.derived-series]], [[grp.solvable.solvable-group]].
*Packaging.* Induction on $i$.

**Comparing the two proofs.** By the standard of this library they are one idea, an induction down the derived series, fed with two different inputs. Proof A uses only that the factors of a central series are abelian, so it shows that nilpotency enters only through a weaker property, and it is the general fact that a normal series of length $c$ with abelian factors gives derived length at most $c$. To reach the inclusion $G^{(i)} \le \gamma_{i+1}(G)$ in a group that is not nilpotent, Proof A has to pass to the nilpotent quotient $G/\gamma_{i+1}(G)$. Proof B keeps the whole group in the second slot of the bracket, and so gives that inclusion in every group directly, which is what [[grp.nilpotent.derived-length-bound]] sharpens to $G^{(k)} \le \gamma_{2^k}(G)$.

<!-- unit: kind=proof id=grp.nilpotent.class-via-inner-automorphisms.proof-through-the-central-quotient of=grp.nilpotent.class-via-inner-automorphisms check=attacked -->
**Proof A of the theorem on inner automorphisms: go through $G/Z(G)$.**

*Idea.* $\mathrm{Inn}(G)$ is a copy of $G/Z(G)$, and the central-quotient criterion relates the class of $G$ to that of $G/Z(G)$ in both directions.

The map $x \mapsto c_x$ is a surjective homomorphism from $G$ to $\mathrm{Inn}(G)$ with kernel $Z(G)$, so $\mathrm{Inn}(G)$ is isomorphic to $G/Z(G)$ ([[grp.homs.inner-automorphisms]]). An isomorphism $f$ satisfies $f(\gamma_i) = \gamma_i$, so isomorphic groups have the same class. It is therefore enough to prove: $G$ has class at most $c + 1$ if and only if $G/Z(G)$ has class at most $c$.

*If.* Suppose $G/Z(G)$ has class $d \le c$. By [[grp.nilpotent.central-quotient-criterion]], part 1 with $N = Z(G)$, $G$ has class at most $d + 1 \le c + 1$.

*Only if.* Suppose $\gamma_{c+2}(G) = \lbrace e \rbrace$. Then $[\gamma_{c+1}(G), G] = \lbrace e \rbrace$, so $\gamma_{c+1}(G) \le Z(G)$, and $\gamma_{c+1}(G/Z(G)) = \gamma_{c+1}(G) Z(G)/Z(G)$ is trivial ([[grp.nilpotent.series-terms-characteristic]]). So $G/Z(G)$ has class at most $c$.

Since this holds for every $c \ge 0$, $G$ is nilpotent exactly when $\mathrm{Inn}(G)$ is. For $c = 1$: $G$ has class at most $2$ if and only if $\mathrm{Inn}(G)$, equivalently $G/Z(G)$, has class at most $1$, that is, is abelian; and $G/Z(G)$ is abelian exactly when $G' \le Z(G)$ ([[grp.solvable.derived-subgroup]]). $\blacksquare$

*Uses.* [[grp.homs.inner-automorphisms]], [[grp.nilpotent.central-quotient-criterion]], [[grp.nilpotent.series-terms-characteristic]], [[grp.solvable.derived-subgroup]].
*Packaging.* Direct; two implications.

<!-- unit: kind=proof id=grp.nilpotent.class-via-inner-automorphisms.proof-compose-conjugations of=grp.nilpotent.class-via-inner-automorphisms check=attacked -->
**Proof B of the class-two clause: compose conjugations.**

*Idea.* Two inner automorphisms commute exactly when a commutator of the elements that define them is central. This proves the equivalence of the three conditions for class at most $2$ directly, without the isomorphism $\mathrm{Inn}(G) \cong G/Z(G)$; it does not prove the general statement.

For $x, y \in G$ we have $c_x c_y = c_{xy}$ and $c_x^{-1} = c_{x^{-1}}$, so

$$c_x c_y c_x^{-1} c_y^{-1} = c_{x y x^{-1} y^{-1}} .$$

An inner automorphism $c_z$ is the identity exactly when $z g z^{-1} = g$ for all $g$, that is, when $z \in Z(G)$. So $\mathrm{Inn}(G)$ is abelian if and only if $x y x^{-1} y^{-1} \in Z(G)$ for all $x, y \in G$. Now $x y x^{-1} y^{-1} = [x^{-1}, y^{-1}]$, and as $x$ and $y$ run over $G$ so do $x^{-1}$ and $y^{-1}$; so the condition says that every commutator is central. Since $Z(G)$ is a subgroup and $G'$ is generated by the commutators, this holds exactly when $G' \le Z(G)$. Finally, $G' \le Z(G)$ says that every element of $G' = \gamma_2(G)$ commutes with every element of $G$, which is $\gamma_3(G) = [\gamma_2(G), G] = \lbrace e \rbrace$, that is, class at most $2$. $\blacksquare$

*Uses.* [[grp.nilpotent.lower-central-series]], [[grp.cosets.centre]].
*Packaging.* A chain of equivalences.

**Comparing the two proofs.** Proof A is general and short, but it rests on the isomorphism $\mathrm{Inn}(G) \cong G/Z(G)$ and on the criterion. Proof B computes inside $\mathrm{Inn}(G)$ with nothing but the rule $c_x c_y = c_{xy}$, and it shows why the case of class $2$ is special: the commutator of two inner automorphisms is again inner, defined by a commutator. For class $3$ and beyond the same computation would have to be iterated inside $\mathrm{Inn}(G)$, and Proof A does that bookkeeping for us.

## Examples and false neighbours

<!-- unit: kind=example id=grp.nilpotent.eg-abelian-is-class-one check=attacked -->
**Example (class at most $1$).** By the definition, the groups of class at most $1$ are the abelian groups: $\mathbb{Z}$, every cyclic group $C_n$ with $n \ge 2$, $V_4$, the additive group of $\mathbb{Q}$ all have class $1$, and the trivial group has class $0$. So "nilpotent" is a weakening of "abelian" by a bounded number of steps, and the class measures how many.

<!-- unit: kind=example id=grp.nilpotent.eg-groups-of-order-8-and-16 check=attacked,script -->
**Example (class $2$ and class $3$ among groups of order $8$ and $16$).**

*$D_4$, of order $8$.* Here $r^4 = s^2 = e$ and $s r s = r^{-1}$, so $s r^a s = r^{-a}$. The centre is $\lbrace e, r^2 \rbrace$: a rotation $r^a$ commutes with $s$ exactly when $r^{-a} = r^a$, that is, when $4$ divides $2a$, so $a \in \lbrace 0, 2 \rbrace$ modulo $4$; and a reflection $r^b s$ does not commute with $r$, since $r \cdot r^b s = r^{b+1} s$ while $r^b s \cdot r = r^{b-1} s$, and $r^2 \ne e$. The quotient $D_4/\lbrace e, r^2 \rbrace$ has order $4$, so it is abelian ([[grp.pgroups.order-p-squared]]); hence $Z_2 = D_4$, and $\gamma_2 \le \lbrace e, r^2 \rbrace$. Since $[r, s] = r^{-1} s r s = r^{-2} = r^2$, $\gamma_2 = \lbrace e, r^2 \rbrace$ and $\gamma_3 = \lbrace e \rbrace$. $D_4$ is not abelian, so its class is $2$. With [[grp.nilpotent.pair-q8-and-s3]], both non-abelian groups of order $8$ have class $2$.

*$D_8$, of order $16$.* Here $r^8 = s^2 = e$ and $s r s = r^{-1}$, so $s r^a s = r^{-a}$ for every integer $a$. Every element outside $\langle r \rangle$ has the form $g = r^b s$, and $g^{-1} r^a g = s r^{-b} r^a r^b s = r^{-a}$. Hence for every integer $a$ and every $g \in D_8$,

$$[r^a, g] = r^{-a} \, (g^{-1} r^a g) = \begin{cases} r^{-2a} & \text{if } g \notin \langle r \rangle , \\ e & \text{if } g \in \langle r \rangle . \end{cases}$$

So for a subgroup $\langle r^m \rangle$, the subgroup $[\langle r^m \rangle, D_8]$ is generated by the $r^{-2a}$ with $a$ a multiple of $m$, and equals $\langle r^{2m} \rangle$. Now $D_8/\langle r^2 \rangle$ has order $4$, hence is abelian, so $\gamma_2 \le \langle r^2 \rangle$, and $\gamma_2$ contains $[r, s] = r^{-2}$; so $\gamma_2 = \langle r^2 \rangle$, of order $4$. Then $\gamma_3 = [\langle r^2 \rangle, D_8] = \langle r^4 \rangle$, of order $2$, and $\gamma_4 = \langle r^8 \rangle = \lbrace e \rbrace$. So $D_8$ has class $3$.

For the upper series we also need the elements outside $\langle r \rangle$. If $y \notin \langle r \rangle$ then $y^{-1} r^{-1} y = r$, by the computation above with $a = -1$, so $[y, r] = r \cdot r = r^2$. Now $x \in Z_{i+1}$ exactly when $[x, g] \in Z_i$ for every $g$. A rotation $r^a$ has $[r^a, g] \in \lbrace e, r^{-2a} \rbrace$, with $r^{-2a}$ attained at $g = s$, so $r^a \in Z_{i+1}$ exactly when $r^{-2a} \in Z_i$; an element $y \notin \langle r \rangle$ has $[y, r] = r^2$, which is not in $\langle r^4 \rangle$, so $y \notin Z_2$. Hence $Z_1 = \lbrace r^a : r^{2a} = e \rbrace = \langle r^4 \rangle$; $Z_2 = \lbrace r^a : r^{2a} \in \langle r^4 \rangle \rbrace = \langle r^2 \rangle$; and $Z_3 = D_8$, because $D_8/\langle r^2 \rangle$ has order $4$ and is abelian. The upper series is $\lbrace e \rbrace < \langle r^4 \rangle < \langle r^2 \rangle < D_8$, the lower series reversed. That is a fact about $D_8$, not a rule: [[grp.nilpotent.false-upper-equals-lower]].

*Two more groups of order $16$.* The semidihedral group $SD_{16} = \langle r, s \rangle$ with $r^8 = s^2 = e$ and $s r s = r^3$, and the generalised quaternion group $Q_{16} = \langle a, x \rangle$ with $a^8 = e$, $x^2 = a^4$ and $x^{-1} a x = a^{-1}$, are handled by the same computation. In each, the cyclic subgroup $A = \langle r \rangle$ or $\langle a \rangle$ has order $8$ and index $2$, and every element $g$ outside $A$ conjugates by the same power: $g^{-1} r^m g = r^{um}$ with $u = 3$ in $SD_{16}$ (for $g = r^b s$, $g^{-1} r^m g = s r^{-b} r^m r^b s = r^{3m}$), and $g^{-1} a^m g = a^{-m}$ in $Q_{16}$ (for $g = a^b x$, $g^{-1} a^m g = x^{-1} a^m x$). So, writing $a$ for the generator of $A$ in both, $[a^m, g] = a^{(u-1)m}$ for $g \notin A$ and $[a^m, g] = e$ for $g \in A$, where $u - 1 = 2$ or $-2$; and for $y \notin A$, $[y, a] = a^{-u} a = a^{1-u} = a^{\mp 2}$. Exactly as for $D_8$: $\gamma_2 = \langle a^2 \rangle$ (it lies there because the quotient by $\langle a^2 \rangle$ has order $4$, and it contains $a^{u-1}$), $\gamma_3 = \langle a^4 \rangle$, $\gamma_4 = \lbrace e \rbrace$; and $Z_1 = \langle a^4 \rangle$, $Z_2 = \langle a^2 \rangle$, $Z_3$ the whole group. So in each the terms of the upper series have orders $1, 2, 4, 16$, those of the lower series $16, 4, 2, 1$, and the class is $3$. This is the case $\ell = 8$ of the rule in Exercise 13(d). The three groups of order $16$ are not isomorphic: they have $9$, $5$ and $1$ elements of order $2$ respectively.

<!-- unit: kind=example id=grp.nilpotent.eg-s3-a4-s4-three-ways check=attacked,script -->
**Example ($S_3$, $A_4$ and $S_4$: solvable and not nilpotent, seen three ways).** All three are solvable: their derived series are $S_3 > A_3 > \lbrace e \rbrace$, $A_4 > V_4 > \lbrace e \rbrace$ and $S_4 > A_4 > V_4 > \lbrace e \rbrace$, where $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$.

1. *The centre.* Each has trivial centre. A non-trivial nilpotent group has non-trivial centre by [[grp.nilpotent.normal-meets-centre]], so none is nilpotent.
2. *The lower series stalls.* In $S_3$, $\gamma_2 = \gamma_3 = A_3$ ([[grp.nilpotent.pair-q8-and-s3]]). In $A_4$, $\gamma_2 = V_4$: the quotient $A_4/V_4$ has order $3$, so is abelian, and $[(1\,2\,3), (1\,2)(3\,4)] = (1\,4)(2\,3)$ is not trivial. Then $\gamma_3 = [V_4, A_4]$ contains $[(1\,2)(3\,4), (1\,2\,3)] = (1\,4)(2\,3)$; it is normal in $A_4$ and lies in $V_4$, and conjugation by $(1\,2\,3)$ permutes the three involutions of $V_4$ in a $3$-cycle, so a normal subgroup containing one of them contains all three: $\gamma_3 = V_4$. In $S_4$, $\gamma_2 = A_4$ and $\gamma_3 = [A_4, S_4] = A_4$. In each case the lower series stops at a non-trivial term.
3. *A Sylow subgroup that is not normal.* $S_3$ has three subgroups of order $2$; $A_4$ has four subgroups of order $3$; $S_4$ has three subgroups of order $8$ and four of order $3$. A finite nilpotent group has exactly one Sylow $p$-subgroup for each prime $p$, by [[grp.nilpotent.finite-characterisation]], which is proved in a later lesson; this third view is a preview, not an argument used here.

<!-- unit: kind=example id=grp.nilpotent.eg-product-of-classes check=attacked,script -->
**Example (the class of a product).** $D_4 \times Q_8 \times C_5$ has order $320$ and class $\max(2, 2, 1) = 2$, by [[grp.nilpotent.closure-properties]], part 3. Its lower central series is $\gamma_2 = \lbrace e, r^2 \rbrace \times \lbrace \pm 1 \rbrace \times \lbrace e \rbrace$, of order $4$, and $\gamma_3 = \lbrace e \rbrace$.

<!-- unit: kind=example id=grp.nilpotent.eg-direct-sum-of-dihedral-2-groups check=attacked -->
**Non-example (an infinite direct sum of nilpotent groups).** Let $G$ be the set of sequences $(g_1, g_2, g_3, \dots)$ with $g_k \in D_{2^k}$ (dihedral of order $2^{k+1}$) and $g_k = e$ for all but finitely many $k$, multiplied term by term. Each $D_{2^k}$ is nilpotent ([[grp.nilpotent.dihedral-nilpotent]], proved in a later lesson; Exercise 13 works it out), but $G$ is not.

*Why.* $G$ contains a copy of each $D_{2^k}$: the sequences that are $e$ except in place $k$. In $D_{2^k} = \langle r, s \rangle$, with $r$ of order $2^k$, the computation in [[grp.nilpotent.eg-groups-of-order-8-and-16]] (which uses only $s r^a s = r^{-a}$) gives $[r^a, s] = r^{-2a}$. So the iterated commutator $[\dots[[r, s], s], \dots, s]$ with $j$ copies of $s$ is $r^{(-2)^j}$, and it lies in $\gamma_{j+1}(D_{2^k})$. For $j = k - 1$ it is $r^{\pm 2^{k-1}} \ne e$. So $\gamma_k(D_{2^k}) \ne \lbrace e \rbrace$, and $D_{2^k}$ has class at least $k$. If $G$ had class $c$, its subgroup $D_{2^{c+1}}$ would have class at most $c$ by [[grp.nilpotent.closure-properties]], part 1. So $G$ is not nilpotent.

*What does hold.* Every finitely generated subgroup of $G$ lies in the finite product of the first $m$ factors for some $m$, which is nilpotent by part 3. And $G$ is solvable of derived length $2$: commutators are computed term by term, the derived subgroup of each $D_{2^k}$ lies in the abelian subgroup $\langle r \rangle$, so $G'' = \lbrace e \rbrace$. A bound on the derived length survives infinite products; a bound on the class is exactly what fails. An infinite product of nilpotent groups whose classes are bounded by $c$ is nilpotent of class at most $c$ (Exercise 4(b)).

<!-- unit: kind=false-statement id=grp.nilpotent.false-extension-closed check=attacked,script -->
**False: "if $N \trianglelefteq G$ and both $N$ and $G/N$ are nilpotent, then $G$ is nilpotent."**

*Why it is tempting.* The same statement with "solvable" is true ([[grp.solvable.closure-properties]]), and the central-quotient criterion looks like it.

*Witness.* $G = S_3$ and $N = A_3$. Then $N \cong C_3$ and $G/N \cong C_2$ are abelian, so of class $1$, and $S_3$ is not nilpotent ([[grp.nilpotent.pair-q8-and-s3]]).

*Where the argument fails.* Proof A of [[grp.nilpotent.central-quotient-criterion]] needs a first step $\lbrace e \rbrace \le N$ with $[N, G] = \lbrace e \rbrace$. A central series of $N$ gives steps with $[N_{k+1}, N] \le N_k$, central in $N$ but not in $G$. Here $[A_3, S_3] = A_3$. Exercise 9 locates the slip in a written proof.

<!-- unit: kind=false-statement id=grp.nilpotent.false-solvable-implies-nilpotent check=attacked,script -->
**False: "a solvable group is nilpotent."**

*Why it is tempting.* Every nilpotent group is solvable ([[grp.nilpotent.nilpotent-implies-solvable]]), and the two notions agree for abelian groups and for all groups of order less than $6$.

*Witness.* $S_3$, solvable with derived series $S_3 > A_3 > \lbrace e \rbrace$ and not nilpotent. It is the smallest non-nilpotent group: a group of order $1$, $2$, $3$ or $5$ is cyclic, and a group of order $4$ is abelian ([[grp.pgroups.order-p-squared]]), so every group of order less than $6$ has class at most $1$.

*Where the argument fails.* Proof A of the theorem uses only that the factors of a central series are abelian. The converse would need abelian factors to be central, which is the difference shown in [[grp.nilpotent.pair-q8-and-s3]].

<!-- unit: kind=false-statement id=grp.nilpotent.false-proper-subgroups-nilpotent check=attacked,script -->
**False: "if every proper subgroup and every proper quotient of $G$ is nilpotent, then $G$ is nilpotent."**

*Why it is tempting.* Many properties of finite groups are proved by taking a smallest counterexample, where every proper subgroup and quotient has the property. It looks as though nilpotency should follow the same pattern.

*Witness.* $S_3$. Its proper subgroups have orders $1$, $2$ and $3$, so are cyclic. Its normal subgroups are $\lbrace e \rbrace$, $A_3$ and $S_3$, so its proper quotients are $S_3/A_3 \cong C_2$ and the trivial group. All of these are abelian, and $S_3$ is not nilpotent.

*Where the argument fails.* Nilpotency lifts from $G/N$ to $G$ only when $N$ is central, or more generally lies in some $Z_i(G)$ ([[grp.nilpotent.central-quotient-criterion]], Exercise 3). Knowing the proper quotients supplies no such $N$, and $S_3$ has none. Finite groups all of whose proper subgroups are nilpotent and which are not nilpotent themselves have been described completely (they are called Schmidt groups); that description is not used or proved here.

<!-- unit: kind=false-statement id=grp.nilpotent.false-normal-meets-centre-converse check=attacked,script -->
**False: "a finite group in which every non-trivial normal subgroup meets the centre in more than the identity is nilpotent."**

*Why it is tempting.* It is the converse of [[grp.nilpotent.normal-meets-centre]], and in small examples (abelian groups, $D_4$, $Q_8$, $S_3$, $A_4$) the property and nilpotency go together.

*Witness.* $SL_2(\mathbb{F}_3)$, the group of $2 \times 2$ matrices of determinant $1$ over the field with three elements; it has order $24$. Its centre is $\lbrace I, -I \rbrace$. Its normal subgroups are exactly four: $\lbrace I \rbrace$, the centre, a subgroup $Q$ of order $8$ isomorphic to $Q_8$ (it consists of the elements of order $1$, $2$ and $4$), and the whole group. Each non-trivial one contains $-I$. But the group is not nilpotent: $G/Z(G)$ has order $12$ and trivial centre, so $Z_2(G) = Z_1(G) \ne G$; equally, $\gamma_2 = \gamma_3 = Q$.

*Where the argument fails.* The property is a statement about the first step only. Nilpotency needs it again in $G/Z(G)$, in $G/Z_2(G)$, and so on, and here $G/Z(G)$ already has trivial centre. No group of order less than $24$ is a witness; Exercise 16 proves it.

<!-- unit: kind=false-statement id=grp.nilpotent.false-class-equals-derived-length check=attacked,script -->
**False: "a nilpotent group of class $c$ has derived length $c$."**

*Why it is tempting.* The derived length is at most $c$ ([[grp.nilpotent.nilpotent-implies-solvable]]), and equality holds for $c \le 2$: a group of class $1$ is non-trivial abelian, of derived length $1$; a group of class $2$ is not abelian, so its derived length is at least $2$, and $G' \le Z(G)$ is abelian, so $G'' = \lbrace e \rbrace$.

*Witness.* $D_8$, of order $16$: class $3$ ([[grp.nilpotent.eg-groups-of-order-8-and-16]]) and derived length $2$, because $D_8' = \langle r^2 \rangle$ is abelian. A witness needs class at least $3$, by the remark above.

*Where the argument fails.* The inclusion $G^{(i)} \le \gamma_{i+1}(G)$ is far from equality: $G'' = [G', G']$ brackets $G'$ only with itself, while $\gamma_3 = [G', G]$ brackets it with everything. The correct bound is logarithmic in $c$: [[grp.nilpotent.derived-length-bound]].

<!-- unit: kind=false-statement id=grp.nilpotent.false-generated-by-nilpotent-subgroups check=attacked,script -->
**False: "a group generated by two nilpotent subgroups is nilpotent."**

*Why it is tempting.* A direct product of two nilpotent groups is nilpotent, and a direct product is generated by its two factors.

*Witness.* $S_3 = \langle (1\,2), (1\,2\,3) \rangle$, generated by two cyclic subgroups.

*Where the argument fails.* The proof for direct products uses that the factors are normal, commute with each other and meet only in $e$, so that commutators are computed factor by factor. Here $\langle (1\,2) \rangle$ is not normal. For two normal nilpotent subgroups the subgroup they generate is nilpotent; with trivial intersection that is Exercise 14, and in general it is Fitting's theorem ([[grp.nilpotent.fitting-subgroup]]), in a later lesson.

<!-- unit: kind=false-statement id=grp.nilpotent.false-every-subgroup-meets-centre check=attacked,script -->
**False: "in a nilpotent group every non-trivial subgroup meets the centre in more than the identity"** (the hypothesis "normal" dropped from [[grp.nilpotent.normal-meets-centre]]).

*Why it is tempting.* The theorem's conclusion mentions only $N$ and the centre.

*Witness.* $D_4$ and $H = \lbrace e, s \rbrace$. The centre is $\lbrace e, r^2 \rbrace$, and $H \cap Z(D_4) = \lbrace e \rbrace$.

*Where the argument fails.* Both proofs use that $[x, g] \in N$ for $x \in N$, which is normality. Here $[s, r] = s r^{-1} s r = r^2 \notin H$: commuting $H$ with $G$ leaves $H$. The same false statement for $p$-groups is [[grp.pgroups.false-every-subgroup-meets-centre]].

## Exercises

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each group, decide whether it is nilpotent, and if it is, give its class.

(a) $C_2 \times C_6$. (b) $D_4 \times C_3$. (c) $Q_8 \times C_2$. (d) $D_6$, of order $12$. (e) $C_2 \times D_8$, of order $32$. (f) $C_3 \times S_3$, of order $18$.

<details>
<summary>Solution</summary>

**Answer.** (a) Class $1$. (b) Class $2$. (c) Class $2$. (d) Not nilpotent. (e) Class $3$. (f) Not nilpotent.

(a) The group is abelian and not trivial, so its class is $1$.

(b), (c), (e) By [[grp.nilpotent.closure-properties]], part 3, the class of a finite direct product is the largest class of a factor. $D_4$ and $Q_8$ have class $2$ and $D_8$ has class $3$ ([[grp.nilpotent.eg-groups-of-order-8-and-16]]); $C_2$ and $C_3$ have class $1$. So the classes are $2$, $2$ and $3$.

(d) In $D_6 = \langle r, s \rangle$, with $r$ of order $6$, the subgroup $\langle r^2, s \rangle$ has the six elements $r^{2a} s^b$; it is not abelian, because $s r^2 s = r^{-2} \ne r^2$. A non-abelian group of order $6$ is isomorphic to $S_3$ ([[grp.classification.order-up-to-7]]), which is not nilpotent. A subgroup of a nilpotent group is nilpotent, so $D_6$ is not.

(f) The subgroup $\lbrace e \rbrace \times S_3$ is a copy of $S_3$, so the same argument applies.

**Techniques.** None from the registry. Each part applies the closure theorem to a factor or to a subgroup that can be seen at once.

**Where else.** The same decisions, made by a centre and a quotient instead of a subgroup, are Exercise 6; the case of $C_3 \times S_3$ returns in Exercise 16.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.02 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 2.** (a) Find a group of class $3$ that has a proper subgroup of class $3$ and a proper quotient (by a non-trivial normal subgroup) of class $3$.
(b) Does $D_8$, of order $16$ and class $3$, have a proper subgroup of class $3$, or a proper quotient (by a non-trivial normal subgroup) of class $3$? Answer yes or no for each.
(c) Find a proper subgroup and a proper quotient of $D_8$ of class exactly $1$.

<details>
<summary>Solution</summary>

**Answer.** (a) $C_2 \times D_8$, with the subgroup $\lbrace e \rbrace \times D_8$ and the quotient by $C_2 \times \lbrace e \rbrace$. (b) No and no: every proper subgroup and every proper quotient of $D_8$ has class at most $2$. (c) $\langle r \rangle$ and $D_8 / \langle r^2 \rangle$.

*What a marker accepts.* (a) Any group $G$ with a subgroup $H \ne G$ and a normal subgroup $N \ne \lbrace e \rbrace$ such that $G$, $H$ and $G/N$ all have class exactly $3$; the marker checks the three classes. For instance $C_3 \times D_8$ with $\lbrace e \rbrace \times D_8$ and the quotient by $C_3 \times \lbrace e \rbrace$ is accepted, by the same argument as below. (b) The two verdicts, both "no"; the reason is given below. (c) Any non-trivial abelian subgroup of $D_8$ other than $D_8$, together with any quotient $D_8/N$ with $N \ne D_8$ and $D_8/N$ abelian. These $N$ are exactly the normal subgroups containing $\gamma_2(D_8) = \langle r^2 \rangle$ other than $D_8$: $\langle r^2 \rangle$, $\langle r \rangle$, $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$. Each is non-trivial, so each quotient has class exactly $1$.

(a) $G = C_2 \times D_8$ has class $\max(1, 3) = 3$ by [[grp.nilpotent.closure-properties]]. The subgroup $\lbrace e \rbrace \times D_8$ is a copy of $D_8$, of class $3$. The map $(a, g) \mapsto g$ is a surjective homomorphism onto $D_8$ with kernel $C_2 \times \lbrace e \rbrace$, so the quotient by that kernel is isomorphic to $D_8$ ([[grp.homs.first-isomorphism]]), of class $3$.

(b) *Subgroups.* A proper subgroup of $D_8$ has order $1$, $2$, $4$ or $8$, by Lagrange's theorem ([[grp.cosets.lagrange]]). Groups of order $1$, $2$ and $4$ are abelian, and a group of order $8$ is abelian or isomorphic to $D_4$ or $Q_8$ ([[grp.classification.order-8]]), which have class $2$. So every proper subgroup has class at most $2$.

*Quotients.* Let $N$ be a non-trivial normal subgroup. By [[grp.nilpotent.normal-meets-centre]], $N \cap Z(D_8) \ne \lbrace e \rbrace$. The centre is $\langle r^4 \rangle$, of order $2$, so $r^4 \in N$. By [[grp.homs.third-isomorphism]], $D_8/N$ is isomorphic to a quotient of $D_8/\langle r^4 \rangle$, which has order $8$ and so class at most $2$, as just shown. By [[grp.nilpotent.closure-properties]], part 2, $D_8/N$ has class at most $2$.

(c) $\langle r \rangle$ is cyclic of order $8$, so of class $1$. $D_8/\langle r^2 \rangle$ has order $4$, so is abelian, and it is not trivial; its class is $1$.

So a group can have the same class as some proper subgroup and some proper quotient, but need not. In $D_8$ the whole of the third step of the lower series, $\gamma_3 = \langle r^4 \rangle$, sits in every non-trivial normal subgroup, and every proper subgroup is too small to contain a group of class $3$.

**Techniques.** None from the registry. Part (a) applies the closure theorem; part (b) bounds subgroups by their order and sends every quotient through the quotient by the centre, using [[grp.nilpotent.normal-meets-centre]].

**Where else.** That the class of a group of order $p^n$, for $n \ge 2$, is at most $n - 1$ is [[grp.nilpotent.class-bound-for-p-groups]]; it explains (b) at once, since a proper subgroup or quotient of $D_8$ has order at most $8$. Groups of order $p^n$ and class $n - 1$ are [[grp.nilpotent.maximal-class]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.03 form=prove marking=judged level=2 check=attacked -->
**Exercise 3.** Let $i \ge 0$.

(a) Show that $G$ is nilpotent if and only if $G/Z_i(G)$ is nilpotent, and that then the class of $G$ is at most the class of $G/Z_i(G)$ plus $i$.
(b) Let $N$ be a normal subgroup of $G$ with $N \le Z_i(G)$. Show that if $G/N$ is nilpotent of class $d$, then $G$ is nilpotent of class at most $d + i$.

<details>
<summary>Solution</summary>

(a) Each $Z_i$ is normal, indeed characteristic ([[grp.nilpotent.series-terms-characteristic]]), so the quotient makes sense. If $G$ is nilpotent, so is $G/Z_i(G)$, by [[grp.nilpotent.closure-properties]].

For the converse we prove, by induction on $i$: if $G/Z_i(G)$ is nilpotent of class $d$, then $G$ is nilpotent of class at most $d + i$. For $i = 0$, $Z_0 = \lbrace e \rbrace$ and there is nothing to prove. Let $i \ge 1$ and put $\bar G = G/Z_{i-1}(G)$. By the definition of the upper central series ([[grp.nilpotent.upper-central-series]]), $Z_i(G)/Z_{i-1}(G) = Z(\bar G)$, and by [[grp.homs.third-isomorphism]],

$$\bar G / Z(\bar G) = \big(G/Z_{i-1}\big) \big/ \big(Z_i/Z_{i-1}\big) \cong G/Z_i .$$

So $\bar G/Z(\bar G)$ is nilpotent of class $d$, and by [[grp.nilpotent.central-quotient-criterion]], part 1, $\bar G = G/Z_{i-1}(G)$ is nilpotent of class at most $d + 1$. By the induction hypothesis for $i - 1$, $G$ is nilpotent of class at most $(d + 1) + (i - 1) = d + i$.

(b) Since $N \le Z_i(G)$ and both are normal, [[grp.homs.third-isomorphism]] gives $G/Z_i(G) \cong (G/N) / (Z_i(G)/N)$, a quotient of $G/N$. So $G/Z_i(G)$ is nilpotent of class at most $d$, and by (a), $G$ is nilpotent of class at most $d + i$. $\blacksquare$

*Packaging.* Induction on $i$.

**Techniques.** [[tech.induct-along-a-series]].

**Where else.** The same induction, one central factor $Z_i/Z_{i-1}$ at a time, is the second proof of [[grp.nilpotent.p-groups-nilpotent]] (the upper series cannot stall). Part (b) is also reached by pushing the lower series into $N$, as in the comparison after the proofs of [[grp.nilpotent.central-quotient-criterion]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.04 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 4.** True or false? Give a proof or a witness for each.

(a) If $H$ is a subgroup of a nilpotent group $G$ and $H$ has the same class as $G$, then $H = G$.
(b) The direct product of infinitely many copies of $D_4$ (all sequences of elements of $D_4$, multiplied term by term) is nilpotent.
(c) If every finitely generated subgroup of a group $G$ is nilpotent, then $G$ is nilpotent.
(d) In a group of class $2$ the derived subgroup is abelian.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True, of class $2$. (c) False. (d) True.

(a) $G = C_2 \times D_8$ and $H = \lbrace e \rbrace \times D_8$ both have class $3$ (Exercise 2), and $H \ne G$.

(b) Let $P$ be the product. Products, inverses and therefore commutators in $P$ are computed term by term. An element of $\gamma_2(P)$ is a product of commutators, so each of its terms is a product of commutators in $D_4$, and lies in $\gamma_2(D_4) = \lbrace e, r^2 \rbrace = Z(D_4)$. An element of $P$ all of whose terms are central in $D_4$ is central in $P$. So $\gamma_2(P) \le Z(P)$, that is, $\gamma_3(P) = [\gamma_2(P), P] = \lbrace e \rbrace$. And $P$ is not abelian, since it contains a copy of $D_4$. So $P$ has class $2$.

The general case needs one more step. Let $P$ be the product of any family of groups $K_\lambda$, finite or infinite, each of class at most $c$, and let $\pi_\lambda \colon P \to K_\lambda$ take an element to its $\lambda$-th term; it is a homomorphism, because products are taken term by term. We show by induction on $i \ge 1$ that $\pi_\lambda(\gamma_i(P)) \le \gamma_i(K_\lambda)$ for every $\lambda$: every term of an element of $\gamma_i(P)$ lies in $\gamma_i$ of its factor. For $i = 1$ this is $\pi_\lambda(P) \le K_\lambda$. Suppose it holds for $i$. An element of $\gamma_{i+1}(P) = [\gamma_i(P), P]$ is a product $y_1 \cdots y_n$ in which each $y_t$ is a commutator $[x, g]$ with $x \in \gamma_i(P)$ and $g \in P$, or the inverse of one. Then $\pi_\lambda([x, g]) = [\pi_\lambda(x), \pi_\lambda(g)]$, which lies in $[\gamma_i(K_\lambda), K_\lambda] = \gamma_{i+1}(K_\lambda)$ by the induction hypothesis; so does its inverse; and $\pi_\lambda(y_1 \cdots y_n) = \pi_\lambda(y_1) \cdots \pi_\lambda(y_n)$ is a product of elements of the subgroup $\gamma_{i+1}(K_\lambda)$. This completes the induction. For $i = c + 1$ every term of every element of $\gamma_{c+1}(P)$ lies in $\gamma_{c+1}(K_\lambda) = \lbrace e \rbrace$, so $\gamma_{c+1}(P) = \lbrace e \rbrace$: the product has class at most $c$. (The inclusion is in fact an equality, by [[grp.nilpotent.series-terms-characteristic]] applied to the surjection $\pi_\lambda$, but the inclusion is all that is needed.)

(c) The group $G$ of [[grp.nilpotent.eg-direct-sum-of-dihedral-2-groups]]: its finitely generated subgroups each lie in a finite product $D_2 \times D_4 \times \dots \times D_{2^m}$, which is nilpotent, but $G$ is not. The classes of the factors are not bounded, and that is what (b) needed.

(d) In a group of class at most $2$, $G' \le Z(G)$ ([[grp.nilpotent.class-via-inner-automorphisms]]), and any two elements of $Z(G)$ commute.

**Techniques.** [[tech.test-against-infinite-groups]] for (b) and (c), where a statement true for every finite product is tested on infinite ones.

**Where else.** A group whose finitely generated subgroups are nilpotent is called locally nilpotent; the finite $p$-groups have an infinite relative of this kind in [[grp.nilpotent.false-infinite-p-groups-nilpotent]]. Part (d) is the first step of [[grp.nilpotent.derived-length-bound]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** Let $G$ be nilpotent.

(a) A *minimal normal subgroup* is a normal subgroup $M \ne \lbrace e \rbrace$ such that the only normal subgroups of $G$ inside $M$ are $\lbrace e \rbrace$ and $M$. Show that every minimal normal subgroup of $G$ lies in $Z(G)$ and has prime order.
(b) Let $f$ be a homomorphism from $G$ to some group, and suppose that $f$ is injective on $Z(G)$. Show that $f$ is injective.
(c) Give a nilpotent group with no minimal normal subgroup.
(d) Show by an example that (b) fails if $G$ is not assumed nilpotent.

<details>
<summary>Solution</summary>

(a) Let $M$ be minimal normal. $Z(G)$ is normal, so $M \cap Z(G)$ is a normal subgroup of $G$ inside $M$, and it is not trivial by [[grp.nilpotent.normal-meets-centre]]. By minimality $M \cap Z(G) = M$, so $M \le Z(G)$. Every subgroup of $M$ is then central, hence normal in $G$, so by minimality $M$ has no subgroups other than $\lbrace e \rbrace$ and $M$. Take $x \in M$ with $x \ne e$; then $\langle x \rangle = M$. If $x$ had infinite order, $\langle x^2 \rangle$ would be a subgroup strictly between $\lbrace e \rbrace$ and $M$. So $x$ has finite order $n \ge 2$, and if $n = ab$ with $1 < a < n$ then $\langle x^a \rangle$ has order $b$ and lies strictly between. So $n$ is prime ([[grp.foundations.no-proper-subgroups]]).

(b) The kernel $K$ of $f$ is a normal subgroup of $G$. Since $f$ is injective on $Z(G)$, the only element of $Z(G)$ that $f$ sends to $e$ is $e$, so $K \cap Z(G) = \lbrace e \rbrace$. By [[grp.nilpotent.normal-meets-centre]], $K = \lbrace e \rbrace$, so $f$ is injective.

(c) $\mathbb{Z}$, which is abelian. Its non-trivial subgroups are the $n\mathbb{Z}$ with $n \ge 1$, all normal, and $n\mathbb{Z}$ contains $2n\mathbb{Z}$, which is non-trivial and different from it. So no non-trivial normal subgroup is minimal. Part (a) needs a minimal normal subgroup to exist. That is guaranteed when $G$ is finite and non-trivial (a non-trivial normal subgroup of least order is minimal), but not in general.

(d) $G = S_3$ and $f$ the sign homomorphism onto $\lbrace \pm 1 \rbrace$. $Z(S_3)$ is trivial, so $f$ is injective on it, but the kernel is $A_3$.

**Techniques.** None from the registry. Each part applies [[grp.nilpotent.normal-meets-centre]] to a normal subgroup the statement supplies: a minimal normal subgroup, a kernel.

**Where else.** For $p$-groups, (a) is [[grp.pgroups.minimal-normal-order-p]] and the prime-order case is [[grp.pgroups.normal-of-order-p-central]]. Part (b) lets one test whether a homomorphism out of a nilpotent group is injective by looking at the centre alone, which is often small: for a group of order $16$ with centre of order $2$ it is enough to check one element.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.06 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 6.** Find every group of order at most $12$, up to isomorphism, that is not nilpotent, and give the order of the centre of each.

<details>
<summary>Solution</summary>

**Answer.** Five groups: $S_3$ (order $6$), $D_5$ (order $10$), and $A_4$, $D_6$ and the dicyclic group $\mathrm{Dic}_3 = \langle a, x \rangle$, where $a$ has order $6$, $x^2 = a^3$ and $x^{-1} a x = a^{-1}$ (all three of order $12$). Their centres have orders $1$, $1$, $1$, $2$ and $2$. The list and the five orders are marked by rule; the reasons below are the argument for them.

*The nilpotent orders.* A group of prime order is cyclic, and a group of order $4$ or $9$ is abelian ([[grp.pgroups.order-p-squared]]). A group of order $8$ is abelian, $D_4$ or $Q_8$ ([[grp.classification.order-8]]), all of class at most $2$. A group of order $6$ is $C_6$ or $S_3$ ([[grp.classification.order-up-to-7]]); a group of order $10$ is $C_{10}$ or $D_5$ ([[grp.classification.order-2p]]); a group of order $12$ is $C_{12}$, $C_2 \times C_6$, $A_4$, $D_6$ or $\mathrm{Dic}_3$ ([[grp.classification.order-12]]). The abelian ones are nilpotent, which leaves the five named.

*Reasons.*

- $S_3$, $D_5$ and $A_4$ have trivial centre, so they are not nilpotent by [[grp.nilpotent.normal-meets-centre]]. For $D_5$: a rotation $r^a$ with $0 < a < 5$ does not commute with $s$, since $s r^a s = r^{-a} \ne r^a$ as $5$ is odd, and a reflection $r^b s$ does not commute with $r$, since $r \cdot r^b s = r^{b+1} s$ while $r^b s \cdot r = r^{b-1} s$, and $r^2 \ne e$.
- $D_6$ and $\mathrm{Dic}_3$ have centre of order $2$: $\lbrace e, r^3 \rbrace$ in $D_6$, and $\lbrace e, a^3 \rbrace$ in $\mathrm{Dic}_3$. In $D_6$, $s r^a s = r^{-a}$, so a rotation $r^a$ commutes with $s$ exactly when $r^{2a} = e$, that is, when $6$ divides $2a$, so $a \in \lbrace 0, 3 \rbrace$ modulo $6$; and a reflection $r^b s$ does not commute with $r$, by the computation just made for $D_5$, since $r^2 \ne e$. So the centre lies in $\lbrace e, r^3 \rbrace$, and $r^3$ is central because it commutes with both generators $r$ and $s$. In $\mathrm{Dic}_3$, every element is $a^b$ or $a^b x$ with $0 \le b < 6$, and $x^{-1} a^m x = a^{-m}$, so $a^m$ commutes with $x$ exactly when $a^{2m} = e$, that is, when $m \in \lbrace 0, 3 \rbrace$ modulo $6$. From $x^{-1} a x = a^{-1}$ we get $x a = a^{-1} x$, so $a^b x \cdot a = a^{b-1} x$ while $a \cdot a^b x = a^{b+1} x$; these differ because $a^2 \ne e$, so no element $a^b x$ is central. Hence the centre lies in $\lbrace e, a^3 \rbrace$, and $a^3$ commutes with both generators $a$ and $x$, so it is central. In each group, the quotient by the centre has order $6$ and is not abelian, because $[r, s] = r^{-2}$ and $[a, x] = a^{-2}$ do not lie in the centre. So the quotient is $S_3$, not nilpotent, and by [[grp.nilpotent.central-quotient-criterion]], part 2, neither is the group.

For $D_6$ the subgroup route of Exercise 1 works as well. For $\mathrm{Dic}_3$ it does not: every proper subgroup of $\mathrm{Dic}_3$ is cyclic, so abelian. The quotient by the centre is the only one of these views that sees it.

**Techniques.** None from the registry. The list comes from the classification of small groups, and each verdict applies [[grp.nilpotent.normal-meets-centre]] or [[grp.nilpotent.central-quotient-criterion]].

**Where else.** $\mathrm{Dic}_3$ is not a witness to [[grp.nilpotent.false-proper-subgroups-nilpotent]], since its proper quotient $\mathrm{Dic}_3/Z(\mathrm{Dic}_3) \cong S_3$ is not nilpotent. It is a witness to the false statement in which only the proper subgroups are assumed nilpotent, a stronger claim than that unit's, since its hypothesis is weaker: a non-nilpotent group all of whose proper subgroups are nilpotent, a Schmidt group in the sense of that unit. The data on these groups are in [[grp.zoo.dic3]], [[grp.zoo.a4]] and [[grp.zoo.dn]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.07 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 7.** This exercise asks which groups can be groups of inner automorphisms.

(a) Suppose $\mathrm{Inn}(G) \cong D_4$. What can the class of $G$ be? Find three pairwise non-isomorphic groups $G$ of order $16$ with $\mathrm{Inn}(G) \cong D_4$.
(b) Can $\mathrm{Inn}(G)$ be a cyclic group of order at least $2$?
(c) Can $\mathrm{Inn}(G)$ be isomorphic to $Q_8$?

<details>
<summary>Solution</summary>

(a) *The class is exactly $3$.* $D_4$ has class $2$, so by [[grp.nilpotent.class-via-inner-automorphisms]] with $c = 2$, $G$ has class at most $3$. If $G$ had class at most $2$, the same theorem with $c = 1$ would make $\mathrm{Inn}(G)$ abelian, and $D_4$ is not. So the class is $3$.

*Examples.* $D_8$, $SD_{16}$ and $Q_{16}$ of [[grp.nilpotent.eg-groups-of-order-8-and-16]]. Each has centre of order $2$: $\langle r^4 \rangle$ in the first two and $\langle a^4 \rangle$ in the third. So $G/Z(G)$ has order $8$, and it is generated by the image $\rho$ of $r$ (or $a$), of order $4$, and the image $\sigma$ of $s$ (or $x$), of order $2$. In $D_8$, $\sigma \rho \sigma = \rho^{-1}$. In $SD_{16}$, $\sigma \rho \sigma = \rho^3 = \rho^{-1}$, because $\rho^4 = e$. In $Q_{16}$, $\sigma^2$ is the image of $x^2 = a^4$, which is $e$, and $\sigma^{-1} \rho \sigma = \rho^{-1}$. A group of order $8$ generated by an element $\rho$ of order $4$ and an element $\sigma$ of order $2$ with $\sigma \rho \sigma = \rho^{-1}$ is $D_4$ ([[grp.zoo.dn]]). The three groups are not isomorphic: they have $9$, $5$ and $1$ elements of order $2$.

(b) No. If $\mathrm{Inn}(G) \cong G/Z(G)$ is cyclic then $G$ is abelian ([[grp.cosets.quotient-by-centre-cyclic]]), so $Z(G) = G$ and $\mathrm{Inn}(G)$ is trivial.

(c) No. Suppose $G/Z(G) \cong Q_8$, and choose $a, b \in G$ whose images are $i$ and $j$. Since $i^2 = j^2$ in $Q_8$, $a^2 = b^2 z$ for some $z \in Z(G)$. So $a^2$ commutes with $b$, because $b^2 z$ does, and with $a$. Every element of $G$ is a product of powers of $a$ and $b$ times an element of $Z(G)$, because $i$ and $j$ generate $Q_8$. So $a^2$ commutes with every element of $G$: $a^2 \in Z(G)$. Then $i^2$ is the identity of $G/Z(G)$, but $i^2 = -1 \ne 1$ in $Q_8$. This contradiction shows that no such $G$ exists. $\blacksquare$

*What else a reader might find.* A group isomorphic to $G/Z(G)$ for some $G$ is called *capable*. (b) and (c) show that non-trivial cyclic groups and $Q_8$ are not capable; $D_4$ is ((a)), $V_4$ is ($D_4/Z(D_4)$), and every group with trivial centre is, being its own $\mathrm{Inn}$. The argument of (c) uses only that two generators of $Q_8$ have equal squares that are not trivial; it shows, for instance, that no generalised quaternion group is capable either. Capability belongs to the theory of central extensions ([[grp.extensions.central-extension]]).

**Techniques.** [[tech.rule-out-cyclic-central-quotient]] in (b).

**Where else.** The same move proves [[grp.pgroups.centre-index-at-least-p-squared]], and it finishes Exercises 8 and 15.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.08 form=prove marking=judged level=3 check=attacked -->
**Exercise 8.** Let $G$ be a nilpotent group whose abelianisation $G/G'$ is cyclic. Show that $G$ is cyclic. Show that the hypothesis "nilpotent" cannot be dropped.

<details>
<summary>Solution</summary>

We prove, by induction on $c \ge 0$: a nilpotent group of class at most $c$ with cyclic abelianisation is cyclic. If $c \le 1$, $G$ is abelian, so $G' = \lbrace e \rbrace$ and $G \cong G/G'$ is cyclic.

Let $c \ge 2$ and let $G$ have class exactly $c$ (if its class is smaller, the induction hypothesis applies to it directly). Put $L = \gamma_c(G)$. Since $[L, G] = \gamma_{c+1}(G) = \lbrace e \rbrace$, $L \le Z(G)$. Since $c \ge 2$, $L \le \gamma_2(G) = G'$. The quotient $G/L$ has class $c - 1$: by [[grp.nilpotent.series-terms-characteristic]], $\gamma_c(G/L) = \gamma_c(G) L/L$ is trivial. Its derived subgroup is $G'L/L = G'/L$, so by [[grp.homs.third-isomorphism]] its abelianisation is $(G/L)/(G'/L) \cong G/G'$, which is cyclic. By the induction hypothesis $G/L$ is cyclic. Since $L \le Z(G)$, the group $G/Z(G)$ is a quotient of $G/L$, so it is cyclic too, and by [[grp.cosets.quotient-by-centre-cyclic]] $G$ is abelian. That contradicts $c \ge 2$. So the class is at most $1$, and $G$ is cyclic by the first case. $\blacksquare$

*Packaging.* Induction on the class, ending in a contradiction at the inductive step.

*Nilpotent is needed.* $S_3$ has abelianisation $S_3/A_3 \cong C_2$, cyclic, and is not cyclic. A perfect group such as $A_5$ has trivial abelianisation, and is not cyclic either. Nothing in the proof used finiteness: the statement holds for infinite nilpotent groups, where it says that $G$ is infinite cyclic or finite cyclic.

**Techniques.** [[tech.induct-on-nilpotency-class]], [[tech.rule-out-cyclic-central-quotient]].

**Where else.** [[grp.nilpotent.no-proper-supplement-of-derived]], in a later lesson, gives a second proof of this exercise: if $G/G'$ is generated by $xG'$, then $\langle x \rangle G' = G$, so $\langle x \rangle = G$. A close relative for $p$-groups is [[grp.pgroups.cyclic-iff-one-maximal]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.09 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 9.** The following argument claims to prove that if $N \trianglelefteq G$ and both $N$ and $G/N$ are nilpotent, then $G$ is nilpotent. Exactly one step is wrong. Which, and why?

> Let $\pi \colon G \to G/N$ be the quotient map.
> (1) Choose a central series $\lbrace e \rbrace = N_0 \le N_1 \le \dots \le N_a = N$ of $N$ and a central series $\bar G_0 \le \bar G_1 \le \dots \le \bar G_b = G/N$ of $G/N$, with $\bar G_0$ trivial.
> (2) Put $M_j = \pi^{-1}(\bar G_j)$. By the correspondence theorem, $N = M_0 \le M_1 \le \dots \le M_b = G$.
> (3) For $j < b$, $x \in M_{j+1}$ and $g \in G$, the image $\pi([x, g]) = [\pi(x), \pi(g)]$ lies in $\bar G_j$, so $[x, g] \in M_j$; hence $[M_{j+1}, G] \le M_j$.
> (4) For $i < a$, $[N_{i+1}, G] \le N_i$, because the series of $N$ is central.
> (5) By (3) and (4), $\lbrace e \rbrace = N_0 \le \dots \le N_a = M_0 \le \dots \le M_b = G$ is a central series of $G$, of length $a + b$.

<details>
<summary>Solution</summary>

**Answer.** Step (4).

A central series of $N$ gives $[N_{i+1}, N] \le N_i$: commutators with elements of $N$, not of $G$. Nothing controls $[N_{i+1}, G]$; the $N_i$ need not even be normal in $G$. The conclusion is false: in $S_3$ with $N = A_3$, the only subgroups of $A_3$ are $\lbrace e \rbrace$ and $A_3$, so every central series of $N$ consists of copies of $\lbrace e \rbrace$ followed by copies of $A_3$; at the step where it passes from one to the other, $N_{i+1} = A_3$ and $N_i = \lbrace e \rbrace$, and $[A_3, S_3] = A_3 \not\le \lbrace e \rbrace$ ([[grp.nilpotent.false-extension-closed]]).

Steps (1), (2) and (3) are correct, and (5) follows from (3) and (4). If $N \le Z(G)$, the series $\lbrace e \rbrace = N_0 \le N_1 = N$ does satisfy (4), and the argument becomes Proof A of [[grp.nilpotent.central-quotient-criterion]]. More generally, the argument is right whenever $N$ has a chain with $[N_{i+1}, G] \le N_i$, for instance when $N \le Z_i(G)$ for some $i$ (Exercise 3).

**Techniques.** None from the registry. Each step is tested against the definition of a central series, which names the group the commutators are taken with.

**Where else.** The same slip, reading "central in $N$" as "central in $G$", is the thing to watch for in [[grp.pgroups.false-normal-of-order-p-squared-central]] and whenever a property of a normal subgroup is used as a property of its position in $G$.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.10 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 10.** Let $G$ be nilpotent of class $c$ and let $N$ be a normal subgroup with $N \ne \lbrace e \rbrace$. Supply the missing step in this proof that $[N, G] \ne N$.

> Put $N_1 = N$ and $N_{k+1} = [N_k, G]$. Suppose $[N, G] = N$. Then $N_k = N$ for every $k \ge 1$, by induction: $N_{k+1} = [N_k, G] = [N, G] = N$.
> $\underline{\qquad\qquad}$
> Taking $k = c + 1$ gives $N = N_{c+1} \le \gamma_{c+1}(G) = \lbrace e \rbrace$, which contradicts $N \ne \lbrace e \rbrace$.

Then say which choice of $N$ turns the result into the statement that a non-trivial nilpotent group $G$ has $G' \ne G$.

<details>
<summary>Solution</summary>

**Answer.** The missing step is: *$N_k \le \gamma_k(G)$ for every $k \ge 1$.* By induction on $k$: $N_1 = N \le G = \gamma_1(G)$, and if $N_k \le \gamma_k(G)$ then $N_{k+1} = [N_k, G] \le [\gamma_k(G), G] = \gamma_{k+1}(G)$, because enlarging one entry of a bracket of subgroups can only enlarge the bracket. The choice is $N = G$.

*What a marker accepts.* For the missing step, the inclusion $N_k \le \gamma_k(G)$ for every $k \ge 1$, or the equivalent $N \le \gamma_k(G)$ for every $k \ge 1$ (equivalent because $N_k = N$ under the supposition), or either inclusion for $k = c + 1$ alone; in each case with the induction on $k$ that proves it, through $[A, G] \le [B, G]$ for $A \le B$. An inclusion stated with no reason is not accepted. For the last part, the choice $N = G$.

*The deduction.* Take $N = G$: then $[G, G] = G' \ne G$. So a non-trivial nilpotent group is never perfect, and its abelianisation $G/G'$ is never trivial.

**Techniques.** [[tech.commute-down-a-normal-subgroup]].

**Where else.** The same chain is Proof A of [[grp.nilpotent.normal-meets-centre]]. The statement $G' \ne G$ for non-trivial nilpotent $G$ is strengthened by [[grp.nilpotent.no-proper-supplement-of-derived]], and it shows at once that $S_4$ is not nilpotent: its normal subgroup $A_4$ has $[A_4, S_4] = A_4$.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.11 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 11.** Let $N$ and $M$ be normal subgroups of $G$ such that $G/N$ and $G/M$ are nilpotent. The lines below, put in the right order, prove that $G/(N \cap M)$ is nilpotent. Two lines do not belong. Give the order and name the two lines.

- **A.** Define $\varphi \colon G \to G/N \times G/M$ by $\varphi(g) = (gN, gM)$.
- **B.** The kernel of the homomorphism $\varphi$ is the set of $g$ with $gN = N$ and $gM = M$, which is $N \cap M$.
- **C.** The group in which that image lies, $G/N \times G/M$, is nilpotent, because it is a direct product of two nilpotent groups.
- **D.** The map $\varphi$ is a homomorphism, because each of its two components is a quotient map, which is a homomorphism.
- **E.** Since $N \cap M$ is normal, $G/(N \cap M)$ is isomorphic to $G/N \times G/M$.
- **F.** So the image $\varphi(G)$, as a subgroup of a nilpotent group, is nilpotent, and so is $G/(N \cap M)$, which is isomorphic to it.
- **G.** By the first isomorphism theorem, $G/(N \cap M)$ is isomorphic to the image $\varphi(G)$.
- **H.** The intersection $N \cap M$ is central in $G$.

<details>
<summary>Solution</summary>

**Answer.** A, D, B, G, C, F. Lines E and H do not belong.

A defines $\varphi$, and D says it is a homomorphism, which B needs before speaking of its kernel. G applies the first isomorphism theorem to the kernel found in B ([[grp.homs.first-isomorphism]]). C refers to "that image", the image named in G, and F combines C with [[grp.nilpotent.closure-properties]], part 1.

Line E is false in general: $\varphi$ need not be surjective. In $G = C_2$ with $N = M = \lbrace e \rbrace$, the quotient $G/(N \cap M)$ has order $2$ and $G/N \times G/M$ has order $4$. ($\varphi$ is surjective exactly when $NM = G$.) Line H is false and not needed: in $G = S_3$ with $N = M = S_3$, the intersection is $S_3$, which is not central.

**Techniques.** [[tech.subdirect-embedding]].

**Where else.** The same embedding, with any property closed under subgroups and finite products in place of nilpotency, shows that $G/(N \cap M)$ is abelian or solvable when both quotients are; it is the first step of Exercise 12, and of the proof that a finite group has a largest normal nilpotent subgroup, [[grp.nilpotent.fitting-subgroup]], where it is used for subgroups rather than quotients.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.12 form=prove marking=judged level=3 check=attacked -->
**Exercise 12.** (a) Let $G$ be a finite group. Show that among the normal subgroups $N$ of $G$ with $G/N$ nilpotent there is a smallest one $R$, contained in all the others, and that $R = \gamma_k(G)$ for every $k$ large enough.
(b) Let $D_\infty$ be the group of maps of $\mathbb{Z}$ to itself generated by $r(x) = x + 1$ and $s(x) = -x$. Show that $D_\infty$ has no smallest normal subgroup with nilpotent quotient.

<details>
<summary>Solution</summary>

(a) *Existence.* Let $\mathcal{N}$ be the set of normal subgroups $N$ with $G/N$ nilpotent. It contains $G$, and it is finite because $G$ is. By Exercise 11, $\mathcal{N}$ is closed under intersecting two of its members, so by induction on the number of members, the intersection $R$ of all of them lies in $\mathcal{N}$. By construction $R$ is contained in every member.

*$R$ is a term of the lower series.* The lower central series is a decreasing chain of subgroups of the finite group $G$, so $\gamma_k(G) = \gamma_{k+1}(G)$ for some $k$; then $\gamma_{j+1} = [\gamma_j, G]$ gives $\gamma_j(G) = \gamma_k(G)$ for all $j \ge k$. Fix such a $k$.

- $G/\gamma_k(G)$ is nilpotent: $\gamma_k(G/\gamma_k(G)) = \gamma_k(G)\gamma_k(G)/\gamma_k(G)$ is trivial ([[grp.nilpotent.series-terms-characteristic]]). So $R \le \gamma_k(G)$.
- $G/R$ is nilpotent, of class $d$ say, so $\gamma_{d+1}(G) R / R = \gamma_{d+1}(G/R)$ is trivial and $\gamma_{d+1}(G) \le R$. If $d + 1 \ge k$ then $\gamma_{d+1}(G) = \gamma_k(G)$; if $d + 1 < k$ then $\gamma_k(G) \le \gamma_{d+1}(G)$. Either way $\gamma_k(G) \le R$.

So $R = \gamma_k(G)$. Finiteness was used twice: to make $\mathcal{N}$ finite and to make the lower series stop.

(b) *The group.* $s r s (x) = -( -x + 1) = x - 1$, so $s r s = r^{-1}$, and $s r^a s = r^{-a}$ for every integer $a$. The elements of $D_\infty$ are $r^a$ and $r^a s$ for $a \in \mathbb{Z}$: these maps are $x \mapsto x + a$ and $x \mapsto -x + a$, they are all different, and the set of them is closed under composition and inverses. For $g = r^b s$ we get $g^{-1} r^a g = s r^{-b} r^a r^b s = r^{-a}$, so

$$[r^a, g] = r^{-2a} \text{ if } g \notin \langle r \rangle, \qquad [r^a, g] = e \text{ if } g \in \langle r \rangle .$$

*The lower series.* $\langle r^2 \rangle$ is normal, since $s r^2 s = r^{-2}$, and the quotient $D_\infty/\langle r^2 \rangle$ has the four elements given by $e, r, s, rs$, each of which squares into $\langle r^2 \rangle$ (as $s^2 = (rs)^2 = e$). A group in which every element squares to the identity is abelian ([[grp.foundations.exponent-two-abelian]]), so $\gamma_2 \le \langle r^2 \rangle$; and $\gamma_2$ contains $[r, s] = r^{-2}$, so $\gamma_2 = \langle r^2 \rangle$. If $\gamma_i = \langle r^{2^{i-1}} \rangle$, the displayed formula gives $\gamma_{i+1} = [\gamma_i, D_\infty] = \langle r^{2^i} \rangle$. So $\gamma_i(D_\infty) = \langle r^{2^{i-1}} \rangle \ne \lbrace e \rbrace$ for every $i \ge 2$, and $D_\infty$ is not nilpotent.

*No smallest $R$.* For each $i$, $D_\infty/\gamma_i$ is nilpotent, of class at most $i - 1$, as in (a). A smallest $R$ would lie in every $\gamma_i$. But the intersection of the $\langle r^{2^{i-1}} \rangle$ is trivial: $r^m$ lies in all of them only if $2^{i-1}$ divides $m$ for every $i$, so $m = 0$. Then $R = \lbrace e \rbrace$ and $D_\infty \cong D_\infty / R$ would be nilpotent, which it is not. $\blacksquare$

**Techniques.** [[tech.subdirect-embedding]], [[tech.define-the-smallest-such-object]], and [[tech.test-against-infinite-groups]] in (b).

**Where else.** The subgroup $R$ is the *nilpotent residual* of $G$; the same construction with "abelian" gives $G'$ ([[grp.solvable.derived-subgroup]]) and with "solvable" the solvable residual. The dual object, the largest normal nilpotent subgroup, is [[grp.nilpotent.fitting-subgroup]]. For $k \ge 1$ the quotients $D_\infty/\gamma_{k+1}$ are the dihedral groups $D_{2^k}$ of Exercise 13, and [[grp.zoo.infinite-dihedral]] has more on $D_\infty$.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.13 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 13.** (a) For which $n \ge 1$ is $D_n$ nilpotent, and what is its class?
(b) The dicyclic group $\mathrm{Dic}_n$, of order $4n$, is generated by an element $a$ of order $2n$ and an element $x$ with $x^2 = a^n$ and $x^{-1} a x = a^{-1}$. For which $n$ is it nilpotent, and of what class?
(c) For $m \ge 4$ the semidihedral group $SD_{2^m}$, of order $2^m$, is generated by $r$ of order $2^{m-1}$ and $s$ of order $2$ with $s r s = r^{2^{m-2} - 1}$. Find its class.
(d) What do these families have in common? State a rule that covers them, and prove it.

<details>
<summary>Solution</summary>

*Small cases first.* Computing the lower series for small $n$ gives the following, where "no" means not nilpotent.

| $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 12 | 16 |
|---|---|---|---|---|---|---|---|---|---|---|
| class of $D_n$ | 1 | 1 | no | 2 | no | no | no | 3 | no | 4 |
| class of $\mathrm{Dic}_n$ | 1 | 2 | no | 3 | no | no | no | 4 | no | 5 |

and $SD_{16}$, $SD_{32}$, $SD_{64}$ have classes $3$, $4$, $5$. The pattern: nilpotent exactly when $n$ is a power of $2$, with class $k$ for $D_{2^k}$ ($k \ge 1$), class $k + 1$ for $\mathrm{Dic}_{2^k}$, and class $m - 1$ for $SD_{2^m}$. In every case the class is the exponent of the order of the cyclic subgroup $\langle r \rangle$ or $\langle a \rangle$, apart from $D_1 \cong C_2$.

(d) *The rule.* Let $G$ have a cyclic subgroup $A = \langle a \rangle$ of index $2$, of finite order $\ell$, and let $g \notin A$ with $g^{-1} a g = a^u$. Then for every $i \ge 2$,

$$\gamma_i(G) = \langle a^{(u-1)^{i-1}} \rangle ,$$

so $G$ is nilpotent exactly when $\ell$ divides some power of $u - 1$, that is, when every prime dividing $\ell$ divides $u - 1$.

*Proof.* $A$ has index $2$, so it is normal, and $G = A \cup Ag$. Every element outside $A$ is $h = a^b g$, and $h^{-1} a^m h = g^{-1} a^{-b} a^m a^b g = g^{-1} a^m g = a^{um}$. So

$$[a^m, h] = a^{-m} \, h^{-1} a^m h = a^{(u-1)m} \text{ for } h \notin A, \qquad [a^m, h] = e \text{ for } h \in A .$$

Hence for a subgroup $\langle a^j \rangle$, $[\langle a^j \rangle, G]$ is generated by the $a^{(u-1)m}$ with $j \mid m$, and equals $\langle a^{(u-1)j} \rangle$. For $\gamma_2$: the subgroup $L = \langle a^{u-1} \rangle$ is normal in $G$, because it is the only subgroup of its order in the cyclic normal subgroup $A$, and modulo $L$ the generators $a$ and $g$ commute, since $[a, g] = a^{u-1} \in L$; a group generated by two commuting elements is abelian, so $\gamma_2 \le L$, and $\gamma_2 \ni [a, g] = a^{u-1}$. So $\gamma_2 = L$, and induction with the formula for $[\langle a^j \rangle, G]$ gives $\gamma_i = \langle a^{(u-1)^{i-1}} \rangle$. This is trivial exactly when $\ell$ divides $(u - 1)^{i-1}$.

*The families.* (a) In $D_n$, $a = r$, $u = -1$, $u - 1 = -2$. So $D_n$ is nilpotent exactly when $n$ is a power of $2$. For $n = 2^k$ with $k \ge 1$, $\gamma_{c+1} = \langle r^{2^c} \rangle$ is trivial exactly when $c \ge k$, so the class is $k$. ($D_1 \cong C_2$ has class $1$; the rule's $\gamma_2$ is trivial there too.)

(b) In $\mathrm{Dic}_n$, $a$ has order $2n$ and $u = -1$. So $\mathrm{Dic}_n$ is nilpotent exactly when $2n$ is a power of $2$, that is, $n = 2^k$, and then $\gamma_{c+1} = \langle a^{2^c} \rangle$ is trivial exactly when $c \ge k + 1$: the class is $k + 1$. For $n = 1, 2, 4$ these are $C_4$, $Q_8$ and $Q_{16}$, of classes $1$, $2$, $3$.

(c) In $SD_{2^m}$, $r$ has order $2^{m-1}$ and $u - 1 = 2^{m-2} - 2 = 2 (2^{m-3} - 1)$, where $2^{m-3} - 1$ is odd for $m \ge 4$. So $(u-1)^c$ is $2^c$ times an odd number, and $2^{m-1}$ divides it exactly when $c \ge m - 1$. The class is $m - 1$.

*What else a reader might find.* The rule also covers $C_\ell \times C_2$ ($u = 1$, class $1$), the modular group of order $16$ ($\ell = 8$, $u = 5$, class $2$), and $C_{12} \rtimes C_2$ with $\ell = 12$ and $u = 7$ (class $2$, since $12$ divides $6^2$). In the nilpotent members of the three families other than $D_1$, the class equals $\log_2 |A|$, and the order of the group is $2|A|$, so a group of order $2^{j}$ among them has class $j - 1$, as large as the class of a group of that order can be: these are $2$-groups of maximal class, [[grp.nilpotent.maximal-class]].

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** Part (a) is [[grp.nilpotent.dihedral-nilpotent]], proved in a later lesson. The three families are the subject of [[grp.pgroups.dihedral-quaternion-semidihedral]]. The case $u = -1$ with $A$ infinite cyclic is $D_\infty$ in Exercise 12.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** Let $H$ and $K$ be normal subgroups of a group $G$ with $H \cap K = \lbrace e \rbrace$. Show that the subgroup $HK$ is nilpotent if and only if $H$ and $K$ are, and express its class in terms of theirs.

<details>
<summary>Solution</summary>

*Elements of $H$ and $K$ commute.* Let $h \in H$ and $k \in K$. Then $[h, k] = h^{-1} (k^{-1} h k) \in H$, because $H$ is normal, and $[h, k] = (h^{-1} k^{-1} h) k \in K$, because $K$ is normal. So $[h, k] \in H \cap K = \lbrace e \rbrace$, and $hk = kh$.

*$HK$ is a copy of $H \times K$.* $HK$ is a subgroup because $H$ is normal ([[grp.cosets.product-is-subgroup]]). The map $H \times K \to HK$, $(h, k) \mapsto hk$, is surjective by definition, and it is a homomorphism because $(hk)(h'k') = (h h')(k k')$, moving $k$ past $h'$. Its kernel consists of the pairs with $hk = e$, so $h = k^{-1} \in H \cap K$ and $h = k = e$. So $HK \cong H \times K$; this is the internal direct product ([[grp.products.internal-direct-product]]).

*Nilpotency.* If $H$ and $K$ are nilpotent of classes $a$ and $b$, then $HK \cong H \times K$ is nilpotent of class $\max(a, b)$ by [[grp.nilpotent.closure-properties]], part 3. Conversely, if $HK$ is nilpotent, so are its subgroups $H$ and $K$, by part 1. $\blacksquare$

The hypothesis $H \cap K = \lbrace e \rbrace$ makes the proof short, but the conclusion that $HK$ is nilpotent holds for any two normal nilpotent subgroups; that is Fitting's theorem, [[grp.nilpotent.fitting-subgroup]]. Normality of both cannot be dropped: [[grp.nilpotent.false-generated-by-nilpotent-subgroups]].

**Techniques.** [[tech.trap-a-commutator-in-two-normal-subgroups]], [[tech.recognise-a-product-from-inside]].

**Where else.** The same recognition of a direct product gives [[grp.nilpotent.direct-product-of-sylows]], where the normal subgroups are Sylow subgroups for different primes, and it extends to any finite number of normal subgroups in [[grp.products.internal-product-of-many]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $G$ be a finite nilpotent group whose order is square-free, that is, a product of distinct primes. Show that $G$ is cyclic. Show that neither hypothesis, "nilpotent" or "square-free", can be dropped.

<details>
<summary>Solution</summary>

By strong induction on $n = |G|$. If $n = 1$ there is nothing to prove. Let $n > 1$. By [[grp.nilpotent.normal-meets-centre]], $Z(G) \ne \lbrace e \rbrace$, so $G/Z(G)$ has order less than $n$. It is nilpotent by [[grp.nilpotent.closure-properties]], and its order divides $n$, so it is square-free. By the induction hypothesis $G/Z(G)$ is cyclic, so $G$ is abelian ([[grp.cosets.quotient-by-centre-cyclic]]).

Now write $n = p_1 p_2 \cdots p_t$ with distinct primes $p_j$. By Cauchy's theorem ([[grp.actions.cauchy]]) there is an element $x_j$ of order $p_j$ for each $j$. The $x_j$ commute, since $G$ is abelian, and their orders are pairwise coprime. By [[grp.foundations.commuting-coprime-orders]], $x_1 x_2$ has order $p_1 p_2$; this is coprime to $p_3$, so $x_1 x_2 x_3$ has order $p_1 p_2 p_3$; continuing, $x_1 \cdots x_t$ has order $n$. So $G$ is cyclic. $\blacksquare$

*Packaging.* Strong induction on the order.

*Both hypotheses are needed.* $S_3$ has square-free order $6$ and is not cyclic: it is not nilpotent. $V_4$ is abelian, so nilpotent, and is not cyclic: $4$ is not square-free.

**Techniques.** [[tech.pass-to-quotient-by-centre]], [[tech.induct-on-the-order]], [[tech.rule-out-cyclic-central-quotient]].

**Where else.** Passing to $G/Z(G)$ and inducting is the first proof of [[grp.nilpotent.p-groups-nilpotent]]. With [[grp.nilpotent.direct-product-of-sylows]] the exercise becomes immediate: a finite nilpotent group of square-free order is a product of groups of prime order, which is cyclic by [[grp.products.crt]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.nilpotent-groups.16 form=prove marking=judged level=4 check=attacked -->
**Exercise 16.** Let $G$ be a finite group that is not nilpotent, in which every non-trivial normal subgroup meets $Z(G)$ in more than the identity. Show that $|G| \ge 24$.

<details>
<summary>Solution</summary>

*Step 1: the centre and the quotient.* $G$ is a non-trivial normal subgroup of itself, so $Z(G) \ne \lbrace e \rbrace$, and $|Z(G)| \ge 2$. Since $G$ is not nilpotent, neither is $G/Z(G)$, by [[grp.nilpotent.central-quotient-criterion]], part 2.

*Step 2: the possible quotients.* Suppose $|G| \le 23$. Then $|G/Z(G)| \le 11$. The non-nilpotent groups of order at most $11$ are $S_3$ and $D_5$ (Exercise 6). So either $G/Z(G) \cong S_3$ with $|Z(G)| \in \lbrace 2, 3 \rbrace$, or $G/Z(G) \cong D_5$ with $|Z(G)| = 2$. In each case we find a non-trivial normal subgroup that meets $Z(G)$ only in $e$, which contradicts the hypothesis.

*Step 3: $|Z(G)| = 2$.* Let $q = 3$ if $G/Z(G) \cong S_3$ and $q = 5$ if $G/Z(G) \cong D_5$, and let $K$ be the preimage in $G$ of the cyclic subgroup of order $q$ of $G/Z(G)$, which is normal of index $2$. Then $K$ is normal in $G$ and $|K| = 2q$. By Cauchy's theorem $K$ has a subgroup $P$ of order $q$. It is the only one: two different subgroups of order $q$ would meet only in $e$, and their product set would have $q^2 > 2q$ elements ([[grp.cosets.product-formula]]). So every automorphism of $K$, which maps $P$ to a subgroup of order $q$, maps $P$ to $P$. Conjugation by any $g \in G$ restricts to an automorphism of the normal subgroup $K$, so $P$ is normal in $G$. Its order $q$ is odd, so $P \cap Z(G)$, whose order divides both $q$ and $2$, is trivial.

*Step 4: $G/Z(G) \cong S_3$ and $|Z(G)| = 3$, so $|G| = 18$.* Let $K$ be the preimage of the subgroup of order $3$ of $G/Z(G)$. Then $K$ is normal, contains $Z(G)$, and has order $9$, so it is abelian ([[grp.pgroups.order-p-squared]]). By Cauchy's theorem $G$ has an element $t$ of order $2$, and $t \notin K$ because $|K|$ is odd. Let $\alpha(k) = t k t$ for $k \in K$; since $t = t^{-1}$ and $K$ is normal, $\alpha$ is an automorphism of $K$ with $\alpha^2 = \mathrm{id}$. Put

$$I = \lbrace k \in K : \alpha(k) = k^{-1} \rbrace .$$

- $I$ is a subgroup: $K$ is abelian, so $\alpha(kl) = \alpha(k)\alpha(l) = k^{-1} l^{-1} = (kl)^{-1}$ for $k, l \in I$, and $e \in I$, and $I$ is closed under inverses.
- $I \cap Z(G) = \lbrace e \rbrace$: an element $z$ of $Z(G)$ has $\alpha(z) = z$, so if also $\alpha(z) = z^{-1}$ then $z^2 = e$, and $z = e$ because $|Z(G)| = 3$ is odd.
- $I \ne \lbrace e \rbrace$: choose $k \in K$ outside $Z(G)$. The image of $t$ in $G/Z(G) \cong S_3$ lies outside the subgroup of order $3$, so it acts on that subgroup by inversion; hence $\alpha(k) Z(G) = k^{-1} Z(G)$. Put $m = k^{-1} \alpha(k)$. Then $\alpha(m) = \alpha(k)^{-1} k = m^{-1}$, using $\alpha^2 = \mathrm{id}$ and that $K$ is abelian, so $m \in I$. And $m Z(G) = k^{-2} Z(G)$, which is not the identity of $G/Z(G)$ because $k Z(G)$ has order $3$. So $m \ne e$.
- $I$ is normal in $G$: $G = K \cup Kt$ since $[G : K] = 2$. Elements of $K$ commute with $I$, because $K$ is abelian, and conjugation by $t$ maps $I$ into $I$: for $k \in I$, $\alpha(\alpha(k)) = k = (k^{-1})^{-1} = \alpha(k)^{-1}$, so $\alpha(k) \in I$.

So $I$ is a non-trivial normal subgroup of $G$ meeting $Z(G)$ only in $e$. This case occurs: in $C_3 \times S_3$ the centre is $C_3 \times \lbrace e \rbrace$, the quotient by it is $S_3$, and $I = \lbrace e \rbrace \times A_3$.

All cases contradict the hypothesis, so $|G| \ge 24$. Since $SL_2(\mathbb{F}_3)$ has order $24$ and is a witness ([[grp.nilpotent.false-normal-meets-centre-converse]]), $24$ is the least possible order. $\blacksquare$

*Packaging.* Contradiction, by cases on $G/Z(G)$.

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]] in Step 3.

**Where else.** Taking the only subgroup of a given order inside a normal subgroup is how normal subgroups are found in [[grp.sylow.order-pq]] and [[grp.classification.order-12]]. Splitting an abelian group of odd order under an automorphism of order $2$, into the elements it fixes and the elements it inverts, is a first case of automorphisms of coprime order acting on a group; compare [[grp.pgroups.coprime-automorphism-faithful-on-frattini-quotient]].

</details>

## Techniques in this lesson

**[[tech.restrict-and-project-a-series]]: intersect a series with a subgroup, or push it to a quotient.** Used here in Proof B of the closure theorem, for central series. Where else: the closure properties of solvable groups ([[grp.solvable.closure-properties]]); composition series of normal subgroups and quotients ([[grp.series.jordan-holder]]).

**[[tech.lift-from-a-quotient]]: solve the problem in $G/N$ and take preimages.** Used here in Proof A of the central-quotient criterion, where a central series of $G/N$ is pulled back. Where else: [[grp.nilpotent.p-groups-nilpotent]] (through the centre); [[grp.pgroups.subgroups-of-every-order]].

**[[tech.commute-down-a-normal-subgroup]]: commute $N$ with $G$ until it vanishes.** Used here in Proof A that normal subgroups meet the centre and in Exercise 10. Where else: [[grp.nilpotent.normaliser-condition]]; [[grp.nilpotent.subgroups-subnormal]].

**[[tech.choose-an-extremal-object]]: take the last non-trivial term, or the first term that meets $N$.** Used here in both proofs that normal subgroups meet the centre. Where else: [[grp.nilpotent.normaliser-condition]] (the largest $i$ with $Z_i \le H$); [[grp.foundations.order-of-element]].

**[[tech.drop-a-hypothesis]] and [[tech.ask-for-the-converse]].** The false statements drop normality from [[grp.nilpotent.normal-meets-centre]] ([[grp.nilpotent.false-every-subgroup-meets-centre]]), drop centrality from the criterion ([[grp.nilpotent.false-extension-closed]]), drop the bound on the classes of the factors from part 3 of the closure theorem ([[grp.nilpotent.eg-direct-sum-of-dihedral-2-groups]]), and test the converses of two theorems ([[grp.nilpotent.false-solvable-implies-nilpotent]], [[grp.nilpotent.false-normal-meets-centre-converse]]). Exercise 5(d) and the last parts of Exercises 8 and 15 drop "nilpotent" in the same way. Where else: [[grp.actions.false-monoid-orbit-stabiliser]]; [[grp.pgroups.false-normal-meets-centre-in-general]].

**[[tech.search-the-small-groups-first]]: try $S_3$, $D_4$, $Q_8$, $A_4$ before anything larger.** $S_3$ is the witness to four of the false statements, $D_4$ to the fifth, and $D_8$, the smallest group of class $3$ among the examples, to the sixth; the converse of the theorem on normal subgroups needs a group of order $24$, and Exercise 16 shows that the search cannot stop earlier. Where else: [[grp.pgroups.false-every-subgroup-meets-centre]]; [[grp.nilpotent.false-upper-equals-lower]].

**[[tech.test-against-infinite-groups]]: check the statement in an infinite group.** Used here in Exercise 4(b) and (c), on infinite products, and in Exercise 12(b), where $D_\infty$ shows that a finiteness hypothesis is needed. Where else: [[grp.nilpotent.false-infinite-p-groups-nilpotent]]; [[grp.foundations.q-no-maximal-subgroup]].

**[[tech.induct-along-a-series]]: one central factor at a time.** Used here in Exercise 3, inducting on $i$ through $Z_i/Z_{i-1}$. Where else: [[grp.nilpotent.p-groups-nilpotent]]; [[grp.solvable.closure-properties]].

**[[tech.induct-on-nilpotency-class]]: apply the statement to $G/\gamma_c(G)$ or $G/Z(G)$, of smaller class.** Used here in Exercise 8. Where else: [[grp.nilpotent.normaliser-condition]] (its third proof); [[grp.nilpotent.lower-factors-from-generators]].

**[[tech.pass-to-quotient-by-centre]]: the centre is non-trivial, so $G/Z(G)$ is smaller and still nilpotent.** Used here in Exercise 15, by induction on the order. Where else: [[grp.nilpotent.p-groups-nilpotent]]; [[grp.pgroups.subgroups-of-every-order]].

**[[tech.induct-on-the-order]].** Used here in Exercise 15, together with the previous move. Where else: [[grp.actions.cauchy]] in its inductive proof; [[grp.sylow.existence]].

**[[tech.rule-out-cyclic-central-quotient]]: a cyclic $G/Z(G)$ forces $G$ abelian.** Used here in Exercises 7(b), 8 and 15. Where else: [[grp.pgroups.centre-index-at-least-p-squared]]; [[grp.pgroups.order-p-cubed]].

**[[tech.subdirect-embedding]]: embed $G/(N \cap M)$ in $G/N \times G/M$.** Used here in Exercises 11 and 12. Where else: [[grp.nilpotent.fitting-subgroup]]; [[grp.products.crt]].

**[[tech.define-the-smallest-such-object]]: the smallest normal subgroup with nilpotent quotient.** Used here in Exercise 12, where the family is always closed under finite intersections (Exercise 11), and finiteness of $G$ makes finite intersections enough; $D_\infty$ shows that an infinite intersection can leave the family. Where else: [[grp.solvable.derived-subgroup]]; [[grp.cosets.normal-closure]].

**[[tech.tabulate-and-guess]].** Used here in Exercise 13, on the classes of dihedral, dicyclic and semidihedral groups. Where else: [[x.grp.actions.orbit-stabiliser.14]]; [[grp.nilpotent.dihedral-nilpotent]].

**[[tech.trap-a-commutator-in-two-normal-subgroups]] and [[tech.recognise-a-product-from-inside]].** Used here together in Exercise 14. Where else: [[grp.products.internal-direct-product]]; [[grp.nilpotent.direct-product-of-sylows]].

**[[tech.pass-through-a-characteristic-subgroup]]: the only subgroup of order $q$ in a normal subgroup is normal in $G$.** Used here in Exercise 16, Step 3. Where else: [[grp.sylow.order-pq]]; [[grp.classification.order-12]].

Exercises 1, 2, 5, 6 and 9 use none of these techniques. Each says so in its solution, with what it uses in their place.

## Connections

- **What the lesson uses.** The two central series and the theorem relating them, from [[lesson.grp.nilpotent.central-series]]; the facts that the $\gamma_i$ are carried by homomorphisms and computed factor by factor in products; the isomorphism theorems and the correspondence theorem; and, for the theorem on inner automorphisms, $\mathrm{Inn}(G) \cong G/Z(G)$ ([[grp.homs.inner-automorphisms]]).
- **What it specialises.** Every nilpotent group is solvable ([[grp.nilpotent.nilpotent-implies-solvable]]); the inclusion of classes is strict, by $S_3$.
- **What it generalises.** The theorem that normal subgroups meet the centre contains the statement for finite $p$-groups ([[grp.pgroups.normal-meets-centre]]), once finite $p$-groups are known to be nilpotent ([[grp.nilpotent.p-groups-nilpotent]], next lesson). The proof here uses a series and no counting.
- **What it is the same idea as.** The closure of nilpotency under subgroups and quotients is the closure of solvability ([[grp.solvable.closure-properties]]) with "central" for "abelian"; both are proved by carrying a series across.
- **What it contrasts with.** Solvability is closed under extensions and nilpotency is not; nilpotency passes up from $G/N$ only when $N$ lies in some $Z_i(G)$ (the criterion and Exercise 3). Solvability survives infinite products of bounded derived length, and nilpotency survives infinite products of bounded class; the example of the infinite direct sum separates the two.
- **What uses it.** The characterisations of finite nilpotent groups ([[grp.nilpotent.finite-characterisation]]), the normaliser condition ([[grp.nilpotent.normaliser-condition]]) and the Fitting subgroup ([[grp.nilpotent.fitting-subgroup]]) all start from the closure theorem and from the non-triviality of the centre.
- **What it is easily confused with.** A group with a non-trivial centre, or in which every non-trivial normal subgroup meets the centre in more than the identity, need not be nilpotent ($D_6$, $SL_2(\mathbb{F}_3)$). A group generated by nilpotent subgroups need not be nilpotent. The class is not the derived length. Each of these is a false statement above with a witness.
- No connection was looked for outside group theory.

## Check record

**Attack, round 1 (5 December 2026).** A second agent read the whole lesson, front matter to Check record, re-derived every proof and solution, and recomputed the concrete claims by brute force with its own scripts. It found no fault in the pair, the definition, the statements, ten of the twelve proofs, the examples other than the one on groups of order $8$ and $16$, the seven false statements, or Exercises 3, 4, 7, 8, 11, 14, 15 and 16. It raised eighteen objections: four errors, two gaps, two unclear points and ten nits. All eighteen were fixed; none is open, and no unit is disputed. Every unit is now marked `attacked`.

1. [[grp.nilpotent.closure-properties.proof-intersect-and-push-a-central-series]], comparison paragraph (error). It said that neither proof runs with the upper central series. That is false: Proof B runs on any central series, and the upper series is carried into the upper series of a subgroup or quotient, which is all a closure proof needs. *Fixed:* the paragraph now says this, proves $Z_i(G) \cap H \le Z_i(H)$, cites $Z_i(G)N/N \le Z_i(G/N)$, and gives the real reason Proof A uses the lower series (equalities for quotients and products).
2. [[x.grp.nilpotent.nilpotent-groups.06]], Where else (error). It called $\mathrm{Dic}_3$ a witness to [[grp.nilpotent.false-proper-subgroups-nilpotent]], whose hypothesis also covers proper quotients, and $\mathrm{Dic}_3/Z \cong S_3$ is not nilpotent. *Fixed:* it now says $\mathrm{Dic}_3$ is not a witness to that unit, and witnesses only the weaker statement about proper subgroups (a Schmidt group).
3. [[grp.nilpotent.closure-properties]], last paragraph, and the Techniques line on [[tech.drop-a-hypothesis]] (error). They said the number of factors in part 3 must be finite; what is needed is a bound on the classes, as Exercise 4(b) shows. *Fixed:* both now say that the bound on the classes is what is needed and what the infinite direct sum drops; the `assumes` reason for direct products was reworded to match.
4. Techniques line on [[tech.define-the-smallest-such-object]] (error). It said the family in Exercise 12 is closed under intersections only when it is finite; for $\mathbb{Z}$ the family is infinite and closed under all intersections. *Fixed:* it now says the family is always closed under finite intersections, that finiteness of $G$ makes those enough, and that $D_\infty$ shows an infinite intersection can leave the family.
5. [[grp.nilpotent.nilpotent-implies-solvable.proof-central-factors-are-abelian]] (gap). It proved the inclusion $G^{(i)} \le \gamma_{i+1}(G)$ only for nilpotent $G$, though the theorem states it for every group. *Fixed:* the proof now applies its first part to the nilpotent quotient $G/\gamma_{i+1}(G)$ and pulls the result back, using that a surjection carries the derived series onto the derived series; the comparison paragraph says how this differs from Proof B.
6. [[grp.nilpotent.eg-groups-of-order-8-and-16]] (gap). The centres of $D_4$, $D_8$, $SD_{16}$, $Q_{16}$, the upper series of $D_8$ and all the series of $SD_{16}$ and $Q_{16}$ were asserted without argument. *Fixed:* the example now computes the centre of $D_4$, the upper series of $D_8$ from $[y, r] = r^2$ for $y \notin \langle r \rangle$, and the series of $SD_{16}$ and $Q_{16}$ from the conjugation formula $g^{-1} a^m g = a^{um}$; the script asserts the new identities.
7. [[x.grp.nilpotent.nilpotent-groups.02]] (unclear). It was rule-marked, but (a) and (c) have many answers and (b) asked for a proof; Exercise 10 had a similar issue with equivalent fillers. *Fixed:* (b) now asks for two yes-or-no verdicts, with the reason in the solution; the solution says exactly what a marker accepts for (a) and (c), and the script checks the alternative answer named for (a) and the list of quotients accepted for (c). Exercise 10 now says which fillers are accepted, and its last part asks for the choice of $N$ instead of a proof. Exercise 6 now asks for the order of each centre instead of a reason.
8. The closure theorem and both its proofs (unclear). $G_1$ meant both a term of a central series and a factor of the product, and $c$ was reused in Proof A, part 3. *Fixed:* the factors are now $K_1, \dots, K_k$ in the theorem and both proofs, and Proof A, part 3 uses $m$.
9. [[x.grp.nilpotent.nilpotent-groups.09]] (nit). "The only central series of $A_3$" ignored repeated terms. *Fixed:* every central series of $A_3$ is described, with the step where it passes from $\lbrace e \rbrace$ to $A_3$.
10. [[x.grp.nilpotent.nilpotent-groups.02]], Where else (nit). The bound $n - 1$ on the class fails for $n = 1$. *Fixed:* "for $n \ge 2$" added.
11. [[x.grp.nilpotent.nilpotent-groups.05]], part (c) (nit). The trivial group is finite and has no minimal normal subgroup. *Fixed:* "guaranteed when $G$ is finite and non-trivial, but not in general".
12. [[x.grp.nilpotent.nilpotent-groups.13]], What else (nit). It used $n$ for $|A|$ where the rule uses $\ell$, and the claim "class $j - 1$" fails for $D_1$. *Fixed:* $\ell$ is used throughout, and the claim is restricted to the nilpotent members other than $D_1$; the "$n = \infty$" in Where else became "$A$ infinite cyclic".
13. [[x.grp.nilpotent.nilpotent-groups.12]], Where else (nit). $D_\infty/\gamma_1$ is trivial, not $D_1$. *Fixed:* "for $k \ge 1$" added.
14. Connections (nit). "Every normal subgroup meets the centre" fails for the trivial subgroup. *Fixed:* "every non-trivial normal subgroup meets the centre in more than the identity".
15. [[x.grp.nilpotent.nilpotent-groups.06]] and the comparison after [[grp.nilpotent.normal-meets-centre.proof-first-upper-term-meeting-n]] (nit). $\mathrm{Dic}_3$ was named before its presentation, and $[N, G, \dots, G]$ was not defined. *Fixed:* the presentation is given in the Answer line, and the subgroup is written $N_m = [\,[\dots[N, G], \dots], G]$.
16. Front matter, `assumes` (nit). Ids used as warrants in proofs and solutions were missing, and the reason for [[grp.nilpotent.series-terms-characteristic]] named too few uses. *Fixed:* the missing ids were added, each with the exercise or proof that uses it (and [[grp.cosets.lagrange]], cited now in Exercise 2(b)); the reason for the series theorem now lists all its uses, including that each $Z_i$ is characteristic.
17. Check record (nit). The paragraph on units marked `none` called them proofs, statements and solutions, though two were examples. *Fixed:* no unit is marked `none` any more, and the paragraph below lists the units without `script`, examples included.
18. [[x.grp.nilpotent.nilpotent-groups.01]], Where else (nit). It said $C_3 \times S_3$ returns in Exercise 16, which never named it. *Fixed:* Step 4 of Exercise 16 now names $C_3 \times S_3$ as an instance of its case, with $I = \lbrace e \rbrace \times A_3$.

**Attack, round 2 (5 December 2026).** Another agent read the whole lesson and the list of round-1 changes, and examined the fourteen units changed in round 1: [[grp.nilpotent.closure-properties]], its two proofs, [[grp.nilpotent.normal-meets-centre.proof-first-upper-term-meeting-n]], [[grp.nilpotent.nilpotent-implies-solvable.proof-central-factors-are-abelian]], [[grp.nilpotent.eg-groups-of-order-8-and-16]] and Exercises 2, 5, 6, 9, 10, 12, 13 and 16, together with the front matter, the Techniques and Connections sections and this record. It re-derived every proof and solution on that list, recomputed the concrete claims by brute force with its own script, and found all eighteen round-1 fixes correct. It raised four objections: one gap, one unclear point and two nits. All four were fixed; none is open, and no unit is disputed.

- R2.1. [[x.grp.nilpotent.nilpotent-groups.06]] (gap). The centres of $D_6$ and $\mathrm{Dic}_3$, which the Answer line gives as orders $2$ and $2$ and on which the non-nilpotency argument depends, were asserted without argument. *Fixed:* the solution now shows that a rotation $r^a$ (or $a^m$) commutes with $s$ (or $x$) exactly when $a$ (or $m$) is $0$ or $3$ modulo $6$, that no element outside the cyclic subgroup of order $6$ commutes with its generator, and that $r^3$ and $a^3$ commute with both generators; the argument for $D_5$ now gives the reason a reflection does not commute with $r$. The script asserts each of these steps.
- R2.2. [[x.grp.nilpotent.nilpotent-groups.06]], Where else (unclear). It called the statement with only the proper subgroups assumed nilpotent "weaker"; since its hypothesis is weaker, it is the stronger statement. *Fixed:* it now says that statement is a stronger claim than that of [[grp.nilpotent.false-proper-subgroups-nilpotent]], because its hypothesis is weaker. (The word "weaker" in item 2 of round 1 above records the wording of that fix.)
- R2.3. [[grp.nilpotent.closure-properties]], last paragraph, with [[x.grp.nilpotent.nilpotent-groups.04]] (nit). The statement cites Exercise 4(b) for products of any number of groups of class at most $c$, but Exercise 4(b) proved only class $2$, by a step special to $D_4$, and said "the same argument shows" the rest. *Fixed:* Exercise 4(b) now proves the general case by induction on $i$: every term of an element of $\gamma_i(P)$ lies in $\gamma_i$ of its factor, so $\gamma_{c+1}(P)$ is trivial. The example [[grp.nilpotent.eg-direct-sum-of-dihedral-2-groups]] now cites Exercise 4(b) for the general fact instead of "a case". The script checks the inclusion, with equality, for $D_4 \times D_8$.
- R2.4. Front matter, `assumes` (nit). The reason for [[grp.zoo.dn]] said the example of groups of order $16$ recognises $D_4$, which it does not; the reason for [[grp.pgroups.order-p-squared]] left out Exercise 2(b) and (c). *Fixed:* the first reason now names Exercise 7(a), and Exercise 6 for the data on $D_5$ and $D_6$; the second now includes Exercise 2(b) and (c).

**Script.** `checks/nilpotent_groups.py` builds every group it checks concretely: permutation groups, $SL_2(\mathbb{F}_3)$ as matrices over $\mathbb{Z}/3$, $Q_8$ with Hamilton's product, and dihedral, dicyclic, semidihedral, affine and product groups by explicit multiplication rules on tuples. It computes centres, both central series, derived series, classes and normal subgroups by brute force, and identifies groups by invariants (order, number of elements of order $2$, commutativity). It asserts:

- the pair: the centre, both series and the commutators displayed for $Q_8$ and $S_3$;
- [[grp.nilpotent.eg-groups-of-order-8-and-16]]: the centres, both series and classes of $D_4$, $Q_8$, $D_8$, $SD_{16}$ and $Q_{16}$; in $D_4$, which rotations commute with $s$ and that no reflection commutes with $r$; in $D_8$, $SD_{16}$ and $Q_{16}$, the identities $g^{-1} a^m g = a^{um}$ and $[a^m, g] = a^{(u-1)m}$ for every $g$ outside the cyclic subgroup of index $2$ and $[y, a] = a^{1-u}$; and the counts $9$, $5$, $1$ of elements of order $2$;
- [[grp.nilpotent.eg-s3-a4-s4-three-ways]]: centres, lower and derived series, the commutators displayed, and the numbers of subgroups of orders $2$, $3$ and $8$;
- [[grp.nilpotent.eg-product-of-classes]]: order $320$, class $2$, and $\gamma_2$;
- the witnesses to all seven false statements, each shown to satisfy the hypotheses and to fail the conclusion; for $SL_2(\mathbb{F}_3)$ the list of exactly four normal subgroups, that the one of order $8$ has a single element of order $2$ and consists of the elements of order dividing $4$, and that $G/Z(G)$ has trivial centre;
- the answers to Exercises 1, 2 (including the alternative $C_3 \times D_8$ for (a) and the four normal subgroups accepted for (c)), 4 ((a) in full, (b) for a product of three copies of $D_4$ and, for its induction, that the terms of the lower series of $D_4 \times D_8$ project onto those of the factors, (c) for the classes of the first five factors and the product of the first three, (d) for the groups of class $2$ in the lesson), 6 (the five groups and the orders of their centres, with each step of the argument for the centres of $D_5$, $D_6$ and $\mathrm{Dic}_3$), 7 (part (a), and that $\mathrm{Inn}(D_4)$ and $\mathrm{Inn}(Q_8)$ are abelian of order $4$) and 13 (for $D_n$ with $n \le 24$, $\mathrm{Dic}_n$ with $n \le 12$, $SD_{16}$, $SD_{32}$, $SD_{64}$, and the rule of part (d) on further groups with a cyclic subgroup of index $2$).

It also asserts instances that do not earn the mark `script`: the iterated commutators of [[grp.nilpotent.eg-direct-sum-of-dihedral-2-groups]] for $k \le 6$; Exercise 12(a) for $S_3$, $A_4$, $S_4$, $D_6$ and $SL_2(\mathbb{F}_3)$, and the lower series of $D_\infty$ through its finite quotients; Exercise 14 for two pairs of normal subgroups; Exercise 15 for several square-free orders; and, for Exercise 16, that each of fourteen non-nilpotent groups of order less than $24$ (all of them, if the classification of groups of those orders is taken as known) has a non-trivial normal subgroup meeting its centre only in $e$. The proof in Exercise 16 does not depend on that list, and the script does not check that the list is complete.

The units marked `attacked` without `script` are the definition, the statements and the proofs, the examples [[grp.nilpotent.eg-abelian-is-class-one]] and [[grp.nilpotent.eg-direct-sum-of-dihedral-2-groups]] (whose iterated commutators are asserted only as instances, for $k \le 6$), and the solutions of Exercises 3, 5, 8 to 12 and 14 to 16, whose content is an argument rather than a finite computation. They rest on reading: the writer's and one attacker's.
