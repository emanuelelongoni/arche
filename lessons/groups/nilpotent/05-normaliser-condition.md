---
id: lesson.grp.nilpotent.normaliser-condition
title: Normalisers grow, subgroups are subnormal, maximal subgroups are normal
cluster: grp.nilpotent
state: draft
assumes:
  - id: grp.nilpotent.nilpotent-group
    reason: Every theorem here is about a nilpotent group, and the proofs read its class off the upper or the lower central series.
  - id: grp.nilpotent.upper-central-series
    reason: Proof A of the normaliser condition, Proof A of subnormality and the order-lines exercise use the element criterion, that x lies in Z_{i+1} exactly when [x, g] lies in Z_i for every g, and that each Z_i is normal in G.
  - id: grp.nilpotent.lower-central-series
    reason: Proof B of the normaliser condition, Proof B of subnormality and Proof A of the theorem on supplements of G' use gamma_{i+1} = [gamma_i, G], that each gamma_i is normal, and that gamma_i is central modulo gamma_{i+1}.
  - id: grp.nilpotent.central-series
    reason: Z_c = G and gamma_{c+1} = 1 for a group of class c, which ends every chain built here; the comparison after Proof B of subnormality uses gamma_{c+1-k} <= Z_k to set the chain H gamma_{c+1-k} inside the chain H Z_k.
  - id: grp.nilpotent.central-quotient-criterion
    reason: Proof C of the normaliser condition inducts on the class through G/Z(G), which has class c - 1.
  - id: grp.nilpotent.central-modulo-n
    reason: The proof of the order bound for p-groups uses that a subgroup B/N of order p that is central in G/N satisfies [B, G] <= N.
  - id: grp.nilpotent.normal-meets-centre
    reason: The proof that a maximal abelian normal subgroup is self-centralising applies it to C_G(A)/A in G/A, and the proof of the order bound applies it to build a chain through A with factors of order p.
  - id: grp.nilpotent.closure-properties
    reason: Quotients of a nilpotent group are nilpotent; used for G/M in Proof B of the theorem on supplements of G' and for G/A in the theorem on abelian normal subgroups.
  - id: grp.nilpotent.p-groups-nilpotent
    reason: Part 3 of the theorem on abelian normal subgroups, Exercise 4 and Exercise 10 apply the theorems of this lesson to finite p-groups.
  - id: grp.nilpotent.dihedral-nilpotent
    reason: The pair and Exercise 14 use that D_{2^k} has class k; Exercise 2 uses that D_8 has class 3, and Exercise 7(a) uses that D_8' = gamma_2(D_8) = <r^2>.
  - id: grp.nilpotent.unitriangular-nilpotent
    reason: Exercises 7 and 16 use that the lower central series of the unitriangular group of degree 4 over F_2 is read off its superdiagonals.
  - id: grp.cosets.normaliser
    reason: The normaliser condition and every normaliser tower are stated with N_G(H); a subgroup is normal exactly when its normaliser is G.
  - id: grp.cosets.centraliser
    reason: The theorem on abelian normal subgroups is about C_G(A), a subgroup that is normal when A is.
  - id: grp.cosets.index-multiplicative
    reason: The proof of the theorem on powers multiplies the indices along a subnormal chain; Exercise 4 uses it to show that a subgroup of prime index is maximal.
  - id: grp.cosets.lagrange
    reason: The proof of the theorem on powers, and Step 1 of part 3 of the proof on maximal abelian normal subgroups, use that the order of an element of a finite group divides the order of the group.
  - id: grp.series.subnormal-subgroup
    reason: The theorem on subnormality is stated with subnormal chains and the defect.
  - id: grp.series.normal-closure-series
    reason: The defects claimed exactly (the false statement on towers, Exercises 2, 14 and 16) are read off the normal closure series, which reaches H after exactly d steps when H has defect d; Exercise 1 uses that a subgroup whose closure series stops above it is not subnormal.
  - id: grp.homs.correspondence
    reason: Proof C of the normaliser condition, both proofs on maximal subgroups and Proof B on supplements pass between subgroups of G containing a normal subgroup N and subgroups of G/N.
  - id: grp.homs.n-over-c
    reason: Part 2 of the theorem on abelian normal subgroups is the embedding of N_G(A)/C_G(A) in Aut(A) with N_G(A) = G.
  - id: grp.foundations.cyclic-classification
    reason: The proofs that a maximal subgroup has prime index, and Exercise 13, show that a non-trivial group with no proper non-trivial subgroup is cyclic, and rule out the infinite cyclic group.
  - id: grp.solvable.derived-subgroup
    reason: A subgroup M containing G' is normal and G/M is abelian exactly when G' <= M; used for maximal subgroups and for the theorem on supplements.
  - id: grp.actions.fixed-point-congruence
    reason: The solution of Exercise 4(b) counts the cosets fixed by a p-subgroup.
  - id: grp.actions.cauchy
    reason: The solution of Exercise 17 finds an element of prime order in a finite quotient.
  - id: grp.actions.n-factorial
    reason: The solution of Exercise 17 uses that the core of a subgroup of index n has finite index.
  - id: grp.sylow.frattini-argument
    reason: The solution of Exercise 15 uses G = M N_G(P) for a normal subgroup M and a Sylow subgroup P of M.
  - id: grp.nilpotent.false-infinite-p-groups-nilpotent
    reason: The false statement on infinite groups uses its model of the locally dihedral 2-group and its proof that this group is not nilpotent.
  - id: grp.solvable.commutator
    reason: Every proof writes x^g = x[x, g] and uses [x, y]^{-1} = [y, x] and [A, B] = [B, A].
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: The Heisenberg example shows that U/Z(U) is not cyclic, because U is not abelian.
  - id: grp.pgroups.order-p-squared-classification
    reason: The Heisenberg example identifies U/Z(U), of order p^2 and not cyclic, with C_p x C_p.
  - id: grp.zoo.q-and-q-mod-z
    reason: The false statement on infinite groups and Exercise 11 use that the proper subgroups of the Prüfer 2-group are its finite cyclic subgroups A_k.
  - id: grp.zoo.heisenberg-p
    reason: The Heisenberg example works in the group of upper unitriangular 3 x 3 matrices over F_p and uses that it has order p^3.
  - id: grp.nilpotent.eg-order-p-cubed
    reason: The Heisenberg example uses that this group is not abelian and that its centre has order p.
  - id: grp.sylow.conjugacy
    reason: The non-example of self-normalising Sylow subgroups counts the conjugates of the Sylow 3-subgroup of A_4 as the four Sylow 3-subgroups, so its normaliser has index 4; Exercise 15 works with a Sylow subgroup of a normal subgroup.
techniques: [tech.choose-an-extremal-object, tech.pass-to-quotient-by-centre, tech.lift-from-a-quotient, tech.multiply-by-a-normal-subgroup, tech.climb-by-normalisers, tech.supplement-a-maximal-subgroup, tech.induct-along-a-series, tech.abelianise, tech.take-a-self-centralising-normal-subgroup, tech.count-by-successive-choices, tech.count-fixed-points-mod-p, tech.act-on-cosets, tech.frattini-argument, tech.search-the-small-groups-first, tech.test-against-infinite-groups, tech.tabulate-and-guess]
connections:
  - from: grp.nilpotent.normaliser-condition
    rel: generalises
    to: grp.pgroups.normalisers-grow
    reason: Finite p-groups are nilpotent, so the theorem for p-groups is the case of a nilpotent group of prime power order.
  - from: grp.nilpotent.subgroups-subnormal
    rel: generalises
    to: grp.nilpotent.normaliser-condition
    reason: If H is proper and H = H_0, H_1, ..., H_d = G is a subnormal chain without repetition, then H is normal in H_1, which is strictly larger than H, so H_1 <= N_G(H).
  - from: grp.nilpotent.maximal-subgroups-normal
    rel: uses
    to: grp.nilpotent.normaliser-condition
    reason: Proof A applies the normaliser condition to a maximal subgroup M, whose normaliser is then G.
  - from: grp.nilpotent.maximal-subgroups-normal
    rel: uses
    to: grp.nilpotent.no-proper-supplement-of-derived
    reason: Proof B shows that M G' is not G, so G' <= M by maximality.
  - from: grp.nilpotent.powers-land-in-subgroups-of-finite-index
    rel: uses
    to: grp.nilpotent.subgroups-subnormal
    reason: The proof raises an element to the index of each step of a subnormal chain from H to G, which exists by the theorem on subnormality.
  - from: grp.nilpotent.abelian-normal-self-centralising
    rel: generalises
    to: grp.pgroups.maximal-normal-abelian-self-centralising
    reason: The proof for p-groups uses only that a non-trivial normal subgroup of a quotient meets its centre, which holds in every nilpotent group.
  - from: grp.nilpotent.abelian-normal-self-centralising
    rel: same-idea-as
    to: grp.nilpotent.fitting-self-centralising
    reason: Both show that a normal subgroup maximal of its kind contains its own centraliser, by finding in the centraliser an element that would enlarge it.
  - from: grp.nilpotent.false-normaliser-condition-in-solvable
    rel: contrasts-with
    to: grp.nilpotent.normaliser-condition
    reason: S_3 is solvable and the subgroup generated by a transposition is its own normaliser, so the normaliser condition needs nilpotency and not only solvability.
  - from: grp.nilpotent.wielandt-derived-in-frattini
    rel: uses
    to: grp.nilpotent.maximal-subgroups-normal
    reason: The direction from nilpotent to G' <= Phi(G) is the statement that every maximal subgroup contains G'.
checks:
  scripts: [checks/normaliser_condition.py]
  attack: {date: 2026-12-05, objections: 22, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 14 changed units and those with an error or gap"}
---

# Normalisers grow, subgroups are subnormal, maximal subgroups are normal

Throughout, $G$ is a group with identity $e$, finite or not unless a statement says otherwise. The conventions are those of the cluster: $[x, y] = x^{-1} y^{-1} x y$ and $x^g = g^{-1} x g$, so that $x^g = x[x, g]$; $\gamma_1 = G$ and $\gamma_{i+1} = [\gamma_i, G]$; $Z_0 = 1$ and $Z_{i+1}/Z_i = Z(G/Z_i)$. A group is nilpotent of class $c$ when $Z_c = G$ with $c$ least, equivalently $\gamma_{c+1} = 1$ with $c$ least ([[grp.nilpotent.nilpotent-group]]). $D_n = \langle r, s \rangle$ is the dihedral group of order $2n$, with $r^n = s^2 = e$ and $s r s = r^{-1}$, so $s r^j = r^{-j} s$. Permutations compose right to left. We write $N(H)$ for $N_G(H)$ when the group $G$ is clear. $H \mathrel{\trianglelefteq\trianglelefteq} G$ says that $H$ is subnormal in $G$ ([[grp.series.subnormal-subgroup]]).

Two computations recur. In $D_n$, for every integer $j$,

$$s^{r^j} = r^{-j} s r^{j} = r^{-2j} s, \qquad s^{r^j s} = s r^{-j} \cdot s \cdot r^{j} s = r^{2j} s . \qquad (\ast)$$

And for a subgroup $H$ and an element $g$: if $g^{-1} H g \subseteq H$ and $g H g^{-1} \subseteq H$, then $g^{-1} H g = H$, because applying the second inclusion after conjugating by $g$ gives $H \subseteq g^{-1} H g$. So to show that every element of a *subgroup* $K$ normalises $H$, it is enough to show $k^{-1} H k \subseteq H$ for every $k \in K$, since $k^{-1}$ lies in $K$ too.

## Two cases first

<!-- unit: kind=pair id=grp.nilpotent.pair-d8-and-s3-normalisers check=attacked,script -->
**Climbing out of a subgroup by normalisers.**

*Case 1: a reflection in $D_8$, the sixteen symmetries of a regular octagon.* Let $H = \langle s \rangle = \lbrace e, s \rbrace$. An element $g$ normalises $H$ exactly when $s^g = s$. By $(\ast)$, $s^{r^j} = r^{-2j} s$ and $s^{r^j s} = r^{2j} s$, and these equal $s$ exactly when $r^{2j} = e$, that is when $j \in \lbrace 0, 4 \rbrace$ modulo $8$. So

$$N_1 = N_{D_8}(H) = \lbrace e, r^4, s, r^4 s \rbrace = \langle s, r^4 \rangle, \quad \text{of order } 4 .$$

Now normalise $N_1$. The element $r^4$ commutes with $s$ and with $r$, so it is central and every conjugate of it is $r^4$. So $g$ normalises $N_1$ exactly when $s^g \in N_1$; and $s^g$ is a reflection, so this asks for $s^g \in \lbrace s, r^4 s \rbrace$. By $(\ast)$ that means $r^{\pm 2j} \in \lbrace e, r^4 \rbrace$, that is $j$ even. So

$$N_2 = N_{D_8}(N_1) = \lbrace r^{2i}, r^{2i} s : 0 \le i < 4 \rbrace = \langle s, r^2 \rangle, \quad \text{of order } 8 .$$

$N_2$ has index $2$, so it is normal and $N_3 = N_{D_8}(N_2) = D_8$. The tower of normalisers has orders $2, 4, 8, 16$: it climbs one step at a time and reaches the whole group.

*Case 2: a transposition in $S_3$.* Let $H = \langle (1\,2) \rangle$. For $g \in S_3$, $g (1\,2) g^{-1} = (g(1)\ g(2))$, so $g$ normalises $H$ exactly when $g$ maps the set with elements $1, 2$ to itself, that is $g \in \lbrace e, (1\,2) \rbrace$. So $N_{S_3}(H) = H$: the tower is stuck at its first step and never reaches $S_3$.

**Prompt.** In Case 1, compare $N_1$ and $N_2$ with the centre $Z(D_8)$ and with the second term $Z_2(D_8)$ of the upper central series. What does the element added at each step have to do with the subgroup it is added to? Why can nothing of the kind happen in Case 2?

<details>
<summary>What the two cases share</summary>

The centre of $D_8$ is $\langle r^4 \rangle$: a rotation $r^j$ commutes with $s$ exactly when $r^{2j} = e$, and no reflection commutes with $r$. The next term is $Z_2(D_8) = \langle r^2 \rangle$, and $Z_3(D_8) = D_8$, since $D_8$ has class $3$ ([[grp.nilpotent.dihedral-nilpotent]]). So

$$N_1 = H Z_1, \qquad N_2 = H Z_2, \qquad N_3 = H Z_3 = D_8 .$$

At each step the new element commutes with the current subgroup *up to something already inside it*. The element $r^4$ commutes with everything. The element $r^2$ does not commute with $s$, but $[s, r^2] = s r^{-2} s r^2 = r^4$, which lies in $N_1$; so conjugating $N_1$ by $r^2$ only moves its elements by factors that are already in $N_1$. The upper central series supplies, at every stage, elements that are central modulo what has been reached so far.

$S_3$ has trivial centre, so its upper central series stays at $1$ and supplies nothing. $S_3$ is not nilpotent, and its subgroup $\langle (1\,2) \rangle$ is its own normaliser. The theorems below say that in a nilpotent group the climb of Case 1 always happens and always reaches the top in at most $c$ steps, $c$ being the class.

</details>

## Statements

<!-- unit: kind=theorem id=grp.nilpotent.normaliser-condition check=attacked -->
**Theorem (the normaliser condition).** Let $G$ be nilpotent and let $H$ be a proper subgroup of $G$. Then $H$ is a proper subgroup of $N_G(H)$.

A group in which every proper subgroup is properly contained in its normaliser is said to *satisfy the normaliser condition*. So the theorem says that nilpotent groups satisfy it. $G$ may be infinite. Nilpotency cannot be weakened to solvability ([[grp.nilpotent.false-normaliser-condition-in-solvable]]), and the converse is false for infinite groups ([[grp.nilpotent.false-normaliser-condition-implies-nilpotent]]); for finite groups the converse is true ([[grp.nilpotent.finite-characterisation]]).

<!-- unit: kind=theorem id=grp.nilpotent.subgroups-subnormal check=attacked -->
**Theorem (every subgroup is subnormal).** Let $G$ be nilpotent of class $c$ and let $H \le G$.

1. For $0 \le i < c$ the subgroup $H Z_i$ is normal in $H Z_{i+1}$. So
$$H = H Z_0 \trianglelefteq H Z_1 \trianglelefteq \cdots \trianglelefteq H Z_c = G ,$$
and $H$ is subnormal in $G$ with defect at most $c$.
2. Put $N^0(H) = H$ and $N^{k+1}(H) = N_G(N^k(H))$. Then $H Z_k \le N^k(H)$ for every $k \ge 0$. In particular $N^c(H) = G$: the tower of normalisers of $H$ reaches $G$ in at most $c$ steps.

$H Z_i$ is a subgroup because $Z_i$ is normal in $G$. The bound $c$ on the defect is attained for every $c \ge 1$ (Exercise 14), and the defect of $H$ can be strictly smaller than the number of steps its tower of normalisers takes (Exercise 16).

<!-- unit: kind=theorem id=grp.nilpotent.maximal-subgroups-normal check=attacked -->
**Theorem (maximal subgroups).** Let $G$ be nilpotent and let $M$ be a maximal subgroup of $G$: $M \ne G$, and no subgroup lies strictly between $M$ and $G$. Then $M$ is normal in $G$, the index $[G : M]$ is a prime, and $G' \le M$.

$G$ may be infinite, but then it need not have any maximal subgroup at all: the additive group $\mathbb{Q}$ and the Prüfer $2$-group are abelian, hence nilpotent, and have none ([[grp.nilpotent.false-frattini-supplement-infinite]]). The theorem is about the maximal subgroups that exist. Without nilpotency all three conclusions fail: [[grp.nilpotent.eg-s4-maximal-subgroup-of-index-four]].

<!-- unit: kind=theorem id=grp.nilpotent.no-proper-supplement-of-derived check=attacked -->
**Theorem (no proper subgroup supplements $G'$).** Let $G$ be nilpotent and let $H \le G$ with $H G' = G$. Then $H = G$.

$H G'$ is a subgroup because $G' = \gamma_2$ is normal. $G$ may be infinite. Without nilpotency the statement fails: [[grp.nilpotent.false-supplement-of-derived-without-nilpotent]].

<!-- unit: kind=theorem id=grp.nilpotent.generators-modulo-derived check=attacked -->
**Corollary (generating modulo $G'$).** Let $G$ be nilpotent and let $X$ be a subset of $G$. Then $X$ generates $G$ if and only if the cosets $x G'$ with $x \in X$ generate $G/G'$. Consequently, if $G/G'$ can be generated by $d$ elements, so can $G$; and if $G/G'$ is cyclic, $G$ is cyclic.

<!-- unit: kind=theorem id=grp.nilpotent.abelian-normal-self-centralising check=attacked -->
**Theorem (maximal abelian normal subgroups).** Let $G$ be nilpotent and let $A$ be maximal among the abelian normal subgroups of $G$: $A$ is abelian and normal, and no abelian normal subgroup of $G$ contains $A$ strictly.

1. $C_G(A) = A$.
2. The map sending $g \in G$ to the automorphism $y \mapsto g y g^{-1}$ of $A$ is a homomorphism $G \to \mathrm{Aut}(A)$ with kernel $C_G(A) = A$, so $G/A$ is isomorphic to a subgroup of $\mathrm{Aut}(A)$.
3. If $G$ is finite of order $p^n$ and $|A| = p^a$, then $n \le a(a+1)/2$.

Such an $A$ exists in every finite group, since $1$ is abelian and normal and there are finitely many subgroups. In an infinite group one exists by Zorn's lemma: the union of a chain of abelian normal subgroups is abelian and normal. Part 3 uses only part 1 and a chain of normal subgroups through $A$ with factors of order $p$; the proof says exactly what is used. Without nilpotency part 1 fails: [[grp.nilpotent.false-maximal-abelian-normal-self-centralising-in-any-group]]. Maximality among *all* abelian subgroups is a different condition: such a subgroup is its own centraliser, but it need not be normal ([[grp.nilpotent.false-maximal-abelian-subgroup-normal]]).

<!-- unit: kind=theorem id=grp.nilpotent.powers-land-in-subgroups-of-finite-index check=attacked -->
**Theorem (powers land in subgroups of finite index).** Let $H$ be a subnormal subgroup of a group $G$ with finite index $[G : H] = n$. Then $x^n \in H$ for every $x \in G$. In particular this holds for every subgroup of finite index $n$ in a nilpotent group.

Subnormality cannot be dropped: [[grp.nilpotent.false-powers-without-subnormality]].

## Proofs

<!-- unit: kind=proof id=grp.nilpotent.normaliser-condition.proof-first-upper-term-outside-h of=grp.nilpotent.normaliser-condition check=attacked -->
**Proof A of the normaliser condition: the first term of the upper series outside $H$.**

*Idea.* Climb the upper central series until it leaves $H$. The first term outside $H$ is central modulo the term before, which lies in $H$, so conjugating $H$ by it only multiplies elements of $H$ by elements of $H$.

Let $c$ be the class of $G$. Since $Z_0 = 1 \le H$ and $Z_c = G \not\le H$ (because $H \ne G$), there is a largest $i$ with $0 \le i < c$ and $Z_i \le H$; then $Z_{i+1} \not\le H$.

Let $z \in Z_{i+1}$ and $h \in H$. By the element criterion of [[grp.nilpotent.upper-central-series]], $[h, z] = [z, h]^{-1}$ lies in $Z_i$, hence in $H$. So

$$h^z = z^{-1} h z = h [h, z] \in H .$$

Thus $z^{-1} H z \subseteq H$ for every $z \in Z_{i+1}$. Since $Z_{i+1}$ is a subgroup, the same holds for $z^{-1}$, and so $z^{-1} H z = H$ (see the remark before the pair). Hence $Z_{i+1} \le N_G(H)$. As $H \le N_G(H)$ and $Z_{i+1} \not\le H$, the normaliser contains an element outside $H$, and $H < N_G(H)$. $\blacksquare$

*Uses.* [[grp.nilpotent.upper-central-series]], [[grp.nilpotent.nilpotent-group]] (for $Z_c = G$), [[grp.cosets.normaliser]].
*Packaging.* Direct, by an extremal choice: the largest $i$ with $Z_i \le H$.

<!-- unit: kind=proof id=grp.nilpotent.normaliser-condition.proof-last-lower-term-outside-h of=grp.nilpotent.normaliser-condition check=attacked -->
**Proof B of the normaliser condition: the last term of the lower series outside $H$.**

*Idea.* Walk down the lower central series until it enters $H$. The last term outside $H$ commutes with everything modulo the next term, which lies in $H$.

Let $c$ be the class, so $\gamma_{c+1} = 1 \le H$ and $\gamma_1 = G \not\le H$. Let $i$ be the least index with $\gamma_i \le H$; then $2 \le i \le c + 1$ and $\gamma_{i-1} \not\le H$.

Let $g \in \gamma_{i-1}$ and $h \in H$. Then $[h, g] \in [G, \gamma_{i-1}] = [\gamma_{i-1}, G] = \gamma_i \le H$ by [[grp.nilpotent.lower-central-series]], so $h^g = h[h, g] \in H$. As in Proof A, $\gamma_{i-1}$ is a subgroup, so $g^{-1} H g = H$ for every $g \in \gamma_{i-1}$, and $\gamma_{i-1} \le N_G(H)$ with $\gamma_{i-1} \not\le H$. $\blacksquare$

*Uses.* [[grp.nilpotent.lower-central-series]], [[grp.nilpotent.nilpotent-group]] (for $\gamma_{c+1} = 1$), [[grp.cosets.normaliser]].
*Packaging.* Direct, by an extremal choice: the least $i$ with $\gamma_i \le H$.

<!-- unit: kind=proof id=grp.nilpotent.normaliser-condition.proof-induct-through-the-centre of=grp.nilpotent.normaliser-condition check=attacked -->
**Proof C of the normaliser condition: induction on the class through the centre.**

*Idea.* If the centre is not inside $H$, it enlarges $H$ at once. If it is, nothing is lost by passing to $G/Z(G)$, whose class is one less.

Induct on the class $c$ of $G$. If $c = 0$ then $G$ is trivial and has no proper subgroup, so there is nothing to prove. Let $c \ge 1$, let $Z = Z(G)$, and let $H < G$.

*Case $Z \not\le H$.* Every element of $Z$ commutes with every element of $H$, so $z^{-1} H z = H$ for $z \in Z$, and $Z \le N_G(H)$. Since $Z \not\le H$, we get $H < N_G(H)$.

*Case $Z \le H$.* The quotient $\bar G = G/Z$ is nilpotent of class $c - 1$ by [[grp.nilpotent.central-quotient-criterion]]. By [[grp.homs.correspondence]], $H/Z$ is a proper subgroup of $\bar G$, since $H \ne G$. By the induction hypothesis there is $gZ \in N_{\bar G}(H/Z)$ with $gZ \notin H/Z$. The first condition says $(g^{-1} H g) Z / Z = H/Z$, so $(g^{-1} H g) Z = H Z = H$ by the correspondence. Now $Z = g^{-1} Z g \le g^{-1} H g$, because $Z$ is normal and lies in $H$; so $(g^{-1} H g) Z = g^{-1} H g$, and therefore $g^{-1} H g = H$, that is $g \in N_G(H)$. The second condition says $g \notin H$. So $H < N_G(H)$. $\blacksquare$

*Uses.* [[grp.nilpotent.central-quotient-criterion]], [[grp.homs.correspondence]], [[grp.cosets.normaliser]].
*Packaging.* Induction on the class, with two cases.

**Comparing the three proofs.** They are one idea in three packagings, and by the standard of this library they count as one. The idea: take any central series $1 = G_0 \le G_1 \le \cdots \le G_n = G$, so that $[G_{k+1}, G] \le G_k$ for each $k$, and the largest $k$ with $G_k \le H$; then $G_{k+1}$ normalises $H$ and is not inside it. Proof A uses the upper series and Proof B the lower series. Proof C is Proof A unrolled into an induction: its first case looks at $Z_1$, and its second case passes to $G/Z_1$, whose centre is $Z_2/Z_1$, and so on up. What A and B show beyond the theorem is that the normaliser of $H$ contains a *normal subgroup of $G$* that is not inside $H$ ($Z_{i+1}$, or $\gamma_{i-1}$); that is what Exercise 5 and the theorem on subnormality build on. Proof C hides the series but shows the shape of many later arguments, in which a statement about a nilpotent group is reduced to $G/Z(G)$.

For finite $p$-groups there is a proof with a genuinely different idea, which uses no series and no centre: a proper subgroup $H$ acts on its left cosets, the number of fixed cosets is divisible by $p$, and every fixed coset lies in $N_G(H)$ ([[grp.pgroups.normalisers-grow.proof-fixed-cosets]]; Exercise 4(b) carries it out). It gives more, the congruence $[N_G(H) : H] \equiv [G : H] \equiv 0 \pmod p$, and it works for a $p$-subgroup $H$ of any finite group whose index is divisible by $p$; but it needs finiteness and a single prime. The writer knows no proof for infinite nilpotent groups that avoids central series.

<!-- unit: kind=proof id=grp.nilpotent.subgroups-subnormal.proof-multiply-by-the-upper-series of=grp.nilpotent.subgroups-subnormal check=attacked -->
**Proof A of subnormality: multiply $H$ by the upper series.**

*Idea.* $Z_{i+1}$ is central modulo $Z_i$, so conjugating $H Z_i$ by an element of $Z_{i+1}$ only multiplies its elements by elements of $Z_i$.

*Part 1.* Fix $i$ with $0 \le i < c$. The sets $H Z_i$ and $H Z_{i+1}$ are subgroups, because $Z_i$ and $Z_{i+1}$ are normal in $G$ ([[grp.nilpotent.upper-central-series]]). Let $z \in Z_{i+1}$, $h \in H$ and $y \in Z_i$. Then

$$(h y)^z = h^z y^z = h [h, z] \cdot z^{-1} y z .$$

Here $[h, z] = [z, h]^{-1} \in Z_i$ by the element criterion, and $z^{-1} y z \in Z_i$ because $Z_i$ is normal. So $(hy)^z \in H Z_i$. Hence $z^{-1} (H Z_i) z \subseteq H Z_i$ for every $z$ in the subgroup $Z_{i+1}$, and so every element of $Z_{i+1}$ normalises $H Z_i$. Every element $h_0$ of $H$ normalises $H Z_i$ too, since $h_0^{-1} H Z_i h_0 = (h_0^{-1} H h_0)(h_0^{-1} Z_i h_0) = H Z_i$. The normaliser of $H Z_i$ is a subgroup containing $H$ and $Z_{i+1}$, so it contains $H Z_{i+1}$, and $H Z_i \trianglelefteq H Z_{i+1}$. Since $Z_0 = 1$ and $Z_c = G$, the chain runs from $H$ to $G$ in $c$ steps, so $H$ is subnormal with defect at most $c$.

*Part 2.* Induct on $k$. For $k = 0$, $H Z_0 = H = N^0(H)$. Suppose $H Z_k \le N^k(H)$; write $N = N^k(H)$. Then $H \le N \le N_G(N) = N^{k+1}(H)$. For $z \in Z_{k+1}$ and $x \in N$, $x^z = x[x, z]$ with $[x, z] \in Z_k \le N$; so $z^{-1} N z \subseteq N$, and as before every element of $Z_{k+1}$ normalises $N$. So $Z_{k+1} \le N^{k+1}(H)$, and $H Z_{k+1} \le N^{k+1}(H)$. For $k = c$ this gives $G = H Z_c \le N^c(H)$. $\blacksquare$

*Uses.* [[grp.nilpotent.upper-central-series]], [[grp.nilpotent.nilpotent-group]], [[grp.series.subnormal-subgroup]].
*Packaging.* Direct for part 1; induction on $k$ for part 2.

<!-- unit: kind=proof id=grp.nilpotent.subgroups-subnormal.proof-multiply-by-the-lower-series of=grp.nilpotent.subgroups-subnormal check=attacked -->
**Proof B of part 1: multiply $H$ by the lower series.**

*Idea.* The same computation with the lower series, read from the top: $\gamma_i$ is central modulo $\gamma_{i+1}$.

For $1 \le i \le c$, $H \gamma_{i+1}$ and $H \gamma_i$ are subgroups because each $\gamma_j$ is normal in $G$. Let $g \in \gamma_i$, $h \in H$ and $y \in \gamma_{i+1}$. Then $(hy)^g = h[h, g] \cdot g^{-1} y g$, with $[h, g] \in [\gamma_i, G] = \gamma_{i+1}$ and $g^{-1} y g \in \gamma_{i+1}$ ([[grp.nilpotent.lower-central-series]]). So every element of $\gamma_i$ normalises $H \gamma_{i+1}$, every element of $H$ does too, and $H \gamma_{i+1} \trianglelefteq H \gamma_i$. Since $\gamma_{c+1} = 1$ and $\gamma_1 = G$,

$$H = H \gamma_{c+1} \trianglelefteq H \gamma_c \trianglelefteq \cdots \trianglelefteq H \gamma_1 = G ,$$

a chain of $c$ steps. $\blacksquare$

*Uses.* [[grp.nilpotent.lower-central-series]], [[grp.nilpotent.nilpotent-group]], [[grp.series.subnormal-subgroup]].
*Packaging.* Direct.

**Comparing the two proofs.** Again one idea: for any central series $(G_k)$ of length $n$, the products $H G_k$ form a subnormal chain from $H$ to $G$ of $n$ steps. The two chains can differ. Since $\gamma_{c+1-k} \le Z_k$ ([[grp.nilpotent.central-series]]), the chain of Proof B lies term by term inside the chain of Proof A: $H \gamma_{c+1-k} \le H Z_k$. Part 2, the tower of normalisers, is the extra information of Proof A, and it can also be had from the lower series: the same induction shows $H \gamma_{c+1-k} \le N^k(H)$. Part 2 also gives a second subnormal chain from $H$ to $G$ of at most $c$ steps, the tower itself, since each $N^k(H)$ is normal in $N^{k+1}(H)$ by definition; that proves the subnormality claim of part 1, though not the particular chain $H Z_i$. For a finite group the normaliser condition alone also gives subnormality, without the bound $c$: the tower increases strictly until it reaches $G$, and a finite group has no infinite strictly increasing chain of subgroups. That is how [[tech.climb-by-normalisers]] is used for finite $p$-groups.

<!-- unit: kind=proof id=grp.nilpotent.maximal-subgroups-normal.proof-normaliser-of-a-maximal-subgroup of=grp.nilpotent.maximal-subgroups-normal check=attacked -->
**Proof A on maximal subgroups: the normaliser of $M$.**

*Idea.* The normaliser of $M$ is strictly larger than $M$, so by maximality it is $G$. The quotient $G/M$ then has no subgroups but the two trivial ones, which forces prime order.

By [[grp.nilpotent.normaliser-condition]], $M < N_G(M)$. Since $M$ is maximal, $N_G(M) = G$, so $M \trianglelefteq G$.

Let $Q = G/M$. By [[grp.homs.correspondence]] the subgroups of $Q$ correspond to the subgroups of $G$ containing $M$, which are $M$ and $G$ alone; so $Q \ne 1$ and the only subgroups of $Q$ are $1$ and $Q$. Take $x \in Q$ with $x \ne e$. Then $\langle x \rangle \ne 1$, so $\langle x \rangle = Q$ and $Q$ is cyclic. $Q$ is not infinite cyclic: if it were, $\langle x^2 \rangle$ would be a subgroup other than $1$ (as $x^2 \ne e$) and other than $Q$ (if $x \in \langle x^2 \rangle$ then $x = x^{2k}$ for some integer $k$, so $x^{2k-1} = e$ with $2k - 1 \ne 0$, which is impossible for an element of infinite order), by [[grp.foundations.cyclic-classification]]. So $Q$ is cyclic of some finite order $m > 1$. If $m$ had a divisor $d$ with $1 < d < m$, then $\langle x^d \rangle$ would have order $m/d$, strictly between $1$ and $m$. So $m$ is a prime $p$, and $[G : M] = |Q| = p$.

Finally $Q$ is cyclic, hence abelian, so $G' \le M$ by [[grp.solvable.derived-subgroup]]. $\blacksquare$

*Uses.* [[grp.nilpotent.normaliser-condition]], [[grp.homs.correspondence]], [[grp.foundations.cyclic-classification]], [[grp.solvable.derived-subgroup]].
*Packaging.* Direct. No finiteness is used: the argument on $Q$ works for any group with exactly two subgroups.

<!-- unit: kind=proof id=grp.nilpotent.maximal-subgroups-normal.proof-supplement-the-derived-subgroup of=grp.nilpotent.maximal-subgroups-normal check=attacked -->
**Proof B on maximal subgroups: $M$ must contain $G'$.**

*Idea.* $M G'$ is a subgroup containing $M$; it cannot be $G$, by the theorem on supplements, so it is $M$. A subgroup containing $G'$ is normal.

$M G'$ is a subgroup, because $G'$ is normal, and it contains $M$. If $M G' = G$ then $M = G$ by [[grp.nilpotent.no-proper-supplement-of-derived]], which is false. So by maximality $M G' = M$, that is $G' \le M$. Then $M/G'$ is a subgroup of the abelian group $G/G'$, hence normal in it, and so $M$ is normal in $G$ by [[grp.homs.correspondence]]; and $G/M$ is abelian. The argument of Proof A on $Q = G/M$ then gives that $[G : M]$ is prime. $\blacksquare$

*Uses.* [[grp.nilpotent.no-proper-supplement-of-derived]], [[grp.homs.correspondence]], [[grp.solvable.derived-subgroup]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof A reaches normality through the normaliser condition and gets $G' \le M$ last; Proof B gets $G' \le M$ first, from the theorem on supplements, and normality follows. They are different ideas: Proof A works for any group with the normaliser condition (so also for the infinite group of [[grp.nilpotent.false-normaliser-condition-implies-nilpotent]]), while Proof B works in any group in which no proper subgroup supplements $G'$. Proof B shows more directly why maximal subgroups of nilpotent groups are so special: they are exactly the preimages of the maximal subgroups of the abelian group $G/G'$. The step from "normal" to "prime index" is the same in both, and it is the one place where the structure of cyclic groups enters.

<!-- unit: kind=proof id=grp.nilpotent.no-proper-supplement-of-derived.proof-lower-series-inside-h-gamma of=grp.nilpotent.no-proper-supplement-of-derived check=attacked -->
**Proof A on supplements: push the factorisation down the lower series.**

*Idea.* If $G = H\gamma_i$, then every commutator of $G$ is, modulo $\gamma_{i+1}$, a commutator of elements of $H$; so $G = H \gamma_{i+1}$. Walk down until $\gamma_{c+1} = 1$.

We show $G = H \gamma_i$ for every $i \ge 2$, by induction on $i$. For $i = 2$ this is the hypothesis, as $\gamma_2 = G'$. Suppose $G = H \gamma_i$ for some $i \ge 2$. Each $\gamma_j$ is normal, so $H \gamma_{i+1}$ is a subgroup. Let $a, b \in H$ and $u, v \in \gamma_i$. In $\bar G = G/\gamma_{i+1}$ the images of $u$ and $v$ are central, because $\gamma_i/\gamma_{i+1} \le Z(G/\gamma_{i+1})$ ([[grp.nilpotent.lower-central-series]]). So the images satisfy $[\bar a \bar u, \bar b \bar v] = [\bar a, \bar b]$: the commutator is a product of $\bar a^{-1}, \bar b^{-1}, \bar a, \bar b$ and of central factors $\bar u^{\pm 1}, \bar v^{\pm 1}$, and moving the central factors together they cancel. Hence

$$[a u, b v] \in [a, b]\, \gamma_{i+1} \subseteq H \gamma_{i+1} .$$

Every element of $G$ has the form $a u$ with $a \in H$, $u \in \gamma_i$, by the induction hypothesis. So every commutator of two elements of $G$ lies in the subgroup $H \gamma_{i+1}$, and therefore $G' \le H \gamma_{i+1}$. Then $G = H G' \le H \cdot H \gamma_{i+1} = H \gamma_{i+1}$. This completes the induction.

If $c$ is the class, then for $i = c + 1 \ge 2$ (taking $c \ge 1$; a group of class $0$ is trivial and has nothing to prove) we get $G = H \gamma_{c+1} = H$. $\blacksquare$

*Uses.* [[grp.nilpotent.lower-central-series]], [[grp.nilpotent.nilpotent-group]].
*Packaging.* Induction on $i$ along the lower central series.

<!-- unit: kind=proof id=grp.nilpotent.no-proper-supplement-of-derived.proof-subnormal-chain-to-a-normal-subgroup of=grp.nilpotent.no-proper-supplement-of-derived check=attacked -->
**Proof B on supplements: a proper subgroup lies in a proper normal subgroup with abelian quotient above it.**

*Idea.* Climb a subnormal chain from $H$ until the last step before $G$. That step is a proper normal subgroup $M$ containing $H$; the non-trivial nilpotent group $G/M$ is not equal to its own derived subgroup, so $M G'$ is still proper.

Suppose $H \ne G$. By [[grp.nilpotent.subgroups-subnormal]] there is a chain $H = H_0 \trianglelefteq H_1 \trianglelefteq \cdots \trianglelefteq H_d = G$; delete repeated terms, so that $d \ge 1$ and $M = H_{d-1}$ is a proper subgroup of $G$ that is normal in $G$ and contains $H$. The quotient $Q = G/M$ is non-trivial and nilpotent ([[grp.nilpotent.closure-properties]]). A non-trivial nilpotent group $Q$ satisfies $Q' \ne Q$: otherwise $\gamma_2(Q) = Q$ and then $\gamma_i(Q) = Q$ for all $i$, so the lower series never reaches $1$. Now $Q' = G' M / M$, because the commutators of $Q$ are the images of the commutators of $G$. So $G' M \ne G$, by [[grp.homs.correspondence]]. Since $H G' \le M G'$, we get $H G' \ne G$. This proves the contrapositive. $\blacksquare$

*Uses.* [[grp.nilpotent.subgroups-subnormal]], [[grp.nilpotent.closure-properties]], [[grp.nilpotent.lower-central-series]], [[grp.homs.correspondence]].
*Packaging.* Contrapositive.

**Comparing the two proofs.** Proof A is a direct computation with the lower series and never mentions subnormality or quotients. Proof B uses subnormality and reduces to a single fact about the quotient $G/M$. They are different ideas. Proof A generalises to a sharper statement: if $G = H \gamma_i$ for one $i \ge 2$ then $G = H \gamma_j$ for every $j \ge i$, in any group, nilpotent or not. Proof B generalises in another direction: in a group in which every subgroup is subnormal, and every non-trivial quotient has a proper derived subgroup, no proper subgroup supplements $G'$. For a finitely generated nilpotent group there is a third route: a proper subgroup lies in a maximal subgroup (by Zorn's lemma, using finite generation), and maximal subgroups contain $G'$. That route fails for groups without maximal subgroups, which is why neither proof above uses it (Exercise 11 shows the failure in the Prüfer group).

<!-- unit: kind=proof id=grp.nilpotent.generators-modulo-derived.proof-apply-to-the-generated-subgroup of=grp.nilpotent.generators-modulo-derived check=attacked -->
**Proof of the corollary.**

*Idea.* Apply the theorem on supplements to the subgroup $\langle X \rangle$.

If $X$ generates $G$, the images of $X$ generate the image $G/G'$. Conversely, suppose the cosets $x G'$ with $x \in X$ generate $G/G'$, and let $H = \langle X \rangle$. The image of $H$ in $G/G'$ is $H G'/G'$, a subgroup containing every $x G'$, so it is all of $G/G'$, and $H G' = G$ by [[grp.homs.correspondence]]. By [[grp.nilpotent.no-proper-supplement-of-derived]], $H = G$.

If $G/G'$ is generated by $d$ cosets $x_1 G', \dots, x_d G'$, then $x_1, \dots, x_d$ generate $G$. The case $d = 1$ is the last claim. $\blacksquare$

*Uses.* [[grp.nilpotent.no-proper-supplement-of-derived]], [[grp.homs.correspondence]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.nilpotent.abelian-normal-self-centralising.proof-central-element-of-the-quotient of=grp.nilpotent.abelian-normal-self-centralising check=attacked -->
**Proof of the theorem on maximal abelian normal subgroups.**

*Idea.* For part 1: if the centraliser $C$ of $A$ were larger than $A$, the normal subgroup $C/A$ of the nilpotent group $G/A$ would contain a central element $xA$, and $A$ with $x$ adjoined would be a larger abelian normal subgroup. For part 3: count where conjugation can send a set of generators of $A$ chosen along a chain.

*Part 1.* Let $C = C_G(A)$. Since $A$ is abelian, $A \le C$. $C$ is normal in $G$: for $g \in G$, $g^{-1} C g$ is the centraliser of $g^{-1} A g = A$. Suppose $C \ne A$. Then $C/A$ is a non-trivial normal subgroup of $G/A$, which is nilpotent ([[grp.nilpotent.closure-properties]]). By [[grp.nilpotent.normal-meets-centre]] there is $x \in C$ with $xA \ne A$ and $xA \in Z(G/A)$. Let $B = A \langle x \rangle$, a subgroup because $x$ normalises $A$ (it even centralises it).

- $B$ is abelian: $A$ is abelian, $x$ commutes with every element of $A$ because $x \in C$, and powers of $x$ commute with each other.
- $B$ is normal in $G$: for $g \in G$, $g^{-1} A g = A$; and $x^g A = xA$ because $xA$ is central in $G/A$, so $x^g \in xA \subseteq B$. Hence $g^{-1} B g \le B$ for every $g$, and $B \trianglelefteq G$.
- $A < B$, because $x \notin A$.

This contradicts the maximality of $A$. So $C = A$.

*Part 2.* $A$ is normal, so $g y g^{-1} \in A$ for $y \in A$, and $y \mapsto g y g^{-1}$ is an automorphism of $A$ (its inverse is $y \mapsto g^{-1} y g$). The map $g \mapsto (y \mapsto g y g^{-1})$ is a homomorphism, since $g (h y h^{-1}) g^{-1} = (gh) y (gh)^{-1}$. (With the convention $y^g = g^{-1} y g$, the map $g \mapsto (y \mapsto y^g)$ reverses products, since $(y^g)^h = y^{gh}$; that is why the homomorphism uses $g y g^{-1}$.) Its kernel is the set of $g$ that commute with every element of $A$, which is $C_G(A)$, and $C_G(A) = A$ by part 1. This is the embedding of $N_G(A)/C_G(A) = G/A$ in $\mathrm{Aut}(A)$ of [[grp.homs.n-over-c]], with $N_G(A) = G$.

*Part 3.* Let $|G| = p^n$ and $|A| = p^a$.

*Step 1: a chain through $A$.* We build normal subgroups $1 = A_0 < A_1 < \cdots < A_a = A$ of $G$ with $|A_j| = p^j$ and $[A_j, G] \le A_{j-1}$. Suppose $A_j$ is built, $j < a$. Then $A/A_j$ is a non-trivial normal subgroup of the $p$-group $G/A_j$, which is nilpotent ([[grp.nilpotent.p-groups-nilpotent]]), so it contains an element $yA_j \ne A_j$ of $Z(G/A_j)$ ([[grp.nilpotent.normal-meets-centre]]). Its order is $p^m$ for some $m \ge 1$, by Lagrange's theorem, and $y^{p^{m-1}} A_j$ is a central element of order $p$ lying in $A/A_j$. Let $A_{j+1}/A_j$ be the subgroup it generates. It has order $p$, it is central in $G/A_j$, hence normal, so $A_{j+1}$ is normal in $G$ ([[grp.homs.correspondence]]); and $[A_{j+1}, G] \le A_j$ by [[grp.nilpotent.central-modulo-n]]. After $a$ steps the order reaches $p^a$, so $A_a = A$.

*Step 2: generators along the chain.* Choose $x_j \in A_j \setminus A_{j-1}$ for $1 \le j \le a$. Then $A_j = \langle x_1, \dots, x_j \rangle$, by induction on $j$: $A_{j-1} \langle x_j \rangle$ is a subgroup of $A_j$ (as $A$ is abelian) that is strictly larger than $A_{j-1}$, and $[A_j : A_{j-1}] = p$ is prime, so it is $A_j$. In particular $x_1, \dots, x_a$ generate $A$.

*Step 3: count.* For $g \in G$ and each $j$, $x_j^g = x_j [x_j, g] \in x_j A_{j-1}$, a set of $p^{j-1}$ elements. Send the right coset $A g$ to the tuple $(x_1^g, \dots, x_a^g)$. This is well defined, because $A$ is abelian and so $x_j^{wg} = x_j^g$ for $w \in A$. It is injective: if $x_j^g = x_j^{g'}$ for every $j$, then conjugation by $g$ and by $g'$ agree on a set of generators of $A$, hence on $A$, so $u = g' g^{-1}$ satisfies $u^{-1} y u = y$ for all $y \in A$; then $u \in C_G(A) = A$ by part 1, and $A g' = A g$. The tuples lie in a set of $p^{0} p^{1} \cdots p^{a-1} = p^{a(a-1)/2}$ elements, and there are $p^{n-a}$ right cosets of $A$. So $n - a \le a(a-1)/2$, that is $n \le a(a+1)/2$. $\blacksquare$

*What part 3 used.* Exactly three things: $C_G(A) = A$ (part 1); a chain of normal subgroups of $G$ from $1$ to $A$ with factors of order $p$, each of which $G$ centralises (it induces the identity on each factor), which exists in any finite $p$-group for any normal subgroup; and the count of the possible images of the chosen generators. In terms of part 2: let $S$ be the set of automorphisms $\alpha$ of $A$ that map each $A_j$ to itself and induce the identity on each factor $A_j/A_{j-1}$, that is, $\alpha(y) \in y A_{j-1}$ for every $y \in A_j$ and every $j$. An element $\alpha$ of $S$ is determined by $(\alpha(x_1), \dots, \alpha(x_a))$, because $x_1, \dots, x_a$ generate $A$, and $\alpha(x_j) \in x_j A_{j-1}$; so $S$ has at most $p^{a(a-1)/2}$ elements. For every $g \in G$ the automorphism $y \mapsto g y g^{-1}$ lies in $S$: each $A_j$ is normal in $G$, and for $y \in A_j$, $g y g^{-1} = y [y, g^{-1}] \in y A_{j-1}$ because $[A_j, G] \le A_{j-1}$. So the embedding of part 2, which is the conjugation map and is injective because $C_G(A) = A$, sends $G/A$ into $S$, and $p^{n-a} = |G/A| \le |S|$. Step 3 is this argument written out: the coset $A g$ is recorded by the automorphism $y \mapsto g^{-1} y g = y^g$ (the image of $g^{-1}$), evaluated at $x_1, \dots, x_a$. Both conditions on $S$ are needed. The automorphisms that only map each $A_j$ to itself can be more numerous than $p^{a(a-1)/2}$: for $A = C_3 \times C_3$ and a subgroup $A_1$ of order $3$, the automorphisms mapping $A_1$ to itself form a group of order $2 \cdot 2 \cdot 3 = 12 > 3$ (in a basis whose first vector spans $A_1$, they are the invertible upper triangular $2 \times 2$ matrices over $\mathbb{F}_3$).

*Uses.* [[grp.nilpotent.normal-meets-centre]], [[grp.nilpotent.closure-properties]], [[grp.nilpotent.p-groups-nilpotent]], [[grp.nilpotent.central-modulo-n]], [[grp.homs.n-over-c]], [[grp.homs.correspondence]], [[grp.cosets.centraliser]], [[grp.cosets.lagrange]].
*Packaging.* Part 1 by contradiction with the maximality of $A$; part 3 by a count.

No proof of part 1 by a different idea is known to the writer. For finite $p$-groups the same proof is [[grp.pgroups.maximal-normal-abelian-self-centralising.proof-enlarge-by-a-central-element-of-the-quotient]].

<!-- unit: kind=proof id=grp.nilpotent.powers-land-in-subgroups-of-finite-index.proof-climb-the-subnormal-chain of=grp.nilpotent.powers-land-in-subgroups-of-finite-index check=attacked -->
**Proof of the theorem on powers: climb down the subnormal chain.**

*Idea.* At each normal step, raising to the index of the step moves an element down one step. The indices multiply to $n$.

Let $H = H_0 \trianglelefteq H_1 \trianglelefteq \cdots \trianglelefteq H_d = G$. Each index $n_i = [H_{i+1} : H_i]$ is finite and $n_0 n_1 \cdots n_{d-1} = n$, by [[grp.cosets.index-multiplicative]] applied along the chain. For $y \in H_{i+1}$, the coset $y H_i$ is an element of the group $H_{i+1}/H_i$ of order $n_i$, so its order divides $n_i$ by [[grp.cosets.lagrange]], and $y^{n_i} \in H_i$.

Let $x \in G = H_d$. Put $y_d = x$ and $y_i = y_{i+1}^{n_i}$ for $i = d-1, \dots, 0$. By the last paragraph and induction downwards, $y_i \in H_i$ for every $i$. And $y_0 = x^{n_{d-1} \cdots n_1 n_0} = x^n$. So $x^n \in H_0 = H$. For a nilpotent $G$, every subgroup is subnormal by [[grp.nilpotent.subgroups-subnormal]]. $\blacksquare$

*Uses.* [[grp.nilpotent.subgroups-subnormal]], [[grp.cosets.index-multiplicative]], [[grp.cosets.lagrange]].
*Packaging.* Induction down the chain.

There is only one idea here that the writer knows: everything goes through the subnormal chain. For finite nilpotent groups the decomposition into Sylow subgroups ([[grp.nilpotent.direct-product-of-sylows]]) gives another view, but the $p$-group case still has to be done, and it is done by the same chain.

## Examples and false neighbours

<!-- unit: kind=example id=grp.nilpotent.eg-normaliser-towers-in-d4 check=attacked,script -->
**Example (every tower in $D_4$).** $D_4$, of order $8$, has ten subgroups. Six are normal: $1$, the centre $\langle r^2 \rangle$, the three subgroups of order $4$ (which have index $2$), and $D_4$. Each of them has defect at most $1$ and a tower of at most one step. The other four are the subgroups $\langle r^j s \rangle$ of order $2$ generated by reflections. By $(\ast)$, with $r$ of order $4$, $s^{r} = r^{-2} s = r^2 s$, so $\langle s \rangle$ is not normal, and its normaliser is the set of $g$ with $s^g = s$, namely $\langle s, r^2 \rangle$; likewise for $\langle r^2 s \rangle$. The normaliser of $\langle r s \rangle$ and of $\langle r^3 s \rangle$ is $\langle r s, r^2 \rangle$. Each of these has index $2$, so every reflection subgroup has the tower $2, 4, 8$ and defect exactly $2$ (it is not normal, and the chain has two steps). $D_4$ has class $2$, so the bound of [[grp.nilpotent.subgroups-subnormal]] is attained. In each case the first normaliser is exactly $\langle r^j s \rangle Z(D_4)$; part 2 of that theorem guarantees only that it contains this product.

<!-- unit: kind=example id=grp.nilpotent.eg-maximal-subgroups-of-order-eight check=attacked,script -->
**Example (maximal subgroups of the non-cyclic groups of order 8).** In each of $Q_8$, $D_4$ and $C_4 \times C_2$ there are exactly three maximal subgroups, all of order $4$, index $2$, normal, and containing $G'$:

- $Q_8$: $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$, with $Q_8' = \lbrace \pm 1 \rbrace$.
- $D_4$: $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$, with $D_4' = \langle r^2 \rangle$.
- $C_4 \times C_2 = \langle a \rangle \times \langle b \rangle$: $\langle a \rangle$, $\langle ab \rangle$, $\langle a^2, b \rangle$, with $G' = 1$.

In all three the maximal subgroups are the preimages of the maximal subgroups of $G/G'$, as Proof B on maximal subgroups predicts. For $Q_8$ and $D_4$, $G/G'$ has order $4$ and is not cyclic, so it is $C_2 \times C_2$ with three subgroups of order $2$; for $C_4 \times C_2$, $G' = 1$ and the maximal subgroups are its three subgroups of index $2$. (The other two groups of order $8$ are $C_8$, with the single maximal subgroup $\langle a^2 \rangle$, and $C_2^3$, with seven.)

<!-- unit: kind=example id=grp.nilpotent.eg-maximal-abelian-normal-in-d4-and-q8 check=attacked,script -->
**Example (maximal abelian normal subgroups of $D_4$ and $Q_8$).** The abelian normal subgroups of $D_4$ are $1$, $\langle r^2 \rangle$ and the three subgroups of order $4$; $D_4$ itself is not abelian. So there are three maximal ones, $\langle r \rangle$, $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$, each equal to its own centraliser. In $Q_8$ the three maximal ones are $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$, each self-centralising. Here $n = 3$ and $a = 2$, and the bound $n \le a(a+1)/2 = 3$ holds with equality. So a group may have several maximal abelian normal subgroups, none of which is preferred.

<!-- unit: kind=example id=grp.nilpotent.eg-maximal-abelian-normal-in-heisenberg check=attacked -->
**Example (the Heisenberg group of order $p^3$).** Let $U = U_3(\mathbb{F}_p)$, the upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_p$ ([[grp.zoo.heisenberg-p]]). It has order $p^3$, it is not abelian, and its centre $Z$ has order $p$ ([[grp.nilpotent.eg-order-p-cubed]]). The quotient $U/Z$ has order $p^2$ and is not cyclic, since otherwise $U$ would be abelian ([[grp.cosets.quotient-by-centre-cyclic]]); so $U/Z \cong C_p \times C_p$ ([[grp.pgroups.order-p-squared-classification]]). A subgroup $A$ of order $p^2$ has index $p$, so it is normal (it is maximal, and maximal subgroups of nilpotent groups are normal), and its intersection with $Z$ is not $1$, by [[grp.nilpotent.normal-meets-centre]], so $A \ge Z$. So the subgroups of order $p^2$ correspond to the subgroups of order $p$ of $U/Z \cong C_p \times C_p$, of which there are $p + 1$. Each is abelian, having order $p^2$. An abelian normal subgroup of order $p$ is central (a normal subgroup of order $p$ in a nilpotent group, [[grp.nilpotent.normal-meets-centre]]), so it is $Z$, which lies in each of the others. So $U$ has exactly $p + 1$ maximal abelian normal subgroups, all of order $p^2$, each its own centraliser (its centraliser contains it and is not $U$, since $A$ is not central). For $p = 2$, $U \cong D_4$ and this is the previous example. The script confirms the count for $p = 2, 3, 5$; the argument is for every prime.

<!-- unit: kind=example id=grp.nilpotent.eg-self-normalising-sylow-subgroups check=attacked,script -->
**Non-example (self-normalising Sylow subgroups).** In $S_3$ the Sylow $2$-subgroup $\langle (1\,2) \rangle$ is its own normaliser (the pair). In $A_4$ the Sylow $3$-subgroup $P = \langle (1\,2\,3) \rangle$ is its own normaliser: there are four Sylow $3$-subgroups, so $[A_4 : N_{A_4}(P)] = 4$ and $|N_{A_4}(P)| = 3$. Neither group is nilpotent. In $A_4$ the Sylow $2$-subgroup $V_4$ is normal, so the failure is at the prime $3$ alone. The lesson [[lesson.grp.nilpotent.finite-characterisation]] shows that a finite group is nilpotent exactly when every Sylow subgroup is normal, that is, when every Sylow subgroup has the whole group as its normaliser.

<!-- unit: kind=example id=grp.nilpotent.eg-s4-maximal-subgroup-of-index-four check=attacked,script -->
**Non-example (a maximal subgroup of index 4).** In $S_4$ the stabiliser of the point $4$ is a copy of $S_3$, of order $6$ and index $4$. Call it $T$.

- *The only subgroup of order $12$ is $A_4$.* A subgroup $K$ of order $12$ has index $2$, so it is normal and $S_4/K$ has order $2$; hence $g^2 \in K$ for every $g \in S_4$. Each $3$-cycle $t$ is the square of $t^{-1}$, so $K$ contains all eight $3$-cycles. The subgroup they generate has at least $9$ elements (the eight and $e$), lies in $A_4$ (a $3$-cycle is even) and has order dividing $12$ (Lagrange's theorem), so it is $A_4$. Hence the $3$-cycles generate $A_4$, and $A_4 \le K$ with $|K| = |A_4|$, so $K = A_4$.
- *$T$ is maximal.* A subgroup strictly containing $T$ has order $12$ or $24$, and the only subgroup of order $12$ is $A_4$, which does not contain the transposition $(1\,2)$.
- *$T$ is not normal.* Conjugation by $(3\,4)$ sends the stabiliser of $4$ to the stabiliser of $3$, which is a different subgroup: it contains $(1\,4)$, and $T$ does not.
- *$T$ is its own normaliser.* $N_{S_4}(T)$ lies between $T$ and $S_4$ and is not $S_4$, because $T$ is not normal; so it is $T$, by maximality.
- *Its index $4$ is not prime.*
- *$T$ does not contain $S_4'$.* Indeed $S_4' = A_4$: every commutator is an even permutation, so $S_4' \le A_4$; and $S_4'$ is normal and contains $[(1\,2), (1\,3)] = (1\,2\,3)$, hence every conjugate of it, that is all eight $3$-cycles, which generate $A_4$ (first point). $A_4$ has order $12 > 6$.

$S_4$ is not nilpotent. So all three conclusions of [[grp.nilpotent.maximal-subgroups-normal]] fail once nilpotency is dropped. (In $S_3$ the maximal subgroup $\langle (1\,2) \rangle$ has prime index $3$ and is still not normal: prime index alone does not give normality.)

<!-- unit: kind=false-statement id=grp.nilpotent.false-subgroups-of-nilpotent-normal check=attacked,script -->
**False: "every subgroup of a nilpotent group is normal."**

*Why it is tempting.* Every subgroup of an abelian group is normal, nilpotent groups are close to abelian, and the theorem says every subgroup is subnormal, which sounds like normal.

*Witness.* $D_4$ is nilpotent of class $2$, and $\langle s \rangle$ is not normal: $s^r = r^2 s \notin \langle s \rangle$.

*Where the argument fails.* Subnormal means normal in a subgroup that is normal in a subgroup … that is normal in $G$. Normality is not transitive: $\langle s \rangle \trianglelefteq \langle s, r^2 \rangle \trianglelefteq D_4$, but $\langle s \rangle$ is not normal in $D_4$. The groups in which every subgroup is normal are rare ([[grp.nilpotent.dedekind-groups]]).

<!-- unit: kind=false-statement id=grp.nilpotent.false-normaliser-condition-in-solvable check=attacked,script -->
**False: "in a finite solvable group every proper subgroup is properly contained in its normaliser."**

*Why it is tempting.* Solvable groups are built from abelian pieces, just as nilpotent groups are, and many first examples of solvable groups are nilpotent.

*Witness.* $S_3$ is solvable ($S_3 \trianglerighteq A_3 \trianglerighteq 1$ with abelian factors) and $\langle (1\,2) \rangle$ is its own normaliser (the pair).

*Where the argument fails.* Every proof above uses a central series. $S_3$ has trivial centre, so its upper series stops at $1$, and its lower series stops at $A_3$; the abelian factors of a solvable series need not be central, and that is what Proof A needs.

<!-- unit: kind=false-statement id=grp.nilpotent.false-defect-at-most-two check=attacked,script -->
**False: "in a nilpotent group, the normaliser of the normaliser of any subgroup is the whole group."**

*Why it is tempting.* In every group of order $8$ it is true, and the standard example of a non-normal subgroup, a reflection in $D_4$, reaches $D_4$ in two steps.

*Witness.* $H = \langle s \rangle$ in $D_8$, of order $16$: by the pair, $N(H) = \langle s, r^4 \rangle$ and $N(N(H)) = \langle s, r^2 \rangle \ne D_8$. Its normal closure series is $D_8 > \langle s, r^2 \rangle > \langle s, r^4 \rangle > \langle s \rangle$, so its defect is exactly $3$ ([[grp.series.normal-closure-series]]). No group of order $8$ is a witness, and the script confirms that $N(N(H)) = G$ for every subgroup of each of the five groups of order $8$.

*Where the argument fails.* The tower reaches $G$ in at most $c$ steps, where $c$ is the class, by [[grp.nilpotent.subgroups-subnormal]]; groups of order $8$ have class at most $2$, and $D_8$ has class $3$. The same witness shows that a subnormal subgroup can have defect $3$ ([[grp.series.false-subnormal-defect-at-most-two]]).

<!-- unit: kind=false-statement id=grp.nilpotent.false-maximal-abelian-subgroup-normal check=attacked,script -->
**False: "a maximal abelian subgroup of a finite $p$-group is normal."**

*Why it is tempting.* The theorem on maximal abelian *normal* subgroups shows they are self-centralising, and maximal abelian subgroups are self-centralising too; and in every group of order $8$ the maximal abelian subgroups are normal.

*Witness.* $A = \langle s, r^4 \rangle = \lbrace e, r^4, s, r^4 s \rbrace$ in $D_8$, of order $16$. It is abelian, since $r^4$ is central. Its centraliser lies in $C_{D_8}(s)$, which is $A$ by the pair, so $C_{D_8}(A) = A$ and no abelian subgroup contains $A$ strictly. But $s^r = r^{-2} s = r^6 s \notin A$, so $A$ is not normal.

No group of order $8$ is a witness. In an abelian group every subgroup is normal. In a non-abelian group $G$ of order $8$, a maximal abelian subgroup $B$ contains $Z(G)$ (otherwise $B Z(G)$ would be a larger abelian subgroup), $|Z(G)| = 2$, and $B \ne Z(G)$ (for $x \notin Z(G)$, $\langle x, Z(G) \rangle$ is abelian and larger). So $|B| = 4$, $B$ has index $2$, and $B$ is normal.

*Where the argument fails.* Maximality among abelian subgroups says nothing about conjugates of $A$, which are maximal abelian too. Maximality among abelian *normal* subgroups is what the proof of part 1 uses, when it enlarges $A$ by an element that is central modulo $A$.

<!-- unit: kind=false-statement id=grp.nilpotent.false-normaliser-condition-implies-nilpotent check=attacked -->
**False: "a group in which every proper subgroup is properly contained in its normaliser is nilpotent", and "a group in which every maximal subgroup is normal is nilpotent".**

*Why it is tempting.* Both are true for finite groups ([[grp.nilpotent.finite-characterisation]], previewed in Exercise 15), and both are consequences of nilpotency.

*Witness: the locally dihedral $2$-group.* As in [[grp.nilpotent.false-infinite-p-groups-nilpotent]], let $A = \mathbb{Z}[\tfrac12]/\mathbb{Z}$, written additively, with its finite subgroups $A_k = \tfrac{1}{2^k}\mathbb{Z}/\mathbb{Z}$ of order $2^k$, and let $G = A \rtimes \langle t \rangle$ with $t$ of order $2$ acting by $a \mapsto -a$. That unit shows that $G$ is not nilpotent. Elements are pairs $(a, \varepsilon)$ with $a \in A$ and $\varepsilon \in \lbrace 0, 1 \rbrace$, multiplied by $(a, \varepsilon)(b, \eta) = (a + (-1)^{\varepsilon} b, \varepsilon + \eta)$; identify $a$ with $(a, 0)$, so that $A$ is a subgroup of index $2$.

- *The subgroups of $A$.* Every proper subgroup of $A$ is one of the $A_k$ ([[grp.zoo.q-and-q-mod-z]]), and $A$ and each $A_k$ are mapped to themselves by $a \mapsto -a$, which is conjugation by $(0, 1)$; so every subgroup of $A$ is normal in $G$.
- *The normaliser condition holds.* Let $H < G$. If $H \le A$ then $H$ is normal, so $N_G(H) = G > H$. Otherwise $H$ contains some $(b, 1)$, and $H \cap A$ has index $2$ in $H$, since $A$ has index $2$ in $G$; so $H$ is generated by $H \cap A$ and $(b, 1)$. If $H \cap A = A$ then $H = G$; so $H \cap A = A_k$ for some $k$. Let $y \in A_{k+1} \setminus A_k$. Then $y$ normalises $A_k$, because $A$ is abelian, and
$$(y, 0)^{-1} (b, 1) (y, 0) = (-y, 0)(b, 1)(y, 0) = (b - y, 1)(y, 0) = (b - 2y, 1) ,$$
which lies in $H$ because it is $(-2y, 0)(b, 1)$ and $2y \in A_k$. So conjugation by $y$ sends a generating set of $H$ into $H$, and the same holds for $y^{-1} \in A_{k+1} \setminus A_k$; so $y \in N_G(H)$. And $y \notin H$ because $H \cap A = A_k$.
- *Every maximal subgroup is normal.* $A$ has index $2$, so it is maximal and normal. A proper subgroup $H \not\le A$ is, as above, generated by $A_k$ and one element $(b, 1)$; it lies strictly inside the subgroup generated by $A_{k+1}$ and $(b, 1)$, which meets $A$ in $A_{k+1}$ (its elements are those of $A_{k+1}$ and the $(a + b, 1)$ with $a \in A_{k+1}$) and so is still proper. So $H$ is not maximal. A proper subgroup inside $A$ lies in $A$. So $A$ is the only maximal subgroup, and it is normal.

*Where the argument fails.* For finite groups the converse goes through Sylow subgroups: either hypothesis forces every Sylow subgroup to be normal, and a finite group whose Sylow subgroups are all normal is a finite direct product of finite $p$-groups, hence nilpotent. Here $G$ is a $2$-group, so it is its own Sylow subgroup and the first step gives nothing; the step that would finish, "a $p$-group is nilpotent", is exactly the one that fails for infinite groups.

<!-- unit: kind=false-statement id=grp.nilpotent.false-supplement-of-derived-without-nilpotent check=attacked,script -->
**False: "if $H G' = G$ then $H = G$", in any group.**

*Why it is tempting.* It holds in every nilpotent group, and in every abelian group (where $G' = 1$).

*Witness.* $G = S_3$, with $G' = A_3$ and $H = \langle (1\,2) \rangle$: $H A_3$ contains $2 \times 3 = 6$ elements, so $H G' = S_3$, but $H \ne S_3$.

*Where the argument fails.* In Proof A, $\gamma_3(S_3) = [A_3, S_3] = A_3 = \gamma_2$, so the factorisation never moves down to $1$. In Proof B, the normal closure of $H$ is $S_3$, because the conjugates of $(1\,2)$ are all three transpositions; equivalently, the proper normal subgroups $1$ and $A_3$ of $S_3$ contain no transposition. So no proper normal subgroup contains $H$. In particular $H$ is not subnormal, and there is no chain whose last step could serve as $M$.

<!-- unit: kind=false-statement id=grp.nilpotent.false-powers-without-subnormality check=attacked,script -->
**False: "if $[G : H] = n$ then $x^n \in H$ for every $x \in G$", in any group.**

*Why it is tempting.* For a normal subgroup it is Lagrange's theorem in $G/H$, and for nilpotent groups it is the theorem above.

*Witness.* $G = S_3$, $H = \langle (1\,2) \rangle$, $n = 3$, $x = (1\,3)$: $x^3 = x \notin H$.

*Where the argument fails.* $H$ is not subnormal in $S_3$: its normal closure is $S_3$ (it contains all three transpositions), so the closure series is stuck at $S_3$. Without a chain of normal steps there are no quotient groups to apply Lagrange's theorem in. What does hold in any group: $x^{m} \in H$ for $m = [G : K]$, where $K$ is the core of $H$, and $[G : K]$ divides $n!$.

<!-- unit: kind=false-statement id=grp.nilpotent.false-maximal-abelian-normal-self-centralising-in-any-group check=attacked,script -->
**False: "a maximal abelian normal subgroup of any group is its own centraliser."**

*Why it is tempting.* The proof of part 1 looks as if it uses only that $A$ is maximal.

*Witness.* $A_5$ is simple, so its only abelian normal subgroup is $1$, whose centraliser is $A_5$. A solvable witness is $SL_2(\mathbb{F}_3)$, of order $24$: its normal subgroups are $1$, its centre $\lbrace \pm I \rbrace$, a copy of $Q_8$ and the whole group, so its maximal abelian normal subgroup is the centre, whose centraliser is everything ([[grp.nilpotent.false-maximal-abelian-normal-self-centralising-in-solvable]]).

*Where the argument fails.* The proof needs a central element of $G/A$ inside $C_G(A)/A$, from [[grp.nilpotent.normal-meets-centre]]. In $A_5$ the quotient by $A = 1$ is $A_5$, whose centre is trivial; in $SL_2(\mathbb{F}_3)$ the quotient by the centre is $A_4$, whose centre is trivial too.

## Exercises

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** (a) Find $N_{Q_8}(H)$ for every subgroup $H$ of $Q_8$.
(b) In $A_4$, find the tower of normalisers of $\langle (1\,2)(3\,4) \rangle$ and of $\langle (1\,2\,3) \rangle$, and say whether each subgroup is subnormal.

<details>
<summary>Solution</summary>

**Answer.** (a) $N_{Q_8}(H) = Q_8$ for all six subgroups. (b) For $\langle (1\,2)(3\,4) \rangle$ the tower has orders $2, 4, 12$ and the subgroup is subnormal of defect $2$; for $\langle (1\,2\,3) \rangle$ the tower stops at once ($N = H$, order $3$) and the subgroup is not subnormal.

(a) The elements of $Q_8$ are $\pm 1, \pm i, \pm j, \pm k$; the six elements $\pm i, \pm j, \pm k$ have order $4$ and $-1$ is the only element of order $2$. So the subgroups are $1$, $\langle -1 \rangle$, the cyclic groups $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ of order $4$ (a subgroup of order $4$ has only one element of order $2$, so it is cyclic, generated by an element of order $4$), and $Q_8$. The subgroup $\langle -1 \rangle$ is the centre, and the three of order $4$ have index $2$. So all six are normal and each normaliser is $Q_8$.

(b) Let $z = (1\,2)(3\,4)$. Its normaliser is its centraliser, since $\langle z \rangle$ has order $2$. The group $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ is abelian, so it centralises $z$. A $3$-cycle does not: $(1\,2\,3)\, z\, (1\,2\,3)^{-1} = (2\,3)(1\,4)$, and each $3$-cycle moves $z$ in the same way, because the three products of two transpositions are permuted cyclically by every $3$-cycle. So $N(\langle z \rangle) = V_4$, which is normal in $A_4$; the tower is $2, 4, 12$, and $\langle z \rangle \trianglelefteq V_4 \trianglelefteq A_4$ with $\langle z \rangle$ not normal in $A_4$, so the defect is $2$.

Let $P = \langle (1\,2\,3) \rangle$. $A_4$ has four Sylow $3$-subgroups, one for each fixed point, so $[A_4 : N(P)] = 4$ and $N(P) = P$. The normal subgroups of $A_4$ are $1$, $V_4$ and $A_4$, so the normal closure of $P$ is $A_4$, and the normal closure series of $P$ stays at $A_4$; by [[grp.series.normal-closure-series]], $P$ is not subnormal.

**Techniques.** None from the registry. Every normaliser is computed from the definition, using the list of subgroups.

**Where else.** That every subgroup of $Q_8$ is normal makes it the smallest non-abelian Dedekind group ([[grp.nilpotent.dedekind-groups]]). Subgroups that are not subnormal are the subject of [[grp.series.false-every-subgroup-subnormal]]; the Sylow $3$-subgroup of $A_4$ is the non-example [[grp.nilpotent.eg-self-normalising-sylow-subgroups]], and $S_3$ already has one, $\langle (1\,2) \rangle$.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** $D_8$, of order $16$, has $19$ subgroups. For each, find the orders of its tower of normalisers and its defect. How does the largest defect compare with the class of $D_8$?

<details>
<summary>Solution</summary>

**Answer.**

| Subgroups | How many | Orders of the tower | Defect |
|---|---|---|---|
| $D_8$ | $1$ | $16$ | $0$ |
| $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$ | $3$ | $8, 16$ | $1$ |
| $\langle r^2 \rangle$, $\langle r^4 \rangle$, $1$ | $3$ | $4, 16$; $2, 16$; $1, 16$ | $1$ |
| $\langle r^4, r^i s \rangle$, $0 \le i \le 3$ | $4$ | $4, 8, 16$ | $2$ |
| $\langle r^i s \rangle$, $0 \le i \le 7$ | $8$ | $2, 4, 8, 16$ | $3$ |

The largest defect is $3$, the class of $D_8$ ([[grp.nilpotent.dihedral-nilpotent]]); and for every subgroup the defect equals the number of steps its tower takes.

*The subgroups.* A subgroup inside $\langle r \rangle$ is one of $\langle r \rangle, \langle r^2 \rangle, \langle r^4 \rangle, 1$. A subgroup $K$ containing a reflection $r^i s$ meets $\langle r \rangle$ in some $\langle r^d \rangle$ with $d \in \lbrace 1, 2, 4, 8 \rbrace$, and its reflections are then the $r^{i + dm} s$, so $K = \langle r^d, r^i s \rangle$ with $i$ taken modulo $d$: $1 + 2 + 4 + 8 = 15$ subgroups. With the four inside $\langle r \rangle$ that makes $19$.

*Normalisers.* The subgroups inside $\langle r \rangle$ are normal, since $s$ inverts $r$; so are the three of order $8$, of index $2$. For $K = \langle r^d, r^i s \rangle$ with $d \in \lbrace 4, 8 \rbrace$, the rotations $\langle r^d \rangle$ are normalised by everything, so $g$ normalises $K$ exactly when $(r^i s)^g$ is one of the reflections $r^{i + dm} s$ of $K$. A computation like $(\ast)$ gives $(r^i s)^{r^j} = r^{i - 2j} s$ and $(r^i s)^{r^j s} = r^{2j - i} s$. So $r^j$ normalises $K$ when $d$ divides $2j$, and $r^j s$ does when $d$ divides $2(j - i)$. For $d = 8$ this gives $N(K) = \langle r^4, r^i s \rangle$ of order $4$; for $d = 4$ it gives $N(K) = \langle r^2, r^i s \rangle$ of order $8$, which is normal. That gives the towers in the table.

*Defects.* Subgroups that are normal and proper have defect $1$. For $\langle r^i s \rangle$ the normal closure series is $D_8 > \langle r^2, r^i s \rangle > \langle r^4, r^i s \rangle > \langle r^i s \rangle$: the conjugates of $r^i s$ in a group $\langle r^{d}, r^i s \rangle$ with $d \in \lbrace 1, 2 \rbrace$ are the $r^{i + 2dm} s$, which generate $\langle r^{2d}, r^i s \rangle$, and $\langle r^4, r^i s \rangle$ is abelian. By [[grp.series.normal-closure-series]] the defect is exactly $3$. For $\langle r^4, r^i s \rangle$ the closure series is $D_8 > \langle r^2, r^i s \rangle > \langle r^4, r^i s \rangle$, so the defect is $2$.

**Techniques.** None from the registry. Each normaliser and each normal closure is computed from the formulas for conjugating a reflection.

**Where else.** The same computation in $D_4$ is [[grp.nilpotent.eg-normaliser-towers-in-d4]] and [[grp.series.eg-subnormal-subgroups-of-d4]]; the reflections of $D_{2^k}$ in general are Exercise 14. In Exercise 16 the defect and the number of steps of the tower come apart.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.03 form=true-false marking=rule level=1 check=attacked -->
**Exercise 3.** True or false? Give a proof or a witness for each.

(a) In a nilpotent group, if $H \trianglelefteq K$ and $K \trianglelefteq G$ then $H \trianglelefteq G$.
(b) In every group, if $H$ has finite index $n$ then $x^n \in H$ for every $x$.
(c) If $G$ is nilpotent and $[G : H] = 4$, then $x^4 \in H$ for every $x \in G$.
(d) If $H$ is a subgroup of index $4$ in $A_4$, then $x^4 \in H$ for every $x \in A_4$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True. (d) False.

(a) In $D_4$: $\langle s \rangle \trianglelefteq \langle s, r^2 \rangle$ (index $2$) and $\langle s, r^2 \rangle \trianglelefteq D_4$ (index $2$), but $s^r = r^2 s \notin \langle s \rangle$. $D_4$ is nilpotent.

(b) In $S_3$, $H = \langle (1\,2) \rangle$ has index $3$, and $x = (1\,3)$ has $x^3 = x \notin H$.

(c) This is [[grp.nilpotent.powers-land-in-subgroups-of-finite-index]] with $n = 4$: every subgroup of a nilpotent group is subnormal, and along a subnormal chain the indices multiply to $4$.

(d) The subgroups of index $4$ in $A_4$ have order $3$; take $H = \langle (1\,2\,3) \rangle$ and $x = (1\,2\,4)$, of order $3$: $x^4 = x \notin H$. $A_4$ is not nilpotent, and $H$ is not subnormal (Exercise 1).

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** That normality is not transitive is the starting point of [[grp.series.subnormal-subgroup]]. The groups $D_4$ and $S_3$ are the first witnesses for many statements of this cluster, for instance [[grp.nilpotent.false-solvable-implies-nilpotent]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.04 form=prove marking=judged level=2 check=attacked -->
**Exercise 4.** (a) Let $G$ be a nilpotent group, possibly infinite, and $p$ a prime. Prove that a subgroup of index $p$ in $G$ is normal. Deduce that in a group of order $p^n$ every subgroup of order $p^{n-1}$ is normal.
(b) Let $G$ be a group of order $p^n$ and $H$ a proper subgroup. Without using the centre of $G$ or any central series, prove that $p$ divides $[N_G(H) : H]$.

<details>
<summary>Solution</summary>

(a) Let $[G : H] = p$. If $H \le K \le G$ then $p = [G : H] = [G : K][K : H]$ by [[grp.cosets.index-multiplicative]], so one of the two factors is $1$: $K = G$ or $K = H$. And $H \ne G$. So $H$ is maximal, and by [[grp.nilpotent.maximal-subgroups-normal]] it is normal. A group of order $p^n$ is nilpotent ([[grp.nilpotent.p-groups-nilpotent]]), and a subgroup of order $p^{n-1}$ has index $p$.

(b) Let $H$ act on the set $X$ of left cosets of $H$ in $G$ by $h \cdot gH = hgH$. Then $|X| = [G : H] = p^m$ with $m \ge 1$, and $H$ is a $p$-group, so the number of fixed cosets is congruent to $|X|$, hence to $0$, modulo $p$ ([[grp.actions.fixed-point-congruence]]). A coset $gH$ is fixed exactly when $hgH = gH$ for every $h \in H$, that is $g^{-1} h g \in H$ for every $h \in H$, that is $g^{-1} H g \subseteq H$; as both sides are finite of the same size, that is $g^{-1} H g = H$, that is $g \in N_G(H)$. So the fixed cosets are the cosets $gH$ with $g \in N_G(H)$, and there are $[N_G(H) : H]$ of them. Hence $p$ divides $[N_G(H) : H]$; in particular $N_G(H) \ne H$. $\blacksquare$

Part (a) for finite $p$-groups also follows from the theorem that a subgroup whose index is the smallest prime dividing the order is normal ([[grp.actions.smallest-prime-index]]). That theorem says nothing about infinite groups, while (a) holds for them.

**Techniques.** [[tech.count-fixed-points-mod-p]].

**Where else.** Part (b) is the proof [[grp.pgroups.normalisers-grow.proof-fixed-cosets]]. The same count, for a $p$-subgroup of any finite group, shows that a $p$-subgroup whose index is divisible by $p$ lies strictly inside a larger $p$-subgroup, which is a step in [[grp.sylow.existence]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.05 form=order-lines marking=rule level=1 check=attacked -->
**Exercise 5.** Let $G$ be nilpotent of class $c$ and $H \le G$. Put six of these lines in order to prove that $H = H Z_0 \trianglelefteq H Z_1 \trianglelefteq \cdots \trianglelefteq H Z_c = G$. Two lines do not belong.

- (A) Every element of $H$ normalises $H Z_i$ as well; so the normaliser of $H Z_i$ contains the subgroup $H Z_{i+1}$ generated by $H$ and $Z_{i+1}$, that is, $H Z_i \trianglelefteq H Z_{i+1}$.
- (B) Since $H Z_i$ contains $Z_i$, which is normal in $G$, the subgroup $H Z_i$ is normal in $G$.
- (C) Let $z \in Z_{i+1}$, $h \in H$ and $y \in Z_i$; then $(hy)^z = h [h, z] \cdot z^{-1} y z$.
- (D) Since $Z_0 = 1$ and $Z_c = G$, the chain runs from $H$ to $G$.
- (E) Fix $i$ with $0 \le i < c$. The subgroups $Z_i$ and $Z_{i+1}$ are normal in $G$, so $H Z_i$ and $H Z_{i+1}$ are subgroups.
- (F) By the normaliser condition $N_G(H Z_i)$ is strictly larger than $H Z_i$, so it equals $H Z_{i+1}$.
- (G) So $z^{-1} (H Z_i) z \subseteq H Z_i$ for every $z \in Z_{i+1}$; since $z^{-1}$ lies in $Z_{i+1}$ too, every element of $Z_{i+1}$ normalises $H Z_i$.
- (H) Here $[h, z] \in Z_i$ by the element criterion for $Z_{i+1}$, and $z^{-1} y z \in Z_i$ because $Z_i \trianglelefteq G$; so $(hy)^z \in H Z_i$.

<details>
<summary>Solution</summary>

**Answer.** E, C, H, G, A, D. Lines B and F do not belong.

E fixes $i$, which every later line uses, so it comes first. C, H and G are one computation, each using the line before. A needs G. D draws the conclusion for all $i$ at once.

Line B is false: a subgroup containing a normal subgroup need not be normal. In $D_8$, $\langle s, r^4 \rangle$ contains the normal subgroup $Z_1 = \langle r^4 \rangle$ and is not normal. Line F is false in its second half: the normaliser condition says only that $N_G(H Z_i)$ is strictly larger, and the normaliser can be larger than $H Z_{i+1}$. For $H = 1$ and $i = 1$ in $D_8$, $N_G(Z_1) = D_8$, while $Z_2 = \langle r^2 \rangle$ has order $4$.

**Techniques.** [[tech.multiply-by-a-normal-subgroup]].

**Where else.** The proof is Proof A of [[grp.nilpotent.subgroups-subnormal]]; Proof B there multiplies by the lower series instead. Multiplying every term of a subnormal chain by a normal subgroup is also how [[grp.series.subnormal-times-normal]] is proved.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.06 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 6.** Find the wrong step in this proof, and say why it is wrong.

> *Claim.* If $G$ is nilpotent and $H$ is a proper subgroup, then $H < N_G(H)$.
>
> (1) If $G$ is trivial there is nothing to prove; otherwise $Z(G) \ne 1$, since a non-trivial nilpotent group has non-trivial centre.
> (2) Since $H$ is a proper subgroup, $H \cap Z(G) = 1$.
> (3) So $Z(G) \not\le H$, as $Z(G) \ne 1$.
> (4) Every element of $Z(G)$ commutes with every element of $H$, so $Z(G) \le N_G(H)$.
> (5) Hence $H < H Z(G) \le N_G(H)$.

<details>
<summary>Solution</summary>

**Answer.** Step (2). Being proper does not stop $H$ from containing central elements.

*Witness.* In $D_4$, the centre $Z = \langle r^2 \rangle$ is itself a proper subgroup, and $Z \cap Z(D_4) = Z \ne 1$. A witness that is not normal: in $D_8$, of order $16$, the subgroup $H = \langle s, r^4 \rangle$ is proper and contains $Z(D_8) = \langle r^4 \rangle$. In both cases the claim is still true ($N_{D_8}(H) = \langle s, r^2 \rangle$ by the pair), but steps (3) to (5) do not reach it: $H Z(G) = H$.

Steps (1), (4) and (5) are correct, and (3) follows from (2). The proof is correct exactly in the case $Z(G) \not\le H$. The other case needs a separate argument, which is the second case of Proof C ([[grp.nilpotent.normaliser-condition.proof-induct-through-the-centre]]): pass to $G/Z(G)$.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The same two cases, centre inside or not inside, organise [[grp.pgroups.normalisers-grow.proof-centre-induction]], the proof of the same statement for finite $p$-groups.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** (a) Give a rule, in terms of rotations and reflections, that decides which pairs of elements generate $D_8$, of order $16$.
(b) Find the least number of elements that generate the group $U$ of $4 \times 4$ upper unitriangular matrices over $\mathbb{F}_2$, and give a generating set of that size.

<details>
<summary>Solution</summary>

**Answer.** (a) Sort the elements of $D_8$ into four classes: the rotations $r^{2m}$, the rotations $r^{2m+1}$, the reflections $r^{2m} s$, the reflections $r^{2m+1} s$. Two elements generate $D_8$ exactly when they lie in two different classes, neither of them the first. (b) Three; for instance $1 + E_{12}$, $1 + E_{23}$, $1 + E_{34}$, where $E_{ij}$ is the matrix with $1$ in place $(i, j)$ and $0$ elsewhere. *What a marker accepts in (a):* any rule, however worded, that picks out exactly the same pairs (for instance "an odd rotation and any reflection, or two reflections $r^i s$ and $r^j s$ with $i - j$ odd"); the marker checks it against the four cosets of $\langle r^2 \rangle$ listed above. *What a marker accepts in (b):* the number three, and any three matrices of $U$ whose first superdiagonals $(a_{12}, a_{23}, a_{34})$ are linearly independent in $\mathbb{F}_2^3$; exactly these triples generate $U$, by the argument below.

(a) $D_8' = \langle r^2 \rangle$ ([[grp.nilpotent.dihedral-nilpotent]]), of index $4$, and the four classes are its cosets; $D_8/D_8'$ has four elements, each of order at most $2$, so it is $C_2 \times C_2$. By [[grp.nilpotent.generators-modulo-derived]], $x$ and $y$ generate $D_8$ exactly when their cosets generate $C_2 \times C_2$, that is, when the two cosets are distinct and neither is the identity coset $\langle r^2 \rangle$.

(b) By [[grp.nilpotent.unitriangular-nilpotent]], $U' = \gamma_2(U)$ is the set of matrices whose first superdiagonal is zero, of order $2^3 = 8$. The map sending $1 + a$ to its first superdiagonal $(a_{12}, a_{23}, a_{34}) \in \mathbb{F}_2^3$ is a homomorphism, because in $(1 + a)(1 + b) = 1 + a + b + ab$ the product $ab$ of two strictly upper triangular matrices has zero first superdiagonal; it is onto and its kernel is $U'$. So $U/U' \cong \mathbb{F}_2^3$. Two elements of $\mathbb{F}_2^3$ generate a subgroup of at most $4$ elements, so $U/U'$ needs three generators, and hence so does $U$. The three elementary matrices have images $(1, 0, 0), (0, 1, 0), (0, 0, 1)$, which generate $\mathbb{F}_2^3$; so by [[grp.nilpotent.generators-modulo-derived]] they generate $U$. The same corollary shows that three elements of $U$ generate $U$ exactly when their images generate $\mathbb{F}_2^3$, that is, when their first superdiagonals are linearly independent.

**Techniques.** [[tech.abelianise]].

**Where else.** For finite $p$-groups the sharper statement uses $G/\Phi(G)$ in place of $G/G'$: [[grp.pgroups.burnside-basis]], and for all finite groups [[grp.nilpotent.generators-modulo-frattini]]. Without nilpotency images can generate $G/G'$ without the elements generating $G$: [[grp.nilpotent.false-supplement-of-derived-without-nilpotent]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** Let $G$ be nilpotent.

(a) Prove that if $G = G'$ then $G = 1$.
(b) Prove that if $G/G'$ is cyclic then $G$ is cyclic, and show by an example that nilpotency is needed.
(c) Let $N$ be a normal subgroup with $N \le G'$. Prove that a subset $X$ generates $G$ if and only if its image generates $G/N$.

<details>
<summary>Solution</summary>

(a) Take $H = 1$: then $H G' = G' = G$, so $1 = G$ by [[grp.nilpotent.no-proper-supplement-of-derived]]. (Directly: $\gamma_2 = \gamma_1$ forces $\gamma_i = G$ for every $i$, and $\gamma_{c+1} = 1$.)

(b) If $G/G' = \langle x G' \rangle$ then $x$ generates $G$, by [[grp.nilpotent.generators-modulo-derived]]. In $S_3$, $S_3' = A_3$ and $S_3/A_3$ has order $2$, so it is cyclic; but $S_3$ is not abelian, so not cyclic.

(c) If $X$ generates $G$ its image generates $G/N$. Conversely, suppose the image of $X$ generates $G/N$. The map $G/N \to G/G'$, $gN \mapsto gG'$, is a surjective homomorphism because $N \le G'$, so the image of $X$ in $G/G'$ generates $G/G'$. By [[grp.nilpotent.generators-modulo-derived]], $X$ generates $G$. $\blacksquare$

**Techniques.** [[tech.abelianise]].

**Where else.** Part (b) is [[grp.nilpotent.cyclic-abelianisation]]. Part (a) says that a non-trivial perfect group is never nilpotent, although it can have a non-trivial centre ([[grp.nilpotent.false-perfect-has-trivial-centre]]).

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.09 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 9.** (a) Find a finite $2$-group with a maximal abelian subgroup (one contained in no larger abelian subgroup) whose order is smaller than that of another abelian subgroup.
(b) Find a group of order $8$ with more than one abelian subgroup of the largest order among its abelian subgroups. Can a group of order $8$ have maximal abelian subgroups of two different orders?

<details>
<summary>Solution</summary>

**Answer.** (a) For instance $D_8$, of order $16$: $\langle s, r^4 \rangle$ is maximal abelian of order $4$, and $\langle r \rangle$ is abelian of order $8$. (b) $D_4$ or $Q_8$; each has three abelian subgroups of order $4$. No.

*What a marker accepts.* (a) Any finite $2$-group with two subgroups exhibited, $B$ and $C$, where $B$ is abelian and contained in no larger abelian subgroup, and $C$ is abelian with $|C| > |B|$; the marker checks these three properties of the named subgroups. No group of order at most $8$ works: groups of order at most $4$ are abelian, and part (b) rules out order $8$. (b) Exactly $D_4$ and $Q_8$ are correct, since they are the only non-abelian groups of order $8$, and an abelian group of order $8$ has only one abelian subgroup of largest order, itself. The second answer is "No".

(a) An element commuting with $s$ lies in $C_{D_8}(s) = \langle s, r^4 \rangle$ (the pair). So an abelian subgroup containing $s$ lies in $\langle s, r^4 \rangle$, which is abelian; that makes it maximal abelian. In the same way the maximal abelian subgroups of $D_8$ are $\langle r \rangle$ and the four groups $\langle r^4, r^i s \rangle$ with $0 \le i \le 3$: an abelian subgroup with no reflection lies in $\langle r \rangle$, and one containing $r^i s$ lies in $C(r^i s) = \langle r^4, r^i s \rangle$.

(b) $D_4$ is not abelian, so its abelian subgroups have order at most $4$, and $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$ are three abelian subgroups of order $4$. In the same way $Q_8$ is not abelian, and $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ are three abelian subgroups of order $4$. For the second question: in an abelian group of order $8$ the only maximal abelian subgroup is the group. In a non-abelian group of order $8$ every maximal abelian subgroup has order $4$, by the argument in [[grp.nilpotent.false-maximal-abelian-subgroup-normal]]. So no.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** In a finite group of class $2$ with cyclic derived subgroup the maximal abelian subgroups all have the same order ([[grp.nilpotent.centre-index-square.proof-maximal-abelian-subgroup-is-lagrangian]]); $D_8$ has class $3$. Maximal abelian *normal* subgroups behave better: [[grp.nilpotent.abelian-normal-self-centralising]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** (a) Prove that every group of order $p^6$ has an abelian normal subgroup of order at least $p^3$.
(b) What lower bound on the order of an abelian normal subgroup does the same argument give for groups of order $p^{10}$, and for groups of order $p^{11}$?

<details>
<summary>Solution</summary>

**Answer to (b).** $p^4$ for order $p^{10}$; $p^5$ for order $p^{11}$. (Part (a) is a proof; the bound it proves is $p^3$, because the least $a$ with $a(a+1)/2 \ge 6$ is $3$.)

Let $A$ be an abelian normal subgroup of a group of order $p^n$, maximal among such; it exists because the group is finite and $1$ is abelian and normal. The group is nilpotent ([[grp.nilpotent.p-groups-nilpotent]]), so if $|A| = p^a$ then $n \le a(a+1)/2$ by [[grp.nilpotent.abelian-normal-self-centralising]]. Since $a(a+1)/2$ increases with $a$, $a$ is at least the least whole number with $a(a+1)/2 \ge n$.

(a) $n = 6$: $a = 2$ gives $3 < 6$, and $a = 3$ gives $6$. So $a \ge 3$.

(b) $n = 10$: $a = 3$ gives $6 < 10$, and $a = 4$ gives $10$; so $a \ge 4$. $n = 11$: $a = 4$ gives $10 < 11$, and $a = 5$ gives $15$; so $a \ge 5$.

In general the bound is roughly $a \ge \sqrt{2n} - \tfrac12$: a group of order $p^n$ has abelian normal subgroups of order growing at least like $p^{\sqrt{2n}}$.

**Techniques.** [[tech.take-a-self-centralising-normal-subgroup]].

**Where else.** The same move with the Fitting subgroup in place of $A$ bounds a finite solvable group by its Fitting subgroup ([[grp.nilpotent.quotient-by-fitting-embeds]]); for $p$-groups alone it is [[grp.pgroups.maximal-normal-abelian-self-centralising]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** (a) Let $G$ be a finite nilpotent group and $H$ a proper subgroup. Prove that $H$ lies in a normal subgroup of $G$ of prime index.
(b) Show that the conclusion of (a) fails in the Prüfer $2$-group $A = \mathbb{Z}[\tfrac12]/\mathbb{Z}$, which is abelian.

<details>
<summary>Solution</summary>

(a) $G$ is finite and $H \ne G$, so among the proper subgroups of $G$ that contain $H$ there is one, $M$, of largest order. No subgroup lies strictly between $M$ and $G$, since it would be a proper subgroup containing $H$ of larger order. So $M$ is maximal, and by [[grp.nilpotent.maximal-subgroups-normal]] it is normal of prime index.

(b) Write $A$ additively. Every $a \in A$ is $2b$ for some $b \in A$, namely $b = a/2$ taken modulo $\mathbb{Z}$. Suppose $K$ were a subgroup of prime index $q$. Then $A/K$ is cyclic of order $q$, and every element of $A/K$ is twice another one. If $q = 2$, twice every element of $A/K$ is zero, so $A/K = 0$, which is false. If $q$ is odd, the element $\tfrac12 + \mathbb{Z}$ of order $2$ maps to an element whose order divides both $2$ and $q$, so to $0$; likewise every element of $A$, whose order is a power of $2$, maps to $0$; so $A/K = 0$, which is false. So $A$ has no subgroup of prime index, and its proper subgroup $0$ lies in no normal subgroup of prime index. $A$ is abelian, so nilpotent. $\blacksquare$

The step of (a) that fails in (b) is the first: $A$ has no maximal subgroup at all, since every proper subgroup is one of the finite subgroups $A_k$, and $A_k < A_{k+1}$.

**Techniques.** [[tech.choose-an-extremal-object]], [[tech.test-against-infinite-groups]].

**Where else.** For finite $p$-groups the statement is [[grp.pgroups.homomorphism-onto-c-p]]. Groups without maximal subgroups are where [[grp.nilpotent.false-frattini-supplement-infinite]] comes from.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.12 form=true-false marking=rule level=2 check=attacked -->
**Exercise 12.** Let $D_\infty = \langle r, s \rangle$ be the infinite dihedral group, with $r$ of infinite order, $s^2 = e$ and $s r s = r^{-1}$; every element is $r^j$ or $r^j s$ for a unique integer $j$. True or false?

(a) Every proper subgroup of $D_\infty$ is properly contained in its normaliser.
(b) Every maximal subgroup of $D_\infty$ is normal.

<details>
<summary>Solution</summary>

**Answer.** Both are false.

(a) The formulas $(\ast)$ hold in $D_\infty$ with the same proof: $s^{r^j} = r^{-2j} s$ and $s^{r^j s} = r^{2j} s$. These equal $s$ only for $j = 0$, because $r$ has infinite order. So $N(\langle s \rangle) = \langle s \rangle$, which is proper.

(b) Let $M = \langle r^3, s \rangle$, whose elements are the $r^{3m}$ and the $r^{3m} s$. It is maximal: if $M \le K$, then $K \cap \langle r \rangle$ is a subgroup $\langle r^d \rangle$ of the infinite cyclic group $\langle r \rangle$ containing $r^3$, so $d \in \lbrace 1, 3 \rbrace$. If $d = 1$ then $K \ge \langle r, s \rangle = D_\infty$. If $d = 3$, then any $r^j s \in K$ gives $r^j = r^j s \cdot s \in K$, so $3 \mid j$; hence $K = M$. But $M$ is not normal: $s^r = r^{-2} s$ and $3 \nmid -2$. (Its index is $3$, a prime.)

So $D_\infty$ is not nilpotent, since a nilpotent group would satisfy both; this agrees with its lower central series, $\gamma_1 = D_\infty$ and $\gamma_i = \langle r^{2^{i-1}} \rangle$ for $i \ge 2$, which never reaches $1$.

**Techniques.** [[tech.test-against-infinite-groups]].

**Where else.** $D_\infty$ is [[grp.zoo.infinite-dihedral]]; it is also the witness in [[grp.nilpotent.false-residually-nilpotent-is-nilpotent]]. Its finite quotients of the form $D_{2^k}$ (by the normal subgroups $\langle r^{2^k} \rangle$) are nilpotent and satisfy both properties; its quotient $D_3 = S_3$, by $\langle r^3 \rangle$, fails both, through the images of the same subgroups.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.13 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 13.** Supply the missing step.

> Let $M$ be a maximal subgroup of a nilpotent group $G$. By the normaliser condition $N_G(M) = G$, so $M \trianglelefteq G$, and $Q = G/M$ is a non-trivial group whose only subgroups are $1$ and $Q$. Take $x \in Q$ with $x \ne e$; then $\langle x \rangle = Q$, so $Q$ is cyclic. $\underline{\qquad\qquad}$ So $Q$ has prime order $p$, and $[G : M] = p$.

<details>
<summary>Solution</summary>

**Answer.** Two things must be ruled out. *$Q$ is not infinite.* If $x$ had infinite order, $\langle x^2 \rangle$ would be a subgroup other than $1$ (as $x^2 \ne e$) and other than $Q$ (if $x = x^{2k}$ then $x^{2k-1} = e$ with $2k - 1 \ne 0$). *The order of $Q$ is prime.* If $|Q| = m$ had a divisor $d$ with $1 < d < m$, then $\langle x^d \rangle$ would have order $m/d$, so it would be neither $1$ nor $Q$.

Nothing here uses that $G$ is finite. Without the first point the argument would prove nothing for infinite $G$, where $G/M$ is not known in advance to be finite.

**Techniques.** None from the registry. The step reads off the subgroups of a cyclic group.

**Where else.** The subgroups of a cyclic group are listed in [[grp.foundations.subgroups-of-cyclic]]. The same step shows that a simple abelian group has prime order.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $k \ge 1$ and let $H = \langle s \rangle$ in $D_{2^k}$, of order $2^{k+1}$.

(a) Prove that $H$ has exactly $2^{k-1}$ conjugates.
(b) Prove that the $j$-th term of the tower of normalisers of $H$ is $\langle s, r^{2^{k-j}} \rangle$, of order $2^{j+1}$, for $0 \le j \le k$.
(c) Prove that $H$ has defect exactly $k$. Deduce that for every $c \ge 1$ there is a nilpotent group of class $c$ with a subgroup of defect exactly $c$.

<details>
<summary>Solution</summary>

Write $n = 2^k$, the order of $r$, and $K_m = \langle s, r^{2^m} \rangle$ for $0 \le m \le k$; its elements are the $r^{2^m t}$ and the $r^{2^m t} s$, so $|K_m| = 2 \cdot 2^{k-m}$. Then $K_0 = D_{2^k}$ and $K_k = H$.

(a) By $(\ast)$ the conjugates of $s$ are the $r^{\pm 2v} s$ with $v$ an integer, that is, the reflections $r^{2u} s$ with $u$ taken modulo $2^{k-1}$; there are $2^{k-1}$ of them, and each generates a different subgroup of order $2$.

(b) Let $1 \le m \le k$. The rotations $\langle r^{2^m} \rangle$ are normalised by every element. So $g$ normalises $K_m$ exactly when $s^g$ is a reflection of $K_m$, that is $s^g = r^{2^m t} s$ for some $t$. By $(\ast)$, for $g = r^v$ or $g = r^v s$ this holds exactly when $2^m$ divides $2v$, that is $2^{m-1}$ divides $v$. So $N(K_m) = K_{m-1}$. Starting from $K_k = H$, the $j$-th normaliser is $K_{k-j}$, of order $2^{j+1}$.

(c) Let $0 \le m < k$. The conjugates of $s$ by elements of $K_m$ are, by $(\ast)$, the $r^{2^{m+1} t} s$; they generate $K_{m+1}$, since they include $s$ and $(r^{-2^{m+1}} s)\, s = r^{-2^{m+1}}$. So the normal closure of $H$ in $K_m$ is $K_{m+1}$, and the normal closure series is $K_0 > K_1 > \cdots > K_k = H$, strictly decreasing for $k$ steps. By [[grp.series.normal-closure-series]], $H$ has defect exactly $k$. $D_{2^k}$ has class $k$ ([[grp.nilpotent.dihedral-nilpotent]]), so for $c \ge 1$ the group $D_{2^c}$ and its subgroup $\langle s \rangle$ attain the bound of [[grp.nilpotent.subgroups-subnormal]]. $\blacksquare$

**Techniques.** [[tech.climb-by-normalisers]].

**Where else.** The defect part is the witness of [[grp.series.false-subnormal-defect-at-most-two]] for every $k$. Climbing by normalisers to reach the whole group is the standard proof that every subgroup of a finite $p$-group is subnormal ([[grp.pgroups.subgroups-subnormal]]).

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $G$ be a finite group in which every maximal subgroup is normal. Prove that every Sylow subgroup of $G$ is normal. (A finite group whose Sylow subgroups are all normal is nilpotent, by [[grp.nilpotent.direct-product-of-sylows]]; so this proves the converse of the theorem on maximal subgroups, for finite groups.)

<details>
<summary>Solution</summary>

Let $P$ be a Sylow $p$-subgroup of $G$ and suppose $N_G(P) \ne G$. Since $G$ is finite, among the proper subgroups of $G$ containing $N_G(P)$ there is one, $M$, of largest order, and it is maximal. By hypothesis $M \trianglelefteq G$. Now $P \le N_G(P) \le M$, and $P$ is a Sylow $p$-subgroup of $M$, since its order is the largest power of $p$ dividing $|G|$, hence the largest dividing $|M|$. By the Frattini argument ([[grp.sylow.frattini-argument]]), $G = M\, N_G(P)$. But $N_G(P) \le M$, so $G = M$, which contradicts $M \ne G$. Hence $N_G(P) = G$ and $P \trianglelefteq G$. $\blacksquare$

**Techniques.** [[tech.frattini-argument]], [[tech.choose-an-extremal-object]].

**Where else.** This is one step of [[grp.nilpotent.finite-characterisation]], and the same use of the Frattini argument is [[grp.nilpotent.finite-characterisation.proof-frattini-argument-on-a-maximal-subgroup]] and [[grp.nilpotent.frattini-nilpotent.proof-frattini-argument-on-a-sylow-subgroup]]. For infinite groups the statement fails: [[grp.nilpotent.false-normaliser-condition-implies-nilpotent]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.16 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 16.** Let $U$ be the group of $4 \times 4$ upper unitriangular matrices over $\mathbb{F}_2$, of order $64$, and write $E_{ij}$ for the matrix with $1$ in place $(i, j)$ and $0$ elsewhere.

(a) What upper bound does this lesson give for the defect of a subgroup of $U$? Which subgroups can you show at once have smaller defect?
(b) Find a cyclic subgroup that attains the bound.
(c) Is the defect of a subgroup always the number of steps its tower of normalisers takes?
(d) Investigate the defects of all cyclic subgroups of $U$, and look for a pattern.

<details>
<summary>Solution</summary>

(a) $U$ has class $3$ ([[grp.nilpotent.unitriangular-nilpotent]]), so every subgroup has defect at most $3$ and its tower reaches $U$ in at most $3$ steps. The upper and lower series coincide here: $Z_1 = \gamma_3 = \langle 1 + E_{14} \rangle$ and $Z_2 = \gamma_2$, the $8$ matrices with zero first superdiagonal. For $j \ge 1$, a subgroup $C \le Z_j$ has defect at most $j$: for $i < j - 1$, $C Z_i \trianglelefteq C Z_{i+1}$ as in Proof A, and $C Z_{j-1} \trianglelefteq U$ because $c^g = c [c, g]$ with $[c, g] \in Z_{j-1}$. So subgroups inside $Z_2$ have defect at most $2$, and a cyclic subgroup of defect $3$ must have a generator with non-zero first superdiagonal.

(b) Let $x = 1 + N$ with $N = E_{12} + E_{23}$. Then $N^2 = E_{13}$ and $N^3 = 0$, so $x^2 = 1 + E_{13}$, $x$ has order $4$, and $x^{-1} = 1 + N + E_{13}$. For an elementary matrix $g = 1 + E$ with $E = E_{ab}$, $a < b$, we have $g^{-1} = g$ and $x^g = 1 + N + EN + NE + ENE$. This gives $x^{1 + E_{12}} = x^{1 + E_{23}} = x^{-1}$ and $x^{1 + E_{34}} = 1 + E_{12} + E_{23} + E_{24}$, so the normal closure $K_1$ of $\langle x \rangle$ contains $y = x^{-1} x^{1 + E_{34}} = 1 + E_{14} + E_{24}$, and also $y^{1 + E_{12}} = 1 + E_{24}$ and $y (1 + E_{24}) = 1 + E_{14}$. So $K_1$ contains $x$ and all of $Z_2$; and $K_1 \le \langle x \rangle Z_2$ because $x^g = x[x, g]$ with $[x, g] \in \gamma_2 = Z_2$. So $K_1 = \langle x \rangle Z_2$, of order $16$. Inside $K_1$, conjugation by an element of $Z_2$ multiplies $x$ by an element of $[x, Z_2] \le Z_1$, and $x^{1 + E_{24}} = x (1 + E_{14})$; so the normal closure of $\langle x \rangle$ in $K_1$ is $K_2 = \langle x, 1 + E_{14} \rangle$, of order $8$, which is abelian. So the normal closure series is $U > K_1 > K_2 > \langle x \rangle$, and by [[grp.series.normal-closure-series]] the defect of $\langle x \rangle$ is exactly $3$.

*The tower of $\langle x \rangle$.* Write $g = 1 + b \in U$, with $b$ strictly upper triangular. Multiplying out, $b N = b_{12} E_{13}$ and $N b = b_{23} E_{13} + b_{24} E_{14} + b_{34} E_{24}$, so $N g = g N + D$ with $D = (b_{12} + b_{23}) E_{13} + b_{24} E_{14} + b_{34} E_{24}$ (signs do not matter over $\mathbb{F}_2$). Hence $g^{-1} N g = N + g^{-1} D$. The first column of the unitriangular matrix $g^{-1}$ is the first unit vector and its second column is $(b_{12}, 1, 0, 0)^{\mathsf T}$, so $g^{-1} E_{13} = E_{13}$, $g^{-1} E_{14} = E_{14}$ and $g^{-1} E_{24} = E_{24} + b_{12} E_{14}$. So

$$x^g = x + (b_{12} + b_{23}) E_{13} + (b_{24} + b_{12} b_{34}) E_{14} + b_{34} E_{24} .$$

A conjugate of $x$ has order $4$, and the elements of order $4$ in $\langle x \rangle$ are $x$ and $x^{-1} = x + E_{13}$. So $g$ normalises $\langle x \rangle$ exactly when $b_{34} = 0$ and $b_{24} = 0$: $N(\langle x \rangle) = P_1$, the set of $16$ matrices with $a_{24} = a_{34} = 0$. Let $M_1$ be the set of $32$ matrices with $a_{34} = 0$. It is a subgroup, the preimage of a plane under the homomorphism to the first superdiagonal of Exercise 7; it contains $P_1$ with index $2$, so it normalises $P_1$. But $P_1$ is not normal in $U$: $1 + E_{23} \in P_1$, and $(1 + E_{23})^{1 + E_{34}} = 1 + E_{23} + E_{24} \notin P_1$. So $N(P_1)$ is a proper subgroup containing $M_1$, and since $M_1$ has index $2$, $N(P_1) = M_1$; then $N(M_1) = U$. The tower has orders $4, 16, 32, 64$.

(c) No. Let $w = 1 + E_{12}$, of order $2$. For $g \in U$, write $E_{12} = e_1 e_2^{\mathsf T}$ with $e_1, e_2$ the first two unit column vectors. Then $g^{-1} E_{12}\, g = (g^{-1} e_1)(e_2^{\mathsf T} g)$. Here $g^{-1} e_1 = e_1$, because the first column of the unitriangular matrix $g^{-1}$ is $e_1$, and $e_2^{\mathsf T} g = (0, 1, g_{23}, g_{24})$ is the second row of $g$. So

$$w^g = 1 + E_{12} + g_{23} E_{13} + g_{24} E_{14} .$$

The conjugates of $w$ are therefore exactly the four matrices $1 + E_{12} + \alpha E_{13} + \beta E_{14}$ with $\alpha, \beta \in \mathbb{F}_2$, and $C_U(w)$ is the set of $g$ with $g_{23} = g_{24} = 0$. So the normal closure of $\langle w \rangle$ is $\langle 1 + E_{12}, 1 + E_{13}, 1 + E_{14} \rangle$, the $8$ matrices whose only non-zero entries off the diagonal are in the first row. That group is abelian, so $\langle w \rangle$ is normal in it, and the defect of $\langle w \rangle$ is $2$. But $N(\langle w \rangle) = C_U(w)$, since $\langle w \rangle$ has order $2$, and $C_U(w)$ is the set of $16$ matrices with $a_{23} = a_{24} = 0$, which is not normal: $1 + E_{34}$ lies in it and $(1 + E_{34})^{1 + E_{23}} = 1 + E_{24} + E_{34}$ does not. Let $M_2$ be the set of $32$ matrices with $a_{23} = 0$, a subgroup for the same reason as $M_1$ in (b). It contains $C_U(w)$ with index $2$, so it normalises $C_U(w)$; and $N(C_U(w))$ is proper, so it equals $M_2$, whose normaliser is $U$. The tower has orders $2, 16, 32, 64$: three steps for a subgroup of defect $2$. The tower always takes at least as many steps as the defect, since it is itself a subnormal chain; it can take more.

(d) A computer count of the $46$ cyclic subgroups gives:

| Cyclic subgroups | How many | Defect | Steps of the tower |
|---|---|---|---|
| trivial | $1$ | $1$ | $1$ |
| $Z_1 = \langle 1 + E_{14} \rangle$ | $1$ | $1$ | $1$ |
| order $2$, not central | $14$ | $2$ | $2$ |
| order $2$, not central | $12$ | $2$ | $3$ |
| order $4$ | $6$ | $2$ | $2$ |
| order $4$ | $12$ | $3$ | $3$ |

*Pattern.* Sort a generator by its first superdiagonal $(a_{12}, a_{23}, a_{34})$. The cyclic subgroups of defect $3$ are exactly the $12$ of order $4$ whose generators have first superdiagonal $(1, 1, 0)$, $(0, 1, 1)$ or $(1, 1, 1)$: the generator has $a_{23} = 1$ and $(a_{12}, a_{34}) \ne (0, 0)$. The $12$ subgroups whose tower is longer than their defect are exactly the subgroups of order $2$ whose generator has first superdiagonal $(1, 0, 0)$, $(0, 0, 1)$ or $(1, 0, 1)$, like $w$.

*What else a reader might find.* In $D_4$ and $D_8$ every subgroup has defect equal to the number of steps of its tower (Exercise 2); $U$ is the first group in this lesson where they differ. The tower measures how fast one can climb using the largest possible step each time; the defect measures the shortest climb, and the closure series, which descends from the top, finds it.

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** The superdiagonal filtration of $U$ is [[grp.nilpotent.unitriangular-nilpotent]]; its lower factors are computed in [[grp.nilpotent.eg-factors-of-unitriangular-four]]. The closure series as the fastest descent is [[grp.series.normal-closure-series]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.normaliser-condition.17 form=prove marking=judged level=4 check=attacked -->
**Exercise 17.** Let $G$ be a nilpotent group, possibly infinite, and $H$ a subgroup of finite index $n$.

(a) Prove that $H$ contains a normal subgroup $K$ of $G$ of finite index such that $G/K$ has exponent dividing $n$.
(b) Prove that every prime dividing $[G : K]$ divides $n$.
(c) Show that (b) can fail when $G$ is not nilpotent, for every choice of a normal subgroup $K \le H$ of finite index.

<details>
<summary>Solution</summary>

(a) Let $K = \bigcap_{g \in G} g H g^{-1}$, the core of $H$. Letting $G$ act on the $n$ left cosets of $H$ by left multiplication gives a homomorphism $G \to S_n$ whose kernel is $K$ ([[grp.actions.n-factorial]]), so $K$ is normal and $[G : K] \le n!$. Let $x \in G$. For each $g \in G$, the element $g^{-1} x g$ satisfies $(g^{-1} x g)^n \in H$ by [[grp.nilpotent.powers-land-in-subgroups-of-finite-index]], that is $g^{-1} x^n g \in H$, that is $x^n \in g H g^{-1}$. So $x^n \in K$, and every element of $G/K$ has order dividing $n$.

(b) $G/K$ is finite. If a prime $q$ divides $|G/K|$, then $G/K$ has an element of order $q$ ([[grp.actions.cauchy]]), and $q$ divides $n$ by (a).

(c) In $S_3$ let $H = \langle (1\,2) \rangle$, of index $n = 3$. Its conjugates are the three subgroups generated by transpositions, which meet in $1$; so the only normal subgroup of $S_3$ inside $H$ is $1$, of index $6$, and $2$ divides $6$ but not $3$. $\blacksquare$

The point of (b): in a nilpotent group, a subgroup of index a power of $p$ contains a normal subgroup of index a power of $p$. For finite nilpotent groups this can also be seen from the decomposition into Sylow subgroups.

**Techniques.** [[tech.act-on-cosets]].

**Where else.** The core and the bound $n!$ are [[grp.actions.n-factorial]]. For finite nilpotent groups, (b) also follows from [[grp.nilpotent.subgroups-split-over-primes]].

</details>

## Techniques in this lesson

**[[tech.choose-an-extremal-object]]: take a largest or smallest object of a kind and show it has the property, since otherwise a better one could be built.** Used in Proofs A and B of the normaliser condition (the largest $i$ with $Z_i \le H$, the least $i$ with $\gamma_i \le H$), in the proof that a maximal abelian normal subgroup is self-centralising (an element of the centraliser outside $A$ would enlarge $A$), and in Exercises 11 and 15 (a proper subgroup of largest order containing a given one is maximal). Where else: [[grp.nilpotent.normal-meets-centre.proof-first-upper-term-meeting-n]]; [[grp.nilpotent.fitting-self-centralising]].

**[[tech.pass-to-quotient-by-centre]]: prove the statement for $G/Z(G)$, of smaller class, and lift.** Used in Proof C of the normaliser condition. Where else: [[grp.nilpotent.p-groups-nilpotent.proof-induct-on-order-through-the-centre]]; [[grp.nilpotent.lower-centralises-upper.proof-induct-through-the-centre]].

**[[tech.lift-from-a-quotient]]: solve in $G/N$ and take preimages.** Used in Proof C of the normaliser condition, in Proof A on maximal subgroups (the subgroups of $G/M$), and in Proof B on supplements ($G'M/M = (G/M)'$). Where else: [[grp.nilpotent.central-quotient-criterion]]; [[grp.nilpotent.frattini-of-quotient]].

**[[tech.multiply-by-a-normal-subgroup]]: form $H N$ with $N$ normal.** Used in both proofs of subnormality and in Exercise 5 (the chains $H Z_i$ and $H \gamma_i$), and in Proof B on maximal subgroups ($M G'$). Where else: [[grp.series.subnormal-times-normal]]; [[grp.nilpotent.fitting-theorem]].

**[[tech.supplement-a-maximal-subgroup]]: a normal subgroup not inside a maximal subgroup $M$ supplements it.** Used in Proof B on maximal subgroups, with $G'$ as the normal subgroup. Where else: [[grp.nilpotent.frattini-subgroup.proof-maximal-subgroup-avoiding-x]]; [[grp.nilpotent.wielandt-derived-in-frattini]].

**[[tech.climb-by-normalisers]]: climb from $H$ through $N_G(H)$, $N_G(N_G(H))$, … to $G$.** Used in part 2 of the theorem on subnormality and in Exercise 14. Where else: [[grp.pgroups.subgroups-subnormal]]; [[grp.pgroups.normalisers-grow]].

**[[tech.induct-along-a-series]]: induct on the position in a series, handling one factor at each step.** Used in Proof A on supplements (down the lower series) and in the proof of the theorem on powers (down a subnormal chain). Where else: [[grp.nilpotent.central-series.proof-squeeze-any-central-series]]; [[grp.nilpotent.chief-factors-central]].

**[[tech.abelianise]]: push the question into $G/G'$.** Used in the corollary on generators and in Exercises 7 and 8. Where else: [[grp.pgroups.burnside-basis]]; [[grp.nilpotent.cyclic-abelianisation]].

**[[tech.take-a-self-centralising-normal-subgroup]]: choose a maximal abelian normal subgroup $A$; then $G/A$ acts faithfully on $A$.** Used in the theorem on maximal abelian normal subgroups and in Exercise 10. Where else: [[grp.pgroups.maximal-normal-abelian-self-centralising]]; [[grp.nilpotent.quotient-by-fitting-embeds]].

**[[tech.count-by-successive-choices]]: count the options at each step and multiply.** Used in part 3 of the theorem on maximal abelian normal subgroups: at most $p^{j-1}$ images for the $j$-th generator. Where else: [[grp.linear.order-of-gl]]; [[grp.pgroups.elementary-abelian-automorphisms]].

**[[tech.count-fixed-points-mod-p]]: a $p$-group acting on a finite set has as many fixed points as the size of the set, modulo $p$.** Used in Exercise 4(b). Where else: [[grp.pgroups.normalisers-grow.proof-fixed-cosets]]; [[grp.pgroups.centre-nontrivial]].

**[[tech.act-on-cosets]]: the action on the cosets of $H$ has the core of $H$ as kernel.** Used in Exercise 17. Where else: [[grp.actions.n-factorial]]; [[grp.actions.smallest-prime-index]].

**[[tech.frattini-argument]]: $G = M N_G(P)$ for $M$ normal and $P$ Sylow in $M$.** Used in Exercise 15. Where else: [[grp.nilpotent.finite-characterisation.proof-frattini-argument-on-a-maximal-subgroup]]; [[grp.nilpotent.frattini-nilpotent.proof-frattini-argument-on-a-sylow-subgroup]].

**[[tech.search-the-small-groups-first]]: test on $S_3$, $D_4$, $Q_8$, $A_4$, … in turn.** Used in Exercises 3, 6 and 9, and behind every witness among the false statements. Where else: [[grp.nilpotent.false-solvable-implies-nilpotent]]; [[grp.series.false-every-subgroup-subnormal]].

**[[tech.test-against-infinite-groups]]: check whether the statement survives in a Prüfer group or the infinite dihedral group.** Used in Exercises 11 and 12, and in the false statement on the locally dihedral $2$-group. Where else: [[grp.nilpotent.false-infinite-p-groups-nilpotent]]; [[grp.nilpotent.false-frattini-supplement-infinite]].

**[[tech.tabulate-and-guess]]: compute a run of cases, tabulate, and look for a pattern.** Used in Exercise 16. Where else: [[x.grp.nilpotent.normaliser-condition.02]] supplies the table that Exercise 16 contrasts with; [[grp.nilpotent.eg-order-sixteen-by-class]].

Exercises 1, 2 and 13 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the theorems use.** Only central series: the element criterion for the upper series, $\gamma_{i+1} = [\gamma_i, G]$ for the lower series, and the fact that a non-trivial normal subgroup of a nilpotent group meets the centre ([[grp.nilpotent.normal-meets-centre]]). Nothing is assumed finite except in part 3 of the theorem on maximal abelian normal subgroups.
- **How they depend on each other.** The normaliser condition follows from subnormality (the first step of a subnormal chain without repetition is a larger subgroup normalising $H$), and the theorem on powers and Proof B on supplements use subnormality. Maximal subgroups are normal either through the normaliser condition (Proof A) or through the theorem on supplements (Proof B).
- **What they generalise.** The theorems on $p$-groups [[grp.pgroups.normalisers-grow]], [[grp.pgroups.maximal-subgroups]], [[grp.pgroups.subgroups-subnormal]], [[grp.pgroups.homomorphism-onto-c-p]] and [[grp.pgroups.maximal-normal-abelian-self-centralising]] are the cases of prime power order, with the same proofs once the centre is replaced by the upper central series.
- **What uses them.** The next lesson, [[lesson.grp.nilpotent.finite-characterisation]], proves that for finite groups each of the normaliser condition, subnormality of all subgroups and normality of all maximal subgroups is equivalent to nilpotency; Exercise 15 previews one step. Wielandt's theorem that a finite group is nilpotent exactly when $G' \le \Phi(G)$ ([[grp.nilpotent.wielandt-derived-in-frattini]]) restates "every maximal subgroup contains $G'$". The corollary on generators is the nilpotent form of [[grp.nilpotent.generators-modulo-frattini]] and gives [[grp.nilpotent.cyclic-abelianisation]].
- **The same idea elsewhere.** The proof that a maximal abelian normal subgroup is self-centralising is the proof, one level up, that the Fitting subgroup of a finite solvable group contains its centraliser ([[grp.nilpotent.fitting-self-centralising]]).
- **What they are easily confused with.** Subnormal is not normal ([[grp.nilpotent.false-subgroups-of-nilpotent-normal]]); a maximal abelian subgroup is not a maximal abelian normal subgroup ([[grp.nilpotent.false-maximal-abelian-subgroup-normal]]); the defect is not the number of steps of the tower (Exercise 16); and solvable groups have none of these properties ([[grp.nilpotent.false-normaliser-condition-in-solvable]]). For infinite groups the converses fail ([[grp.nilpotent.false-normaliser-condition-implies-nilpotent]]); the classes of groups beyond the nilpotent ones are outlined in [[grp.nilpotent.beyond-nilpotent]].
- No connection was looked for outside group theory.

## Check record

**Attack, round 1 (5 December 2026).** A second agent, given only the lesson, read the whole of it: all 51 units, the front matter, the preamble, the Techniques and Connections sections and this record. It re-derived every proof and solution and recomputed every finite claim by brute force in its own scripts. It raised 16 objections: 1 error, 3 gaps, 4 unclear, 8 nits. All 16 were fixed; none is open, and no unit is disputed.

1. `grp.nilpotent.abelian-normal-self-centralising.proof-central-element-of-the-quotient`, unclear. The remark after the proof said that the map $Ag \mapsto (x_1^g, \dots, x_a^g)$ is a "restriction" of the embedding of part 2 to the automorphisms that "stabilise the chain", and that at most $p^{a(a-1)/2}$ automorphisms do so; under the natural reading (each $A_j$ mapped to itself) the bound is false, for instance for $C_3 \times C_3$. *Fixed:* the remark now defines the set $S$ of automorphisms that map each $A_j$ to itself and induce the identity on each factor $A_j/A_{j-1}$, proves $|S| \le p^{a(a-1)/2}$, shows that the conjugation map, injective because $C_G(A) = A$, sends $G/A$ into $S$, and gives the $C_3 \times C_3$ example (12 automorphisms) to show that both conditions are needed.
2. `x.grp.nilpotent.normaliser-condition.12`, error. The solution wrote $\gamma_i = \langle r^{2^{i-1}} \rangle$ for every $i$, which is wrong for $i = 1$. *Fixed:* $\gamma_1 = D_\infty$ and $\gamma_i = \langle r^{2^{i-1}} \rangle$ for $i \ge 2$.
3. `grp.nilpotent.eg-s4-maximal-subgroup-of-index-four`, gap. The unit claimed that all three conclusions of the theorem fail but showed only two. *Fixed:* it now shows $S_4' = A_4$, of order $12$, which the subgroup of order $6$ does not contain; the script asserts it.
4. `grp.nilpotent.maximal-subgroups-normal`, unclear. The commentary said "both conclusions" of a theorem with three. *Fixed:* "all three conclusions".
5. `grp.nilpotent.false-supplement-of-derived-without-nilpotent`, gap. The step "$H$ is not subnormal, so no proper normal subgroup contains it" is not a valid inference in general. *Fixed:* the unit now says that the normal closure of $H$ is $S_3$, since the conjugates of $(1\,2)$ are the three transpositions, so no proper normal subgroup contains $H$; non-subnormality follows. The script asserts the closure and the two proper normal subgroups.
6. `x.grp.nilpotent.normaliser-condition.16`, gap. In (b) and (c) the towers, the set of conjugates of $w$ and $C_U(w)$ were stated without argument. *Fixed:* (c) now derives $w^g = 1 + E_{12} + g_{23} E_{13} + g_{24} E_{14}$ from the first column of $g^{-1}$ and the second row of $g$, and identifies $N(C_U(w))$ as the subgroup of order $32$ with $a_{23} = 0$; (b) now derives a formula for $x^g$, finds $N(\langle x \rangle)$ (the $16$ matrices with $a_{24} = a_{34} = 0$) and its normaliser (the $32$ with $a_{34} = 0$). The script asserts both formulas for all $64$ elements and the three normalisers.
7. `x.grp.nilpotent.normaliser-condition.09`, unclear. A rule-marked exercise with several valid answers did not say what is accepted; in (b) $Q_8$ is as good as $D_4$. *Fixed:* the answer gives $D_4$ or $Q_8$ in (b), and a paragraph says what a marker accepts and checks in each part. The script asserts that exactly $D_4$ and $Q_8$, among the five groups of order $8$, qualify.
8. `x.grp.nilpotent.normaliser-condition.07`, nit. Part (b) has many correct generating sets and gave one "for instance". *Fixed:* the answer states the accepted rule (three matrices with linearly independent first superdiagonals), and the solution proves it; the script checks the rule over all $64^3$ triples.
9. `x.grp.nilpotent.normaliser-condition.10`, nit. The answer line gave only part (b). *Fixed:* it now gives part (a) too ($p^3$).
10. `grp.nilpotent.subgroups-subnormal.proof-multiply-by-the-lower-series`, unclear. The last sentence of the comparison mixed two routes to subnormality. *Fixed:* it now says that part 2 gives the tower as a subnormal chain of at most $c$ steps (not the chain $H Z_i$), and that for a finite group the normaliser condition alone gives subnormality without the bound $c$.
11. `x.grp.nilpotent.normaliser-condition.14`, nit. Letters $m$ and $j$ were used with two meanings. *Fixed:* the exponents in (a) and (b) are now $u$ and $v$.
12. `grp.nilpotent.false-maximal-abelian-subgroup-normal`, nit. The case of an abelian group of order $8$ was not mentioned. *Fixed:* one sentence added.
13. `grp.nilpotent.eg-maximal-abelian-normal-in-heisenberg`, nit. Two cited units were not in `assumes`. *Fixed:* `grp.zoo.heisenberg-p` and `grp.nilpotent.eg-order-p-cubed` are now assumed, with reasons.
14. Front matter, nit. The reason for `grp.series.normal-closure-series` named the pair, which claims no defect, and the reason of the connection from the theorem on powers named the chain $H Z_i$, which that proof does not use. *Fixed:* both reasons corrected.
15. `grp.nilpotent.abelian-normal-self-centralising`, nit. With $x^g = g^{-1} x g$, the map $g \mapsto (x \mapsto x^g)$ reverses products, and part 2 did not say which map it meant. *Fixed:* part 2 and its proof now name the map $g \mapsto (y \mapsto g y g^{-1})$ and say why the other one is not a homomorphism.
16. Notation, nit. Several units wrote $N(H)$ without the group. *Fixed:* the preamble now says that $N(H)$ means $N_G(H)$ when $G$ is clear.

**Attack, round 2 (5 December 2026).** A second agent, given the lesson and the list of units changed after round 1, examined the front matter, the preamble, the Check record and the 14 units changed in the fix: `grp.nilpotent.maximal-subgroups-normal`, `grp.nilpotent.abelian-normal-self-centralising`, its proof `grp.nilpotent.abelian-normal-self-centralising.proof-central-element-of-the-quotient`, `grp.nilpotent.subgroups-subnormal.proof-multiply-by-the-lower-series` with the comparison paragraph after it, `grp.nilpotent.eg-s4-maximal-subgroup-of-index-four`, `grp.nilpotent.false-maximal-abelian-subgroup-normal`, `grp.nilpotent.false-supplement-of-derived-without-nilpotent`, and Exercises 7, 9, 10, 12, 14 and 16. These include every unit that had an error or a gap in round 1. It re-derived the changed arguments and recomputed their finite claims by brute force in its own scripts; it found the four round-1 errors and gaps fixed. It raised 6 objections: 1 gap, 1 unclear, 4 nits. All 6 were fixed; none is open, and no unit is disputed.

- R2.1. `grp.nilpotent.eg-s4-maximal-subgroup-of-index-four`, gap. Three claims were stated without reason: that the stabiliser of $4$ is not normal, that $A_4$ is the only subgroup of order $12$ (on which maximality rests), and that the eight $3$-cycles generate $A_4$. *Fixed:* the unit is now a list with a reason for each claim. A subgroup of order $12$ has index $2$, so it contains every square, hence the eight $3$-cycles; these generate a subgroup of $A_4$ with at least $9$ elements, which is $A_4$ by Lagrange's theorem; this gives both the uniqueness and the generation. Conjugation by $(3\,4)$ sends the subgroup to the stabiliser of $3$, so it is not normal, and maximality then makes it its own normaliser. The script now asserts the squares, the conjugate and the transposition $(1\,4)$ that tells the two stabilisers apart.
- R2.2. `x.grp.nilpotent.normaliser-condition.10`, unclear. The exercise was marked `form=compute marking=rule`, but part (a) asks for a proof, which no rule can mark, and the answer line for (a) only restated the claim. *Fixed:* the unit is now `form=prove marking=judged`. Part (a) stays a proof, and the solution gives it in full, now with the remark that $a(a+1)/2$ increases with $a$. The answer line gives only part (b), whose values are unique. The lesson still has exercises in all eight forms, six of which are rule-marked forms.
- R2.3. `x.grp.nilpotent.normaliser-condition.07`, nit. Part (a) is rule-marked, and its answer can be worded in many ways, but the solution did not say what a marker accepts. *Fixed:* the answer now says that any rule picking out exactly the same pairs is accepted, gives an example of another wording, and says that the marker checks it against the four cosets of $\langle r^2 \rangle$. The script already checks the rule over all $256$ pairs.
- R2.4. `x.grp.nilpotent.normaliser-condition.12`, nit. In "Where else", "its finite quotients $D_{2^k}$" read as if every finite quotient of $D_\infty$ were a $D_{2^k}$, and the same sentence named the quotient $D_3$. *Fixed:* it now says "its finite quotients of the form $D_{2^k}$" and names the normal subgroups that give $D_{2^k}$ and $D_3$.
- R2.5. `x.grp.nilpotent.normaliser-condition.16`, nit. In (a), "a subgroup $C \le Z_j$ has defect at most $j$" is false for $j = 0$: $C = 1$ has defect $1$, as the table in (d) records, and the argument needs $j \ge 1$. *Fixed:* the claim now begins "For $j \ge 1$".
- R2.6. Front matter, nit. Three `assumes` reasons left out uses made by changed units. Step 1 of part 3 of the proof on maximal abelian normal subgroups cites Lagrange's theorem. The comparison after Proof B of subnormality cites $\gamma_{c+1-k} \le Z_k$ from `grp.nilpotent.central-series`. Exercise 7(a) takes $D_8' = \langle r^2 \rangle$, and Exercise 2 the class of $D_8$, from `grp.nilpotent.dihedral-nilpotent`. *Fixed:* the three reasons are extended. (Exercise 9 names the class of $D_8$ only in its "Where else" and does not cite the unit for it, so it is not added to the reason.)

**Script.** `checks/normaliser_condition.py` builds every group concretely, as permutations ($S_3$, $A_4$, $S_4$, $A_5$, the dihedral groups, $C_4 \times C_2$, $C_2^3$, $C_8$) or as matrices over $\mathbb{F}_2$, $\mathbb{F}_3$ or $\mathbb{F}_5$ ($Q_8$ and $SL_2(\mathbb{F}_3)$ inside $GL_2(\mathbb{F}_3)$, the unitriangular groups), with the lesson's conventions for commutators and conjugates, and computes normalisers, towers, normal closure series (hence defects), centralisers and series by brute force. It asserts:

- for the pair: the three normalisers in $D_8$ and their orders, the conjugates of $s$, the upper central series of $D_8$ and the equalities $N_1 = H Z_1$, $N_2 = H Z_2$, the commutator $[s, r^2] = r^4$, and the self-normalising subgroup of $S_3$;
- for the examples on $D_4$, on the groups of order $8$, on $D_4$ and $Q_8$, on $S_3$ and $A_4$, and on $S_4$: every subgroup, normaliser, tower, defect, maximal subgroup and centraliser named, and the five groups of order $8$ are checked to be pairwise non-isomorphic;
- for the false statements on $D_4$, $S_3$, $D_8$, $A_5$ and $SL_2(\mathbb{F}_3)$: that each witness meets the hypotheses and fails the conclusion, with every element and subgroup named; that no group of order $8$ is a witness to the false statements on towers and on maximal abelian subgroups;
- for the non-example in $S_4$: also that $S_4' = A_4$ is not inside the subgroup of order $6$, that the eight $3$-cycles generate $A_4$, that the subgroup of order $12$ contains every square and each $3$-cycle is the square of its inverse, and that conjugation by $(3\,4)$ sends the stabiliser of $4$ to the stabiliser of $3$, which contains $(1\,4)$ while the stabiliser of $4$ does not; for the false statement on supplements in $S_3$: also that $\gamma_2 = \gamma_3 = A_3$, that the normal closure of $\langle (1\,2) \rangle$ is $S_3$, and that the proper normal subgroups $1$ and $A_3$ contain no transposition;
- the answers of Exercises 1, 2, 6, 7, 9 and 16, including for Exercise 7 the rule for generating pairs of $D_8$, checked over all $256$ pairs, and the rule for generating triples of $U$, checked over all $64^3$ triples; for Exercise 9 that exactly $D_4$ and $Q_8$, among the five groups of order $8$, have more than one abelian subgroup of the largest order; and for Exercise 16 every matrix computed in the solution, the formulas for $x^g$ and $w^g$ for all $64$ elements $g$, the normalisers in both towers, and the table of the $46$ cyclic subgroups.

It also asserts instances only, which do not earn the mark `script` for the units concerned: the Heisenberg example for $p = 2, 3, 5$; Exercise 3(c) for every subgroup of index $4$ in $D_4$, $Q_8$, $C_4 \times C_2$ and $D_8$, and parts (a), (b), (d); the arithmetic of Exercise 10; Exercise 14 for $k = 1, 2, 3, 4, 5$; the theorem on powers and Exercises 17(a) and 17(b) for every subgroup of $D_8$ and of the five groups of order $8$; Exercise 17(c) for $S_3$; for the false statement on the locally dihedral $2$-group, the computation of its finite pieces inside $D_{32}$; and the count of $12$ automorphisms of $C_3 \times C_3$ in the remark after the proof on maximal abelian normal subgroups.

**Not checked by the script.** The proofs; every statement about infinite groups (the locally dihedral $2$-group, the Prüfer group in Exercise 11, $D_\infty$ in Exercise 12); the general arguments of Exercises 4, 5, 8, 13, 14, 15 and 17.
