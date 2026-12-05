---
id: lesson.grp.nilpotent.p-groups-nilpotent
title: Finite p-groups are nilpotent, and how long the series can be
cluster: grp.nilpotent
state: draft
assumes:
  - id: grp.pgroups.centre-nontrivial
    reason: Proofs A and B of the main theorem use that a non-trivial finite p-group, and so every non-trivial quotient of one, has non-trivial centre.
  - id: grp.pgroups.order-p-squared
    reason: Exercise 5 uses that a group of order p^2 is abelian, to show that a central quotient of order p^2 forces class 2.
  - id: grp.pgroups.p-group
    reason: The Statements take from it the definition of a p-group by element orders, which the false statement on infinite p-groups and Exercise 11 use, and its agreement with the definition by the order for finite groups.
  - id: grp.nilpotent.upper-central-series
    reason: Proof B of the main theorem, the first proof of the class bound, the theorem on maximal class and Proof B of the dihedral theorem climb the upper central series, Z_(i+1)/Z_i = Z(G/Z_i).
  - id: grp.nilpotent.lower-central-series
    reason: The second proof of the class bound, the first proof of the unitriangular theorem and the second proof of the theorem on chief factors descend the lower central series, gamma_(i+1) = [gamma_i, G].
  - id: grp.nilpotent.nilpotent-group
    reason: The definitions of a nilpotent group and of its class, which is the length of the upper and of the lower central series.
  - id: grp.nilpotent.central-quotient-criterion
    reason: Proof A and the second proof of the unitriangular theorem lift nilpotency from a quotient by a central subgroup, with the class going up by at most one.
  - id: grp.nilpotent.central-series
    reason: The preamble takes from it that the upper and the lower series have the same length; Statements 2 and 3 of the theorem on maximal class and Exercise 15 use the inclusion of gamma_(c+1-k) in Z_k.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: The first proof of the class bound uses that a group whose quotient by the centre is cyclic is abelian.
  - id: grp.sylow.sylow-of-gl
    reason: Proof C uses that the upper unitriangular matrices form a Sylow p-subgroup of GL_N(F_p).
  - id: grp.sylow.containment
    reason: Proof C places the image of G inside some Sylow p-subgroup of GL_N(F_p).
  - id: grp.sylow.conjugacy
    reason: Proof C moves that Sylow subgroup onto the unitriangular one by a conjugation.
  - id: grp.permutations.cayley
    reason: Proof C starts from the embedding of G in the permutations of its own elements.
  - id: grp.actions.fixed-point-congruence
    reason: Exercise 16 replaces the Sylow theorems in Proof C by a fixed vector found with this congruence.
  - id: grp.nilpotent.closure-properties
    reason: Proof C and Exercise 4 use that subgroups of nilpotent groups are nilpotent; the second proof of the unitriangular theorem uses subgroups and finite direct products; the first proof of the theorem on chief factors uses quotients.
  - id: grp.nilpotent.normal-meets-centre
    reason: The first proof of the theorem on chief factors uses that a non-trivial normal subgroup of a nilpotent group contains a non-trivial central element.
  - id: grp.pgroups.normal-meets-centre
    reason: The induction in the theorem on maximal class uses that a non-trivial normal subgroup of a finite p-group contains a non-trivial central element.
  - id: grp.nilpotent.series-terms-characteristic
    reason: The induction in the theorem on maximal class uses that gamma_i(G/N) = gamma_i(G)N/N.
  - id: grp.series.chief-series
    reason: The theorem on chief factors is stated for chief series, which every finite group has.
  - id: grp.pgroups.cyclic-iff-one-maximal
    reason: The second proof of the class bound uses that a finite p-group whose abelianisation is cyclic is itself cyclic.
  - id: grp.pgroups.centre-index-at-least-p-squared
    reason: Exercise 10(a) uses that the centre of a non-abelian finite p-group does not have index p.
  - id: grp.pgroups.class-two-identities
    reason: Exercise 14 uses that in a group of class 2 the commutator is bilinear and [x^m, y] = [x, y]^m.
  - id: grp.pgroups.maximal-subgroups
    reason: Exercise 13(a) uses that a subgroup of index p in a finite p-group is normal.
  - id: grp.pgroups.order-p-cubed
    reason: Exercise 1(b) and the example on groups of order p^3 take the list of the five groups of order p^3.
  - id: grp.pgroups.order-16-list
    reason: The example of the fourteen groups of order 16 takes the list of those groups as known.
  - id: grp.pgroups.dihedral-quaternion-semidihedral
    reason: Consequence 2 of the dihedral theorem and the example of maximal class of order 16 take the dihedral, semidihedral and generalised quaternion groups and their relations from there.
  - id: grp.zoo.dn
    reason: Proof B of the dihedral theorem and Exercise 4 recognise a dihedral group from an element of order m inverted by an involution outside the subgroup it generates.
  - id: grp.zoo.heisenberg-p
    reason: The example on groups of order p^3 takes from it that U_3(F_p) has exponent p for odd p.
  - id: grp.solvable.derived-subgroup
    reason: Proof A of the dihedral theorem uses that G' lies in every normal subgroup with abelian quotient.
  - id: grp.solvable.commutator
    reason: The second proof of the theorem on chief factors uses the identity [xk, g] = [x, g]^k [k, g].
  - id: grp.nilpotent.series-of-products
    reason: Exercise 2 uses that the centre, the derived subgroup and the class of a direct product come from those of the factors.
  - id: grp.actions.class-equation
    reason: Exercise 10 counts conjugacy classes by their sizes, each the index of a centraliser.
  - id: grp.foundations.order-of-power
    reason: Proof A of the dihedral theorem, Exercise 4 and the claim on prime order in the theorem on chief factors use the order of a power of an element.
  - id: grp.homs.correspondence
    reason: Statement 4 of the theorem on maximal class, the first proof of the theorem on chief factors and Exercise 12 pass between normal subgroups of G containing N and normal subgroups of G/N.
  - id: grp.sylow.sylow-of-sn
    reason: Exercise 13(b) takes the shape of a Sylow p-subgroup of the symmetric group of degree p^2.
  - id: grp.products.wreath-product
    reason: Exercise 11 builds its witness as a restricted wreath product.
techniques: [tech.pass-to-quotient-by-centre, tech.induct-on-the-order, tech.rule-out-cyclic-central-quotient, tech.realise-inside-a-concrete-group, tech.count-fixed-points-mod-p, tech.filter-by-superdiagonals, tech.subdirect-embedding, tech.commute-down-a-normal-subgroup, tech.commutator-map-is-a-homomorphism, tech.compute-with-central-commutators, tech.take-a-minimal-normal-subgroup, tech.lift-from-a-quotient, tech.search-the-small-groups-first, tech.do-linear-algebra-over-fp]
connections:
  - from: grp.nilpotent.p-groups-nilpotent
    rel: uses
    to: grp.pgroups.centre-nontrivial
    reason: Proofs A and B need a non-trivial centre in every non-trivial quotient G/Z_i, and that is the theorem applied to the finite p-group G/Z_i.
  - from: grp.nilpotent.p-groups-nilpotent.proof-embed-in-unitriangular-matrices
    rel: uses
    to: grp.nilpotent.unitriangular-nilpotent
    reason: Proof C embeds G in the group of unitriangular matrices of size |G| over F_p and borrows its nilpotency.
  - from: grp.nilpotent.finite-characterisation
    rel: uses
    to: grp.nilpotent.p-groups-nilpotent
    reason: A finite group that is the direct product of its Sylow subgroups is nilpotent because each factor is a finite p-group, hence nilpotent, and a finite direct product of nilpotent groups is nilpotent.
  - from: grp.nilpotent.false-infinite-p-groups-nilpotent
    rel: contrasts-with
    to: grp.nilpotent.p-groups-nilpotent
    reason: In the locally dihedral 2-group the upper central series increases strictly at every step and still never reaches the group; finiteness is what ends the chain in Proof B.
  - from: grp.nilpotent.class-bound-for-p-groups.proof-top-factor-is-not-cyclic
    rel: same-idea-as
    to: grp.pgroups.centre-index-at-least-p-squared
    reason: Both apply the fact that a non-trivial cyclic quotient by the centre is impossible; the class bound applies it to G/Z_(c-2) instead of to G.
  - from: grp.nilpotent.dihedral-nilpotent
    rel: illuminates
    to: grp.pgroups.dihedral-quaternion-semidihedral
    reason: The lower series of a 2-group with a cyclic subgroup of index 2 is the chain of subgroups generated by r^((u-1)^(i-1)); it separates the three families with u = 3 mod 4 (maximal class) from the modular group, where u = 1 mod 4 and the class is 2.
  - from: grp.nilpotent.maximal-class-series
    rel: contrasts-with
    to: grp.nilpotent.false-upper-equals-lower
    reason: In a group of maximal class the two central series agree term by term below G; C_2 x D_4 shows that in general they need not.
  - from: x.grp.nilpotent.p-groups-nilpotent.12
    rel: generalises
    to: grp.pgroups.subgroups-of-every-order
    reason: Taking N = G in the exercise gives a normal subgroup of G of every order p^j with j at most n.
checks:
  scripts: [checks/p_groups_nilpotent.py]
  attack: {date: 2026-12-05, objections: 24, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 17 changed units and those with an error or gap"}
---

# Finite p-groups are nilpotent, and how long the series can be

Throughout, $p$ is a prime. The commutator is $[x, y] = x^{-1} y^{-1} x y$, and $x^y = y^{-1} x y$. The lower central series is $\gamma_1 = G$, $\gamma_{i+1} = [\gamma_i, G]$; the upper central series is $Z_0 = 1$, $Z_{i+1}/Z_i = Z(G/Z_i)$, so that $x \in Z_{i+1}$ exactly when $[x, g] \in Z_i$ for every $g \in G$. A group is nilpotent of class $c \ge 1$ when $Z_c = G$ and $Z_{c-1} \neq G$, equivalently $\gamma_{c+1} = 1$ and $\gamma_c \neq 1$ ([[grp.nilpotent.central-series]], [[grp.nilpotent.nilpotent-group]]); the trivial group, and only it, has class $0$. $D_n$ is the dihedral group of order $2n$, with a rotation $r$ of order $n$ and a reflection $s$, and $s^{-1} r s = r^{-1}$. The semidihedral group $SD_{2^n}$ and the generalised quaternion group $Q_{2^n}$ are named by their **order** $2^n$, unlike $D_n$ ([[grp.pgroups.dihedral-quaternion-semidihedral]]).

## Two cases first

<!-- unit: kind=pair id=grp.nilpotent.pair-d8-and-c2-x-d4 check=attacked,script -->
**Two non-abelian groups of order 16, climbed to the top.**

*Case 1: $D_8$, of order $16$.* Here $r$ has order $8$ and $s^{-1} r s = r^{-1}$, so $[r, s] = r^{-1} (s^{-1} r s) = r^{-2}$. A rotation $r^j$ commutes with $s$ only when $r^{-j} = r^j$, that is $j \in \lbrace 0, 4 \rbrace$, and no reflection commutes with $r$; so $Z_1 = Z(D_8) = \langle r^4 \rangle$, of order $2$. The quotient $D_8 / \langle r^4 \rangle$ is $D_4$, whose centre is generated by the image of $r^2$; so $Z_2 = \langle r^2 \rangle$, of order $4$. The quotient $D_8 / \langle r^2 \rangle$ has order $4$ and so is abelian; so $Z_3 = D_8$. The upper series climbs

$$1 < \langle r^4 \rangle < \langle r^2 \rangle < D_8, \qquad \text{orders } 1, 2, 4, 16 .$$

The lower series falls $D_8 > \langle r^2 \rangle > \langle r^4 \rangle > 1$, with orders $16, 4, 2, 1$. The class is $3$. The first two steps up each multiply the order by $2$; the last step multiplies it by $4$.

*Case 2: $C_2 \times D_4$, of order $16$.* Write $D_4 = \langle r, s \rangle$ with $r$ of order $4$, and $C_2 = \langle z \rangle$. The centre is $\langle z \rangle \times \langle r^2 \rangle$, of order $4$, and the quotient by it has order $4$, so is abelian. The upper series is $1 < C_2 \times \langle r^2 \rangle < G$, with orders $1, 4, 16$. The derived subgroup is $1 \times \langle r^2 \rangle$, of order $2$, and the lower series is $G > 1 \times \langle r^2 \rangle > 1$. The class is $2$.

**Prompt.** Both groups have order $2^4$ and neither is abelian. In each, how many steps does the upper series take to reach the group, and by what factor does each step multiply the order? What would have to happen for a group of order $16$ to have class $4$? What would have to happen for the upper series of a group of order $16$ to stop before reaching the group?

<details>
<summary>What the two cases share</summary>

In both, every step of the upper series multiplies the order by a power of $2$ greater than $1$: the series never stalls, because every quotient $G/Z_i$ with $Z_i \neq G$ is again a non-trivial $2$-group and so has a non-trivial centre. That is why both groups are nilpotent, and it is the first theorem below, [[grp.nilpotent.p-groups-nilpotent]].

In both, the **last** step multiplies the order by $4$, not by $2$. That is no accident. If the class $c$ is at least $2$ and $G/Z_{c-1}$ had order $2$, then $G/Z_{c-2}$ would be a group whose quotient by its centre is cyclic, hence abelian, and the series would have stopped one step earlier; and if $c = 1$, the only step multiplies the order by $16$. So in a group of order $2^4$ the top step multiplies the order by at least $4 = 2^2$; that leaves a factor of at most $2^2$ for the steps below it, so at most $2$ further steps, each multiplying by at least $2$, and the class is at most $3$; class $4$ is impossible. Both conclusions are the case $p = 2$, $n = 4$ of the class bound, [[grp.nilpotent.class-bound-for-p-groups]], proved below. $D_8$ uses all the room ($2, 2, 4$), and $C_2 \times D_4$ does not ($4, 4$). Groups that use all the room are said to have *maximal class*.

</details>

## Statements

A finite group is a *$p$-group* when its order is a power of $p$; for a group that may be infinite, a $p$-group is one in which every element has order a power of $p$, and for finite groups the two agree by Cauchy's theorem ([[grp.pgroups.p-group]]). The first two theorems are about **finite** $p$-groups, and their proofs say where finiteness is used.

<!-- unit: kind=theorem id=grp.nilpotent.p-groups-nilpotent check=attacked -->
**Theorem (finite $p$-groups are nilpotent).** Let $G$ be a group of order $p^n$, with $n \ge 0$. Then $G$ is nilpotent, of class at most $n$. More precisely, $Z_{i+1} \neq Z_i$ whenever $Z_i \neq G$, so $\lvert Z_i \rvert \ge p^i$ for every $i$ up to the class.

Three proofs follow, and they prove different parts. Proof B proves all three claims. Proof A proves that $G$ is nilpotent of class at most $n$. Proof C proves only that $G$ is nilpotent, with the weaker bound $p^n - 1$ on the class. The last claim, that the upper series strictly increases, is proved by Proof B alone.

<!-- unit: kind=theorem id=grp.nilpotent.class-bound-for-p-groups check=attacked -->
**Theorem (the class bound).** Let $G$ be a group of order $p^n$ with $n \ge 2$, and let $c$ be its class. Then $[G : Z_{c-1}] \ge p^2$: the last factor of the upper series has order at least $p^2$. Consequently $c \le n - 1$.

For $n = 1$ the group is cyclic of order $p$, of class $1 = n$, and for $n = 0$ it is trivial, of class $0$; so the bound $c \le n - 1$ really needs $n \ge 2$.

<!-- unit: kind=theorem id=grp.nilpotent.unitriangular-nilpotent check=attacked -->
**Theorem (unitriangular matrices).** Let $R$ be a commutative ring with $1 \neq 0$ and $n \ge 1$. Let $U = U_n(R)$ be the group of $n \times n$ upper unitriangular matrices over $R$: upper triangular, with every diagonal entry $1$. For $k \ge 1$ let

$$U^{(k)} = \lbrace 1 + a \in U : a_{ij} = 0 \text{ whenever } j - i < k \rbrace ,$$

the unitriangular matrices whose first $k - 1$ superdiagonals vanish. Then:

1. each $U^{(k)}$ is a normal subgroup of $U$, with $U^{(1)} = U$ and $U^{(k)} = 1$ for $k \ge n$;
2. $[U^{(i)}, U^{(j)}] \le U^{(i+j)}$ for all $i, j \ge 1$;
3. $\gamma_k(U) = U^{(k)}$ for every $k \ge 1$;
4. $U$ is nilpotent of class exactly $n - 1$.

The upper central series is $Z_k(U) = U^{(n-k)}$ for $0 \le k \le n - 1$; that is Exercise 15.

<!-- unit: kind=definition id=grp.nilpotent.maximal-class check=attacked -->
**Definition (maximal class).** A group of order $p^n$ with $n \ge 3$ has *maximal class* if its class is $n - 1$, the largest the class bound allows.

Groups of order $p^2$ have class $1 = n - 1$ as well, but they are abelian, and by convention they are not called groups of maximal class. The theorem below is stated for $n \ge 2$ all the same, because its proof passes through groups of order $p^2$.

<!-- unit: kind=theorem id=grp.nilpotent.maximal-class-series check=attacked -->
**Theorem (the series of a group of maximal class).** Let $G$ have order $p^n$ with $n \ge 2$ and class $n - 1$. Then:

1. $\lvert Z_i \rvert = p^i$ for $0 \le i \le n - 2$, and $Z_{n-1} = G$; in particular $\lvert Z(G) \rvert = p$ when $n \ge 3$;
2. $\lvert \gamma_i \rvert = p^{n-i}$ for $2 \le i \le n$; in particular $[G : G'] = p^2$;
3. $\gamma_i = Z_{n-i}$ for $2 \le i \le n$: below $G$, the two series are the same chain read in opposite directions;
4. every normal subgroup $N$ of $G$ with $[G : N] \ge p^2$ is one of the $\gamma_i$ with $i \ge 2$. So $G$ has exactly one normal subgroup of each order $p^k$ with $k \le n - 2$.

<!-- unit: kind=theorem id=grp.nilpotent.dihedral-nilpotent check=attacked -->
**Theorem (dihedral, semidihedral and quaternion groups).** Let $G$ be a finite group with a cyclic normal subgroup $A = \langle r \rangle$ of index $2$, and let $s \in G \setminus A$ with $s^{-1} r s = r^u$. Then

$$\gamma_i(G) = \langle r^{(u-1)^{i-1}} \rangle \quad \text{for every } i \ge 2 .$$

Consequently:

1. $\gamma_i(D_n) = \langle r^{2^{i-1}} \rangle$ for $n \ge 1$ and $i \ge 2$; $D_n$ is nilpotent if and only if $n$ is a power of $2$; and $D_{2^k}$ has class $k$ for $k \ge 1$, so it has maximal class for $k \ge 2$. ($D_1$, of order $2$, is abelian of class $1$.)
2. If $\lvert G \rvert = 2^n$ with $n \ge 3$ and $u \equiv 3 \pmod 4$, then $\gamma_i(G) = \langle r^{2^{i-1}} \rangle$ for $i \ge 2$ and $G$ has maximal class. This covers $D_{2^{n-1}}$ and $Q_{2^n}$ for $n \ge 3$ (with $u = -1$) and $SD_{2^n}$ for $n \ge 4$ (with $u = 2^{n-2} - 1$).

<!-- unit: kind=theorem id=grp.nilpotent.chief-factors-central check=attacked -->
**Theorem (chief factors).** Let $G$ be a finite group. A chief factor $H/K$ of $G$ (so $K < H$ are normal subgroups of $G$ with no normal subgroup of $G$ strictly between them, [[grp.series.chief-series]]) is *central* if $H/K \le Z(G/K)$, that is $[H, G] \le K$. The following are equivalent:

1. $G$ is nilpotent;
2. every chief factor of $G$ is central;
3. some chief series of $G$ has all its factors central.

When they hold, every chief factor of $G$ has prime order. In particular every chief factor of a finite $p$-group is central of order $p$.

Finiteness is used only to know that chief series exist and that a non-trivial finite group has an element of prime order.

## Proofs

<!-- unit: kind=proof id=grp.nilpotent.p-groups-nilpotent.proof-induct-on-order-through-the-centre of=grp.nilpotent.p-groups-nilpotent check=attacked -->
**Proof A that finite $p$-groups are nilpotent, of class at most $n$: induct on the order through the centre.**

*What it proves.* That $G$ is nilpotent of class at most $n$: the first two claims of the theorem. The last claim, that the upper series strictly increases, is proved by Proof B.

*Idea.* A non-trivial finite $p$-group has a non-trivial centre, so the quotient by the centre is a smaller $p$-group; it is nilpotent by induction, and nilpotency climbs back through a central subgroup with the class going up by at most one.

We prove, by strong induction on $n \ge 0$, that every group of order $p^n$ is nilpotent of class at most $n$. If $n = 0$ the group is trivial, of class $0$. Let $n \ge 1$, let $G$ have order $p^n$, and assume the claim for all orders $p^m$ with $m < n$. Since $G$ is a non-trivial finite $p$-group, its centre is non-trivial by [[grp.pgroups.centre-nontrivial]]. Finiteness is used here, and in the induction on the order itself. By Lagrange's theorem $\lvert Z(G) \rvert = p^k$ for some $k$ with $1 \le k \le n$. The quotient $G/Z(G)$ has order $p^{n-k}$ with $n - k < n$, so by the induction hypothesis it is nilpotent of class at most $n - k$. Since $Z(G)$ is central, [[grp.nilpotent.central-quotient-criterion]] (applied with $N = Z(G)$) shows that $G$ is nilpotent of class at most $n - k + 1 \le n$. $\blacksquare$

*Uses.* [[grp.pgroups.centre-nontrivial]], [[grp.nilpotent.central-quotient-criterion]], [[grp.cosets.lagrange]].
*Packaging.* Strong induction on the exponent $n$ of the order. Technique: [[tech.pass-to-quotient-by-centre]], an instance of [[tech.induct-on-the-order]].

<!-- unit: kind=proof id=grp.nilpotent.p-groups-nilpotent.proof-upper-series-cannot-stall of=grp.nilpotent.p-groups-nilpotent check=attacked -->
**Proof B: the upper central series cannot stall.**

*What it proves.* All three claims of the theorem.

*Idea.* Each step of the upper series is the centre of a quotient. While the series has not reached $G$, that quotient is a non-trivial finite $p$-group, so its centre is not trivial and the series strictly increases. A strictly increasing chain of subgroups of a finite group must end.

Let $G$ have order $p^n$ and let $i \ge 0$ with $Z_i \neq G$. Then $G/Z_i$ has order $[G : Z_i]$, a power of $p$ by Lagrange's theorem, and greater than $1$. By [[grp.pgroups.centre-nontrivial]] applied to the finite $p$-group $G/Z_i$, the centre $Z(G/Z_i)$ is non-trivial. By the definition of the upper series that centre is $Z_{i+1}/Z_i$, so $Z_{i+1} \neq Z_i$, and $[Z_{i+1} : Z_i] = \lvert Z(G/Z_i) \rvert$ is a power of $p$ greater than $1$, hence at least $p$.

Now suppose $Z_0, Z_1, \dots, Z_{m-1}$ are all different from $G$. Applying the previous paragraph to $i = 0, 1, \dots, m - 1$ gives

$$\lvert Z_m \rvert = [Z_1 : Z_0]\,[Z_2 : Z_1] \cdots [Z_m : Z_{m-1}] \ge p^m .$$

Since $\lvert Z_m \rvert \le p^n$, this cannot hold with $m > n$. So $Z_i = G$ for some $i \le n$: $G$ is nilpotent of class $c \le n$, and $\lvert Z_i \rvert \ge p^i$ for $i \le c$. Finiteness was used twice: to apply [[grp.pgroups.centre-nontrivial]] to each quotient, and to stop the strictly increasing chain. $\blacksquare$

*Uses.* [[grp.pgroups.centre-nontrivial]], [[grp.nilpotent.upper-central-series]], [[grp.cosets.lagrange]].
*Packaging.* Direct: an iteration along the upper series, with a count of orders.

<!-- unit: kind=proof id=grp.nilpotent.p-groups-nilpotent.proof-embed-in-unitriangular-matrices of=grp.nilpotent.p-groups-nilpotent check=attacked -->
**Proof C that finite $p$-groups are nilpotent, with class at most $p^n - 1$: embed the group in unitriangular matrices over $\mathbb{F}_p$.**

*What it proves.* Only that $G$ is nilpotent, with class at most $p^n - 1$. The bound $n$ on the class is proved by Proofs A and B, and the strict increase of the upper series by Proof B alone.

*Idea.* Let $G$ permute a basis of a vector space over $\mathbb{F}_p$ by left multiplication. This makes $G$ a $p$-subgroup of $GL_N(\mathbb{F}_p)$, which can be conjugated into the Sylow subgroup of unitriangular matrices; that group is nilpotent, and so is every subgroup of it.

Let $G$ have order $N = p^n$. Let $V$ be the vector space over $\mathbb{F}_p$ with a basis $(e_h)_{h \in G}$ indexed by the elements of $G$, so $\dim V = N$. For $g \in G$ let $P_g$ be the linear map with $P_g e_h = e_{gh}$. It permutes the basis, so it is invertible, and $P_g P_{g'} e_h = P_g e_{g'h} = e_{gg'h} = P_{gg'} e_h$, so $g \mapsto P_g$ is a homomorphism $G \to GL(V)$. It is injective, because $P_g e_e = e_g$, which equals $e_e$ only when $g = e$. This is Cayley's embedding of $G$ in the permutations of its elements ([[grp.permutations.cayley]]), followed by the passage from a permutation to its permutation matrix. Ordering $G$ identifies $GL(V)$ with $GL_N(\mathbb{F}_p)$, and the image $P(G)$ is a subgroup of order $p^n$.

The group $U_N(\mathbb{F}_p)$ of upper unitriangular matrices is a Sylow $p$-subgroup of $GL_N(\mathbb{F}_p)$ ([[grp.sylow.sylow-of-gl]]). The $p$-subgroup $P(G)$ lies in some Sylow $p$-subgroup $S$ ([[grp.sylow.containment]]), and $S = h\, U_N(\mathbb{F}_p)\, h^{-1}$ for some $h \in GL_N(\mathbb{F}_p)$ ([[grp.sylow.conjugacy]]). So $h^{-1} P(G) h \le U_N(\mathbb{F}_p)$, and $G \cong h^{-1} P(G) h$. By [[grp.nilpotent.unitriangular-nilpotent]] with $R = \mathbb{F}_p$, the group $U_N(\mathbb{F}_p)$ is nilpotent of class $N - 1$. A subgroup of a nilpotent group is nilpotent of no larger class ([[grp.nilpotent.closure-properties]]). So $G$ is nilpotent of class at most $p^n - 1$. Finiteness is used to make $V$ finite-dimensional. $\blacksquare$

*Uses.* [[grp.permutations.cayley]], [[grp.sylow.sylow-of-gl]], [[grp.sylow.containment]], [[grp.sylow.conjugacy]], [[grp.nilpotent.unitriangular-nilpotent]], [[grp.nilpotent.closure-properties]].
*Packaging.* Direct: an embedding into a group already known to be nilpotent. Technique: [[tech.realise-inside-a-concrete-group]].

**Comparing the three proofs.** Proofs A and B are **one idea in two packagings**: every non-trivial quotient of a finite $p$-group has a non-trivial centre. A packages it as an induction on the order through $G/Z(G)$; B as an iteration along the upper series. B shows more, namely that the upper series strictly increases and $\lvert Z_i \rvert \ge p^i$, and the class bound and the theorem on maximal class are built on that. A generalises most easily: the same induction shows that a finite group is nilpotent as soon as every non-trivial quotient of it has a non-trivial centre.

Proof C is a different idea. It never mentions the centre of $G$; instead it places $G$ inside one standard nilpotent group, and every finite $p$-group appears that way. It pays twice. Its class bound, $p^n - 1$, is far weaker than the bound $n$ of A and B and the bound $n - 1$ proved next. And it leans on the Sylow theorems; the containment theorem is proved by letting a $p$-group act on cosets and counting fixed points modulo $p$ ([[grp.actions.fixed-point-congruence]]), the same count that proves the centre non-trivial. So underneath, all three rest on counting fixed points modulo $p$. Exercise 16 makes that visible by removing the Sylow theorems from Proof C.

<!-- unit: kind=proof id=grp.nilpotent.class-bound-for-p-groups.proof-top-factor-is-not-cyclic of=grp.nilpotent.class-bound-for-p-groups check=attacked -->
**First proof of the class bound: the top factor is not cyclic.**

*Idea.* The last factor $G/Z_{c-1}$ is the quotient of the non-abelian group $G/Z_{c-2}$ by its centre. Such a quotient is never cyclic, so it has order at least $p^2$; the steps below it each have order at least $p$.

Let $G$ have order $p^n$ with $n \ge 2$. By [[grp.nilpotent.p-groups-nilpotent]] it is nilpotent; let $c$ be its class. Since $G$ is non-trivial, $c \ge 1$.

If $c = 1$, then $Z_{c-1} = Z_0 = 1$ and $[G : Z_0] = p^n \ge p^2$.

If $c \ge 2$, let $H = G/Z_{c-2}$. By the definition of the upper series, $Z(H) = Z_{c-1}/Z_{c-2}$, and by the third isomorphism theorem $H/Z(H) \cong G/Z_{c-1}$. The group $H$ is not abelian: if it were, then $Z(H) = H$, that is $Z_{c-1} = G$, and the class would be at most $c - 1$. A group whose quotient by its centre is cyclic is abelian ([[grp.cosets.quotient-by-centre-cyclic]]), so $H/Z(H)$ is not cyclic. Its order is a power of $p$; it is not $1$ or $p$, since groups of those orders are cyclic. So $[G : Z_{c-1}] = \lvert H/Z(H) \rvert \ge p^2$.

In both cases $[G : Z_{c-1}] \ge p^2$. By Proof B of [[grp.nilpotent.p-groups-nilpotent]], each of the $c - 1$ steps from $Z_0$ to $Z_{c-1}$ has index at least $p$, so $\lvert Z_{c-1} \rvert \ge p^{c-1}$. Hence

$$p^n = \lvert Z_{c-1} \rvert \cdot [G : Z_{c-1}] \ge p^{c-1} \cdot p^2 = p^{c+1},$$

and $c \le n - 1$. $\blacksquare$

*Uses.* [[grp.nilpotent.p-groups-nilpotent]] (with the strict increase of Proof B), [[grp.cosets.quotient-by-centre-cyclic]], [[grp.homs.third-isomorphism]].
*Packaging.* Direct, with a case split on $c$. Technique: [[tech.rule-out-cyclic-central-quotient]].

<!-- unit: kind=proof id=grp.nilpotent.class-bound-for-p-groups.proof-abelianisation-is-not-cyclic of=grp.nilpotent.class-bound-for-p-groups check=attacked -->
**Second proof of $c \le n - 1$: the abelianisation is not cyclic.**

*What it proves.* Only the consequence $c \le n - 1$ of the theorem. The main claim, $[G : Z_{c-1}] \ge p^2$, is proved by the first proof alone.

*Idea.* Count down the lower series instead of up the upper one. Every step has index at least $p$, and the first step, $G/G'$, has index at least $p^2$ when $G$ is not abelian.

Let $G$ have order $p^n$ with $n \ge 2$ and class $c$. If $G$ is abelian then $c \le 1 \le n - 1$. Otherwise $c \ge 2$, and the lower series $G = \gamma_1 \ge \gamma_2 \ge \dots \ge \gamma_{c+1} = 1$ strictly decreases: if $\gamma_i = \gamma_{i+1}$ for some $i \le c$, then every later term equals $\gamma_i$, since each term is computed from the one before, so $\gamma_{c+1} = \gamma_i \ge \gamma_c \neq 1$, which is false. Each index $[\gamma_i : \gamma_{i+1}]$ is therefore a power of $p$ greater than $1$. A finite $p$-group with cyclic abelianisation $G/G'$ is cyclic ([[grp.pgroups.cyclic-iff-one-maximal]]); $G$ is not abelian, so not cyclic, so $G/G'$ is not cyclic and $[G : G'] \ge p^2$. So

$$p^n = [G : \gamma_2] \prod_{i=2}^{c} [\gamma_i : \gamma_{i+1}] \ge p^2 \cdot p^{c-1} = p^{c+1},$$

and $c \le n - 1$. $\blacksquare$

*Uses.* [[grp.pgroups.cyclic-iff-one-maximal]], [[grp.nilpotent.lower-central-series]].
*Packaging.* Direct: a count of indices down the lower series.

**Comparing the two proofs of the class bound.** They are different ideas. The first looks at the top of the upper series and needs only the elementary fact about cyclic central quotients; it also yields the statement about $G/Z_{c-1}$, which the theorem on maximal class uses. The second looks at the top of the lower series; its key fact, that $G/G'$ is not cyclic, comes from the Frattini subgroup of a $p$-group and is deeper. In return it says something about $G/G'$, which the first proof does not. Both facts survive for every finite nilpotent group in a suitable form: a non-trivial central quotient $G/Z(G)$ is never cyclic, in any group, and a nilpotent group with cyclic abelianisation is cyclic.

<!-- unit: kind=proof id=grp.nilpotent.unitriangular-nilpotent.proof-powers-of-the-strictly-upper-ideal of=grp.nilpotent.unitriangular-nilpotent check=attacked -->
**First proof of the unitriangular theorem: powers of the strictly upper triangular matrices.**

*Idea.* Write each element as $1 + a$ with $a$ strictly upper triangular, and sort the $a$ by the first superdiagonal on which they can be non-zero. Products of such matrices move up at least as far as the sum of the indices, so a commutator of elements from levels $i$ and $j$ lands at level $i + j$. Elementary matrices show that nothing smaller suffices.

For $k \ge 1$ let $\mathfrak{n}_k$ be the set of $n \times n$ matrices $a$ over $R$ with $a_{ij} = 0$ whenever $j - i < k$; so $U^{(k)} = 1 + \mathfrak{n}_k$ and $\mathfrak{n}_k = 0$ for $k \ge n$. Three facts about matrices are used.

- (i) Each $\mathfrak{n}_k$ is closed under addition.
- (ii) $\mathfrak{n}_i \mathfrak{n}_j \subseteq \mathfrak{n}_{i+j}$. For $a \in \mathfrak{n}_i$ and $b \in \mathfrak{n}_j$, the entry $(ab)_{rl} = \sum_m a_{rm} b_{ml}$ has a term that can be non-zero only when $m - r \ge i$ and $l - m \ge j$, which forces $l - r \ge i + j$.
- (iii) If $T$ is upper triangular then $T \mathfrak{n}_k \subseteq \mathfrak{n}_k$ and $\mathfrak{n}_k T \subseteq \mathfrak{n}_k$: in $(Ta)_{rl} = \sum_m T_{rm} a_{ml}$ a term can be non-zero only when $m \ge r$ and $l - m \ge k$, so $l - r \ge k$; the other side is the same.

*Statement 1.* Let $1 + a, 1 + b \in U^{(k)}$. Their product is $1 + (a + b + ab)$, in $U^{(k)}$ by (i) and (ii). Since $a^m \in \mathfrak{n}_{mk}$ by (ii) and $\mathfrak{n}_{nk} = 0$, the sum $c = \sum_{m=1}^{n-1} (-a)^m$ lies in $\mathfrak{n}_k$, and $(1 + a)(1 + c) = 1 - (-a)^n = 1$, the sum telescoping; so $(1 + a)^{-1} = 1 + c \in U^{(k)}$. So $U^{(k)}$ is a subgroup. For $g \in U$ we have $g(1 + a)g^{-1} = 1 + g a g^{-1}$, and $g a g^{-1} \in \mathfrak{n}_k$ by (iii), since $g$ and $g^{-1}$ are upper triangular; so $U^{(k)}$ is normal. $U^{(1)} = U$ by definition, and $U^{(k)} = 1$ for $k \ge n$ because $\mathfrak{n}_k = 0$.

*Statement 2.* Let $x = 1 + a \in U^{(i)}$ and $y = 1 + b \in U^{(j)}$. Then $xy - yx = ab - ba$, which lies in $\mathfrak{n}_{i+j}$ by (i) and (ii). So

$$[x, y] = x^{-1} y^{-1} x y = (yx)^{-1}(xy) = 1 + (yx)^{-1}(xy - yx) \in 1 + \mathfrak{n}_{i+j}$$

by (iii), since $(yx)^{-1}$ is upper triangular. The subgroup $U^{(i+j)}$ contains every such commutator, so it contains the subgroup $[U^{(i)}, U^{(j)}]$ they generate.

*Statement 3, first half.* By induction on $k$, $\gamma_k \le U^{(k)}$: $\gamma_1 = U = U^{(1)}$, and if $\gamma_k \le U^{(k)}$ then $\gamma_{k+1} = [\gamma_k, U] \le [U^{(k)}, U^{(1)}] \le U^{(k+1)}$ by Statement 2.

*Statement 3, second half.* For $i < l$ and $t \in R$ let $x_{il}(t) = 1 + t e_{il}$, where $e_{il}$ is the matrix with $1$ in place $(i, l)$ and $0$ elsewhere. For $i < j < l$ and $s, t \in R$ we compute $[x_{ij}(s), x_{jl}(t)]$. Using $e_{ij} e_{jl} = e_{il}$ and that every other product of two of $e_{ij}, e_{jl}, e_{il}$ is $0$ (because $i, j, l$ are distinct),

$$x_{ij}(s)\, x_{jl}(t) = 1 + s e_{ij} + t e_{jl} + st\, e_{il}, \qquad x_{ij}(s)^{-1} x_{jl}(t)^{-1} = (1 - s e_{ij})(1 - t e_{jl}) = 1 - s e_{ij} - t e_{jl} + st\, e_{il} .$$

Multiplying the second by the first, the terms of degree one give $2st\, e_{il}$ and the only non-zero product of two terms is $(-s e_{ij})(t e_{jl}) = -st\, e_{il}$, so

$$[x_{ij}(s), x_{jl}(t)] = 1 + st\, e_{il} = x_{il}(st) .$$

Now we show by induction on $m = l - i \ge 1$ that $x_{il}(t) \in \gamma_m$. For $m = 1$, $\gamma_1 = U$. For $m \ge 2$, $x_{il}(t) = [x_{i,l-1}(t), x_{l-1,l}(1)]$, with $x_{i,l-1}(t) \in \gamma_{m-1}$ by induction; so $x_{il}(t) \in [\gamma_{m-1}, U] = \gamma_m$. Since the lower series decreases, $x_{il}(t) \in \gamma_k$ whenever $l - i \ge k$.

It remains to see that these elements generate $U^{(k)}$; we show it by downward induction on $k$, the case $k \ge n$ being empty. Let $k \le n - 1$ and $1 + a \in U^{(k)}$. Let $d$ be the product, in any order, of the matrices $x_{il}(a_{il})$ with $l - i = k$. Expanding the product, $d = 1 + a' + q$, where $a'$ keeps the entries of $a$ on the $k$-th superdiagonal and zeros elsewhere, and $q$ is a sum of products of two or more matrices in $\mathfrak{n}_k$, so $q \in \mathfrak{n}_{2k} \subseteq \mathfrak{n}_{k+1}$. Hence $(1 + a) - d \in \mathfrak{n}_{k+1}$, and $d^{-1}(1 + a) = 1 + d^{-1}\big((1 + a) - d\big) \in U^{(k+1)}$ by (iii). By induction $d^{-1}(1 + a)$ is a product of elements $x_{il}(t)$ with $l - i \ge k + 1$, and so $1 + a$ is a product of elements $x_{il}(t)$ with $l - i \ge k$. All of them lie in $\gamma_k$, so $U^{(k)} \le \gamma_k$, and with the first half, $\gamma_k = U^{(k)}$.

*Statement 4.* $\gamma_n = U^{(n)} = 1$, so $U$ is nilpotent of class at most $n - 1$. If $n \ge 2$, then $\gamma_{n-1} = U^{(n-1)}$ contains $x_{1n}(1) \neq 1$, because $1 \neq 0$ in $R$; so the class is exactly $n - 1$. If $n = 1$, $U$ is trivial, of class $0 = n - 1$. $\blacksquare$

*Uses.* Matrix multiplication over a commutative ring; [[grp.nilpotent.lower-central-series]].
*Packaging.* Direct, with an induction for each half of Statement 3. Technique: [[tech.filter-by-superdiagonals]].

<!-- unit: kind=proof id=grp.nilpotent.unitriangular-nilpotent.proof-delete-a-corner-and-induct of=grp.nilpotent.unitriangular-nilpotent check=attacked -->
**Second proof of Statement 4: delete a corner and induct.**

*Idea.* Deleting the last row and column, or the first row and column, of a unitriangular matrix gives two homomorphisms onto $U_{n-1}(R)$. Only the corner entry $(1, n)$ is lost by both, and the matrices that differ from $1$ only there are central. So $U_n(R)$ modulo a central subgroup sits inside $U_{n-1}(R) \times U_{n-1}(R)$, and induction on $n$ gives the class.

We show by induction on $n \ge 1$ that $U_n(R)$ has class at most $n - 1$. For $n = 1$ it is trivial. Let $n \ge 2$. For $g \in U_n(R)$ let $\rho(g)$ be $g$ with its last row and column deleted and $\lambda(g)$ be $g$ with its first row and column deleted. Both are homomorphisms to $U_{n-1}(R)$: for upper triangular $g, h$ and $i, l \le n - 1$, the entry $(gh)_{il} = \sum_m g_{im} h_{ml}$ has non-zero terms only for $m \le l \le n - 1$, so the top left block of $gh$ is the product of the top left blocks; the bottom right block is handled the same way, with $m \ge i \ge 2$. An entry $(i, l)$ with $i < l$ survives in $\rho(g)$ if $l \le n - 1$ and in $\lambda(g)$ if $i \ge 2$; only $(1, n)$ survives in neither. So the kernel of $g \mapsto (\rho(g), \lambda(g))$ is $K = \lbrace x_{1n}(t) : t \in R \rbrace$, and $U_n(R)/K$ is isomorphic to a subgroup of $U_{n-1}(R) \times U_{n-1}(R)$ by the first isomorphism theorem. By induction and [[grp.nilpotent.closure-properties]] (finite direct products, then subgroups), $U_n(R)/K$ is nilpotent of class at most $n - 2$.

The subgroup $K$ is central. For $a$ strictly upper triangular, $e_{1n} a = 0$, since row $n$ of $a$ is zero, and $a e_{1n} = 0$, since column $1$ of $a$ is zero; so $x_{1n}(t)$ commutes with $1 + a$. By [[grp.nilpotent.central-quotient-criterion]], $U_n(R)$ is nilpotent of class at most $n - 1$.

For the reverse inequality one commutator suffices. With the identity $[x_{ij}(s), x_{jl}(t)] = x_{il}(st)$ of the first proof, the left-normed commutator $[x_{12}(1), x_{23}(1), \dots, x_{n-1,n}(1)]$ equals $x_{1n}(1)$, which is not $1$. It is a commutator of weight $n - 1$, so it lies in $\gamma_{n-1}$, and the class is at least $n - 1$. $\blacksquare$

*Uses.* [[grp.nilpotent.closure-properties]], [[grp.nilpotent.central-quotient-criterion]], [[grp.homs.first-isomorphism]], and the commutator identity from the first proof.
*Packaging.* Induction on $n$. Technique: [[tech.subdirect-embedding]].

**Comparing the two proofs.** The first computes inside the ring of matrices: the filtration by superdiagonals behaves like the powers of an ideal, and every term of the lower series comes out. The same computation shows that $1 + I$ is a nilpotent group for any nilpotent ideal $I$ of any ring, with $[1 + I^i, 1 + I^j] \le 1 + I^{i+j}$. The second sees only the group: two projections, a central kernel, and induction. It gives the class without computing any $\gamma_k$, and it needs one commutator from the first proof for the lower bound. Its pattern, a central subgroup modulo which the group embeds in a product of smaller groups of the same kind, recurs whenever a family of groups is built from smaller members of itself.

<!-- unit: kind=proof id=grp.nilpotent.maximal-class-series.proof-count-both-series-then-induct of=grp.nilpotent.maximal-class-series check=attacked -->
**Proof of the theorem on maximal class: count both series, then induct through the centre.**

*Idea.* The upper series has $n - 1$ strict steps whose orders multiply to $p^n$, and the top step alone takes $p^2$; so every other step is exactly $p$. The lower series is squeezed inside the upper one, which fixes its orders too. For normal subgroups, a non-trivial one contains the centre, of order $p$, and the quotient by the centre again has maximal class.

Let $c = n - 1$ be the class.

*Statement 1.* By Proof B of [[grp.nilpotent.p-groups-nilpotent]], $Z_0 < Z_1 < \dots < Z_c = G$ with every index at least $p$, so $\lvert Z_{c-1} \rvert \ge p^{c-1} = p^{n-2}$. By [[grp.nilpotent.class-bound-for-p-groups]], $[G : Z_{c-1}] \ge p^2$, so $\lvert Z_{c-1} \rvert \le p^{n-2}$. Hence $\lvert Z_{n-2} \rvert = p^{n-2}$ and each of the $n - 2$ steps below it has index exactly $p$: $\lvert Z_i \rvert = p^i$ for $0 \le i \le n - 2$.

*Statement 2.* The lower series strictly decreases from $\gamma_1 = G$ to $\gamma_{c+1} = 1$, by the argument in the second proof of the class bound. By [[grp.nilpotent.central-series]], $\gamma_{i+1} \le Z_{c-i}$ for every $i$; in particular $\lvert \gamma_2 \rvert \le \lvert Z_{n-2} \rvert = p^{n-2}$. The chain $\gamma_2 > \gamma_3 > \dots > \gamma_n = 1$ has $n - 2$ strict steps, each of index at least $p$, so $\lvert \gamma_2 \rvert \ge p^{n-2}$. Hence $\lvert \gamma_2 \rvert = p^{n-2}$, every step below $\gamma_2$ has index exactly $p$, and $\lvert \gamma_i \rvert = p^{n-i}$ for $2 \le i \le n$; also $[G : G'] = p^2$.

*Statement 3.* For $2 \le i \le n$, $\gamma_i \le Z_{c+1-i} = Z_{n-i}$ by [[grp.nilpotent.central-series]], and both have order $p^{n-i}$ by Statements 1 and 2 (note $n - i \le n - 2$). So they are equal.

*Statement 4.* We prove by induction on $n \ge 2$: if $G$ has order $p^n$ and class $n - 1$, every normal subgroup $N$ with $[G : N] \ge p^2$ is some $\gamma_i$ with $2 \le i \le n$. For $n = 2$, $G$ is abelian and $[G : N] \ge p^2$ forces $N = 1 = \gamma_2$. Let $n \ge 3$, and let $N$ be such a subgroup. If $N = 1$ then $N = \gamma_n$. Otherwise $N \cap Z(G) \neq 1$ ([[grp.pgroups.normal-meets-centre]]); since $\lvert Z(G) \rvert = p$ by Statement 1, $Z(G) \le N$. Write $\bar G = G/Z(G)$, of order $p^{n-1}$ with $n - 1 \ge 2$. Its upper series is $Z_i(\bar G) = Z_{i+1}/Z(G)$, from the definition of the upper series, so $\bar G$ has class $c - 1 = (n - 1) - 1$. The subgroup $N/Z(G)$ is normal in $\bar G$ with index $[G : N] \ge p^2$. By induction $N/Z(G) = \gamma_j(\bar G)$ for some $2 \le j \le n - 1$, and $\gamma_j(\bar G) = \gamma_j Z(G)/Z(G)$ by [[grp.nilpotent.series-terms-characteristic]]. By Statement 3, $Z(G) = Z_1 = \gamma_{n-1} \le \gamma_j$, so $\gamma_j Z(G) = \gamma_j$ and $N/Z(G) = \gamma_j/Z(G)$. By the correspondence theorem, $N = \gamma_j$.

Finally, by Statement 2 the $\gamma_i$ with $2 \le i \le n$ have the distinct orders $p^{n-2}, \dots, p, 1$, so for each $k \le n - 2$ there is exactly one normal subgroup of order $p^k$. $\blacksquare$

*Uses.* [[grp.nilpotent.p-groups-nilpotent]], [[grp.nilpotent.class-bound-for-p-groups]], [[grp.nilpotent.central-series]], [[grp.pgroups.normal-meets-centre]], [[grp.nilpotent.series-terms-characteristic]], [[grp.homs.correspondence]].
*Packaging.* Statements 1 to 3: direct counts. Statement 4: induction on $n$, through $G/Z(G)$. Technique: [[tech.pass-to-quotient-by-centre]].

No proof by a different idea is given here. Statements 1 to 3 are forced by counting once the class bound is known, and the counting is the content.

<!-- unit: kind=proof id=grp.nilpotent.dihedral-nilpotent.proof-commutators-with-the-cyclic-subgroup of=grp.nilpotent.dihedral-nilpotent check=attacked -->
**Proof A of the dihedral theorem: commutators with the cyclic subgroup.**

*Idea.* Every commutator of $G$ involves the cyclic subgroup $A$, and commuting $r^m$ with an element outside $A$ multiplies the exponent $m$ by $u - 1$. So each term of the lower series is the previous one with exponents multiplied by $u - 1$.

For $i \ge 1$ let $B_i = \langle r^{(u-1)^{i-1}} \rangle$, so $B_1 = A$. Every subgroup of $A$ is normal in $G$: $A$ is abelian, $s^{-1} r^m s = r^{um}$ lies in $\langle r^m \rangle$, and $G$ is generated by $r$ and $s$ because $A$ has index $2$ and $s \notin A$.

*The first step.* In $G/B_2$ the images $\bar r, \bar s$ satisfy $\bar s^{-1} \bar r \bar s = \bar r^{u} = \bar r \cdot \bar r^{\,u-1} = \bar r$, since $r^{u-1} \in B_2$. So $G/B_2$ is generated by two commuting elements and is abelian, and $G' \le B_2$ ([[grp.solvable.derived-subgroup]]). Conversely $[r, s] = r^{-1}(s^{-1} r s) = r^{-1} r^u = r^{u-1}$ lies in $G'$, so $B_2 \le G'$. Hence $\gamma_2 = B_2$.

*Each later step.* Let $b = r^m \in A$ and $g \in G$. If $g \in A$ then $[b, g] = e$, since $A$ is abelian. Otherwise $g = as$ with $a \in A$, and since $a$ and $b$ commute,

$$[b, as] = b^{-1} s^{-1} a^{-1} b a s = b^{-1} s^{-1} b s = r^{-m} r^{um} = r^{m(u-1)} .$$

If $b \in B_i$ then $m$ can be taken to be a multiple of $(u-1)^{i-1}$, and $r^{m(u-1)} \in B_{i+1}$. So every generator of $[B_i, G]$ lies in $B_{i+1}$ and $[B_i, G] \le B_{i+1}$. Taking $b = r^{(u-1)^{i-1}}$ and $g = s$ gives the generator $r^{(u-1)^i}$ of $B_{i+1}$, so $[B_i, G] = B_{i+1}$. By induction on $i$, $\gamma_i = B_i$ for every $i \ge 2$: if $\gamma_i = B_i$ then $\gamma_{i+1} = [B_i, G] = B_{i+1}$.

*Consequence 1.* In $D_n$, $u = -1$ and $(u - 1)^{i-1} = (-2)^{i-1}$; a power and its inverse generate the same subgroup, so $\gamma_i = \langle r^{2^{i-1}} \rangle$, of order $n / \gcd(n, 2^{i-1})$ ([[grp.foundations.order-of-power]]). If $n = 2^k$ with $k \ge 1$, then $\gamma_{k+1} = \langle r^{2^k} \rangle = 1$ and $\gamma_k = \langle r^{2^{k-1}} \rangle$ has order $2$, so the class is $k$; $D_{2^k}$ has order $2^{k+1}$, so for $k \ge 2$ its class $k$ is maximal. If $n$ is not a power of $2$, write $n = 2^a b$ with $b \ge 3$ odd; then $\gcd(n, 2^{i-1}) \le 2^a$, so $\lvert \gamma_i \rvert \ge b > 1$ for every $i$, the lower series never reaches $1$, and $D_n$ is not nilpotent.

*Consequence 2.* Let $\lvert G \rvert = 2^n$ with $n \ge 3$, so $r$ has order $2^{n-1} \ge 4$ and $u$ is defined modulo $4$. If $u \equiv 3 \pmod 4$ then $u - 1 = 2v$ with $v$ odd, and $r^{(u-1)^{i-1}} = \big(r^{2^{i-1}}\big)^{v^{i-1}}$, where $v^{i-1}$ is odd and so prime to the order of $r^{2^{i-1}}$, a power of $2$. So $\gamma_i = \langle r^{2^{i-1}} \rangle$, of order $2^{n-i}$ for $2 \le i \le n$. Then $\gamma_n = 1 \neq \gamma_{n-1}$, and the class is $n - 1$. For $D_{2^{n-1}}$ and $Q_{2^n}$, $u = -1 \equiv 3$. For $SD_{2^n}$ with $n \ge 4$, $u = 2^{n-2} - 1 \equiv -1 \equiv 3 \pmod 4$, because $4$ divides $2^{n-2}$. $\blacksquare$

*Uses.* [[grp.solvable.derived-subgroup]], [[grp.foundations.order-of-power]], [[grp.pgroups.dihedral-quaternion-semidihedral]] for the three families.
*Packaging.* Direct computation, with an induction on $i$. Technique: [[tech.commute-down-a-normal-subgroup]], with $A$ written additively so that commuting with $s$ is multiplication by $u - 1$.

<!-- unit: kind=proof id=grp.nilpotent.dihedral-nilpotent.proof-peel-off-the-centre of=grp.nilpotent.dihedral-nilpotent check=attacked -->
**Proof B of the nilpotency criterion and the class in Consequence 1: peel off the centre.**

*What it proves.* That $D_n$ is nilpotent if and only if $n$ is a power of $2$, and that $D_{2^k}$ has class $k$, which is maximal for $k \ge 2$. The formula for $\gamma_i(D_n)$ in Consequence 1, the general formula for $\gamma_i(G)$ and Consequence 2 are proved by Proof A alone.

*Idea.* The centre of $D_n$ is trivial when $n$ is odd and is $\langle r^{n/2} \rangle$ when $n$ is even, and the quotient by it is $D_{n/2}$. So climbing the upper series of $D_n$ halves $n$ at each step, until $n$ becomes $2$ (nilpotent) or odd (stuck).

*The centre.* Let $n \ge 3$. A rotation $r^j$ commutes with $s$ exactly when $r^{-j} = s^{-1} r^j s = r^j$, that is when $n$ divides $2j$. A reflection $r^j s$ never commutes with $r$: $r^{-1}(r^j s) r = r^{j-1}(s r s^{-1}) s = r^{j-2} s$, which differs from $r^j s$ because $r^2 \neq e$. So $Z(D_n) = 1$ for $n$ odd and $Z(D_n) = \langle r^{n/2} \rangle$, of order $2$, for $n$ even.

*The quotient.* Let $n \ge 4$ be even and $\bar G = D_n/\langle r^{n/2} \rangle$, of order $n$. The image $\bar r$ has order $n/2$, since $r^k \in \langle r^{n/2} \rangle$ exactly when $n/2$ divides $k$; the image $\bar s$ satisfies $\bar s^2 = e$ and $\bar s^{-1} \bar r \bar s = \bar r^{-1}$, and $\bar s \notin \langle \bar r \rangle$ because $s \notin \langle r \rangle$. A group of order $2m$ generated by an element of order $m$ and an element outside the cyclic subgroup it generates, of order $2$, inverting it, is $D_m$ ([[grp.zoo.dn]]); so $\bar G \cong D_{n/2}$.

*The induction.* For a non-trivial group $G$, $Z_i(G/Z(G)) = Z_{i+1}(G)/Z(G)$, so $G$ is nilpotent exactly when $G/Z(G)$ is, and then its class is one more than the class of $G/Z(G)$ ([[grp.nilpotent.central-quotient-criterion]]). We prove the statement about $D_n$ by induction on $n$. $D_1$ (order $2$) and $D_2$ (order $4$) are abelian, of class $1$. For $n \ge 3$ odd, $Z(D_n) = 1$, so $Z_i = 1$ for every $i$ and $D_n$ is not nilpotent. For $n \ge 4$ even, $D_n$ is nilpotent exactly when $D_{n/2}$ is, with class one more. Writing $n = 2^a b$ with $b$ odd and halving: if $b = 1$, the halvings run from $D_{2^k}$ down to $D_2$ in $k - 1$ steps, giving class $(k - 1) + 1 = k$, and since $D_{2^k}$ has order $2^{k+1}$, this class is maximal for $k \ge 2$; if $b \ge 3$, every intermediate $2^j b$ with $j \ge 1$ is even and at least $6$, and after $a$ halvings we reach $D_b$, which is not nilpotent. $\blacksquare$

*Uses.* [[grp.nilpotent.central-quotient-criterion]], [[grp.zoo.dn]].
*Packaging.* Induction on $n$, along the upper series. Technique: [[tech.pass-to-quotient-by-centre]].

**Comparing the two proofs.** Proof A computes the lower series of every group with a cyclic subgroup of index $2$ at once, and so covers the semidihedral and quaternion groups and shows where the modular group differs ($u \equiv 1 \pmod 4$ gives class $2$). Proof B computes the upper series and uses only centres and the self-similarity $D_n / Z(D_n) \cong D_{n/2}$; it says nothing about the other families unless their central quotients are identified too (they are dihedral: $SD_{2^n}/Z \cong Q_{2^n}/Z \cong D_{2^{n-2}}$). A third way, through a subgroup isomorphic to $D_b$ with $b$ odd, is Exercise 4.

<!-- unit: kind=proof id=grp.nilpotent.chief-factors-central.proof-minimal-normal-meets-centre of=grp.nilpotent.chief-factors-central check=attacked -->
**First proof of the theorem on chief factors: a minimal normal subgroup meets the centre.**

*Idea.* A chief factor $H/K$ is a minimal normal subgroup of $G/K$. In a nilpotent group a non-trivial normal subgroup meets the centre, and by minimality it must then lie inside the centre.

*(1) implies (2).* Let $G$ be nilpotent and $H/K$ a chief factor. The quotient $G/K$ is nilpotent ([[grp.nilpotent.closure-properties]]), and $H/K$ is a non-trivial normal subgroup of it, minimal among non-trivial normal subgroups by the correspondence theorem. By [[grp.nilpotent.normal-meets-centre]], $(H/K) \cap Z(G/K)$ is non-trivial. It is normal in $G/K$, as an intersection of two normal subgroups, and it lies in $H/K$; by minimality it equals $H/K$. So $H/K \le Z(G/K)$.

*(2) implies (3).* A finite group has a chief series ([[grp.series.chief-series]]); by (2) its factors are central.

*(3) implies (1).* A chief series with central factors is a central series, so $G$ is nilpotent ([[grp.nilpotent.nilpotent-group]]).

*Prime order.* Let $H/K$ be a central chief factor. Every subgroup of $H/K$ lies in $Z(G/K)$, hence is normal in $G/K$. The non-trivial finite group $H/K$ has an element $x$ of some order $m > 1$; for a prime $q$ dividing $m$, the element $x^{m/q}$ has order $q$ ([[grp.foundations.order-of-power]]). The subgroup it generates is normal in $G/K$, non-trivial and inside $H/K$, so by minimality it is $H/K$, of order $q$. If $G$ is a $p$-group, $q = p$; and $G$ is then nilpotent by [[grp.nilpotent.p-groups-nilpotent]], so all of the above applies. $\blacksquare$

*Uses.* [[grp.nilpotent.normal-meets-centre]], [[grp.nilpotent.closure-properties]], [[grp.series.chief-series]], [[grp.homs.correspondence]], [[grp.foundations.order-of-power]], [[grp.nilpotent.p-groups-nilpotent]].
*Packaging.* A cycle of implications, each direct.

<!-- unit: kind=proof id=grp.nilpotent.chief-factors-central.proof-commute-the-factor-down of=grp.nilpotent.chief-factors-central check=attacked -->
**Second proof that (1) implies (2): commute the factor down.**

*Idea.* The subgroup $[H, G]K$ lies between $K$ and $H$ and is normal, so it is $K$ or $H$. If it were $H$, commuting with $G$ again and again would never leave $H$ modulo $K$, yet in a nilpotent group repeated commutators reach $1$.

Let $G$ be nilpotent of class $c$ and $H/K$ a chief factor. The subgroup $[H, G]$ is normal in $G$, being generated by a set closed under conjugation ($[h, g]^x = [h^x, g^x]$), and $[H, G] \le H$ because $H$ is normal. So $M = [H, G]K$ is a normal subgroup of $G$ with $K \le M \le H$, and $M = K$ or $M = H$ by the definition of a chief factor.

Suppose $M = H$. For normal subgroups $X$ and $K$, every commutator $[xk, g]$ with $x \in X$, $k \in K$, $g \in G$ equals $[x, g]^k [k, g]$ ([[grp.solvable.commutator]]), so $[XK, G] \le [X, G][K, G] \le [X, G] K$. Applying this with $X = [H, G]$ gives $[H, G] = [[H,G]K, G] \le [H, G, G] K$, so $H = [H, G] K \le [H, G, G] K$. Repeating, $H \le [H, G, \dots, G] K$ with $j$ copies of $G$, for every $j$. But $[H, G, \dots, G] \le \gamma_{j+1}$, since $H \le G = \gamma_1$, and $\gamma_{c+1} = 1$. Taking $j = c$ gives $H \le K$, which contradicts $K < H$. So $M = K$, that is $[H, G] \le K$: the factor is central. $\blacksquare$

*Uses.* [[grp.solvable.commutator]], [[grp.nilpotent.lower-central-series]].
*Packaging.* Contradiction, with an iteration. Technique: [[tech.commute-down-a-normal-subgroup]].

**Comparing the two proofs.** The first rests on the theorem that normal subgroups meet the centre, and gets centrality from minimality in one step. The second reproves what it needs: it pushes $H$ down the lower series and uses only that $\gamma_{c+1} = 1$, so it is the same idea as the proof of [[grp.nilpotent.normal-meets-centre]] by commuting down, applied modulo $K$. Neither needs finiteness for the implication from (1) to (2) once a chief factor is given; finiteness enters in (2) implies (3), where a chief series must exist, and in the claim about prime order.

## Examples and false neighbours

<!-- unit: kind=example id=grp.nilpotent.eg-two-groups-of-maximal-class check=attacked,script -->
**Example (the $2$-groups of maximal class of order 16).** Each of $D_8$, $SD_{16}$ and $Q_{16}$ has a cyclic subgroup $\langle r \rangle$ of order $8$ and an element $s$ outside it with $s^{-1} r s = r^u$, where $u = -1, 3, -1$ respectively; in $D_8$ and $SD_{16}$, $s^2 = e$, and in $Q_{16}$, $s^2 = r^4$. The commutator $[r, s] = r^{u-1}$ is $r^{-2}$, $r^{2}$ and $r^{-2}$. By [[grp.nilpotent.dihedral-nilpotent]], in all three

$$\gamma_2 = \langle r^2 \rangle,\quad \gamma_3 = \langle r^4 \rangle,\quad \gamma_4 = 1, \qquad Z_1 = \langle r^4 \rangle,\quad Z_2 = \langle r^2 \rangle,\quad Z_3 = G,$$

with orders $4, 2, 1$ and $2, 4, 16$. So $\gamma_i = Z_{4-i}$, $[G : G'] = 4$ and $\lvert Z(G) \rvert = 2$, as [[grp.nilpotent.maximal-class-series]] predicts. In $D_8$ the normal subgroups are $1$, $\langle r^4 \rangle$, $\langle r^2 \rangle$, the three subgroups of index $2$ (namely $\langle r \rangle$, $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$) and $D_8$; those of index at least $4$ are exactly $\gamma_2, \gamma_3, \gamma_4$. One size up, $D_{16}$, $SD_{32}$ and $Q_{32}$, of order $32$, have class $4$, with the same pattern one step longer.

<!-- unit: kind=example id=grp.nilpotent.eg-order-p-cubed check=attacked,script -->
**Example (the groups of order $p^3$ have class 1 or 2).** There are five groups of order $p^3$ ([[grp.pgroups.order-p-cubed]]). The three abelian ones have class $1$. A non-abelian one has class at least $2$, and at most $3 - 1 = 2$ by the class bound; so it has class exactly $2$, with $\lvert Z(G) \rvert = p$ and $G' = Z(G)$ by [[grp.nilpotent.maximal-class-series]] (a non-abelian group of order $p^3$ is of maximal class). For $p = 2$ these are $D_4$ and $Q_8$. For odd $p$ they are the Heisenberg group $U_3(\mathbb{F}_p)$, of exponent $p$ ([[grp.zoo.heisenberg-p]]), and the group of maps $x \mapsto (1 + kp)x + b$ of $\mathbb{Z}/p^2$ with $k \in \mathbb{Z}/p$ and $b \in \mathbb{Z}/p^2$, which is $C_{p^2} \rtimes C_p$ and has an element of order $p^2$ (the translation $x \mapsto x + 1$).

<!-- unit: kind=example id=grp.nilpotent.eg-order-sixteen-by-class check=attacked,script -->
**Example (the fourteen groups of order 16, by class).** Granting the list of [[grp.pgroups.order-16-list]], the groups of order $16$ sort as follows; the class is at most $3$ by the class bound.

- *Class 1 (five).* $C_{16}$, $C_8 \times C_2$, $C_4 \times C_4$, $C_4 \times C_2 \times C_2$, $C_2^4$.
- *Class 2 (six).* $C_2 \times D_4$; $C_2 \times Q_8$; the modular group $M_{16}$, realised as the maps $x \mapsto ux + b$ of $\mathbb{Z}/8$ with $u \in \lbrace 1, 5 \rbrace$; $C_4 \rtimes C_4 = \langle a, b \rangle$ with $a^4 = b^4 = e$ and $b^{-1} a b = a^{-1}$; $(C_4 \times C_2) \rtimes C_2$, realised as the pairs $(v, j)$ with $v \in \mathbb{F}_2^2$ and $j \in \mathbb{Z}/4$, multiplied by $(v, j)(w, l) = (v + \sigma^j w, j + l)$ where $\sigma$ swaps the two coordinates; and the central product $C_4 \circ D_4$, realised as the $2 \times 2$ complex matrices generated by $\left(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\right)$, $\left(\begin{smallmatrix} 1 & 0 \\ 0 & -1 \end{smallmatrix}\right)$ and $i$ times the identity.
- *Class 3 (three).* $D_8$, $SD_{16}$, $Q_{16}$, the groups of maximal class.

On this list, class $3$ happens exactly when the centre has order $2$ and exactly when $G'$ has order $4$; every non-abelian group of class $2$ here has centre of order $4$ and $G'$ of order $2$. Exercise 14 explains the first of these without the list.

<!-- unit: kind=example id=grp.nilpotent.eg-unitriangular-small check=attacked,script -->
**Example (unitriangular groups of degree 3 and 4).** In $U_3(\mathbb{F}_p)$, of order $p^3$, the filtration has two steps: $\gamma_2 = U^{(2)} = \lbrace x_{13}(t) \rbrace$, of order $p$, is both the derived subgroup and the centre, and the class is $2$. In $U_4(\mathbb{F}_p)$, of order $p^6$,

$$\gamma_2 = U^{(2)} = \left\lbrace \begin{pmatrix} 1 & 0 & \ast & \ast \\ 0 & 1 & 0 & \ast \\ 0 & 0 & 1 & 0 \\ 0 & 0 & 0 & 1 \end{pmatrix} \right\rbrace,\qquad \gamma_3 = U^{(3)} = \left\lbrace \begin{pmatrix} 1 & 0 & 0 & \ast \\ 0 & 1 & 0 & 0 \\ 0 & 0 & 1 & 0 \\ 0 & 0 & 0 & 1 \end{pmatrix} \right\rbrace,$$

of orders $p^3$ and $p$, and $\gamma_4 = 1$. The upper series is the same chain reversed: $Z_1 = U^{(3)}$, $Z_2 = U^{(2)}$, $Z_3 = U$. The class is $3$, well short of the maximal class $5$ for a group of order $p^6$: the steps of the series have orders $p^3, p^2, p$, not $p^2, p, p, p, p$.

<!-- unit: kind=false-statement id=grp.nilpotent.false-infinite-p-groups-nilpotent check=attacked -->
**False: "every $p$-group is nilpotent, finite or not."** Here a $p$-group is a group in which every element has order a power of $p$.

*Why it is tempting.* Every finitely generated subgroup of the witness below is a finite $2$-group, hence nilpotent; the group looks nilpotent wherever one looks at finitely many elements.

*Witness: the locally dihedral $2$-group.* Let $A = \mathbb{Z}[\tfrac12]/\mathbb{Z}$, the rationals with denominator a power of $2$, taken modulo the integers and written additively; let $A_k = \tfrac{1}{2^k}\mathbb{Z}/\mathbb{Z}$, cyclic of order $2^k$, so $A = \bigcup_k A_k$. Let $G = A \rtimes \langle s \rangle$, where $s$ has order $2$ and acts by $a \mapsto -a$: the elements are pairs $(a, \varepsilon)$ with $\varepsilon \in \lbrace 0, 1 \rbrace$, multiplied by $(a, \varepsilon)(b, \eta) = (a + (-1)^\varepsilon b, \varepsilon + \eta)$.

- *It is a $2$-group.* $(a, 0)$ has order the denominator of $a$, a power of $2$; $(a, 1)^2 = (a - a, 0) = (0, 0)$.
- *Its finite pieces.* Finitely many elements of $G$ lie in some $A_k \rtimes \langle s \rangle$, which is $D_{2^k}$, a finite $2$-group of class $k$.
- *It is not nilpotent.* Conjugation by $s$ sends $(a, 0)$ to $(-a, 0)$, so $[(a, 0), s] = (-a, 0)(-a, 0) = (-2a, 0)$. Since $G/A$ has order $2$, $\gamma_2 \le A$; and every $b \in A$ is $-2a$ for $a = -b/2 \in A$, so $\gamma_2 = A$. In the same way $[A, G] \supseteq \lbrace -2a : a \in A \rbrace = A$, so $\gamma_i = A$ for every $i \ge 2$, and the lower series never reaches $1$.
- *Its centre is not trivial.* $(a, 0)$ is central exactly when $-a = a$, that is $a \in A_1$; no $(a, 1)$ commutes with $(\tfrac14, 0)$. So $Z(G) = A_1$, of order $2$. In the same way $Z_i = A_i$ for every $i$: if $Z_i = A_i$, then $(a, 0) \in Z_{i+1}$ exactly when $[(a, 0), s] = (-2a, 0) \in A_i$, that is $a \in A_{i+1}$, while $[(a, 1), (b, 0)] = (2b, 0)$ lies outside $A_i$ for $b = 1/2^{i+2}$. So the upper series strictly increases for ever, and its union $A$ is not $G$.

*Where the argument fails.* Proof A inducts on the order, which is not available. Proof B uses finiteness twice. Its first step applies [[grp.pgroups.centre-nontrivial]], a theorem about finite groups, to $G/Z_i$, so it does not apply here; its conclusion, that the upper series strictly increases, happens still to be true for this $G$, as computed above; whether even its first step, a non-trivial centre, holds in every infinite $p$-group is the question of Exercise 11. What fails for this $G$ is the second use of finiteness: a strictly increasing chain of subgroups need not reach the whole group.

<!-- unit: kind=false-statement id=grp.nilpotent.false-non-abelian-p-group-has-maximal-class check=attacked,script -->
**False: "a non-abelian group of order $p^n$ has class $n - 1$."**

*Why it is tempting.* It holds for $n = 3$, where class at least $2$ and at most $n - 1 = 2$ leave no choice, and $D_8$, $SD_{16}$, $Q_{16}$ suggest it for $n = 4$.

*Witness.* $C_2 \times D_4$, of order $2^4$, has centre of order $4$ and class $2$, not $3$ (the pair at the start of the lesson).

*Where the argument fails.* The class bound only says that the top step of the upper series has order at least $p^2$. Maximal class needs every other step to have order exactly $p$, and nothing forces that: in $C_2 \times D_4$ the first step, $Z(G)$, already has order $p^2$.

<!-- unit: kind=false-statement id=grp.nilpotent.false-upper-terms-have-order-p-to-the-i check=attacked,script -->
**False: "in a group of order $p^n$, the term $Z_i$ of the upper series has order $p^i$."**

*Why it is tempting.* Proof B shows that each step multiplies the order by at least $p$, and in $D_8$ each step below the top is exactly $p$.

*Witness.* $Q_8$: $Z_1 = \lbrace \pm 1 \rbrace$ has order $2$, but $Z_2 = Q_8$ has order $8$, not $4$. More simply, an abelian group of order $p^2$ has $Z_1$ of order $p^2$.

*Where the argument fails.* "At least $p$" was turned into "exactly $p$". The true statement is $\lvert Z_i \rvert \ge p^i$ up to the class ([[grp.nilpotent.p-groups-nilpotent]]), and the top step is always at least $p^2$ when $n \ge 2$ ([[grp.nilpotent.class-bound-for-p-groups]]). For $n \ge 3$, equality $\lvert Z_i \rvert = p^i$ for all $i \le n - 2$ characterises maximal class: a group of maximal class has it by Statement 1 of [[grp.nilpotent.maximal-class-series]]; conversely, if $\lvert Z_{n-2} \rvert = p^{n-2} < p^n$ then $Z_{n-2} \neq G$, so the class is at least $n - 1$, and the class bound gives at most $n - 1$.

<!-- unit: kind=false-statement id=grp.nilpotent.false-prime-power-element-orders check=attacked,script -->
**False: "a finite group in which every element has prime power order is nilpotent."**

*Why it is tempting.* Each element then lies in a $q$-subgroup for some prime $q$, and those subgroups are nilpotent; it drops only the requirement that one prime serve for all elements.

*Witness.* $S_3$, with element orders $1, 2, 3$. Its centre is trivial, and its lower series stalls at $\gamma_2 = \gamma_3 = A_3$. $A_5$, with element orders $1, 2, 3, 5$, is another.

*Where the argument fails.* Nilpotency is not decided element by element: it needs one central series for the whole group. Proofs A and B use that the order of every quotient is a power of a single prime, so that its centre is non-trivial; with two primes, the quotient $S_3$ of itself has trivial centre.

<!-- unit: kind=false-statement id=grp.nilpotent.false-all-dihedral-nilpotent check=attacked,script -->
**False: "every dihedral group is nilpotent."**

*Why it is tempting.* $D_2$, $D_4$ and $D_8$ are, and every $D_n$ has an abelian subgroup of index $2$.

*Witness.* $D_3 = S_3$, with trivial centre. For a witness with non-trivial centre take $D_6$, of order $12$: $Z(D_6) = \langle r^3 \rangle$ and $D_6 / \langle r^3 \rangle \cong D_3$ has trivial centre, so $Z_1 = Z_2 = \langle r^3 \rangle$; the lower series stalls at $\gamma_2 = \gamma_3 = \langle r^2 \rangle$, of order $3$.

*Where the argument fails.* Commuting $r^m$ with $s$ gives $r^{-2m}$. On the subgroup of $\langle r \rangle$ of odd order $b$, doubling is a bijection, so the lower series cannot shrink below it ([[grp.nilpotent.dihedral-nilpotent]]). An abelian subgroup of index $2$ gives nothing by itself: it says the group is metabelian, not nilpotent.

## Exercises

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** (a) For each of the five groups of order $8$, namely $C_8$, $C_4 \times C_2$, $C_2^3$, $D_4$ and $Q_8$, give the order of the centre, the orders of the terms of the upper central series, and the class. (b) Let $p$ be an odd prime. Which classes occur among the five groups of order $p^3$, and how many of the five have each class?

<details>
<summary>Solution</summary>

**Answer.** (a) The three abelian groups: centre of order $8$, upper series of orders $1, 8$, class $1$. $D_4$ and $Q_8$: centre of order $2$, upper series of orders $1, 2, 8$, class $2$. (b) Class $1$: three groups. Class $2$: two groups. No other class occurs.

(a) An abelian group is its own centre, so $Z_1 = G$ and the class is $1$. In $D_4$ the centre is $\langle r^2 \rangle$ (a rotation $r^j$ commutes with $s$ only for $r^{-j} = r^j$, and no reflection commutes with $r$); in $Q_8$ it is $\lbrace \pm 1 \rbrace$. In both, $G/Z(G)$ has order $4$, so it is abelian ([[grp.pgroups.order-p-squared]]), and $Z_2 = G$.

(b) By [[grp.pgroups.order-p-cubed]] there are three abelian groups of order $p^3$ and two non-abelian ones. The abelian ones have class $1$. A non-abelian one has class at least $2$ and, by [[grp.nilpotent.class-bound-for-p-groups]] with $n = 3$, at most $2$.

**Techniques.** None from the registry. The answers are read off the definition of the upper series and the class bound.

**Where else.** The same reading gives the classes of [[grp.nilpotent.eg-order-p-cubed]] and of [[grp.nilpotent.eg-order-sixteen-by-class]]; Exercise 5 pushes it one step further, to central quotients of order $p^3$.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** For each group of order $16$ below, give the order of its centre, the order of its derived subgroup, and its class.

1. $M_{16}$: the maps $x \mapsto ux + b$ of $\mathbb{Z}/8$ with $u \in \lbrace 1, 5 \rbrace$ and $b \in \mathbb{Z}/8$.
2. $C_4 \rtimes C_4 = \langle a, b \rangle$ with $a^4 = b^4 = e$ and $b^{-1} a b = a^{-1}$.
3. $Q_8 \times C_2$.
4. $SD_{16}$: the maps $x \mapsto ux + b$ of $\mathbb{Z}/8$ with $u \in \lbrace 1, 3 \rbrace$.
5. $Q_{16} = \langle r, s \rangle$ with $r^8 = e$, $s^2 = r^4$ and $s^{-1} r s = r^{-1}$.
6. The group of $2 \times 2$ complex matrices generated by $X = \left(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\right)$, $Z = \left(\begin{smallmatrix} 1 & 0 \\ 0 & -1 \end{smallmatrix}\right)$ and $iI$.

<details>
<summary>Solution</summary>

**Answer.** As (centre, derived subgroup, class): $M_{16}$: $(4, 2, 2)$. $C_4 \rtimes C_4$: $(4, 2, 2)$. $Q_8 \times C_2$: $(4, 2, 2)$. $SD_{16}$: $(2, 4, 3)$. $Q_{16}$: $(2, 4, 3)$. The matrix group: $(4, 2, 2)$.

1. Let $r(x) = x + 1$ and $s(x) = 5x$. Then $s^{-1} r s (x) = 5^{-1}(5x + 1) = x + 5$, since $5 \cdot 5 = 25 \equiv 1$, so $s^{-1} r s = r^5$ and $[r, s] = r^{-1} r^5 = r^4$. Modulo $\langle r^4 \rangle$ the images of $r$ and $s$ commute, so $G' = \langle r^4 \rangle$, of order $2$. A map $f(x) = ux + b$ commutes with $r$ exactly when $u + b = b + 1$, that is $u = 1$, and $x \mapsto x + b$ commutes with $s$ exactly when $5b = b$, that is $b$ is even. So $Z = \langle r^2 \rangle$, of order $4$; $G/Z$ has order $4$, hence is abelian, and the class is $2$.
2. $[a, b] = a^{-1} (b^{-1} a b) = a^{-2}$, and modulo $\langle a^2 \rangle$ the generators commute, so $G' = \langle a^2 \rangle$, of order $2$. Every element is $a^i b^j$. It commutes with $b$ exactly when $a^{-i} = a^i$, that is $i$ is even, and with $a$ exactly when $b^j$ commutes with $a$, that is $j$ is even. So $Z = \langle a^2, b^2 \rangle$, of order $4$, and $G/Z$ has order $4$: class $2$.
3. The centre and the derived subgroup of a direct product are the products of those of the factors, and its class is the larger of the two classes ([[grp.nilpotent.series-of-products]]): centre $\lbrace \pm 1 \rbrace \times C_2$ of order $4$, derived subgroup $\lbrace \pm 1 \rbrace \times 1$ of order $2$, class $2$.
4. and 5. Both have a cyclic subgroup $\langle r \rangle$ of index $2$ and an element $s$ outside it with $s^{-1} r s = r^u$, $u \equiv 3 \pmod 4$ ($u = 3$ for $SD_{16}$, where $s(x) = 3x$, and $u = -1$ for $Q_{16}$). By [[grp.nilpotent.dihedral-nilpotent]] they have maximal class $3$, and by [[grp.nilpotent.maximal-class-series]] the centre has order $2$ and $G' = \gamma_2$ has order $4$.
6. $XZ = -ZX$, so $[X, Z] = X^{-1} Z^{-1} X Z = XZXZ = -X^2 Z^2 = -I$. The images of the three generators commute modulo $\lbrace \pm I \rbrace$, so $G' = \lbrace \pm I \rbrace$. The group consists of the matrices $\lambda P$ with $\lambda \in \lbrace \pm 1, \pm i \rbrace$ and $P \in \lbrace I, X, Z, XZ \rbrace$; such a matrix commutes with $X$ only if $P \in \lbrace I, X \rbrace$, since $Z$ and $XZ$ anticommute with $X$, and with $Z$ only if $P \in \lbrace I, Z \rbrace$, since $X$ and $XZ$ anticommute with $Z$. So $Z(G) = \lbrace \pm I, \pm iI \rbrace$, of order $4$, and the class is $2$. This is $C_4 \circ D_4$.

**Techniques.** None from the registry. Each part computes commutators of generators and the centre directly.

**Where else.** The same computations, organised by the class, give [[grp.nilpotent.eg-order-sixteen-by-class]]; the commutator $[r, s] = r^{u-1}$ is the first step of [[grp.nilpotent.dihedral-nilpotent.proof-commutators-with-the-cyclic-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.03 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 3.** True or false? (a) Every group of order $32$ has class at most $4$. (b) Every group of order $32$ whose centre has order $2$ has class $4$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False.

(a) By [[grp.nilpotent.class-bound-for-p-groups]] with $n = 5$, the class is at most $4$.

(b) Let $X = \left(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\right)$ and $Z = \left(\begin{smallmatrix} 1 & 0 \\ 0 & -1 \end{smallmatrix}\right)$, so that $X^2 = Z^2 = I$ and $XZ = -ZX$. Let $E$ be the group of $4 \times 4$ real matrices generated by the Kronecker products $X \otimes I$, $Z \otimes I$, $I \otimes X$, $I \otimes Z$, using $(A \otimes B)(C \otimes D) = AC \otimes BD$. Each generator squares to the identity, and two generators commute or anticommute. So $E$ consists of the matrices $\pm P_1 \otimes P_2$ with $P_1, P_2 \in \lbrace I, X, Z, XZ \rbrace$, which are $32$ distinct matrices, and $\lvert E \rvert = 32$.

*Centre.* $(P_1 \otimes P_2)(X \otimes I) = P_1 X \otimes P_2$ and $(X \otimes I)(P_1 \otimes P_2) = X P_1 \otimes P_2$, so $\pm P_1 \otimes P_2$ commutes with $X \otimes I$ exactly when $P_1$ commutes with $X$, that is $P_1 \in \lbrace I, X \rbrace$; commuting with $Z \otimes I$ forces $P_1 \in \lbrace I, Z \rbrace$. So $P_1 = I$, and in the same way $P_2 = I$. The centre is $\lbrace \pm I \rbrace$, of order $2$.

*Class.* $[X \otimes I, Z \otimes I] = (XZXZ) \otimes I = -I$, so $E' \ne 1$. Modulo $\lbrace \pm I \rbrace$ all generators commute, so $E' = \lbrace \pm I \rbrace \le Z(E)$, and $E$ has class $2$, not $4$.

The group $E$ is the central product $D_4 \circ D_4$, an extraspecial group ([[grp.pgroups.extraspecial-group]]). Here $E/Z(E)$ has order $2^4$, an even power of $2$. In a group of order $16$ with centre of order $2$, the quotient by the centre has order $2^3$, an odd power, and Exercise 14 shows that this forces maximal class.

**Techniques.** [[tech.realise-inside-a-concrete-group]]: the witness is built from $2 \times 2$ matrices so that the centre and the commutators can be computed.

**Where else.** [[x.grp.nilpotent.p-groups-nilpotent.09]] (a group of order $8$ realised as unitriangular matrices); [[grp.nilpotent.p-groups-nilpotent.proof-embed-in-unitriangular-matrices]]; [[grp.zoo.heisenberg-p]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.04 form=prove marking=judged level=2 check=attacked -->
**Exercise 4.** Let $n$ be a positive integer that is not a power of $2$. Show that $D_n$ has a subgroup isomorphic to $D_b$ for some odd $b \ge 3$, and deduce that $D_n$ is not nilpotent, without computing either central series of $D_n$.

<details>
<summary>Solution</summary>

Write $n = 2^a b$ with $b \ge 3$ odd. Let $t = r^{2^a}$; it has order $n / \gcd(n, 2^a) = b$ ([[grp.foundations.order-of-power]]). Let $H = \langle t, s \rangle$. Then $s^{-1} t s = t^{-1}$ and $s \notin \langle t \rangle$, so $H = \langle t \rangle \cup \langle t \rangle s$ has order $2b$, and a group of order $2b$ generated by an element of order $b$ and an involution outside it that inverts it is $D_b$ ([[grp.zoo.dn]]).

The centre of $D_b$ is trivial for $b$ odd and at least $3$: a rotation $t^j$ commutes with $s$ only if $t^{-j} = t^j$, that is $b$ divides $2j$, hence $j$, since $b$ is odd; and a reflection $t^j s$ does not commute with $t$, because $t^{-1}(t^j s) t = t^{j-2} s \neq t^j s$ when $t^2 \neq e$. A non-trivial group with trivial centre is not nilpotent, since then $Z_i = 1$ for every $i$. So $D_b$ is not nilpotent. Subgroups of nilpotent groups are nilpotent ([[grp.nilpotent.closure-properties]]), so $D_n$ is not nilpotent.

A fourth way, through Sylow subgroups, uses a later lesson: a finite nilpotent group has a normal Sylow $2$-subgroup ([[grp.nilpotent.finite-characterisation]]). Here $P = \langle r^b, s \rangle$ has order $2^{a+1}$ and is a Sylow $2$-subgroup, but $r^{-1} s r = r^{-2} s$ lies in $P$ only if $r^{-2} \in \langle r^b \rangle$, that is $b$ divides $2$; so $P$ is not normal.

**Techniques.** None from the registry. The solution transfers a known failure from a subgroup to the whole group, by closure under subgroups.

**Where else.** [[grp.nilpotent.dihedral-nilpotent.proof-peel-off-the-centre]] (the upper series, reaching the same $D_b$ as a quotient instead of a subgroup); [[grp.nilpotent.false-extension-closed]] (the same small group $S_3 = D_3$ as witness).

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.05 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 5.** Let $G$ be a finite $p$-group. (a) Show that if $[G : Z(G)] = p^2$ then $G$ has class $2$. (b) Show that if $[G : Z(G)] = p^3$ then $G$ has class $2$ or $3$, and give an example of each with $p = 2$.

<details>
<summary>Solution</summary>

For a non-trivial group $G$, the upper series of $G/Z(G)$ is $Z_{i+1}/Z(G)$, from its definition; so the class of $G$ is one more than the class of $G/Z(G)$.

(a) $G/Z(G)$ has order $p^2$, so it is abelian ([[grp.pgroups.order-p-squared]]) and non-trivial: its class is $1$, and the class of $G$ is $2$.

(b) $G/Z(G)$ has order $p^3$, so by [[grp.nilpotent.class-bound-for-p-groups]] it has class $1$ or $2$, and $G$ has class $2$ or $3$.

*Class 3.* $D_8$, of order $16$, has centre $\langle r^4 \rangle$ of order $2$, index $8$, and class $3$ ([[grp.nilpotent.pair-d8-and-c2-x-d4]]).

*Class 2.* Let $G$ be the set of pairs $(x, z)$ with $x, z \in \mathbb{F}_2^3$, with product

$$(x, z)(x', z') = \big(x + x',\; z + z' + \beta(x, x')\big), \qquad \beta(x, x') = (x_1 x'_2,\; x_1 x'_3,\; x_2 x'_3).$$

Since $\beta$ is bilinear, $\beta(x, x') + \beta(x + x', x'') = \beta(x, x' + x'') + \beta(x', x'')$ (both sides equal $\beta(x, x') + \beta(x, x'') + \beta(x', x'')$), which is exactly associativity; $(0, 0)$ is the identity and $(x, z)^{-1} = (x, z + \beta(x, x))$. So $G$ is a group of order $64$. Elements $(0, w)$ commute with everything, and $(y, z)(0, w) = (y, z + w)$. Comparing $gh$ and $hg$ for $g = (x, z)$, $h = (x', z')$ gives $gh = hg \cdot (0, \beta(x, x') - \beta(x', x))$, so

$$[g, h] = (hg)^{-1}(gh) = \big(0,\; (x_1 x'_2 - x'_1 x_2,\; x_1 x'_3 - x'_1 x_3,\; x_2 x'_3 - x'_2 x_3)\big).$$

If $x \neq 0$ this is non-zero for a suitable basis vector $x'$ (take $x' = e_2$ if $x_1 \neq 0$, and $x' = e_1$ otherwise). So $Z(G) = \lbrace (0, z) \rbrace$, of order $8$ and index $8$, and $G' \le Z(G)$ with $G$ non-abelian: class $2$.

**Techniques.** [[tech.pass-to-quotient-by-centre]]: the class of $G$ is read from the class of $G/Z(G)$.

**Where else.** [[grp.nilpotent.p-groups-nilpotent.proof-induct-on-order-through-the-centre]]; [[grp.nilpotent.dihedral-nilpotent.proof-peel-off-the-centre]]; [[grp.pgroups.central-quotient-of-order-p-squared]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.06 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 6.** The argument below claims to prove that every finite $p$-group is nilpotent. Exactly one step is wrong. Name the step, and give a group that shows the principle used in that step to be false.

> Induct on $\lvert G \rvert$.
> (1) If $\lvert G \rvert = 1$, then $G$ is nilpotent, of class $0$.
> (2) If $\lvert G \rvert > 1$, the centre $Z(G)$ is not trivial, because $G$ is a non-trivial finite $p$-group ([[grp.pgroups.centre-nontrivial]]).
> (3) If $Z(G) = G$, then $G$ is abelian, hence nilpotent.
> (4) Otherwise $Z(G)$ is a $p$-group of smaller order than $G$, so by the induction hypothesis $Z(G)$ is nilpotent.
> (5) So $G$ has a non-trivial central subgroup, $Z(G)$, which is nilpotent; and a group with a non-trivial nilpotent central subgroup is nilpotent.
> Hence $G$ is nilpotent.

<details>
<summary>Solution</summary>

**Answer.** Step (5), with a group that is not nilpotent and has a non-trivial central subgroup; for example $C_2 \times S_3$. A marker accepts step (5) with any group that has these two properties.

The principle in step (5) is false. In $C_2 \times S_3$, of order $12$, the centre is $C_2 \times 1$: an element $(z, \sigma)$ is central exactly when $\sigma$ is central in $S_3$, and $Z(S_3) = 1$. So $C_2 \times 1$ is a non-trivial nilpotent central subgroup. But $(C_2 \times S_3)/(C_2 \times 1) \cong S_3$ has trivial centre, so $Z_2 = Z_1$, the upper series stops at a subgroup of order $2$, and $C_2 \times S_3$ is not nilpotent.

Step (4) is true but useless: $Z(G)$ is abelian, so it is nilpotent without any induction. The induction hypothesis must be applied to $G/Z(G)$, which is a $p$-group of smaller order, and then [[grp.nilpotent.central-quotient-criterion]] lifts nilpotency to $G$; that is Proof A.

**Techniques.** [[tech.search-the-small-groups-first]]: the principle of step (5) is tested on the smallest groups with a non-trivial centre that are not nilpotent.

**Where else.** [[grp.nilpotent.false-extension-closed]] (a normal subgroup and its quotient both nilpotent is not enough); [[grp.nilpotent.false-upper-series-reaches-1-or-g]], whose witness is the same group, $D_6 \cong C_2 \times S_3$.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.07 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 7.** Put the lines below in order to prove that a group of order $p^n$ with $n \ge 1$ has class at most $n$. Two lines do not belong; name them.

- **A.** Let $n \ge 1$, let $G$ have order $p^n$, and assume the statement for every group of order $p^m$ with $1 \le m < n$.
- **B.** The centre $Z(G)$ is non-trivial, since $G$ is a non-trivial finite $p$-group; write $\lvert Z(G) \rvert = p^k$, so that $1 \le k \le n$.
- **C.** If $k = n$, then $G = Z(G)$ is abelian, of class at most $1$, which is at most $n$.
- **D.** Otherwise $k < n$, and the quotient $G/Z(G)$ has order $p^{n-k}$ with $1 \le n - k < n$, so by the assumption its class is at most $n - k$.
- **E.** Since $Z(G)$ is central in $G$, the class of $G$ is at most one more than that of $G/Z(G)$, so at most $n - k + 1$, which is at most $n$ because $k \ge 1$.
- **F.** The subgroup $Z(G)$ has order $p^k < p^n$, so by the assumption $Z(G)$ has class at most $k$.
- **G.** Since $G$ is nilpotent, every subgroup of index $p$ in $G$ is normal.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D, E. Lines F and G do not belong.

A sets up a strong induction on $n$; no separate base case is needed, because for $n = 1$ line B gives $k = 1 = n$ and line C finishes. B introduces $k$, which C and D split on. D opens with "Otherwise", which refers to the case $k = n$ of C, so D comes directly after C; the order A, B, D, E, C is not accepted, because there "Otherwise" would follow B, which states no case. E uses the bound of D, so it comes last. The answer is therefore unique. Line F is true when $k < n$ but useless, since $Z(G)$ is abelian; it is the wrong quotient-or-subgroup choice of Exercise 6. Line G assumes that $G$ is nilpotent, which is what is being proved, and nothing uses it.

**Techniques.** [[tech.pass-to-quotient-by-centre]], within [[tech.induct-on-the-order]].

**Where else.** [[grp.nilpotent.p-groups-nilpotent.proof-induct-on-order-through-the-centre]], which this is; [[grp.nilpotent.maximal-class-series.proof-count-both-series-then-induct]] (Statement 4); [[grp.pgroups.subgroups-of-every-order]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.08 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 8.** Supply the missing step.

> Let $G$ be a finite $p$-group of class $c \ge 2$, and let $H = G/Z_{c-2}$. Then $Z(H) = Z_{c-1}/Z_{c-2}$, and $H/Z(H) \cong G/Z_{c-1}$. Suppose that $[G : Z_{c-1}] = p$. Then $\underline{\qquad\qquad}$. Hence $Z(H) = H$, that is $Z_{c-1} = G$, which contradicts the assumption that the class is $c$.

<details>
<summary>Solution</summary>

**Answer.** $H/Z(H)$ has order $p$, so it is cyclic; a group whose quotient by its centre is cyclic is abelian ([[grp.cosets.quotient-by-centre-cyclic]]); so $H$ is abelian.

The step turns "the top factor has order $p$" into "$H$ is abelian", which the next sentence rewrites as $Z(H) = H$. It is the heart of [[grp.nilpotent.class-bound-for-p-groups.proof-top-factor-is-not-cyclic]].

**Techniques.** [[tech.rule-out-cyclic-central-quotient]].

**Where else.** [[grp.pgroups.centre-index-at-least-p-squared]]; [[grp.pgroups.order-p-squared]]; the claim in [[grp.nilpotent.pair-d8-and-c2-x-d4]] that the last step up is never of order $2$.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.09 form=example-hunt marking=rule level=1 check=attacked,script -->
**Exercise 9.** In $U_3(\mathbb{F}_2)$, find an element $x$ of order $4$ and an element $y$ of order $2$ with $y x y = x^{-1}$ that together generate $U_3(\mathbb{F}_2)$. Does $U_3(\mathbb{F}_2)$ contain a subgroup isomorphic to $Q_8$? One isomorphic to $C_8$?

<details>
<summary>Solution</summary>

**Answer.** Any pair $(x, y)$ with the stated properties is accepted; there are $8$ of them. One is $x = \left(\begin{smallmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{smallmatrix}\right)$ and $y = \left(\begin{smallmatrix} 1 & 1 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{smallmatrix}\right)$. There is no subgroup isomorphic to $Q_8$ or to $C_8$.

Write $x = 1 + e_{12} + e_{23}$ and $y = 1 + e_{12}$, with $e_{ij}$ the matrix units. Over $\mathbb{F}_2$, $(1 + a)^2 = 1 + a^2$, so $x^2 = 1 + e_{13}$ and $x^4 = 1$: $x$ has order $4$, and $y^2 = 1$. Using $e_{12} e_{23} = e_{13}$ and that the other products of these units vanish, $y x = 1 + e_{23} + e_{13}$ and $y x y = 1 + e_{12} + e_{23} + e_{13}$, while $x^{-1} = 1 - a + a^2 = 1 + e_{12} + e_{23} + e_{13}$ for $a = e_{12} + e_{23}$. So $y x y = x^{-1}$. The powers of $x$ are $1$, $x$, $1 + e_{13}$ and $x^{-1}$, and $y$ is none of them, so $\langle x, y \rangle$ has order $8 = \lvert U_3(\mathbb{F}_2) \rvert$; it is $U_3(\mathbb{F}_2)$, and the relations show it is $D_4$.

Why there are $8$ pairs: in $D_4 = \langle x \rangle \cup \langle x \rangle y$ the elements of order $4$ are $x$ and $x^{-1}$, and the involutions other than the central one, $x^2$, are the four elements $x^j y$. Each $x^j y$ inverts $x$ and $x^{-1}$ and lies outside $\langle x \rangle$, so it generates the group with either of them; the central involution $x^2$ commutes with $x$, so it does not invert it. That gives $2 \cdot 4 = 8$ pairs.

A subgroup isomorphic to $Q_8$ would have order $8$, so it would be the whole group $D_4$; but $D_4$ has five elements of order $2$ ($x^2$, $y$, $xy$, $x^2 y$, $x^3 y$) and $Q_8$ has one. For $C_8$: every element is $1 + a$ with $a^3 = 0$, and $(1 + a)^4 = 1 + a^4 = 1$, so no element has order $8$. (Every group of order $8$ does embed in some unitriangular group over $\mathbb{F}_2$, by Proof C, in $U_8(\mathbb{F}_2)$.)

**Techniques.** [[tech.realise-inside-a-concrete-group]].

**Where else.** [[grp.nilpotent.p-groups-nilpotent.proof-embed-in-unitriangular-matrices]]; [[x.grp.nilpotent.p-groups-nilpotent.16]]; [[grp.zoo.heisenberg-p]], the case of odd $p$.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.10 form=compute marking=rule level=3 check=attacked -->
**Exercise 10.** (a) How many conjugacy classes has a non-abelian group of order $p^3$? (b) How many has a group of order $p^4$ of maximal class? Give each answer as a polynomial in $p$.

<details>
<summary>Solution</summary>

**Answer.** (a) $p^2 + p - 1$. (b) $2p^2 - 1$.

The size of the class of $x$ is $[G : C_G(x)]$, and $G$ is the disjoint union of its classes ([[grp.actions.class-equation]]); we count the classes of each size.

(a) $\lvert Z(G) \rvert = p$: it is non-trivial, a proper subgroup, and not of index $p$ ([[grp.pgroups.centre-index-at-least-p-squared]]). For $x \notin Z(G)$, the centraliser contains $\langle x \rangle Z(G)$, of order at least $p^2$ since $x \notin Z(G)$, and is not $G$; so $\lvert C_G(x) \rvert = p^2$ and the class of $x$ has $p$ elements. So there are $p$ classes of size $1$ and $(p^3 - p)/p = p^2 - 1$ classes of size $p$: in all $p^2 + p - 1$.

(b) By [[grp.nilpotent.maximal-class-series]], $\lvert Z(G) \rvert = p$, $\gamma_3 = Z(G)$ and $\gamma_2$ has order $p^2$. Choose $y \in \gamma_2 \setminus Z(G)$. For every $g$, $[y, g] \in [\gamma_2, G] = \gamma_3 = Z(G)$, which is central, so $[y, gh] = [y, h][y, g]^h = [y, g][y, h]$, and $g \mapsto [y, g]$ is a homomorphism from $G$ to $Z(G)$. Its kernel is $C_G(y)$, which therefore has index at most $p$, and is not $G$ since $y \notin Z(G)$. So $A = C_G(y)$ has index $p$. Since $\gamma_2 = \langle y \rangle Z(G)$, $A = C_G(\gamma_2)$; and $\gamma_2$, of order $p^2$, is abelian, so $\gamma_2 \le A$ and $\gamma_2 \le Z(A)$. Then $A/Z(A)$ is a quotient of $A/\gamma_2$, of order $p$, so it is cyclic and $A$ is abelian ([[grp.cosets.quotient-by-centre-cyclic]]).

- For $x \in Z(G)$: $p$ classes of size $1$.
- For $x \in A \setminus Z(G)$: $C_G(x) \ge A$ and $C_G(x) \neq G$, so $C_G(x) = A$ and the class has $p$ elements: $(p^3 - p)/p = p^2 - 1$ classes.
- For $x \notin A$: $C_G(x) \ge \langle x \rangle Z(G)$, of order at least $p^2$, and $C_G(x) \neq G$ because $x \notin Z(G) = \gamma_3 \le A$. If $\lvert C_G(x) \rvert$ were $p^3$, then $C_G(x) A = G$, because $C_G(x)$ contains $x \notin A$ and $A$ has index $p$; so $C_G(x) \cap A$ would have order $p^3 \cdot p^3 / p^4 = p^2$; its elements commute with $x$ and with the abelian group $A$, hence with $\langle x, A \rangle = G$, so $Z(G)$ would have order at least $p^2$, which is false. So $\lvert C_G(x) \rvert = p^2$ and the class has $p^2$ elements: $(p^4 - p^3)/p^2 = p^2 - p$ classes.

In all $p + (p^2 - 1) + (p^2 - p) = 2p^2 - 1$. For $p = 2$ this is $7$, the number of classes of $D_8$, $SD_{16}$ and $Q_{16}$.

**Techniques.** [[tech.commutator-map-is-a-homomorphism]] (to find the abelian subgroup $A$ of index $p$); [[tech.rule-out-cyclic-central-quotient]] (to see that $A$ is abelian).

**Where else.** [[grp.nilpotent.grun-lemma]]; [[grp.pgroups.non-abelian-order-p-cubed-shape]], where part (a) is proved in other ways; [[grp.pgroups.class-number-congruence]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.11 form=true-false marking=rule level=4 check=attacked -->
**Exercise 11.** True or false: if every element of an infinite group $G$ has order a power of $p$, then the centre of $G$ is non-trivial.

<details>
<summary>Solution</summary>

**Answer.** False.

Let $P = \mathbb{Z}[\tfrac1p]/\mathbb{Z}$, written additively: the rationals with denominator a power of $p$, modulo the integers. It is infinite, and each element has order a power of $p$. Let $B$ be the set of functions $f : P \to \mathbb{F}_p$ that are zero outside a finite set, a group under addition of exponent $p$. Let $P$ act on $B$ by translation, $(t \cdot f)(q) = f(q - t)$, and let $W = B \rtimes P$, with product $(f, t)(g, u) = (f + t \cdot g, t + u)$. This is the restricted wreath product $C_p \wr P$ ([[grp.products.wreath-product]]).

*Every element has order a power of $p$.* Let $(f, t) \in W$, where $t$ has order $p^k$. Then $(f, t)^{p^k} = \big(\sum_{j=0}^{p^k - 1} (jt) \cdot f,\; 0\big)$, an element of $B$, whose order divides $p$. So the order of $(f, t)$ divides $p^{k+1}$.

*The centre is trivial.* Let $(f, t)$ be central, and let $\delta_q \in B$ be the function equal to $1$ at $q$ and $0$ elsewhere. Then $(f, t)(\delta_0, 0) = (f + \delta_t, t)$ and $(\delta_0, 0)(f, t) = (\delta_0 + f, t)$, so $\delta_t = \delta_0$ and $t = 0$. Next, $(f, 0)$ commutes with $(0, u)$ exactly when $u \cdot f = f$; if this holds for every $u \in P$, then $f$ takes the same value at every point of $P$, because $P$ acts transitively on itself. A function with finite support on the infinite set $P$ that is constant is zero. So $(f, t) = (0, 0)$.

The finite analogue behaves differently: in $C_p \wr C_{p^k}$ every function is finitely supported, and the non-zero constant functions are central. The infinite set $P$ is exactly what removes them. The locally dihedral group of [[grp.nilpotent.false-infinite-p-groups-nilpotent]] shows the opposite failure: a non-trivial centre, and still not nilpotent.

**Techniques.** None from the registry. The solution builds a witness by a standard construction and checks the two properties directly.

**Where else.** [[grp.pgroups.false-infinite-p-group-has-centre]], which uses an infinite elementary abelian group in place of $P$; [[grp.pgroups.centre-nontrivial]], whose proof by counting fixed points needs the finite set.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $G$ be a finite $p$-group and $N$ a normal subgroup of $G$ of order $p^k$. Show that for every $j$ with $0 \le j \le k$ there is a normal subgroup of $G$ of order $p^j$ contained in $N$.

<details>
<summary>Solution</summary>

Induct on $k$. For $k = 0$ take $1$. Let $k \ge 1$. Among the non-trivial normal subgroups of $G$ contained in $N$, choose one, $M$, of least order. A normal subgroup of $G$ contained in $M$ is contained in $N$, so by the choice of $M$ it is $1$ or $M$; so $M/1$ is a chief factor of $G$. Since $G$ is a $p$-group, $\lvert M \rvert = p$ by [[grp.nilpotent.chief-factors-central]].

Now $N/M$ is a normal subgroup of the $p$-group $G/M$, of order $p^{k-1}$. By induction, for each $j'$ with $0 \le j' \le k - 1$ there is a normal subgroup of $G/M$ of order $p^{j'}$ inside $N/M$. By the correspondence theorem ([[grp.homs.correspondence]]) it is $L/M$ for a normal subgroup $L$ of $G$ with $M \le L \le N$ and $\lvert L \rvert = p^{j'+1}$. As $j'$ runs from $0$ to $k - 1$ this gives every $j$ from $1$ to $k$, and $j = 0$ is given by $1$. $\blacksquare$

With $N = G$ this is the theorem that a group of order $p^n$ has a normal subgroup of every order $p^j$, $j \le n$.

**Techniques.** [[tech.take-a-minimal-normal-subgroup]]; [[tech.lift-from-a-quotient]].

**Where else.** [[grp.pgroups.subgroups-of-every-order]]; [[grp.series.chief-series]]; [[grp.solvable.minimal-normal-elementary-abelian]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.13 form=explore marking=judged level=3 check=attacked -->
**Exercise 13.** Let $G$ be a finite $p$-group with an abelian subgroup $A$ of index $p$, and let $x \in G \setminus A$. Write $A$ additively, and for $a \in A$ write $a^x = x^{-1} a x$.

(a) Describe every term $\gamma_i(G)$ with $i \ge 2$ in terms of the map $\varphi(a) = a^x - a$ on $A$, and deduce the class of $G$ from $\varphi$.
(b) Find the class of a Sylow $p$-subgroup of $S_{p^2}$.
(c) What is the largest class of a group of order $p^n$ with an abelian subgroup of index $p$? Test small cases, conjecture, and prove what you can.

<details>
<summary>Solution</summary>

(a) **Claim.** $\gamma_i(G) = \varphi^{\,i-1}(A)$ for every $i \ge 2$, and the class of $G$ is the least $c \ge 1$ with $\varphi^c = 0$.

A subgroup of index $p$ in a $p$-group is normal ([[grp.pgroups.maximal-subgroups]]), so conjugation by $x$ is an automorphism of the abelian group $A$, and $\varphi$, the difference of two endomorphisms, is an endomorphism of $A$. Also $[a, x] = a^{-1} x^{-1} a x$, which in additive notation is $-a + a^x = \varphi(a)$. Since $A$ has index $p$ and $x \notin A$, $G = A \langle x \rangle$, and every $g \in G$ is $b x^j$ with $b \in A$.

Let $M \le A$ with $M^x = M$. For $m \in M$ and $g = b x^j$, using $[m, b x^j] = [m, x^j] [m, b]^{x^j}$ and $[m, b] = 0$, we get $[m, g] = m^{x^j} - m = \varphi_j(m)$, where $\varphi_j(m) = m^{x^j} - m$. Writing conjugation by $x$ as an operator $\xi$, $\varphi = \xi - 1$ and $\varphi_j = \xi^j - 1 = (\xi^{j-1} + \dots + 1)\varphi$, and $\varphi(M)$ is $\xi$-invariant; so $[m, g] \in \varphi(M)$. Conversely $\varphi(m) = [m, x]$. So $[M, G] = \varphi(M)$. For $i = 2$: $\varphi(A)$ is normal (it is $\xi$-invariant and $A$ is abelian), and modulo $\varphi(A)$ the element $x$ commutes with $A$, so $G/\varphi(A)$ is abelian and $G' \le \varphi(A) = [A, x] \le G'$. Then by induction $\gamma_{i+1} = [\varphi^{i-1}(A), G] = \varphi^i(A)$. The class is the least $c$ with $\gamma_{c+1} = 0$, that is $\varphi^c(A) = 0$.

(b) $\lvert S_{p^2} \rvert$ has $p$-part $p^{p+1}$, and a Sylow $p$-subgroup is $P = \langle a, t \rangle$ with $a = (1\,2\,\cdots\,p)$ and $t$ the permutation with $t(kp + j) = ((k + 1) \bmod p)\,p + j$ for $0 \le k \le p - 1$ and $1 \le j \le p$, which moves the block $\lbrace kp+1, \dots, kp+p \rbrace$ onto the next block, keeping the position inside the block ([[grp.sylow.sylow-of-sn]]). Then $t^p = e$. The base $A$, generated by $a$ and its conjugates by powers of $t$ (one $p$-cycle on each block), is $\mathbb{F}_p^p$, abelian of index $p$, and conjugation by $t$ permutes its coordinates cyclically. As a module over $\mathbb{F}_p[\xi]$ it is generated by one coordinate vector, whose $p$ translates form a basis, so $A \cong \mathbb{F}_p[\xi]/(\xi^p - 1)$. In characteristic $p$, $\xi^p - 1 = (\xi - 1)^p$, so with $y = \xi - 1$, $A \cong \mathbb{F}_p[y]/(y^p)$ and $\varphi$ is multiplication by $y$. Then $\varphi^i(A) = y^i A$ has dimension $p - i$, non-zero for $i < p$ and zero for $i = p$. **The class is $p$**; since $\lvert P \rvert = p^{p+1}$, $P = C_p \wr C_p$ has maximal class. For $p = 2$ it is $D_4$; for $p = 3$, of order $81$, the class is $3$.

(c) **Answer.** $n - 1$, for every $n \ge 2$; it cannot be more, by the class bound. Proved below for $p = 2$ and $p = 3$ and every $n$, and for every $p$ when $n \le p + 1$.

*Tests.* For $p = 2$, $D_{2^{n-1}}$ has the cyclic subgroup $\langle r \rangle$ of index $2$ and class $n - 1$ ([[grp.nilpotent.dihedral-nilpotent]]). For any $p$ and $2 \le n \le p + 1$, the quotient $P/\gamma_n(P)$ of the group of part (b) has order $p^{p+1} / p^{p+1-n} = p^n$, class $n - 1$ (its lower series is $\gamma_i(P)/\gamma_n(P)$), and the abelian subgroup $A/\gamma_n(P)$ of index $p$.

*An obstruction.* If $A$ has exponent $p$, then $\varphi^p = (\xi - 1)^p = \xi^p - 1$ in characteristic $p$, and $\xi^p$ is conjugation by $x^p \in A$, which is trivial on the abelian group $A$; so $\varphi^p = 0$ and the class is at most $p$. To pass order $p^{p+1}$ the subgroup $A$ must have larger exponent.

*$p = 3$, every $n$.* Let $\mathcal{O} = \lbrace u + v\omega : u, v \in \mathbb{Z} \rbrace$ with $\omega^2 = -1 - \omega$, a commutative ring without zero divisors (a subring of $\mathbb{C}$), and $\pi = \omega - 1$. Multiplication by $\pi$ has matrix $\left(\begin{smallmatrix} -1 & -1 \\ 1 & -2 \end{smallmatrix}\right)$ in the basis $1, \omega$, of determinant $3$, so $\lvert \mathcal{O}/\pi\mathcal{O} \rvert = 3$; and since multiplication by $\pi^j$ is injective, $\lvert \pi^j \mathcal{O}/\pi^{j+1}\mathcal{O} \rvert = 3$ for every $j$. For $k \ge 1$ let $A_k = \mathcal{O}/\pi^k \mathcal{O}$, of order $3^k$, and $G_k = A_k \rtimes \langle x \rangle$ with $x$ of order $3$ acting by multiplication by $\omega$. This map preserves $\pi^k\mathcal{O}$, and its cube is the identity since $\omega^3 = 1$; it has order $3$ when $k \ge 2$, because $\omega - 1 = \pi$ does not lie in $\pi^2\mathcal{O}$, and it is the identity when $k = 1$, so that $G_1 = C_3 \times C_3$. Here $\varphi$ is multiplication by $\omega^{-1} - 1 = -\omega^2 \pi$, a unit times $\pi$, so $\varphi^i(A_k) = \pi^i \mathcal{O}/\pi^k \mathcal{O}$, of order $3^{k-i}$. By part (a) $G_k$, of order $3^{k+1}$, has class $k$. With $n = k + 1$ this is class $n - 1$ for every $n \ge 2$.

*What else a reader might find.* For any odd $p$ the same construction with $\mathbb{Z}[\zeta_p]$ in place of $\mathcal{O}$ and $\pi = \zeta_p - 1$ gives class $n - 1$ for every $n$; it needs that the cyclotomic polynomial $\Phi_p$ is irreducible and that $\Phi_p(1) = p$, which gives $\lvert \mathbb{Z}[\zeta_p]/\pi \rvert = p$. That step is not proved here. A reader might also notice that in all these examples $\gamma_2 = \varphi(A)$ has index exactly $p$ in $A$, which part (a) and the maximal class theorem together force.

**Techniques.** [[tech.commute-down-a-normal-subgroup]] (the chain $A \ge [A, G] \ge [A, G, G] \ge \dots$, computed as $\varphi^i(A)$); [[tech.realise-inside-a-concrete-group]] (the Sylow subgroup inside $S_{p^2}$, and $G_k$ built from $\mathcal{O}$).

**Where else.** [[grp.nilpotent.dihedral-nilpotent.proof-commutators-with-the-cyclic-subgroup]] (the case $A$ cyclic, where $\varphi$ is multiplication by $u - 1$); [[grp.nilpotent.false-infinite-p-groups-nilpotent]] (where $\varphi$ is multiplication by $-2$ and is onto); [[grp.pgroups.false-abelian-index-p-gives-class-two]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.14 form=example-hunt marking=rule level=3 check=attacked -->
**Exercise 14.** Is there a group of order $p^4$ whose centre has order $p$ and whose class is $2$? Answer with such a group, or with "none". The answer is marked; the reason is in the solution.

<details>
<summary>Solution</summary>

**Answer.** None. The reason, below, is that a group of order $p^4$ with centre of order $p$ has maximal class $3$.

Suppose $G$ has order $p^4$, $\lvert Z(G) \rvert = p$ and class $2$. Then $1 \neq G' \le Z(G)$, so $G' = Z(G)$, of order $p$. Since every commutator is central, $[xy, z] = [x, z][y, z]$, $[x, yz] = [x, y][x, z]$ and $[x^m, y] = [x, y]^m$ ([[grp.pgroups.class-two-identities]]). In particular $[x^p, y] = [x, y]^p = 1$ for all $y$, so $x^p \in Z(G)$. So $V = G/Z(G)$ is abelian (as $G' \le Z(G)$) of exponent $p$ and order $p^3$: a vector space of dimension $3$ over $\mathbb{F}_p$.

Fix an isomorphism of $Z(G)$ with $\mathbb{F}_p$ and define $B(xZ, yZ) = [x, y]$. It is well defined, because $[xz, y] = [x, y][z, y] = [x, y]$ for $z \in Z(G)$, and bilinear by the identities above. It is alternating: $B(v, v) = 0$. And it is non-degenerate: if $B(xZ, \cdot) = 0$ then $x$ commutes with every element, so $xZ = 0$.

Take a basis of $V$ and let $M$ be the matrix of $B$. Since $B$ is alternating, $0 = B(v + w, v + w) = B(v, w) + B(w, v)$, so $M$ is skew-symmetric with zero diagonal:

$$M = \begin{pmatrix} 0 & a & b \\ -a & 0 & c \\ -b & -c & 0 \end{pmatrix}, \qquad \det M = -a(0 \cdot 0 + bc) + b(ac - 0) = 0 .$$

So some non-zero $v$ has $B(v, \cdot) = 0$, contradicting non-degeneracy. Hence the class is not $2$. It is not $1$, since $Z(G) \neq G$, and it is at most $3$ by the class bound. So it is $3$.

At order $p^5$ the obstruction disappears: $V$ can have dimension $4$, and Exercise 3 gives a group of order $32$ with centre of order $2$ and class $2$.

**Techniques.** [[tech.compute-with-central-commutators]]; [[tech.do-linear-algebra-over-fp]].

**Where else.** [[grp.pgroups.extraspecial-symplectic-form]], where the same form forces the order of an extraspecial group to be an odd power of $p$; [[grp.pgroups.class-two-commutator-pairing]]; the class-$3$ groups of [[grp.nilpotent.eg-order-sixteen-by-class]], which are exactly those with centre of order $2$.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $R$ be a commutative ring with $1 \neq 0$, $n \ge 2$, and $U = U_n(R)$, with $U^{(k)}$ as in [[grp.nilpotent.unitriangular-nilpotent]]. Show that $Z_k(U) = U^{(n-k)}$ for $0 \le k \le n - 1$.

<details>
<summary>Solution</summary>

Write $\mathfrak{n}_k$ for the matrices vanishing on the first $k - 1$ superdiagonals, as in the first proof of the theorem, so $U^{(k)} = 1 + \mathfrak{n}_k$, and recall that $U$ has class $c = n - 1$ and $\gamma_j = U^{(j)}$.

*$U^{(n-k)} \le Z_k$.* By [[grp.nilpotent.central-series]], $\gamma_{c+1-k} \le Z_k$, and $\gamma_{c+1-k} = \gamma_{n-k} = U^{(n-k)}$.

*$Z_k \le U^{(n-k)}$, by induction on $k$.* For $k = 0$ both are $1$. Suppose $Z_k = U^{(n-k)}$ with $k + 1 \le n - 1$, and let $x = 1 + a \in Z_{k+1}$. Suppose, for a contradiction, that $x \notin U^{(n-k-1)}$. Then $a$ has a non-zero entry on some superdiagonal $m$ with $m < n - k - 1$; take $m$ least, and an entry $a_{i, i+m} \neq 0$. Then $a \in \mathfrak{n}_m$.

Choose $g = 1 + b$ as follows. If $i + m < n$, let $b = e_{i+m, i+m+1}$. Then $(ab)_{i, i+m+1} = a_{i, i+m} \neq 0$, while $(ba)_{i, \cdot} = 0$ because row $i$ of $b$ is zero. If $i + m = n$, then $i \ge 2$ (as $m \le n - 2$); let $b = e_{i-1, i}$. Then $(ba)_{i-1, i+m} = a_{i, i+m} \neq 0$, while $ab$ is zero outside column $i$, and $i + m \neq i$. In both cases $ab - ba$ has a non-zero entry on superdiagonal $m + 1$.

Now $[x, g] = 1 + (gx)^{-1}(xg - gx) = 1 + (gx)^{-1}(ab - ba)$. Write $(gx)^{-1} = 1 + d$ with $d \in \mathfrak{n}_1$. Since $ab - ba \in \mathfrak{n}_{m+1}$, the product $d(ab - ba)$ lies in $\mathfrak{n}_{m+2}$, so on superdiagonal $m + 1$ the matrix $[x, g] - 1$ agrees with $ab - ba$ and has a non-zero entry. As $m + 1 < n - k$, $[x, g] \notin U^{(n-k)} = Z_k$. But $x \in Z_{k+1}$ means $[x, g] \in Z_k$ for every $g$: a contradiction. So $Z_{k+1} \le U^{(n-k-1)}$. $\blacksquare$

So the upper series is the lower series read backwards: $Z_k = \gamma_{n-k}$.

**Techniques.** [[tech.filter-by-superdiagonals]].

**Where else.** [[grp.nilpotent.unitriangular-nilpotent.proof-powers-of-the-strictly-upper-ideal]]; [[grp.nilpotent.maximal-class-series]], the other family in this lesson where the two series coincide; [[grp.nilpotent.false-upper-equals-lower]], where they do not.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.p-groups-nilpotent.16 form=prove marking=judged level=3 check=attacked -->
**Exercise 16.** Let $P$ be a finite $p$-group and $\rho : P \to GL(V)$ a homomorphism, where $V$ is a vector space of dimension $N \ge 1$ over $\mathbb{F}_p$. (a) Show that some non-zero vector of $V$ is fixed by every $\rho(g)$. (b) Deduce that $V$ has a basis in which every $\rho(g)$ is upper unitriangular. (c) What does this do to Proof C?

<details>
<summary>Solution</summary>

(a) $P$ acts on the finite set $V$, of size $p^N$, through $\rho$. By [[grp.actions.fixed-point-congruence]] the number of fixed vectors is congruent to $p^N \equiv 0$ modulo $p$. The zero vector is fixed, so there are at least $p$ fixed vectors, and one of them, $v_1$, is non-zero.

(b) Induct on $N$. If $N = 1$, $v_1$ spans $V$ and every $\rho(g)$ is the identity, a $1 \times 1$ unitriangular matrix. Let $N \ge 2$. The line $L = \mathbb{F}_p v_1$ is preserved by every $\rho(g)$, so $P$ acts linearly on $V/L$, of dimension $N - 1$. By induction $V/L$ has a basis $\bar w_2, \dots, \bar w_N$ with $\rho(g)\bar w_j \in \bar w_j + \operatorname{span}(\bar w_2, \dots, \bar w_{j-1})$ for every $g$ and $j$. Choose preimages $w_j \in V$. Then $v_1, w_2, \dots, w_N$ is a basis of $V$, $\rho(g) v_1 = v_1$, and $\rho(g) w_j \in w_j + \operatorname{span}(v_1, w_2, \dots, w_{j-1})$, the extra multiple of $v_1$ coming from $L$. So in this basis the matrix of $\rho(g)$ has $1$ on the diagonal and zeros below it.

(c) Applied to the regular representation of Proof C, (b) conjugates $P(G)$ into $U_N(\mathbb{F}_p)$ directly, with no appeal to [[grp.sylow.sylow-of-gl]], [[grp.sylow.containment]] or [[grp.sylow.conjugacy]]. What remains of Proof C is the fixed-point congruence and the unitriangular theorem; so Proof C, like Proofs A and B, rests on counting fixed points modulo $p$.

**Techniques.** [[tech.count-fixed-points-mod-p]].

**Where else.** [[grp.pgroups.p-subgroups-of-gl-are-unitriangular]], which is parts (a) and (b); [[grp.pgroups.centre-nontrivial]] (conjugation on $G$); [[grp.sylow.containment]] (a $p$-group acting on cosets).

</details>

## Techniques in this lesson

**[[tech.pass-to-quotient-by-centre]]: pass to $G/Z(G)$, whose class is one less, and lift.** Used in Proof A of the main theorem, in Statement 4 of the theorem on maximal class (where $G/Z(G)$ again has maximal class), in Proof B of the dihedral theorem (where $D_n/Z(D_n) \cong D_{n/2}$), and in Exercises 5 and 7. Where else: [[grp.nilpotent.central-quotient-criterion]]; [[grp.nilpotent.nilpotent-group]]; [[grp.pgroups.normalisers-grow]].

**[[tech.induct-on-the-order]]: strong induction on the order, through a smaller quotient.** Used in Proof A and in Exercise 7, where the smaller group is $G/Z(G)$. Where else: [[grp.actions.cauchy]]; [[grp.sylow.existence]]; [[grp.pgroups.subgroups-of-every-order]].

**[[tech.rule-out-cyclic-central-quotient]]: a non-trivial quotient by the centre is never cyclic.** Used in the first proof of the class bound (applied to $G/Z_{c-2}$, not to $G$), in Exercise 8, and in Exercise 10, to see that a subgroup containing $\gamma_2$ with index $p$ is abelian. Where else: [[grp.pgroups.order-p-squared]]; [[grp.pgroups.centre-index-at-least-p-squared]]; [[grp.homs.inner-automorphisms]].

**[[tech.realise-inside-a-concrete-group]]: model the group by matrices, permutations or affine maps.** Used in Proof C (a finite $p$-group inside $U_N(\mathbb{F}_p)$), in the models of the examples, in Exercise 3 (an extraspecial group from Kronecker products), in Exercise 9 ($D_4$ as $U_3(\mathbb{F}_2)$) and in Exercise 13 (the Sylow subgroup of $S_{p^2}$, and a group built from $\mathbb{Z}[\omega]$). Where else: [[grp.permutations.cayley]]; [[grp.zoo.heisenberg-p]]; [[grp.products.holomorph]].

**[[tech.count-fixed-points-mod-p]]: a $p$-group acting on a set fixes a number of points congruent to the size of the set modulo $p$.** Used in Exercise 16, to find a fixed vector and so remove the Sylow theorems from Proof C. It also lies under Proofs A and B, through [[grp.pgroups.centre-nontrivial]], though those proofs only cite it. Where else: [[grp.actions.fixed-point-congruence]]; [[grp.sylow.counting]]; [[grp.pgroups.normal-meets-centre]].

**[[tech.filter-by-superdiagonals]]: sort unitriangular matrices by their first non-zero superdiagonal.** Used in the first proof of the unitriangular theorem and in Exercise 15. Where else: [[grp.sylow.sylow-of-gl]]; [[grp.zoo.heisenberg-p]].

**[[tech.subdirect-embedding]]: embed in a product of two quotients.** Used in the second proof of the unitriangular theorem, where the two corner maps embed $U_n(R)$ modulo a central subgroup in $U_{n-1}(R) \times U_{n-1}(R)$. Where else: [[grp.nilpotent.nilpotent-group]]; [[grp.products.goursat]].

**[[tech.commute-down-a-normal-subgroup]]: follow $N \ge [N, G] \ge [N, G, G] \ge \cdots$.** Used in Proof A of the dihedral theorem (with $N = \langle r \rangle$), in the second proof of the theorem on chief factors (modulo $K$), and in Exercise 13 (with $N = A$). Where else: [[grp.nilpotent.normal-meets-centre.proof-commute-down-with-g]].

**[[tech.commutator-map-is-a-homomorphism]]: when $[y, g]$ is always central, $g \mapsto [y, g]$ is a homomorphism.** Used in Exercise 10, to find an abelian subgroup of index $p$ in a group of order $p^4$ of maximal class. Where else: [[grp.nilpotent.grun-lemma.proof-commutator-map-is-a-homomorphism]].

**[[tech.compute-with-central-commutators]]: in class $2$ the commutator is bilinear.** Used in Exercise 14, to make $G/Z(G)$ a vector space with an alternating form. Where else: [[grp.pgroups.order-p-cubed]]; [[grp.pgroups.extraspecial-symplectic-form]].

**[[tech.do-linear-algebra-over-fp]]: treat an elementary abelian section as a vector space.** Used in Exercise 14 (a determinant rules out a non-degenerate alternating form in dimension $3$). Where else: [[grp.pgroups.elementary-abelian]]; [[grp.pgroups.burnside-basis]].

**[[tech.take-a-minimal-normal-subgroup]] and [[tech.lift-from-a-quotient]].** Used together in Exercise 12: a minimal normal subgroup inside $N$ has order $p$, induction runs in $G/M$, and the answer is pulled back. Where else: [[grp.series.chief-series]]; [[grp.homs.correspondence]]; [[grp.pgroups.subgroups-of-every-order]].

**[[tech.search-the-small-groups-first]]: test a general principle on the standard small groups.** Used in Exercise 6, where $C_2 \times S_3$ refutes the principle of step (5), and in choosing the witnesses $S_3$, $D_6$, $Q_8$ and $C_2 \times D_4$ for the false statements. Where else: [[grp.zoo.counterexamples]]; [[grp.nilpotent.false-normal-meets-centre-converse]].

Exercises 1, 2, 4 and 11 use none of these techniques; each says so in its solution, with what it uses in their place.

Two moves recur here that the registry does not record, and they are proposed separately. One is to share out the exponent along a strictly increasing chain of subgroups of a group of order $p^n$: every step multiplies the order by at least $p$, so a large step at one place forces small steps elsewhere (Proof B, both proofs of the class bound, Statements 1 and 2 of the theorem on maximal class). The other is to write an abelian normal subgroup additively, so that commuting with a fixed element $x$ is the endomorphism $\xi - 1$ and the lower central series becomes the images of its powers (Proof A of the dihedral theorem, the locally dihedral group, Exercise 13).

## Connections

- **What the main theorem uses.** Only that a non-trivial finite $p$-group has a non-trivial centre ([[grp.pgroups.centre-nontrivial]]), applied to every quotient, together with the criterion that nilpotency lifts through a central subgroup ([[grp.nilpotent.central-quotient-criterion]]). Proof C replaces the centre by the Sylow theorems in $GL_N(\mathbb{F}_p)$ and the unitriangular theorem; Exercise 16, which is [[grp.pgroups.p-subgroups-of-gl-are-unitriangular]], shows that all three proofs rest on the fixed-point congruence.
- **What uses it.** The description of finite nilpotent groups as direct products of their Sylow subgroups ([[grp.nilpotent.finite-characterisation]]) needs it for the direction "a direct product of $p$-groups is nilpotent". The theorem on chief factors applies it to show that a chief series of a $p$-group has factors of order $p$, and so (Exercise 12) recovers [[grp.pgroups.subgroups-of-every-order]].
- **What the class bound is the same idea as.** Its first proof is [[grp.pgroups.centre-index-at-least-p-squared]] applied one level up the upper series, to $G/Z_{c-2}$ instead of $G$. Its second proof rests on [[grp.pgroups.cyclic-iff-one-maximal]], a different fact.
- **What it illuminates.** The dihedral theorem computes the lower series of every $2$-group with a cyclic subgroup of index $2$ ([[grp.pgroups.dihedral-quaternion-semidihedral]]) from one number, $u - 1$: when $u \equiv 3 \pmod 4$ the class is maximal, and for the modular group, where $u \equiv 1 \pmod 4$, it is $2$.
- **What it contrasts with.** In a group of maximal class, and in $U_n(R)$ (Exercise 15), the two central series are the same chain read in opposite directions; in general they are not ([[grp.nilpotent.false-upper-equals-lower]], whose witness $C_2 \times D_4$ is the second case of the pair). The theorem fails for infinite $p$-groups ([[grp.nilpotent.false-infinite-p-groups-nilpotent]]), and an infinite $p$-group need not even have a non-trivial centre (Exercise 11, and [[grp.pgroups.false-infinite-p-group-has-centre]]).
- **What it is easily confused with.** "Every element has prime power order" is not "the order is a prime power" ([[grp.nilpotent.false-prime-power-element-orders]]); "the top step is at least $p^2$" is not "every step is $p$" ([[grp.nilpotent.false-upper-terms-have-order-p-to-the-i]]); "non-abelian" is not "maximal class" ([[grp.nilpotent.false-non-abelian-p-group-has-maximal-class]]).
- No connection was looked for outside group theory, beyond the remark in the comparison of the unitriangular proofs that $1 + I$ is nilpotent for a nilpotent ideal $I$ of any ring.

## Check record

**Attack, round 1 (5 December 2026).** A second agent, given only this lesson, read the whole of it: all 45 units, the front matter, the preamble, the comparison paragraphs and the last three sections. It re-derived every proof and solution by hand and recomputed the concrete claims by brute force with its own code. It raised 19 objections: 1 error, 2 gaps, 4 unclear, 12 nits. All 19 were fixed; none is open, and no unit is disputed. Every unit is now marked `attacked`. A second round followed; it is recorded below.

1. [[grp.nilpotent.p-groups-nilpotent.proof-induct-on-order-through-the-centre]], [[grp.nilpotent.p-groups-nilpotent.proof-embed-in-unitriangular-matrices]], and more mildly [[grp.nilpotent.class-bound-for-p-groups.proof-abelianisation-is-not-cyclic]] (gap). Proofs A and C are marked as proofs of the whole main theorem, but A does not prove the strict increase of the upper series and C proves only nilpotency, with class at most $p^n - 1$; the second proof of the class bound does not prove $[G : Z_{c-1}] \ge p^2$. *Fixed:* Proofs A and C are retitled by what they prove, and each of the three proofs now opens with a line *What it proves*, saying which parts it proves and which proof proves the rest; a paragraph under the main theorem says the same. No id changed.
2. [[grp.nilpotent.dihedral-nilpotent.proof-peel-off-the-centre]] (gap). Titled "Proof B of Consequence 1", it does not prove the formula for $\gamma_i(D_n)$ in Consequence 1, nor mention maximal class. *Fixed:* retitled "Proof B of the nilpotency criterion and the class in Consequence 1", with a line saying that the formula for $\gamma_i$ and Consequence 2 are proved by Proof A alone; the induction now also notes that class $k$ is maximal for $D_{2^k}$, of order $2^{k+1}$, when $k \ge 2$.
3. [[x.grp.nilpotent.p-groups-nilpotent.07]] (error). The order A, B, D, E, C was an equally valid proof, so the rule-marked answer was not unique, and the stated reason "D needs $k < n$, so it follows C" was false. *Fixed:* line D now opens "Otherwise $k < n$", referring to the case of line C, so it must come directly after C; the solution says why A, B, D, E, C is not accepted and that the answer is unique.
4. [[grp.nilpotent.false-infinite-p-groups-nilpotent]] (unclear). The unit said that Proof B's strict increase "is still true here", but Proof B's argument for it applies a theorem about finite groups, so it does not apply to the infinite witness. *Fixed:* the paragraph now says that Proof B's first step does not apply, that its conclusion happens still to hold for this group (as computed in the unit) and can fail for others (Exercise 11), and that what fails for this group is the second use of finiteness.
5. [[grp.nilpotent.p-groups-nilpotent.proof-induct-on-order-through-the-centre]] (nit). "This is the place where finiteness is used" contradicted the false-statement unit, since the induction on the order also uses finiteness. *Fixed:* "Finiteness is used here, and in the induction on the order itself."
6. [[x.grp.nilpotent.p-groups-nilpotent.09]] (unclear). Rule-marked, but there are 8 valid pairs $(x, y)$. *Fixed:* the answer says that any pair with the properties is accepted, that there are $8$, and why; the script now counts the pairs.
7. [[x.grp.nilpotent.p-groups-nilpotent.14]] (unclear). Rule-marked, but it asked to "show that none exists", which is a proof. *Fixed:* the exercise now asks whether such a group exists, to be answered with a group or "none"; the verdict is what is marked, and the proof stays in the solution.
8. [[x.grp.nilpotent.p-groups-nilpotent.06]] (nit). Rule-marked, but "why?" invited a free-form reason. *Fixed:* the exercise asks for the step and a group refuting the principle it uses; the solution says a marker accepts step (5) with any group that is not nilpotent and has a non-trivial central subgroup.
9. [[grp.nilpotent.false-upper-terms-have-order-p-to-the-i]] (nit). For $n = 2$ the condition "$\lvert Z_i \rvert = p^i$ for $i \le n - 2$" is vacuous, so it does not characterise maximal class there. *Fixed:* "for $n \ge 3$" added.
10. [[grp.nilpotent.pair-d8-and-c2-x-d4]] (nit). "Climbs $4 = 2^2$ at the top" should be "at least $4$". *Fixed:* the sentence now says the top step multiplies the order by at least $4$ and counts the room left below.
11. [[grp.nilpotent.unitriangular-nilpotent]] (nit). $Z_k(U) = U^{(n-k)}$ was given with no range of $k$. *Fixed:* "for $0 \le k \le n - 1$", as in Exercise 15.
12. Preamble (nit). The definition of class $c$ uses $Z_{c-1}$ and $\gamma_c$, undefined for $c = 0$. *Fixed:* the definition is for $c \ge 1$, and the trivial group, and only it, has class $0$.
13. Front matter, `assumes` entry [[grp.nilpotent.closure-properties]] (nit). The reason omitted quotients, used in the first proof of the theorem on chief factors. *Fixed:* the reason now says which unit uses subgroups, which uses direct products and which uses quotients.
14. Front matter, `assumes` entry [[grp.nilpotent.central-series]] (nit). The reason cited a use that no unit makes (that $G/Z(G)$ has class $c - 1$) and omitted Exercise 15. *Fixed:* the reason now names the preamble, Statements 2 and 3 of the theorem on maximal class and Exercise 15, and the inclusion $\gamma_{c+1-k} \le Z_k$.
15. Front matter, `assumes` (nit). Several prerequisites cited and used substantively were missing. *Fixed:* the eight named by the attacker were added, each with the unit that uses it, and so were nine more found on a second pass ([[grp.pgroups.order-p-cubed]], [[grp.pgroups.order-16-list]], [[grp.pgroups.dihedral-quaternion-semidihedral]], [[grp.zoo.dn]], [[grp.zoo.heisenberg-p]], [[grp.solvable.derived-subgroup]], [[grp.actions.class-equation]], [[grp.foundations.order-of-power]], [[grp.homs.correspondence]]). Lagrange's theorem and the isomorphism theorems are still left out as basic.
16. Check record, the bullet for [[grp.nilpotent.eg-two-groups-of-maximal-class]] (nit). It said "all four groups of order 16 and 32 tested" without naming them, while naming six. *Fixed:* the script now enumerates the normal subgroups of all six groups ($D_8$, $SD_{16}$, $Q_{16}$, $D_{16}$, $SD_{32}$, $Q_{32}$), and the bullet says so.
17. Check record, Exercises 10 and 13 (unclear). They were marked `script` although their formulas were checked only on instances, while the dihedral theorem, checked the same way, was not. *Fixed:* both lose `script` and move to the paragraph on instance checks. The rule now applied throughout is stated below the list of units marked `script`.
18. [[x.grp.nilpotent.p-groups-nilpotent.13]], part (b) (nit). "Sending each block to the next block cyclically" did not fix $t$, and with arbitrary bijections between blocks $t^p$ need not be $e$. *Fixed:* $t(kp + j) = ((k + 1) \bmod p)\,p + j$, and $t^p = e$ is stated; this is the permutation the script builds.
19. [[x.grp.nilpotent.p-groups-nilpotent.03]], the closing remark (nit). The sentence switched between $\lvert E/Z(E) \rvert$ and $\lvert G \rvert$. *Fixed:* it now compares $E/Z(E)$, of order $2^4$, with $G/Z(G)$ of order $2^3$ for a group of order $16$ with centre of order $2$; the script asserts $\lvert E/Z(E) \rvert = 2^4$.

**Attack, round 2 (5 December 2026).** A second agent read the whole lesson and the list of changes made after round 1, and attacked the 17 units changed in that fix, which include every unit that had an objection of severity error or gap: the pair, the main theorem, the unitriangular theorem, Proofs A, B and C of the main theorem, the second proof of the class bound, Proof B of the dihedral theorem, the false statements on infinite $p$-groups and on $\lvert Z_i \rvert = p^i$, and Exercises 3, 6, 7, 9, 10, 13 and 14. It re-derived each proof and solution by hand and recomputed the concrete claims by brute force with its own code, and it found each of the round-1 objections on these units really fixed. It raised 5 objections, all nits. All 5 were fixed; none is open, and no unit is disputed. The rest of the lesson was read for context only in this round.

- R2.1. [[grp.nilpotent.false-infinite-p-groups-nilpotent]] (nit). The sentence "Exercise 11 shows that it can fail for other infinite $p$-groups" gave away the verdict of Exercise 11, a rule-marked true/false exercise, and the next sentence pointed to Exercise 11 a second time. *Fixed:* the clause now says that whether even the first step of the strict increase, a non-trivial centre, holds in every infinite $p$-group is the question of Exercise 11, and the second pointer was dropped.
- R2.2. [[x.grp.nilpotent.p-groups-nilpotent.13]], part (c) (nit). Multiplication by $\omega$ was called an automorphism of order $3$ of $A_k$ for every $k \ge 1$, but on $A_1 = \mathcal{O}/\pi\mathcal{O}$ it is the identity, since $\omega \equiv 1$ modulo $\pi$. *Fixed:* the text now says that its cube is the identity, that it has order $3$ when $k \ge 2$ because $\pi \notin \pi^2\mathcal{O}$, and that it is the identity when $k = 1$, so $G_1 = C_3 \times C_3$, of class $1 = k$ as part (a) gives. The script now asserts that multiplication by $\omega$ is the identity modulo $\pi$ and has order $3$ on $\mathcal{O}/3\mathcal{O}$ and $\mathcal{O}/9\mathcal{O}$ (that is, $k = 2$ and $k = 4$).
- R2.3. [[grp.nilpotent.pair-d8-and-c2-x-d4]] (nit). The pair is marked `script`, but its answer derives two general claims itself (in every group of order $16$ the top step of the upper series multiplies the order by at least $4$, so no group of order $16$ has class $4$) without citing a theorem, against the rule stated below; the case $c = 1$ of the top-step argument was also not covered. *Fixed, keeping `script`:* the answer now says that both claims are the case $p = 2$, $n = 4$ of [[grp.nilpotent.class-bound-for-p-groups]], and cites [[grp.nilpotent.p-groups-nilpotent]] for the claim that the series never stalls, so every general claim of the pair is read off a cited theorem; the case $c = 1$ (the only step is the whole factor $16$) is stated; and the pair is added to the list of such units in the rule below. The script still asserts every claim about $D_8$ and $C_2 \times D_4$.
- R2.4. [[grp.nilpotent.false-upper-terms-have-order-p-to-the-i]] (nit). "For $n \ge 3$, equality $\lvert Z_i \rvert = p^i$ for all $i \le n - 2$ characterises maximal class" was asserted without a reference or argument, in a unit marked `script`. *Fixed, keeping `script`:* one direction is now cited as Statement 1 of [[grp.nilpotent.maximal-class-series]], and the converse is given in one line from the class bound ($\lvert Z_{n-2} \rvert < p^n$ forces class at least $n - 1$); the two other general claims of the paragraph now cite the main theorem and the class bound. The unit is added to the list in the rule below.
- R2.5. Front matter, `assumes` (nit). [[grp.nilpotent.upper-central-series]], [[grp.nilpotent.lower-central-series]] and [[grp.pgroups.p-group]] are cited and used substantively but were absent from `assumes`, against the standard adopted in round-1 objection 15. *Fixed:* all three were added, each with the units that use it.

**Script.** `checks/p_groups_nilpotent.py` builds every group it uses concretely: as permutations (composed right to left), as matrices over $\mathbb{Z}/p$ or over $\mathbb{Z}[i]$, as affine maps of $\mathbb{Z}/m$, or by an explicit product whose associativity it first asserts over all triples. It computes both central series of each group, from their definitions, and asserts that they have the same length. Units marked `script`, with what is asserted:

- the pair: both series of $D_8$ and of $C_2 \times D_4$, term by term, the commutator $[r, s] = r^{-2}$ and the orders of the successive steps;
- [[grp.nilpotent.eg-two-groups-of-maximal-class]]: the series of $D_8$, $SD_{16}$, $Q_{16}$, $D_{16}$, $SD_{32}$ and $Q_{32}$, $\gamma_i = Z_{n-i}$, the commutators $[r, s]$, the centres, the seven normal subgroups of $D_8$, and that in each of the six groups the normal subgroups of index at least $4$ are exactly the $\gamma_i$ with $i \ge 2$;
- [[grp.nilpotent.eg-order-p-cubed]] for $p = 2, 3, 5$, including the exponents for odd $p$;
- [[grp.nilpotent.eg-order-sixteen-by-class]]: that the fourteen models have order $16$, are pairwise non-isomorphic (by element orders, element orders in the centre, the order of $G'$ and element orders in $G/G'$), and have the classes stated; that the model of $(C_4 \times C_2) \rtimes C_2$ has a normal subgroup of that shape with an involution outside it; and the correlations of class with the centre and $G'$. That there are no other groups of order $16$ is taken from [[grp.pgroups.order-16-list]], not checked;
- [[grp.nilpotent.eg-unitriangular-small]] for $n = 3, 4$ and $p = 2, 3$: $\gamma_k = U^{(k)}$, $Z_{n-k} = U^{(k)}$, and the identity $[x_{ij}(s), x_{jl}(t)] = x_{il}(st)$;
- the false statements with finite witnesses: [[grp.nilpotent.false-non-abelian-p-group-has-maximal-class]], [[grp.nilpotent.false-upper-terms-have-order-p-to-the-i]], [[grp.nilpotent.false-prime-power-element-orders]], [[grp.nilpotent.false-all-dihedral-nilpotent]] (each witness satisfies the hypothesis and fails the conclusion);
- Exercises 1, 2, 3, 5, 6, 9: every stated answer and every example group, including in Exercise 9 that there are exactly $8$ valid pairs. For Exercise 1(b) the script checks the classes of the two non-abelian groups of order $p^3$ for $p = 3, 5$; that there are exactly three abelian and two non-abelian groups is taken from [[grp.pgroups.order-p-cubed]].

*The rule for the mark.* A unit is marked `script` when the script asserts every claim the unit makes about a specific group (an order, a count, a list of subgroups, a class). Some of these units also make general claims, for every prime $p$ or for every group of a given order (the pair, the example on order $p^3$, the unitriangular example, the false statement on $\lvert Z_i \rvert = p^i$, Exercise 1(b), Exercise 3(a)); each such claim is read off directly from a theorem the unit cites, and where the script checks it at all, it checks it only on the instances listed. A unit whose own answer is a formula for every $p$, or a general statement that it derives itself, does not earn the mark from checks on instances: that is why the theorems, Exercise 10 and Exercise 13 are not marked `script`.

**Checked on instances, without earning the mark.** The dihedral theorem for $D_n$, $2 \le n \le 24$ (the lower series, nilpotency and the class); the theorem on maximal class for the six $2$-groups above and $C_3 \wr C_3$; the unitriangular theorem and Exercise 15 for $n = 3, 4$ and $p = 2, 3$; for the locally dihedral group, the finite layers $A_k$ with $k \le 7$ in exact rational arithmetic (doubling maps $A_k$ onto $A_{k-1}$, and $A_1$ is the set of elements killed by $2$); Exercise 10 for $p = 2$ ($D_4$, $Q_8$, $D_8$, $SD_{16}$, $Q_{16}$) and $p = 3$ (the two non-abelian groups of order $27$, and $C_3 \wr C_3$), including the abelian subgroup of index $p$ and the centraliser orders; and Exercise 13 for $D_8$, $D_{16}$, $C_3 \wr C_3$ (whose lower series is checked as the sum-zero and constant triples) and the group of order $3^5$ built from $\mathbb{Z}[\omega]/9$, including the commutator formula, and that multiplication by $\omega$ is the identity modulo $\pi$ and has order $3$ modulo $3$ and modulo $9$. Exercises 11 and 14 are not checked by script.

**Not checked by script.** Every proof, and the solutions of Exercises 4, 7, 8, 11, 12, 14, 15 and 16, were checked only by the attack.
