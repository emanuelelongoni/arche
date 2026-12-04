---
id: lesson.grp.nilpotent.commutator-calculus
title: The Hall–Witt identity, the three subgroups lemma and what they give
cluster: grp.nilpotent
state: draft
assumes:
  - id: grp.solvable.commutator
    reason: The definition of a commutator and the rules (C1) to (C6), listed at the head of the lesson, are used in every proof. Exercise 2 proves them again.
  - id: grp.solvable.derived-series
    reason: The theorem on the derived length compares the derived series with the lower central series.
  - id: grp.nilpotent.central-series
    reason: The theorems on the terms of the series are about the upper and the lower central series, and the class of a nilpotent group is read off either of them.
  - id: grp.nilpotent.lower-central-series
    reason: The proofs about the terms of the lower central series use its definition, that the next term is the commutator of the present term with the whole group, and that each term is normal.
  - id: grp.nilpotent.upper-central-series
    reason: The proof of the theorem on the lower series against the upper uses the description of the upper series by commutators, that x lies in the next term exactly when every commutator of x with an element of the group lies in the present term.
  - id: grp.cosets.normal-subgroup
    reason: The three subgroups lemma has a normal subgroup among its hypotheses, and the theorem on products is about normal subgroups.
  - id: grp.cosets.quotient-group
    reason: Proof A of the three subgroups lemma and Proof B of the theorem on products pass to a quotient group.
  - id: grp.cosets.centraliser
    reason: The last step of both proofs of the three subgroups lemma uses that the centraliser of a subgroup is a subgroup.
  - id: grp.foundations.generated-subgroup
    reason: A commutator subgroup is defined by generators, and many proofs check a property on those generators only.
  - id: grp.nilpotent.unitriangular-nilpotent
    reason: The pair, two examples and Exercise 17 use the description of the lower central series of a group of unitriangular matrices by superdiagonals.
  - id: grp.products.semidirect-product
    reason: The solutions of Exercises 9 and 18 place a group and a group of its automorphisms inside one semidirect product.
  - id: grp.sylow.counting
    reason: The solution of Exercise 11 counts Sylow subgroups in the groups of order 12, 15, 20 and 21.
techniques: [tech.rotate-with-three-subgroups-lemma, tech.evaluate-a-product-two-ways, tech.expand-a-commutator-of-products, tech.work-in-a-quotient, tech.check-on-generators, tech.induct-on-nilpotency-class, tech.commutator-map-is-a-homomorphism, tech.translate-into-commutator-language, tech.filter-by-superdiagonals, tech.search-the-small-groups-first, tech.test-against-infinite-groups, tech.narrow-the-sylow-count, tech.count-elements-until-no-room, tech.tabulate-and-guess, tech.induct-along-a-series]
connections:
  - from: grp.nilpotent.three-subgroups-lemma
    rel: uses
    to: grp.nilpotent.hall-witt
    reason: Proof A reads the identity in the quotient by N, where two of its three factors are the identity.
  - from: grp.nilpotent.commutators-of-series-terms
    rel: uses
    to: grp.nilpotent.three-subgroups-lemma
    reason: Proof A is an induction whose step is one application of the lemma to a term of the series, the whole group and another term.
  - from: grp.nilpotent.derived-length-bound
    rel: generalises
    to: grp.nilpotent.nilpotent-implies-solvable
    reason: The inclusion of the k-th derived subgroup in the term of index 2^k of the lower central series implies its inclusion in the term of index k + 1, because 2^k is at least k + 1.
  - from: grp.nilpotent.lower-against-upper
    rel: generalises
    to: grp.nilpotent.central-series
    reason: With j = i it gives that the i-th term of the lower series commutes with the i-th term of the upper series, which is the step from Z_c = G to gamma_{c+1} = 1 in the comparison of the two series.
  - from: grp.nilpotent.commutators-of-series-terms
    rel: same-idea-as
    to: grp.nilpotent.unitriangular-nilpotent
    reason: For unitriangular matrices the inclusion says that a product of a matrix supported from the i-th superdiagonal upward with one supported from the j-th upward is supported from the (i + j)-th upward; the general theorem is the same additivity of indices without matrices.
  - from: grp.nilpotent.false-derived-length-equals-log-class
    rel: contrasts-with
    to: grp.nilpotent.derived-length-bound
    reason: The dihedral group of order 32 has class 4 and derived length 2, below the bound 3, which the unitriangular group of degree 5 attains.
checks:
  scripts: [checks/commutator_calculus.py]
  attack: {date: 2026-12-04, objections: 0, open: 0, note: "not yet attacked"}
---

# The Hall–Witt identity, the three subgroups lemma and what they give

Throughout, $G$ is a group with identity $e$. For $x, y, z \in G$ write

$$[x, y] = x^{-1} y^{-1} x y, \qquad x^y = y^{-1} x y, \qquad [x, y, z] = [[x, y], z],$$

and in general $[x_1, \dots, x_i] = [[x_1, \dots, x_{i-1}], x_i]$. For subgroups $H, K, L$ of $G$, the *commutator subgroup* $[H, K]$ is the subgroup generated by all $[h, k]$ with $h \in H$ and $k \in K$, and $[H, K, L] = [[H, K], L]$. The terms of the lower central series are $\gamma_1 = G$ and $\gamma_{i+1} = [\gamma_i, G]$ ([[grp.nilpotent.lower-central-series]]); the terms of the upper central series are $Z_0 = 1$ and $Z_{i+1}$ with $Z_{i+1}/Z_i = Z(G/Z_i)$ ([[grp.nilpotent.upper-central-series]]); the derived series is $G^{(0)} = G$, $G^{(k+1)} = [G^{(k)}, G^{(k)}]$ ([[grp.solvable.derived-series]]). When several groups are in play the group is shown, as in $\gamma_i(G)$.

The following rules hold for all $x, y, z, g \in G$. They are part of [[grp.solvable.commutator]]; each is checked by writing out both sides, and Exercise 2 does so.

- (C1) $[x, y]^{-1} = [y, x]$.
- (C2) $[xy, z] = [x, z]^y\, [y, z]$.
- (C3) $[x, yz] = [x, z]\, [x, y]^z$.
- (C4) $x^y = x\, [x, y]$.
- (C5) $[x, y]^g = [x^g, y^g]$.
- (C6) $[x^{-1}, y] = \bigl([x, y]^{x^{-1}}\bigr)^{-1}$ and $[x, y^{-1}] = \bigl([x, y]^{y^{-1}}\bigr)^{-1}$.

Note the order in $x^{yz} = (x^y)^z$. Permutations are multiplied from right to left.

## Two cases first

<!-- unit: kind=pair id=grp.nilpotent.pair-d8-and-unitriangular-five check=script -->
**Commutators of the terms of a lower central series, in two groups of class 3 and 4.**

*Case 1: the dihedral group $D_8$ of order $16$.* Let $G = D_8 = \langle r, s \rangle$ with $r$ of order $8$, $s$ of order $2$ and $s r s = r^{-1}$. For every $k$,

$$[r^k, s] = r^{-k} s^{-1} r^k s = r^{-k} \cdot r^{-k} = r^{-2k}, \qquad [r^k, r^m] = e .$$

*The series.* The subgroup $\langle r^2 \rangle$ contains $[r, s] = r^{-2}$, it is normal, and its quotient has order $4$ and so is abelian; hence $\gamma_2 = G' = \langle r^2 \rangle$, of order $4$. For $a \in \langle r \rangle$ and an element $r^m s$ outside $\langle r \rangle$, rule (C3) gives $[a, r^m s] = [a, s]\,[a, r^m]^s = [a, s] = a^{-2}$. So $[\langle a \rangle, G] = \langle a^2 \rangle$ for every $a \in \langle r \rangle$, and

$$\gamma_1 = G, \qquad \gamma_2 = \langle r^2 \rangle, \qquad \gamma_3 = \langle r^4 \rangle, \qquad \gamma_4 = 1,$$

of orders $16, 4, 2, 1$.

*Commutators of two terms.* The same formula gives $[\gamma_1, \gamma_2] = \gamma_3$ and $[\gamma_1, \gamma_3] = 1$. The subgroup $\gamma_2$ is cyclic, so any two of its elements commute: $[\gamma_2, \gamma_2] = 1$, and likewise $[\gamma_2, \gamma_3] = 1$.

*Case 2: the unitriangular group of degree $5$ over $\mathbb{F}_2$.* Let $U$ be the group of $5 \times 5$ matrices over the field $\mathbb{F}_2$ with $1$ in every diagonal place and $0$ below the diagonal. It has $2^{10}$ elements, one for each choice of the ten entries above the diagonal. Write $e_{ij}$ for the matrix with $1$ in place $(i, j)$ and $0$ elsewhere, so that $e_{ij} e_{kl}$ is $e_{il}$ if $j = k$ and $0$ otherwise. Say that a matrix $\alpha$ has *depth at least $k$* if its entry in place $(i, j)$ is $0$ whenever $j - i < k$. A product of a matrix of depth at least $k$ with one of depth at least $m$ has depth at least $k + m$, and a $5 \times 5$ matrix of depth at least $5$ is $0$.

*The series.* By [[grp.nilpotent.unitriangular-nilpotent]], $\gamma_k(U)$ is the set of matrices $1 + \alpha$ with $\alpha$ of depth at least $k$. So $\gamma_1, \dots, \gamma_5$ have orders $2^{10}, 2^6, 2^3, 2, 1$, and $\gamma_4 = \lbrace 1,\ 1 + e_{15} \rbrace$.

*Commutators of two terms.* Let $a = 1 + \alpha$ and $b = 1 + \beta$ with $\alpha$ of depth at least $i$ and $\beta$ of depth at least $j$. Then $ab = 1 + \alpha + \beta + \alpha\beta$ and $ba = 1 + \alpha + \beta + \beta\alpha$, so

$$[a, b] = (ba)^{-1}(ab) = (ba)^{-1}\bigl(ba + \alpha\beta - \beta\alpha\bigr) = 1 + (ba)^{-1}(\alpha\beta - \beta\alpha),$$

and $\alpha\beta - \beta\alpha$ has depth at least $i + j$. Multiplying by the unitriangular matrix $(ba)^{-1}$ does not lower the depth, so $[a, b] \in \gamma_{i+j}$. For $i = j = 2$ this places every commutator of two elements of $\gamma_2$ in $\gamma_4$. The value $1 + e_{15}$ is taken: with $a = 1 + e_{13}$ and $b = 1 + e_{35}$, both in $\gamma_2$ and both their own inverses, $ab = 1 + e_{13} + e_{35} + e_{15}$ and $ba = 1 + e_{13} + e_{35}$, so

$$[1 + e_{13},\ 1 + e_{35}] = 1 + e_{15} \ne 1 .$$

Hence $[\gamma_2, \gamma_2] = \gamma_4$, of order $2$: the subgroup $\gamma_2$ is not abelian. For $i = 2$ and $j = 3$ the depth is at least $5$, so $[\gamma_2, \gamma_3] = 1$.

**Prompt.** In each group, set $[\gamma_1, \gamma_2]$, $[\gamma_1, \gamma_3]$, $[\gamma_2, \gamma_2]$ and $[\gamma_2, \gamma_3]$ beside the terms $\gamma_3$, $\gamma_4$, $\gamma_4$ and $\gamma_5$. What relation between the indices holds in both groups? In Case 1 the subgroup $[\gamma_2, \gamma_2]$ is trivial; is that because $\gamma_4$ is trivial?

<details>
<summary>What the two cases share</summary>

In both groups $[\gamma_i, \gamma_j] \le \gamma_{i+j}$: the indices add.

| | $[\gamma_1, \gamma_2]$ | $[\gamma_1, \gamma_3]$ | $[\gamma_2, \gamma_2]$ | $[\gamma_2, \gamma_3]$ |
|---|---|---|---|---|
| $D_8$ | $\gamma_3$ | $1 = \gamma_4$ | $1 = \gamma_4$ | $1 = \gamma_5$ |
| $U$ | $\gamma_3$ | $\gamma_4$ | $\gamma_4 \ne 1$ | $1 = \gamma_5$ |

In $U$ every inclusion is an equality, and the matrices show why the indices add: depths add under multiplication. In $D_8$ the equality $[\gamma_2, \gamma_2] = \gamma_4$ holds too, but for a reason that has nothing to do with $\gamma_4$: the subgroup $\gamma_2$ is cyclic. The same reason applies in the dihedral group $D_{16}$ of order $32$, where $\gamma_2 = \langle r^2 \rangle$ is cyclic and $\gamma_4 = \langle r^8 \rangle$ has order $2$; there $[\gamma_2, \gamma_2] = 1$ is strictly smaller than $\gamma_4$. So in general there is an inclusion and not an equality.

The first two columns hold by the definition $\gamma_{i+1} = [\gamma_i, G]$. The third and fourth do not follow from the definition: $\gamma_2$ was defined by commutators with the whole group, and nothing in the definition says where commutators of $\gamma_2$ with itself lie. A general proof needs a way to move brackets: from $[[G, G], \gamma_2]$ to $[[G, \gamma_2], G]$. The three subgroups lemma below is that way.

</details>

## Statements

<!-- unit: kind=theorem id=grp.nilpotent.commutator-subgroup-basics check=none -->
**Lemma (commutator subgroups: first properties).** Let $H$ and $K$ be subgroups of a group $G$.

1. $[H, K] = [K, H]$.
2. Both $H$ and $K$ normalise $[H, K]$. So $[H, K]$ is a normal subgroup of $\langle H, K \rangle$, the subgroup generated by $H$ and $K$.
3. $H$ normalises $K$, that is $K^h = K$ for every $h \in H$, if and only if $[H, K] \le K$.
4. $[H, K] = 1$ if and only if every element of $H$ commutes with every element of $K$.
5. If $f$ is a homomorphism from $G$ to a group, then $f([H, K]) = [f(H), f(K)]$. In particular, for a normal subgroup $N$ of $G$, the image of $[H, K]$ in $G/N$ is the commutator subgroup of the images of $H$ and $K$, and $[H, K] \le N$ if and only if those images commute elementwise.
6. If $H \le H_1$ and $K \le K_1$ are subgroups of $G$ then $[H, K] \le [H_1, K_1]$.

The set of commutators $[h, k]$ need not be a subgroup ([[grp.nilpotent.false-commutators-form-a-subgroup]]); $[H, K]$ is what it generates.

<!-- unit: kind=theorem id=grp.nilpotent.commutator-of-normal-products check=none -->
**Theorem (commutators of normal subgroups and of their products).** Let $H$, $K$ and $L$ be normal subgroups of a group $G$. Then:

1. $[H, K]$ is a normal subgroup of $G$, and $[H, K] \le H \cap K$.
2. $[HK, L] = [H, L]\,[K, L]$.

In 2 the left side makes sense because $HK$ is a subgroup when $H$ is normal, and the right side is a product of two normal subgroups, hence a normal subgroup. Normality cannot be dropped in either part ([[grp.nilpotent.false-commutator-of-product-without-normality]]). The proof of 2 uses only that $K$ normalises $[H, L]$.

<!-- unit: kind=theorem id=grp.nilpotent.hall-witt check=none -->
**Theorem (the Hall–Witt identity).** For all elements $x, y, z$ of a group,

$$[x, y^{-1}, z]^y \cdot [y, z^{-1}, x]^z \cdot [z, x^{-1}, y]^x = e .$$

The second factor is obtained from the first, and the third from the second, by the substitution $x \to y \to z \to x$. No hypothesis is made on the group or on the elements. Neither the inverses nor the conjugations can be left out ([[grp.nilpotent.false-jacobi-without-conjugates]]).

<!-- unit: kind=theorem id=grp.nilpotent.three-subgroups-lemma check=none -->
**Theorem (the three subgroups lemma).** Let $H$, $K$ and $L$ be subgroups of a group $G$ and let $N$ be a normal subgroup of $G$. If

$$[H, K, L] \le N \quad \text{and} \quad [K, L, H] \le N, \quad \text{then} \quad [L, H, K] \le N .$$

Two forms are used most.

- *With $N = 1$.* If $[H, K, L] = 1$ and $[K, L, H] = 1$ then $[L, H, K] = 1$.
- *For normal subgroups.* If $H$, $K$ and $L$ are normal in $G$ then $[H, K, L] \le [K, L, H]\,[L, H, K]$.

The subgroups $H$, $K$, $L$ need not be normal, and nothing is assumed finite. The subgroup $N$ must be normal in $G$ ([[grp.nilpotent.false-three-subgroups-without-normality]]); it is enough that $N$ is normal in $\langle H, K, L \rangle$, since the lemma can be applied inside that subgroup. By part 1 of [[grp.nilpotent.commutator-subgroup-basics]], each of the three subgroups can be written in other ways, for instance $[H, K, L] = [[K, H], L] = [L, [H, K]]$.

<!-- unit: kind=theorem id=grp.nilpotent.commutators-of-series-terms check=none -->
**Theorem (commutators of terms of the lower central series).** For every group $G$ and all $i, j \ge 1$,

$$[\gamma_i(G), \gamma_j(G)] \le \gamma_{i+j}(G) .$$

Equality can fail, also in a nilpotent group ([[grp.nilpotent.false-series-commutator-equality]]).

<!-- unit: kind=theorem id=grp.nilpotent.lower-against-upper check=none -->
**Theorem (the lower series against the upper).** For every group $G$, with the convention $Z_m = 1$ for $m \le 0$, and for all $i \ge 1$ and $j \ge 0$,

$$[\gamma_i(G), Z_j(G)] \le Z_{j-i}(G) .$$

So $[\gamma_i, Z_j] \le Z_{j-i}$ when $j \ge i$, and $[\gamma_i, Z_j] = 1$ when $i \ge j$. In particular $[\gamma_i, Z_i] = 1$ for every $i$: the $i$-th term of the lower series centralises the $i$-th term of the upper series. For $i = 2$ this says that $Z_2(G)$ centralises $G'$.

<!-- unit: kind=theorem id=grp.nilpotent.derived-length-bound check=none -->
**Theorem (the derived series falls at least as fast as the indices $2^k$).** For every group $G$ and every $k \ge 0$,

$$G^{(k)} \le \gamma_{2^k}(G) .$$

Consequently a nilpotent group of class $c \ge 1$ is solvable of derived length at most $\lfloor \log_2 c \rfloor + 1$: at most $1$ for $c = 1$, at most $2$ for $c = 2, 3$, at most $3$ for $4 \le c \le 7$, at most $4$ for $8 \le c \le 15$. In particular $G'' \le \gamma_4$, and a group of class at most $3$ has abelian derived subgroup. The bound is attained for every $c$ (Exercise 17) and is not always attained ([[grp.nilpotent.false-derived-length-equals-log-class]]).

<!-- unit: kind=theorem id=grp.nilpotent.lower-factors-from-generators check=none -->
**Theorem (the factors of the lower central series, from generators).** Let $G$ be a group and $i \ge 1$. The factor $\gamma_i/\gamma_{i+1}$ is abelian, being central in $G/\gamma_{i+1}$.

1. The rule

$$\beta_i\bigl(a\gamma_{i+1},\ g G'\bigr) = [a, g]\,\gamma_{i+2} \qquad (a \in \gamma_i,\ g \in G)$$

is a well-defined map $\beta_i \colon \gamma_i/\gamma_{i+1} \times G/G' \to \gamma_{i+1}/\gamma_{i+2}$. It is a homomorphism in each variable when the other is held fixed, and its image generates $\gamma_{i+1}/\gamma_{i+2}$.

2. If $G$ is generated by a set $X$, then $\gamma_i/\gamma_{i+1}$ is generated by the cosets of the elements $[x_1, \dots, x_i]$ with all $x_m \in X$ (for $i = 1$, by the cosets of the elements of $X$).

Nothing is assumed finite. The image of $\beta_i$ need not be a subgroup; the statement is that it is a generating set.

## Proofs

<!-- unit: kind=proof id=grp.nilpotent.commutator-subgroup-basics.proof-generators-go-to-generators of=grp.nilpotent.commutator-subgroup-basics check=none -->
**Proof of the lemma on commutator subgroups.**

*Idea.* Each part is a statement about the generators $[h, k]$, read off one of the rules (C1) to (C3), and then extended from the generators to the subgroup they generate.

*Part 1.* By (C1) the generators $[k, h]$ of $[K, H]$ are the inverses of the generators $[h, k]$ of $[H, K]$. A subgroup contains a set exactly when it contains the set of inverses, so the two sets generate the same subgroup.

*Part 2.* Let $h, h' \in H$ and $k \in K$. By (C2), $[h h', k] = [h, k]^{h'}\,[h', k]$, so

$$[h, k]^{h'} = [h h', k]\,[h', k]^{-1} \in [H, K] .$$

Conjugation by $h'$ is an automorphism of $G$, so it carries the subgroup generated by the elements $[h, k]$ onto the subgroup generated by their conjugates; hence $[H, K]^{h'} \le [H, K]$. The same holds for $h'^{-1}$, which gives $[H, K] \le [H, K]^{h'}$, so $[H, K]^{h'} = [H, K]$. For $k' \in K$, rule (C3) gives $[h, k k'] = [h, k']\,[h, k]^{k'}$, so $[h, k]^{k'} = [h, k']^{-1}[h, k k'] \in [H, K]$, and the same argument shows that $K$ normalises $[H, K]$. The normaliser of $[H, K]$ in $G$ is a subgroup containing $H$ and $K$, so it contains $\langle H, K \rangle$, and $[H, K] \le \langle H, K \rangle$.

*Part 3.* For $h \in H$ and $k \in K$ we have $[h, k] = (k^{-1})^h\, k$. If $H$ normalises $K$ then $(k^{-1})^h \in K$, so every generator $[h, k]$ lies in $K$ and $[H, K] \le K$. Conversely, if $[H, K] \le K$ then $(k^{-1})^h = [h, k]\, k^{-1} \in K$ for all $h$ and $k$, so $K^h \le K$ for every $h \in H$; applying this to $h^{-1}$ gives $K \le K^h$.

*Part 4.* $[h, k] = e$ says that $hk = kh$, and the subgroup generated by a set is trivial exactly when every element of the set is $e$.

*Part 5.* A homomorphism satisfies $f([h, k]) = [f(h), f(k)]$, so it carries the generating set of $[H, K]$ onto the generating set of $[f(H), f(K)]$, and the image of a generated subgroup is generated by the images of the generators ([[grp.foundations.generated-subgroup]]). For the last sentence take $f$ to be the map $G \to G/N$: $[H, K] \le N$ if and only if $f([H, K]) = 1$, if and only if $[f(H), f(K)] = 1$, and part 4 applies.

*Part 6.* Every generator $[h, k]$ of $[H, K]$ is a generator of $[H_1, K_1]$. $\blacksquare$

*Uses.* [[grp.solvable.commutator]], [[grp.foundations.generated-subgroup]], [[grp.cosets.normaliser]].
*Packaging.* Direct, part by part.

<!-- unit: kind=proof id=grp.nilpotent.commutator-of-normal-products.proof-expand-the-commutator of=grp.nilpotent.commutator-of-normal-products check=none -->
**Proof A of the theorem on normal subgroups: expand the commutator.**

*Idea.* Rule (C2) writes $[hk, l]$ as a conjugate of $[h, l]$ times $[k, l]$, and normality absorbs the conjugation.

*Part 1.* Let $g \in G$. By (C5), $[h, k]^g = [h^g, k^g]$, and $h^g \in H$, $k^g \in K$ because $H$ and $K$ are normal. So conjugation by $g$ maps the generating set of $[H, K]$ into itself, and, as in part 2 of [[grp.nilpotent.commutator-subgroup-basics]], $[H, K]^g = [H, K]$. Next, $[h, k] = (k^{-1})^h\, k$ lies in $K$ because $K$ is normal, and $[h, k] = h^{-1}\, h^k$ lies in $H$ because $H$ is normal. So every generator lies in $H \cap K$.

*Part 2.* Put $M = [H, L]\,[K, L]$. Both factors are normal in $G$ by part 1, so $M$ is a normal subgroup of $G$, and it is the smallest subgroup containing both factors. Since $H \le HK$ and $K \le HK$, both $[H, L]$ and $[K, L]$ lie in $[HK, L]$, so $M \le [HK, L]$. For the other inclusion take a generator $[hk, l]$ of $[HK, L]$, with $h \in H$, $k \in K$, $l \in L$. By (C2),

$$[hk, l] = [h, l]^k\,[k, l] .$$

The first factor lies in $[H, L]$, because that subgroup is normal, and the second in $[K, L]$. So every generator of $[HK, L]$ lies in $M$, and $[HK, L] \le M$. $\blacksquare$

*Uses.* [[grp.solvable.commutator]], [[grp.nilpotent.commutator-subgroup-basics]], [[grp.cosets.normal-subgroup]], [[grp.cosets.product-is-subgroup]].
*Packaging.* Direct; two inclusions.

<!-- unit: kind=proof id=grp.nilpotent.commutator-of-normal-products.proof-centralise-in-the-quotient of=grp.nilpotent.commutator-of-normal-products check=none -->
**Proof B of part 2: make the right side trivial and use a centraliser.**

*Idea.* Modulo $M = [H, L][K, L]$ both $H$ and $K$ commute with $L$. The elements commuting with $L$ form a subgroup, so $HK$ commutes with $L$ modulo $M$ as well.

Part 1 is taken as proved, so $M$ is a normal subgroup of $G$, and $M \le [HK, L]$ as in Proof A. Write $\bar{X}$ for the image of a subgroup $X$ in $\bar{G} = G/M$. Since $[H, L] \le M$ and $[K, L] \le M$, part 5 of [[grp.nilpotent.commutator-subgroup-basics]] says that every element of $\bar{H}$ and every element of $\bar{K}$ commutes with every element of $\bar{L}$. So $\bar{H}$ and $\bar{K}$ lie in the centraliser $C_{\bar{G}}(\bar{L})$, which is a subgroup ([[grp.cosets.centraliser]]). Therefore the subgroup $\bar{H}\bar{K}$, which is the image of $HK$, lies in $C_{\bar{G}}(\bar{L})$. By part 5 again, $[HK, L] \le M$. $\blacksquare$

*Uses.* [[grp.nilpotent.commutator-subgroup-basics]], [[grp.cosets.quotient-group]], [[grp.cosets.centraliser]].
*Packaging.* Direct, in a quotient.

**Comparing the two proofs.** Proof A works with elements and shows exactly what is needed: only that $K$ normalises $[H, L]$, so that $[h, l]^k$ stays in $[H, L]$. Proof B never expands anything; it replaces the computation by the fact that a centraliser is a subgroup. It generalises at once: for any family of normal subgroups $H_m$ generating a subgroup $J$, the same argument gives that $[J, L]$ is the subgroup generated by all $[H_m, L]$, while Proof A would need an induction on the length of a product. Proof A is the one to imitate when the subgroups are not normal and one has to see which conjugates appear.

<!-- unit: kind=proof id=grp.nilpotent.hall-witt.proof-three-words-that-telescope of=grp.nilpotent.hall-witt check=none -->
**Proof of the Hall–Witt identity.**

*Idea.* Each of the three factors is $p^{-1} q$ for two of three words $u, v, w$, arranged so that the product is $u^{-1}v \cdot v^{-1}w \cdot w^{-1}u$.

By definition $[x, y^{-1}] = x^{-1} y x y^{-1}$, whose inverse is $y x^{-1} y^{-1} x$. So

$$[x, y^{-1}, z] = [x, y^{-1}]^{-1}\, z^{-1}\, [x, y^{-1}]\, z = y x^{-1} y^{-1} x \cdot z^{-1} \cdot x^{-1} y x y^{-1} \cdot z .$$

Conjugating by $y$ multiplies by $y^{-1}$ on the left, which cancels the leading $y$, and by $y$ on the right:

$$[x, y^{-1}, z]^y = x^{-1} y^{-1} x z^{-1} x^{-1} \cdot y x y^{-1} z y .$$

Put

$$u = x z x^{-1} y x, \qquad v = y x y^{-1} z y, \qquad w = z y z^{-1} x z .$$

Then $u^{-1} = x^{-1} y^{-1} x z^{-1} x^{-1}$, so the last display reads $[x, y^{-1}, z]^y = u^{-1} v$. This is an identity in $x, y, z$, so it remains true when $x, y, z$ are replaced by $y, z, x$. That substitution turns $u$ into $v$ and $v$ into $w$, so $[y, z^{-1}, x]^z = v^{-1} w$. Substituting once more turns $v$ into $w$ and $w$ into $u$, so $[z, x^{-1}, y]^x = w^{-1} u$. Multiplying the three,

$$[x, y^{-1}, z]^y\,[y, z^{-1}, x]^z\,[z, x^{-1}, y]^x = u^{-1} v \cdot v^{-1} w \cdot w^{-1} u = e . \qquad \blacksquare$$

*Uses.* Only the definitions of the commutator and of a conjugate.
*Packaging.* Direct: a computation with words, organised by a cyclic substitution.

The identity is an equality of words in three letters and their inverses, so any proof comes down to a cancellation; the three words $u, v, w$ are a way to see the cancellation without writing out every letter. No proof by a different idea is known to the writer of this lesson.

<!-- unit: kind=proof id=grp.nilpotent.three-subgroups-lemma.proof-hall-witt-modulo-n of=grp.nilpotent.three-subgroups-lemma check=none -->
**Proof A of the three subgroups lemma: the Hall–Witt identity modulo $N$.**

*Idea.* Pass to $G/N$, so that $N$ becomes trivial. Then two factors of the identity are $e$, so the third is, and that says $K$ commutes with a generating set of $[L, H]$.

*Reduction to $N = 1$.* Let $f \colon G \to G/N$ be the quotient map. By part 5 of [[grp.nilpotent.commutator-subgroup-basics]], applied twice, $f([H, K, L]) = [f(H), f(K), f(L)]$, and likewise for the other two triple commutators. The hypotheses say that $[f(H), f(K), f(L)]$ and $[f(K), f(L), f(H)]$ are trivial, and the conclusion $[L, H, K] \le N$ says that $[f(L), f(H), f(K)]$ is trivial. So it is enough to prove the lemma for the subgroups $f(H), f(K), f(L)$ of $G/N$ and the trivial normal subgroup. This step needs $N$ to be normal: otherwise there is no group $G/N$.

*The case $N = 1$.* Assume $[H, K, L] = 1$ and $[K, L, H] = 1$, and let $h \in H$, $k \in K$, $l \in L$. Since $k^{-1} \in K$, the element $[h, k^{-1}]$ lies in $[H, K]$, so $[h, k^{-1}, l]$ is one of the generators of $[H, K, L]$ and equals $e$. In the same way $[k, l^{-1}, h] = e$. The Hall–Witt identity ([[grp.nilpotent.hall-witt]]) with $x = h$, $y = k$, $z = l$ is

$$[h, k^{-1}, l]^k\,[k, l^{-1}, h]^l\,[l, h^{-1}, k]^h = e,$$

and its first two factors are conjugates of $e$. So $[l, h^{-1}, k]^h = e$, hence $[l, h^{-1}, k] = e$: the element $k$ commutes with $[l, h^{-1}]$.

This holds for all $l \in L$, $h \in H$, $k \in K$. As $h$ runs over $H$ so does $h^{-1}$, so every generator $[l, h']$ of $[L, H]$, with $l \in L$ and $h' \in H$, commutes with every element of $K$; that is, the generators lie in the centraliser $C_G(K)$. The centraliser is a subgroup ([[grp.cosets.centraliser]]), so it contains the subgroup they generate: $[L, H] \le C_G(K)$. Therefore $[c, k] = e$ for all $c \in [L, H]$ and $k \in K$, and these elements are the generators of $[L, H, K]$. So $[L, H, K] = 1$.

*The form for normal subgroups.* Let $H, K, L$ be normal in $G$. By part 1 of [[grp.nilpotent.commutator-of-normal-products]], used twice, $[K, L, H]$ and $[L, H, K]$ are normal in $G$, so $N = [K, L, H]\,[L, H, K]$ is a normal subgroup containing both. The lemma, applied to the subgroups $K, L, H$ in this order, says: if $[K, L, H] \le N$ and $[L, H, K] \le N$ then $[H, K, L] \le N$. $\blacksquare$

*Uses.* [[grp.nilpotent.hall-witt]], [[grp.nilpotent.commutator-subgroup-basics]], [[grp.nilpotent.commutator-of-normal-products]], [[grp.cosets.quotient-group]], [[grp.cosets.centraliser]].
*Packaging.* Direct, after a reduction to a quotient. Techniques: [[tech.work-in-a-quotient]], [[tech.check-on-generators]].

<!-- unit: kind=proof id=grp.nilpotent.three-subgroups-lemma.proof-conjugate-in-two-orders of=grp.nilpotent.three-subgroups-lemma check=none -->
**Proof B of the case $N = 1$: conjugate an element of $K$ by $hl$ and by $lh$.**

*Idea.* The conclusion says that $[h', l']$ fixes every $k \in K$ under conjugation, which is the same as saying that conjugating $k$ by $h$ then $l$ gives the same as conjugating by $l$ then $h$. The two hypotheses let each of these be computed.

The reduction to $N = 1$ is as in Proof A. Assume $[H, K, L] = 1$ and $[K, L, H] = 1$, and put $A = [H, K] = [K, H]$ and $B = [K, L]$. By part 4 of [[grp.nilpotent.commutator-subgroup-basics]] the hypotheses say that every element of $L$ commutes with every element of $A$, and every element of $H$ with every element of $B$. By part 2 of the same lemma, $K$ normalises $B$.

Let $h \in H$, $k \in K$, $l \in L$. By (C4), $k^h = k\,[k, h]$ with $[k, h] \in A$, and $k^l = k\,[k, l]$ with $[k, l] \in B$. Conjugate $k$ by $h$ and then by $l$; since $l$ commutes with $[k, h] \in A$,

$$k^{hl} = \bigl(k\,[k, h]\bigr)^l = k^l\,[k, h]^l = k\,[k, l]\,[k, h] .$$

Conjugate $k$ by $l$ and then by $h$; since $h$ commutes with $[k, l] \in B$,

$$k^{lh} = \bigl(k\,[k, l]\bigr)^h = k^h\,[k, l]^h = k\,[k, h]\,[k, l] .$$

The elements $b = [k, l]$ and $[k, h]$ commute. Indeed $[k, h] = k^{-1} h^{-1} k h$, and conjugating $b$ by its four factors in turn gives: $b^{k^{-1}}$, which lies in $B$ because $K$ normalises $B$; then $(b^{k^{-1}})^{h^{-1}} = b^{k^{-1}}$, because $h^{-1}$ commutes with every element of $B$; then $(b^{k^{-1}})^k = b$; then $b^h = b$. So $b^{[k, h]} = b$.

Hence $k^{hl} = k^{lh}$. Conjugating both sides by $(lh)^{-1} = h^{-1} l^{-1}$ gives $k^{h l h^{-1} l^{-1}} = k$, and $h l h^{-1} l^{-1} = [h^{-1}, l^{-1}]$. So $[h^{-1}, l^{-1}]$ commutes with $k$, for all $h \in H$, $l \in L$, $k \in K$. As $h$ and $l$ run over $H$ and $L$, the elements $[h^{-1}, l^{-1}]$ run over all the generators of $[H, L] = [L, H]$. As at the end of Proof A, the centraliser $C_G(K)$ is a subgroup containing these generators, so $[L, H] \le C_G(K)$ and $[L, H, K] = 1$. $\blacksquare$

*Uses.* [[grp.solvable.commutator]], [[grp.nilpotent.commutator-subgroup-basics]], [[grp.cosets.centraliser]].
*Packaging.* Direct: one element computed in two ways. Technique: [[tech.evaluate-a-product-two-ways]].

**Comparing the two proofs.** Proof A rests on the identity and Proof B on no identity beyond (C4). Proof A gives more than the lemma: for three *elements* of any group, if two of the factors $[x, y^{-1}, z]$, $[y, z^{-1}, x]$, $[z, x^{-1}, y]$ are $e$ then so is the third, a statement Proof B cannot reach because it uses the hypotheses for whole subgroups (to know that $K$ normalises $[K, L]$, and that all of $H$ centralises it). Proof B shows what the lemma means: under the two hypotheses, the conjugation actions of $H$ and of $L$ on the elements of $K$ commute with each other. Both proofs end with the same step, from generators to the subgroup by way of a centraliser, and both need $N$ normal for the same reason, the passage to $G/N$.

<!-- unit: kind=proof id=grp.nilpotent.commutators-of-series-terms.proof-induct-with-three-subgroups of=grp.nilpotent.commutators-of-series-terms check=none -->
**Proof A that $[\gamma_i, \gamma_j] \le \gamma_{i+j}$: induction on $j$ with the three subgroups lemma.**

*Idea.* Write $\gamma_{j+1}$ as $[\gamma_j, G]$. Then $[\gamma_{j+1}, \gamma_i]$ is a triple commutator of $\gamma_j$, $G$, $\gamma_i$, and the other two bracketings are covered by the induction hypothesis.

The statement to prove by induction on $j$ is: for every $i \ge 1$, $[\gamma_i, \gamma_j] \le \gamma_{i+j}$. All the terms $\gamma_m$ are normal in $G$ ([[grp.nilpotent.lower-central-series]]).

*The case $j = 1$.* $[\gamma_i, \gamma_1] = [\gamma_i, G] = \gamma_{i+1}$ by definition.

*The step.* Assume the statement for $j$ and every $i$. Fix $i$. By part 1 of [[grp.nilpotent.commutator-subgroup-basics]],

$$[\gamma_i, \gamma_{j+1}] = [\gamma_{j+1}, \gamma_i] = [[\gamma_j, G], \gamma_i] = [\gamma_j, G, \gamma_i] .$$

The form of [[grp.nilpotent.three-subgroups-lemma]] for the normal subgroups $H = \gamma_j$, $K = G$, $L = \gamma_i$ gives

$$[\gamma_j, G, \gamma_i] \le [G, \gamma_i, \gamma_j]\,[\gamma_i, \gamma_j, G] .$$

For the first factor: $[G, \gamma_i] = \gamma_{i+1}$, and $[\gamma_{i+1}, \gamma_j] \le \gamma_{i+j+1}$ by the induction hypothesis for the index $i + 1$. For the second: $[\gamma_i, \gamma_j] \le \gamma_{i+j}$ by the induction hypothesis, so by part 6 of the lemma on commutator subgroups $[[\gamma_i, \gamma_j], G] \le [\gamma_{i+j}, G] = \gamma_{i+j+1}$. Both factors lie in the subgroup $\gamma_{i+j+1}$, so their product does. $\blacksquare$

*Uses.* [[grp.nilpotent.three-subgroups-lemma]], [[grp.nilpotent.lower-central-series]], [[grp.nilpotent.commutator-subgroup-basics]].
*Packaging.* Induction on $j$, with the statement quantified over all $i$ so that the step may use the index $i + 1$. Technique: [[tech.rotate-with-three-subgroups-lemma]].

<!-- unit: kind=proof id=grp.nilpotent.commutators-of-series-terms.proof-commutator-map-constant-on-classes of=grp.nilpotent.commutators-of-series-terms check=none -->
**Proof B that $[\gamma_i, \gamma_j] \le \gamma_{i+j}$: a homomorphism that is constant on conjugacy classes.**

*Idea.* Fix $b \in \gamma_j$. Modulo $\gamma_{i+j+1}$ the map $a \mapsto [a, b]$ on $\gamma_i$ is a homomorphism into an abelian group, and it takes the same value on $a$ and on every conjugate $a^g$. Such a map sends $a^{-1} a^g = [a, g]$ to the identity, and the elements $[a, g]$ generate $\gamma_{i+1}$.

The statement to prove by induction on $i$ is: for every $j \ge 1$, $[\gamma_i, \gamma_j] \le \gamma_{i+j}$.

*The case $i = 1$.* $[G, \gamma_j] = [\gamma_j, G] = \gamma_{j+1}$.

*The step.* Assume the statement for $i$ and every $j$. Fix $j$ and $b \in \gamma_j$, and write $Q = \gamma_{i+j}/\gamma_{i+j+1}$, an abelian group whose elements are central in $G/\gamma_{i+j+1}$. Define

$$\varphi \colon \gamma_i \to Q, \qquad \varphi(a) = [a, b]\,\gamma_{i+j+1} .$$

The values lie in $Q$ by the induction hypothesis for $(i, j)$.

*$\varphi$ is a homomorphism.* For $a, a' \in \gamma_i$, rules (C2) and (C4) give $[a a', b] = [a, b]^{a'}[a', b] = [a, b]\,[[a, b], a']\,[a', b]$, and $[[a, b], a'] \in [\gamma_{i+j}, G] = \gamma_{i+j+1}$. So $\varphi(a a') = \varphi(a)\varphi(a')$.

*$\varphi$ is constant on conjugacy classes of $G$.* Let $a \in \gamma_i$ and $g \in G$; then $a^g \in \gamma_i$. By (C5), $[a^g, b] = [a, b^{g^{-1}}]^g$. By (C4), $b^{g^{-1}} = b\,t$ with $t = [b, g^{-1}] \in \gamma_{j+1}$, and by (C3)

$$[a, b\,t] = [a, t]\,[a, b]^{t} .$$

Here $[a, t] \in [\gamma_i, \gamma_{j+1}] \le \gamma_{i+j+1}$ by the induction hypothesis for $(i, j+1)$. Also $[a, b]^t = [a, b]\,[[a, b], t]$ and $[a, b]^g = [a, b]\,[[a, b], g]$, where $[[a, b], t]$ and $[[a, b], g]$ lie in $[\gamma_{i+j}, G] = \gamma_{i+j+1}$. Since $\gamma_{i+j+1}$ is normal, it follows that $[a^g, b]$ and $[a, b]$ lie in the same coset of $\gamma_{i+j+1}$: $\varphi(a^g) = \varphi(a)$.

*Conclusion.* For $a \in \gamma_i$ and $g \in G$ we have $[a, g] = a^{-1} a^g$ by (C4), so $\varphi([a, g]) = \varphi(a)^{-1}\varphi(a^g)$ is the identity of $Q$. The kernel of $\varphi$ is a subgroup of $\gamma_i$ that contains all the elements $[a, g]$, and these generate $\gamma_{i+1}$; so $\gamma_{i+1}$ lies in the kernel. That is, $[c, b] \in \gamma_{i+j+1}$ for every $c \in \gamma_{i+1}$, and, $b \in \gamma_j$ being arbitrary, every generator of $[\gamma_{i+1}, \gamma_j]$ lies in $\gamma_{i+j+1}$. $\blacksquare$

*Uses.* [[grp.solvable.commutator]], [[grp.nilpotent.lower-central-series]], [[grp.foundations.generated-subgroup]].
*Packaging.* Induction on $i$, with the statement quantified over all $j$ so that the step may use the index $j + 1$. Technique: [[tech.commutator-map-is-a-homomorphism]], [[tech.check-on-generators]].

**Comparing the two proofs.** Proof A is short because the three subgroups lemma carries the whole computation; it uses the lemma once per step and nothing about elements. Proof B uses neither the lemma nor the Hall–Witt identity, only the rules (C2) to (C5). It shows more of the structure: along the way it proves that $[a, b]\,\gamma_{i+j+1}$ depends multiplicatively on $a \in \gamma_i$, which is the start of the bilinear map in [[grp.nilpotent.lower-factors-from-generators]]. Proof A generalises to other families of normal subgroups: the same induction proves the next theorem, and Exercise 18 runs it for a group of automorphisms. Proof B also carries over to the next theorem, as noted after its proof.

<!-- unit: kind=proof id=grp.nilpotent.lower-against-upper.proof-induct-with-three-subgroups of=grp.nilpotent.lower-against-upper check=none -->
**Proof that $[\gamma_i, Z_j] \le Z_{j-i}$: induction on $i$ with the three subgroups lemma.**

*Idea.* The same rotation as before, with $Z_j$ in place of $\gamma_j$: each commutator with $G$ lowers the index of a term $Z_m$ by one.

Recall that $x \in Z_{m}$ if and only if $[x, g] \in Z_{m-1}$ for every $g \in G$ ([[grp.nilpotent.upper-central-series]]); so $[Z_m, G] \le Z_{m-1}$ for $m \ge 1$, and with the convention $Z_m = 1$ for $m \le 0$ this inclusion holds for every integer $m$. All the terms $Z_m$ and $\gamma_m$ are normal in $G$. The statement to prove by induction on $i$ is: for every integer $j$, $[\gamma_i, Z_j] \le Z_{j-i}$. For $j \ge 0$ this is the theorem, and for $j < 0$ it says $1 \le 1$.

*The case $i = 1$.* $[\gamma_1, Z_j] = [G, Z_j] = [Z_j, G] \le Z_{j-1}$.

*The step.* Assume the statement for $i$ and every $j$. Fix $j$. Then $[\gamma_{i+1}, Z_j] = [\gamma_i, G, Z_j]$, and the form of [[grp.nilpotent.three-subgroups-lemma]] for the normal subgroups $\gamma_i$, $G$, $Z_j$ gives

$$[\gamma_i, G, Z_j] \le [G, Z_j, \gamma_i]\,[Z_j, \gamma_i, G] .$$

For the first factor: $[G, Z_j] \le Z_{j-1}$, and $[Z_{j-1}, \gamma_i] \le Z_{j-1-i}$ by the induction hypothesis for the index $j - 1$. For the second: $[Z_j, \gamma_i] \le Z_{j-i}$ by the induction hypothesis, and $[Z_{j-i}, G] \le Z_{j-i-1}$. Both factors lie in $Z_{j-(i+1)}$. $\blacksquare$

*Uses.* [[grp.nilpotent.three-subgroups-lemma]], [[grp.nilpotent.upper-central-series]], [[grp.nilpotent.lower-central-series]], [[grp.nilpotent.commutator-subgroup-basics]].
*Packaging.* Induction on $i$, with the statement quantified over all $j$. Technique: [[tech.rotate-with-three-subgroups-lemma]].

*A second proof, by the method of Proof B above.* Induct on $i$ in the same way. For the step fix $j$ and $z \in Z_j$, and define $\varphi \colon \gamma_i \to Z_{j-i}/Z_{j-i-1}$ by $\varphi(a) = [a, z]\,Z_{j-i-1}$. It is a homomorphism because $[[a, z], a'] \in [Z_{j-i}, G] \le Z_{j-i-1}$. It is constant on conjugacy classes because $z^{g^{-1}} = z\,t$ with $t = [z, g^{-1}] \in Z_{j-1}$, and $[a, t] \in [\gamma_i, Z_{j-1}] \le Z_{j-i-1}$ by the induction hypothesis for $(i, j-1)$, while $[[a, z], t]$ and $[[a, z], g]$ lie in $[Z_{j-i}, G] \le Z_{j-i-1}$. So $\varphi$ sends every $[a, g]$ to the identity and hence all of $\gamma_{i+1}$, which gives $[\gamma_{i+1}, z] \subseteq Z_{j-i-1}$. The two proofs compare as the two proofs of the previous theorem do.

<!-- unit: kind=proof id=grp.nilpotent.derived-length-bound.proof-square-the-index of=grp.nilpotent.derived-length-bound check=none -->
**Proof of the bound on the derived length.**

*Idea.* Each step of the derived series takes the commutator of a subgroup with itself, which doubles the index of the term of the lower central series that contains it.

*The inclusion.* Induct on $k$. For $k = 0$, $G^{(0)} = G = \gamma_1$. If $G^{(k)} \le \gamma_{2^k}$ then, by part 6 of [[grp.nilpotent.commutator-subgroup-basics]] and by [[grp.nilpotent.commutators-of-series-terms]] with $i = j = 2^k$,

$$G^{(k+1)} = [G^{(k)}, G^{(k)}] \le [\gamma_{2^k}, \gamma_{2^k}] \le \gamma_{2^k + 2^k} = \gamma_{2^{k+1}} .$$

*The bound.* Let $G$ be nilpotent of class $c \ge 1$, so $\gamma_{c+1} = 1$ ([[grp.nilpotent.nilpotent-group]]). Put $k = \lfloor \log_2 c \rfloor + 1$. Then $k > \log_2 c$, so $2^k > c$, and since both are integers $2^k \ge c + 1$. The lower central series is decreasing, so $G^{(k)} \le \gamma_{2^k} \le \gamma_{c+1} = 1$. So $G$ is solvable of derived length at most $k$. For $c \le 3$ this gives $k \le 2$, that is $G'' = 1$; and for any group $G'' = G^{(2)} \le \gamma_4$. $\blacksquare$

*Uses.* [[grp.nilpotent.commutators-of-series-terms]], [[grp.nilpotent.commutator-subgroup-basics]], [[grp.nilpotent.nilpotent-group]], [[grp.solvable.derived-series]].
*Packaging.* Induction on $k$, then arithmetic. No second proof is given: the weaker inclusion $G^{(k)} \le \gamma_{k+1}$ of [[grp.nilpotent.nilpotent-implies-solvable]] needs nothing from this lesson, and the present one is exactly as strong as the theorem it quotes.

<!-- unit: kind=proof id=grp.nilpotent.lower-factors-from-generators.proof-commutators-are-bilinear-modulo-the-next-term of=grp.nilpotent.lower-factors-from-generators check=none -->
**Proof of the theorem on the factors.**

*Idea.* Modulo $\gamma_{i+2}$ the correction terms in rules (C2) and (C3) disappear, so $[a, g]$ is multiplicative in $a \in \gamma_i$ and in $g \in G$. A multiplicative map is known once it is known on generators.

Fix $i \ge 1$ and write $\bar{c} = c\,\gamma_{i+2}$ for $c \in \gamma_{i+1}$. The group $\gamma_{i+1}/\gamma_{i+2}$ is abelian, and for $c \in \gamma_{i+1}$ and $g \in G$ we have $c^g = c\,[c, g]$ with $[c, g] \in \gamma_{i+2}$, so $\overline{c^g} = \bar{c}$.

*Multiplicative in the first variable.* For $a, a' \in \gamma_i$ and $g \in G$, rule (C2) gives $[a a', g] = [a, g]^{a'}[a', g]$ with $[a, g] \in \gamma_{i+1}$, so $\overline{[a a', g]} = \overline{[a, g]}\;\overline{[a', g]}$.

*Multiplicative in the second variable.* For $a \in \gamma_i$ and $g, g' \in G$, rule (C3) gives $[a, g g'] = [a, g']\,[a, g]^{g'}$, so $\overline{[a, g g']} = \overline{[a, g']}\;\overline{[a, g]} = \overline{[a, g]}\;\overline{[a, g']}$, the group being abelian.

*Well defined.* If $a \in \gamma_i$ is replaced by $a c$ with $c \in \gamma_{i+1}$, the value changes by the factor $\overline{[c, g]}$, which is trivial because $[c, g] \in \gamma_{i+2}$. If $g$ is replaced by $g d$ with $d \in G' = \gamma_2$, the value changes by the factor $\overline{[a, d]}$, and $[a, d] \in [\gamma_i, \gamma_2] \le \gamma_{i+2}$ by [[grp.nilpotent.commutators-of-series-terms]]. This is the one place where that theorem is needed; without it the map would be defined on $\gamma_i/\gamma_{i+1} \times G$ only. So $\beta_i$ is well defined on pairs of cosets, and by the two paragraphs above it is a homomorphism in each variable.

*The image generates.* $\gamma_{i+1} = [\gamma_i, G]$ is generated by the elements $[a, g]$ with $a \in \gamma_i$, $g \in G$, so $\gamma_{i+1}/\gamma_{i+2}$ is generated by their cosets, which are the values of $\beta_i$. This proves part 1.

*Part 2.* Induct on $i$. For $i = 1$: $G$ is generated by $X$, so $G/\gamma_2$ is generated by the cosets of the elements of $X$. Assume the claim for $i$. By part 1, $\gamma_{i+1}/\gamma_{i+2}$ is generated by the values $\beta_i(a\gamma_{i+1}, gG')$. The coset $a\gamma_{i+1}$ is a product of cosets of elements $c = [x_1, \dots, x_i]$ with $x_m \in X$ and of inverses of such cosets, by the induction hypothesis; the coset $gG'$ is a product of cosets of elements $x \in X$ and their inverses. Since $\beta_i$ is a homomorphism in each variable, $\beta_i(a\gamma_{i+1}, gG')$ is a product of elements $\beta_i(c\gamma_{i+1}, xG')$ and their inverses, and $\beta_i(c\gamma_{i+1}, xG')$ is the coset of $[c, x] = [x_1, \dots, x_i, x]$. $\blacksquare$

*Uses.* [[grp.solvable.commutator]], [[grp.nilpotent.lower-central-series]], [[grp.nilpotent.commutators-of-series-terms]], [[grp.foundations.generated-subgroup]].
*Packaging.* Direct for part 1; induction on $i$ for part 2. Techniques: [[tech.expand-a-commutator-of-products]], [[tech.check-on-generators]]. No second proof is given; the writer knows none that does not pass through the same multiplicativity.

## Examples and false neighbours

<!-- unit: kind=example id=grp.nilpotent.eg-hall-witt-in-s4 check=script -->
**Example (the Hall–Witt identity for three transpositions).** In $S_4$ take $x = (1\,2)$, $y = (1\,3)$, $z = (1\,4)$. Each is its own inverse. Two rules shorten the work. A conjugate $\sigma^\tau = \tau^{-1}\sigma\tau$ is found by replacing each entry $i$ in the cycles of $\sigma$ by $\tau^{-1}(i)$ ([[grp.permutations.conjugacy-is-cycle-type]]). And $[\sigma, \tau] = \sigma^{-1}\sigma^\tau$ by (C4).

*First factor.* $[x, y^{-1}] = [x, y] = x^{-1} x^y = (1\,2)(3\,2) = (1\,2\,3)$. Then $[(1\,2\,3), z] = (1\,3\,2)\,(1\,2\,3)^z = (1\,3\,2)(4\,2\,3) = (1\,3\,4)$. Conjugating by $y = (1\,3)$ swaps the entries $1$ and $3$: $[x, y^{-1}, z]^y = (3\,1\,4) = (1\,4\,3)$.

*Second factor.* $[y, z] = (1\,3)(4\,3) = (1\,3\,4)$. Then $[(1\,3\,4), x] = (1\,4\,3)(2\,3\,4) = (1\,4\,2)$, and conjugating by $z = (1\,4)$ gives $[y, z^{-1}, x]^z = (4\,1\,2) = (1\,2\,4)$.

*Third factor.* $[z, x] = (1\,4)(2\,4) = (1\,4\,2)$. Then $[(1\,4\,2), y] = (1\,2\,4)(3\,4\,2) = (1\,2\,3)$, and conjugating by $x = (1\,2)$ gives $[z, x^{-1}, y]^x = (2\,1\,3) = (1\,3\,2)$.

*The product.* $(1\,4\,3)(1\,2\,4) = (1\,2\,3)$, and $(1\,2\,3)(1\,3\,2) = e$, as the identity requires.

*The three words.* Here $u = x z x^{-1} y x = (1\,4\,2\,3)$, $v = y x y^{-1} z y = (1\,2\,3\,4)$ and $w = z y z^{-1} x z = (1\,3\,4\,2)$, and the three factors are $u^{-1}v$, $v^{-1}w$, $w^{-1}u$.

*Without the conjugations.* The product of the three unconjugated triple commutators is $(1\,3\,4)(1\,4\,2)(1\,2\,3) = (1\,3)(2\,4) \ne e$. So the conjugations by $y$, $z$, $x$ matter.

<!-- unit: kind=example id=grp.nilpotent.eg-jacobi-in-class-three check=script -->
**Example (the shape of the identity in a group of class at most $3$).** Let $G$ be a group with $\gamma_4 = 1$. Then every $[c, g]$ with $c \in \gamma_2$ lies in $\gamma_3$, and $\gamma_3 \le Z(G)$. For all $x, y, z \in G$,

$$[x, y, z]\,[y, z, x]\,[z, x, y] = e . \qquad (\ast)$$

*Proof.* Three facts about $c \in \gamma_2$, $t \in \gamma_3$ and $z \in G$. First, $[ct, z] = [c, z]^t\,[t, z] = [c, z]$ by (C2), since $t$ is central. Second, $[c^{-1}, z] = \bigl([c, z]^{c^{-1}}\bigr)^{-1} = [c, z]^{-1}$ by (C6), since $[c, z]$ is central. Third, by (C6) and (C4), $[x, y^{-1}] = \bigl([x, y]^{-1}\bigr)^{y^{-1}} = [x, y]^{-1}\,t$ with $t = [[x, y]^{-1}, y^{-1}] \in \gamma_3$. Together,

$$[x, y^{-1}, z] = \bigl[[x, y]^{-1}\,t,\ z\bigr] = \bigl[[x, y]^{-1}, z\bigr] = [x, y, z]^{-1},$$

and this element is central, so conjugating it by $y$ changes nothing. The same holds for the other two factors. So in $G$ the Hall–Witt identity reads $[x, y, z]^{-1}[y, z, x]^{-1}[z, x, y]^{-1} = e$. The three factors lie in the abelian group $\gamma_3$, so inverting gives $(\ast)$. $\square$

*An instance.* In $D_8 = \langle r, s \rangle$, of class $3$, take $x = r$, $y = z = s$. By the formulas of the pair, $[r, s, s] = [r^{-2}, s] = r^4$, $[s, s, r] = [e, r] = e$ and $[s, r, s] = [r^2, s] = r^{-4} = r^4$. The product is $r^4 \cdot e \cdot r^4 = e$.

*What $(\ast)$ is.* Write the abelian groups $\gamma_1/\gamma_2$ and $\gamma_3$ additively. By [[grp.nilpotent.lower-factors-from-generators]] the commutator induces maps that are additive in each variable, and $(\ast)$ becomes $[[\bar{x}, \bar{y}], \bar{z}] + [[\bar{y}, \bar{z}], \bar{x}] + [[\bar{z}, \bar{x}], \bar{y}] = 0$, the Jacobi identity of a Lie bracket. In general the direct sum of all the factors $\gamma_i/\gamma_{i+1}$ of a group carries a bracket induced by the commutator, well defined because $[\gamma_i, \gamma_j] \le \gamma_{i+j}$, and it satisfies the Jacobi identity for the same reason: the Hall–Witt identity, read modulo the next term. This lesson proves that only for three elements of $G$ and a group with $\gamma_4 = 1$, as above. For any group $G$, applying $(\ast)$ to $G/\gamma_4$ shows that the left side of $(\ast)$ always lies in $\gamma_4$.

<!-- unit: kind=example id=grp.nilpotent.eg-second-term-of-unitriangular-five check=script -->
**Example ($[\gamma_2, \gamma_2]$ in the unitriangular group of degree $5$).** Let $F$ be a field and $U$ the group of $5 \times 5$ upper unitriangular matrices over $F$. By [[grp.nilpotent.unitriangular-nilpotent]], $U$ has class $4$ and $\gamma_k$ is the set of $1 + \alpha$ with $\alpha$ of depth at least $k$, in the language of the pair; in particular $\gamma_4 = \lbrace 1 + t e_{15} : t \in F \rbrace$.

By [[grp.nilpotent.commutators-of-series-terms]], $U'' = [\gamma_2, \gamma_2] \le \gamma_4$. Every element of $\gamma_4$ is a commutator of two elements of $\gamma_2$: for $t \in F$ put $a = 1 + t e_{13}$ and $b = 1 + e_{35}$; then $ab = 1 + t e_{13} + e_{35} + t e_{15}$ and $ba = 1 + t e_{13} + e_{35}$, so

$$[1 + t e_{13},\ 1 + e_{35}] = (ba)^{-1}(ab) = 1 + (ba)^{-1}\, t e_{15} = 1 + t e_{15} .$$

So $U'' = \gamma_4$, which is not trivial, and $U''' = [\gamma_4, \gamma_4] = 1$ because $\gamma_4$ is abelian. The derived series is $U > \gamma_2 > \gamma_4 > 1$: derived length $3$, which is the bound $\lfloor \log_2 4 \rfloor + 1$ of [[grp.nilpotent.derived-length-bound]]. Over $\mathbb{F}_2$ the orders are $2^{10}, 2^6, 2, 1$. Compare $D_{16}$, also of class $4$, where $\gamma_2$ is cyclic and the derived length is $2$.

<!-- unit: kind=example id=grp.nilpotent.eg-factors-of-unitriangular-four check=none -->
**Example (the factors of the unitriangular group of degree $4$ over $\mathbb{Z}$, by generating commutators).** Let $T$ be the subgroup of $GL_4(\mathbb{Q})$ generated by

$$x_1 = 1 + e_{12}, \qquad x_2 = 1 + e_{23}, \qquad x_3 = 1 + e_{34} .$$

Its elements are upper unitriangular matrices with integer entries. For $i < j < k$ and integers $a, b$, the formula $[1 + \alpha, 1 + \beta] = 1 + \bigl((1 + \beta)(1 + \alpha)\bigr)^{-1}(\alpha\beta - \beta\alpha)$ of the pair, which holds for unitriangular matrices over any commutative ring, gives $[1 + a e_{ij},\ 1 + b e_{jk}] = 1 + ab\, e_{ik}$, and two matrices $1 + a e_{ij}$, $1 + b e_{kl}$ with $j \ne k$ and $l \ne i$ commute.

*Commutators of the generators.* $[x_1, x_2] = 1 + e_{13}$, $[x_2, x_3] = 1 + e_{24}$, $[x_1, x_3] = e$. Call the first two $y_1$ and $y_2$. Then $[y_1, x_3] = 1 + e_{14}$, which we call $w$; $[y_2, x_1] = [1 + e_{24}, 1 + e_{12}] = w^{-1}$ by (C1); and $[y_1, x_1]$, $[y_1, x_2]$, $[y_2, x_2]$, $[y_2, x_3]$ are all $e$. The matrix $w$ commutes with every upper unitriangular matrix.

*The factors.* By [[grp.nilpotent.lower-factors-from-generators]], $T/\gamma_2$ is generated by the cosets of $x_1, x_2, x_3$; $\gamma_2/\gamma_3$ by the cosets of $y_1$ and $y_2$ (the other commutators of two generators are trivial or inverses of these); and $\gamma_3/\gamma_4$ by the coset of $w$. Since $w$ is central, $\gamma_4/\gamma_5$ is trivial; and $\gamma_4(T) = 1$ because $T$ lies in a group of class $3$ ([[grp.nilpotent.unitriangular-nilpotent]]). So $\gamma_3 = \langle w \rangle$, infinite cyclic since $w^n = 1 + n e_{14}$.

To see that the other two factors are free abelian on the generators named, read off superdiagonals. The map $T \to \mathbb{Z}^3$ sending a matrix to its entries in places $(1,2), (2,3), (3,4)$ is a homomorphism, because those entries add when unitriangular matrices are multiplied. It sends $x_1, x_2, x_3$ to the standard basis and it is trivial on $\gamma_2$, the target being abelian. So it induces a homomorphism $T/\gamma_2 \to \mathbb{Z}^3$, and composing the homomorphism $\mathbb{Z}^3 \to T/\gamma_2$, $(a, b, c) \mapsto x_1^a x_2^b x_3^c\,\gamma_2$, with it gives the identity of $\mathbb{Z}^3$. The latter map is therefore injective, and it is surjective because the cosets of the $x_m$ generate; so $T/\gamma_2 \cong \mathbb{Z}^3$. In particular every element of $\gamma_2$ has zeros on the first superdiagonal. On such matrices the entries in places $(1,3)$ and $(2,4)$ add under multiplication and do not change under conjugation by an element of $T$, so they define a homomorphism $\gamma_2 \to \mathbb{Z}^2$ that is trivial on every $c^{-1}c^g$, hence on $\gamma_3$. It sends $y_1, y_2$ to the standard basis, and the same argument gives $\gamma_2/\gamma_3 \cong \mathbb{Z}^2$.

So the factors of the lower central series of $T$ are $\mathbb{Z}^3$, $\mathbb{Z}^2$, $\mathbb{Z}$, with bases the cosets of $\lbrace x_1, x_2, x_3 \rbrace$, $\lbrace [x_1, x_2], [x_2, x_3] \rbrace$ and $\lbrace [x_1, x_2, x_3] \rbrace$. In fact $T$ is the group of all upper unitriangular integer matrices of degree $4$: given such a matrix $m$ with first superdiagonal $(a, b, c)$, the matrix $m\,(x_1^a x_2^b x_3^c)^{-1}$ has zero first superdiagonal; multiplying it by a suitable $(y_1^d y_2^f)^{-1}$ clears the second superdiagonal as well; and what is left is a power of $w$.

*The three triple commutators of the generators.* $[x_1, x_2, x_3] = w$, $[x_2, x_3, x_1] = w^{-1}$ and $[x_3, x_1, x_2] = e$: their product is $e$, as $(\ast)$ of the previous example says it must be in a group of class $3$.

<!-- unit: kind=false-statement id=grp.nilpotent.false-commutators-form-a-subgroup check=script -->
**False: "for subgroups $H$ and $K$, the set of commutators $[h, k]$ with $h \in H$, $k \in K$ is a subgroup; so every element of $[H, K]$ is a commutator $[h, k]$."**

*Why it is tempting.* The notation $[H, K]$ looks like a set of values, and in many first examples (a central factor, an abelian normal subgroup) the set of values is a subgroup.

*Witness.* In $S_3$ let $H = \langle (1\,2) \rangle$ and $K = \langle (1\,3) \rangle$. The only commutators $[h, k]$ are $e$ and $[(1\,2), (1\,3)] = (1\,2\,3)$. The set $\lbrace e, (1\,2\,3) \rbrace$ is not a subgroup, and $[H, K] = A_3$ contains $(1\,3\,2)$, which is $[(1\,3), (1\,2)]$ but is not $[h, k]$ for any $h \in H$ and $k \in K$. No group of smaller order is a witness, since a group of order less than $6$ is abelian. A witness in $S_4$ where even the product of two commutators is not a commutator: $H = \langle (1\,2)(3\,4) \rangle$, $K = \langle (1\,2\,3) \rangle$, with set of commutators $\lbrace e, (1\,4)(2\,3), (1\,3)(2\,4) \rbrace$ and $[H, K] = V_4$.

*Where the argument fails.* Rules (C2) and (C3) express $[h h', k]$ and $[h, k k']$ through conjugates of commutators, not the product $[h, k][h', k']$ as a commutator. An argument about $[H, K]$ must be made on the generators and then carried to the subgroup, as in the last step of both proofs of the three subgroups lemma (Exercises 5 and 7).

<!-- unit: kind=false-statement id=grp.nilpotent.false-commutator-of-product-without-normality check=script -->
**False: "if $H$, $K$, $L$ are subgroups and $HK$ is a subgroup, then $[HK, L] = [H, L]\,[K, L]$" (the theorem on products, with normality dropped).**

*Why it is tempting.* The formula $[hk, l] = [h, l]^k [k, l]$ holds for all elements, and the hypothesis that $HK$ is a subgroup makes the left side meaningful.

*Witness.* In $S_4$ let $H = \langle (1\,4)(2\,3) \rangle$, $K = \langle (1\,4) \rangle$, $L = \langle (1\,2) \rangle$. Then $HK = \lbrace e, (1\,4), (2\,3), (1\,4)(2\,3) \rbrace$ is a subgroup. Here $[H, L] = \langle (1\,2)(3\,4) \rangle$ and $[K, L] = \langle (1\,2\,4) \rangle$, so the set $[H, L][K, L]$ has six elements; it is not a subgroup, and it does not contain $[(2\,3), (1\,2)] = (1\,2\,3)$, which lies in $[HK, L]$. In fact $[HK, L] = A_4$. No triple of subgroups of $S_3$ is a witness. Part 1 fails without normality as well: in $S_3$, $[\langle (1\,2) \rangle, \langle (1\,3) \rangle] = A_3$, which meets neither subgroup outside $e$.

*Where the argument fails.* At the step "$[h, l]^k$ lies in $[H, L]$". That needs $K$ to normalise $[H, L]$. Here $[(1\,4)(2\,3), (1\,2)] = (1\,2)(3\,4)$ and its conjugate by $(1\,4)$ is $(1\,3)(2\,4)$, outside $[H, L]$.

<!-- unit: kind=false-statement id=grp.nilpotent.false-commutator-of-subgroups-associative check=script -->
**False: "$[[H, K], L] = [H, [K, L]]$ for subgroups $H, K, L$."**

*Why it is tempting.* Forming $[H, K]$ looks like a product of subgroups, and products are associative.

*Witness.* In $S_3$ let $H = K = \langle (1\,2) \rangle$ and $L = S_3$. Then $[H, K] = 1$ because $H$ is abelian, so $[[H, K], L] = 1$. But $[K, L] = A_3$: it lies in the derived subgroup $A_3$ and contains $[(1\,2), (1\,3)] = (1\,2\,3)$. And $[H, A_3] = A_3$, because $(1\,2)$ does not commute with $(1\,2\,3)$. So the left side is $1$ and the right side is $A_3$. Normal subgroups do no better: with $H = K = S_3$ and $L = A_3$ the left side is $[A_3, A_3] = 1$ and the right side is $[S_3, A_3] = A_3$. Nor do elements: with $x = y = (1\,2)$ and $z = (1\,3)$, $[[x, y], z] = e$ and $[x, [y, z]] = [(1\,2), (1\,2\,3)] \ne e$.

*Where the argument fails.* There is no argument, only the analogy with a product. What takes the place of associativity is the three subgroups lemma: for normal subgroups, $[H, K, L] \le [K, L, H]\,[L, H, K]$. It relates the three ways of pairing off, and it is an inclusion. Exercise 16 looks at how far it can be pushed.

<!-- unit: kind=false-statement id=grp.nilpotent.false-three-subgroups-without-normality check=script -->
**False: "the three subgroups lemma holds for an arbitrary subgroup $N$" (the hypothesis that $N$ is normal, dropped).**

*Why it is tempting.* The conclusion is an inclusion of subgroups and mentions no quotient, so it is not visible in the statement that $N$ has to be normal.

*Witness.* In $S_4$ let $H = \langle (1\,2) \rangle$, $K = \langle (1\,4)(2\,3) \rangle$, $L = \langle (2\,3) \rangle$ and $N = K$.

- $[H, K]$ is generated by $[(1\,2), (1\,4)(2\,3)] = (1\,2)(3\,4)$, and $[(1\,2)(3\,4), (2\,3)] = (1\,4)(2\,3)$. So $[H, K, L] = \langle (1\,4)(2\,3) \rangle = N$.
- $(1\,4)(2\,3)$ and $(2\,3)$ commute, so $[K, L] = 1$ and $[K, L, H] = 1 \le N$.
- $[L, H]$ is generated by $[(2\,3), (1\,2)] = (1\,2\,3)$, so $[L, H] = \langle (1\,2\,3) \rangle$. Its commutators with $(1\,4)(2\,3)$ are $[(1\,2\,3), (1\,4)(2\,3)] = (1\,3)(2\,4)$ and $[(1\,3\,2), (1\,4)(2\,3)] = (1\,2)(3\,4)$. So $[L, H, K] = V_4$, which does not lie in $N$.

The subgroup $N$ is not normal in $S_4$: its conjugate by $(1\,2)$ is $\langle (1\,3)(2\,4) \rangle$. A search by the check script found no witness (three subgroups and a fourth subgroup $N$) in any of $S_3$, $D_4$, $Q_8$, $D_5$, $D_6$, $A_4$.

*Where the argument fails.* Proof A passes to $G/N$, and there is no such group. In terms of elements: by the Hall–Witt identity, $[l, h^{-1}, k]^h$ is the inverse of a product of a conjugate by $k$ of an element of $[H, K, L]$ and a conjugate by $l$ of an element of $[K, L, H]$, and $[l, h^{-1}, k]$ is the conjugate of that by $h^{-1}$. Conjugates of elements of $N$ lie in $N$ only when the conjugating elements normalise $N$, and here $(1\,2) \in H$ does not.

<!-- unit: kind=false-statement id=grp.nilpotent.false-jacobi-without-conjugates check=script -->
**False: "$[x, y, z]\,[y, z, x]\,[z, x, y] = e$ in every group" (the Hall–Witt identity with the inverses and the conjugations left out).**

*Why it is tempting.* It is the Jacobi identity of a Lie bracket written multiplicatively. It holds in every group of class at most $3$ ([[grp.nilpotent.eg-jacobi-in-class-three]]) and in every group with abelian derived subgroup (Exercise 10), so it holds in every group of order less than $24$ (Exercise 11).

*Witness.* In $S_4$ take $x = y = (1\,2\,3\,4)$ and $z = (1\,4)$. Then $[x, y, z] = [e, z] = e$, $[y, z, x] = (1\,4\,2)$ and $[z, x, y] = (1\,3\,2)$, and the product is $(1\,4\,2)(1\,3\,2) = (1\,3)(2\,4) \ne e$. The three transpositions of the first example are another witness. By Exercise 11, $24$ is the least order of a witness.

*Where the argument fails.* Replacing $[x, y^{-1}, z]^y$ by $[x, y, z]^{-1}$ changes it by an element of $\gamma_4$, and by an element of $G''$, as the two cases in which the statement holds show; so the product always lies in $\gamma_4 \cap G''$, and nothing forces it to be $e$. In $S_4$ that intersection is $A_4 \cap V_4 = V_4$, and the witness lands on a non-trivial element of it.

<!-- unit: kind=false-statement id=grp.nilpotent.false-series-commutator-equality check=script -->
**False: "$[\gamma_i, \gamma_j] = \gamma_{i+j}$."**

*Why it is tempting.* It holds for $j = 1$ by definition, and in the unitriangular group of the pair it holds for all $i, j$.

*Witness.* $S_3$ with $i = j = 2$: the lower central series is $S_3 > A_3 = A_3 = \cdots$, so $\gamma_4 = A_3$, while $[\gamma_2, \gamma_2] = [A_3, A_3] = 1$. A nilpotent witness is $D_{16}$, of order $32$: $\gamma_2 = \langle r^2 \rangle$ is cyclic, so $[\gamma_2, \gamma_2] = 1$, and $\gamma_4 = \langle r^8 \rangle$ has order $2$. The group $D_8$ of the pair is not a witness, because there $\gamma_4 = 1$.

*Where the argument fails.* The proof of the inclusion gives no way back: $\gamma_{i+j}$ is generated by commutators $[c, g]$ with $c \in \gamma_{i+j-1}$ and $g$ anywhere in $G$, and nothing forces such an element into the subgroup generated by commutators of $\gamma_i$ with $\gamma_j$.

<!-- unit: kind=false-statement id=grp.nilpotent.false-derived-length-equals-log-class check=script -->
**False: "a nilpotent group of class $c$ has derived length exactly $\lfloor \log_2 c \rfloor + 1$."**

*Why it is tempting.* It is true for $c = 1, 2, 3$: a non-abelian group of class at most $3$ has derived length exactly $2$. And the unitriangular groups attain the bound for every $c$.

*Witness.* $D_{16}$, of order $32$: its lower central series has orders $32, 8, 4, 2, 1$, so the class is $4$ and the formula predicts $3$. But $G' = \langle r^2 \rangle$ is abelian, so the derived length is $2$. More generally $D_{2^c}$ has class $c$ and derived length $2$ for every $c \ge 2$ (Exercise 17).

*Where the argument fails.* The theorem bounds $G^{(k)}$ above by $\gamma_{2^k}$. An upper bound for a subgroup says nothing about how small the subgroup may be; equality needs $[\gamma_i, \gamma_i] = \gamma_{2i}$, which is the previous false statement.

## Exercises

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.01 form=compute marking=rule level=1 check=script -->
**Exercise 1.** (a) In $S_4$ let $x = (1\,2)$, $y = (2\,3)$ and $z = (1\,2\,3\,4)$. Compute the three elements $[x, y^{-1}, z]^y$, $[y, z^{-1}, x]^z$, $[z, x^{-1}, y]^x$ and their product in this order.

(b) In the group of $3 \times 3$ upper unitriangular matrices with integer entries let $x = 1 + e_{12}$ and $y = 1 + e_{23}$, and let $z$ be any element. What are the same three elements now?

<details>
<summary>Solution</summary>

**Answer.** (a) $(1\,4\,2)$, $(1\,3\,4)$, $(1\,2\,3)$, with product $e$. (b) Each is the identity matrix.

(a) As in the first example, $[\sigma, \tau] = \sigma^{-1}\sigma^\tau$, and $\sigma^\tau$ is found by replacing each entry $i$ of $\sigma$ by $\tau^{-1}(i)$. Note $z^{-1} = (1\,4\,3\,2)$.

*First.* $[x, y^{-1}] = [x, y] = (1\,2)\,(1\,2)^y = (1\,2)(1\,3) = (1\,3\,2)$. Then $(1\,3\,2)^z = (4\,2\,1) = (1\,4\,2)$, so $[(1\,3\,2), z] = (1\,2\,3)(1\,4\,2) = (1\,4\,3)$. Conjugating by $y = (2\,3)$ swaps the entries $2$ and $3$: the first element is $(1\,4\,2)$.

*Second.* $(2\,3)^{z^{-1}}$ is found by replacing $i$ by $z(i)$, giving $(3\,4)$; so $[y, z^{-1}] = (2\,3)(3\,4) = (2\,3\,4)$. Then $(2\,3\,4)^x = (1\,3\,4)$ and $[(2\,3\,4), x] = (2\,4\,3)(1\,3\,4) = (1\,2\,4)$. Conjugating by $z$ replaces $i$ by $z^{-1}(i)$: the second element is $(4\,1\,3) = (1\,3\,4)$.

*Third.* $z^x = (2\,1\,3\,4) = (1\,3\,4\,2)$, so $[z, x^{-1}] = [z, x] = (1\,4\,3\,2)(1\,3\,4\,2) = (1\,2\,4)$. Then $(1\,2\,4)^y = (1\,3\,4)$ and $[(1\,2\,4), y] = (1\,4\,2)(1\,3\,4) = (1\,3\,2)$. Conjugating by $x$ swaps $1$ and $2$: the third element is $(2\,3\,1) = (1\,2\,3)$.

*Product.* $(1\,4\,2)(1\,3\,4) = (1\,3\,2)$ and $(1\,3\,2)(1\,2\,3) = e$, in agreement with [[grp.nilpotent.hall-witt]].

(b) A commutator of two upper unitriangular $3 \times 3$ matrices has the form $1 + t e_{13}$ (their entries on the first superdiagonal add under multiplication, so a commutator has zeros there), and $1 + t e_{13}$ commutes with every upper unitriangular matrix. So $[x, y^{-1}]$ is central and $[x, y^{-1}, z] = e$, and likewise for the other two. In a group in which every commutator is central the identity holds because each factor is $e$ on its own.

**Techniques.** None from the registry. The three elements are computed from their definitions.

**Where else.** The same computation with three transpositions is [[grp.nilpotent.eg-hall-witt-in-s4]]. The group in (b) is the integer form of [[grp.zoo.heisenberg-p]]; identities that hold factor by factor in class $2$ are the subject of the technique [[tech.compute-with-central-commutators]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.02 form=prove marking=judged level=1 check=none -->
**Exercise 2.** Prove the rules (C1) to (C6) listed at the head of the lesson, for all elements $x, y, z, g$ of a group.

<details>
<summary>Solution</summary>

(C1) $[x, y]\,[y, x] = x^{-1} y^{-1} x y \cdot y^{-1} x^{-1} y x = e$, since the middle factors cancel in pairs. So $[y, x]$ is the inverse of $[x, y]$.

(C2) $[x, z]^y\,[y, z] = y^{-1}\bigl(x^{-1} z^{-1} x z\bigr) y \cdot y^{-1} z^{-1} y z = y^{-1} x^{-1} z^{-1} x \cdot y z = (xy)^{-1} z^{-1} (xy) z = [xy, z]$, after cancelling $z\,y\,y^{-1} z^{-1}$.

(C3) $[x, z]\,[x, y]^z = x^{-1} z^{-1} x z \cdot z^{-1}\bigl(x^{-1} y^{-1} x y\bigr) z = x^{-1} z^{-1} y^{-1} x y z = x^{-1} (yz)^{-1} x (yz) = [x, yz]$, after cancelling $x\,z\,z^{-1} x^{-1}$.

(C4) $x\,[x, y] = x\,x^{-1} y^{-1} x y = y^{-1} x y = x^y$.

(C5) Conjugation by $g$ is a homomorphism: $(ab)^g = g^{-1} a g\, g^{-1} b g = a^g b^g$, and so $(a^{-1})^g = (a^g)^{-1}$. Applying it to the word $x^{-1} y^{-1} x y$ gives $(x^g)^{-1}(y^g)^{-1} x^g y^g$.

(C6) By (C2) with $x, x^{-1}, y$ in the places of $x, y, z$: $e = [x x^{-1}, y] = [x, y]^{x^{-1}}\,[x^{-1}, y]$, so $[x^{-1}, y]$ is the inverse of $[x, y]^{x^{-1}}$. By (C3) with $x, y, y^{-1}$ in the places of $x, y, z$: $e = [x, y y^{-1}] = [x, y^{-1}]\,[x, y]^{y^{-1}}$, so $[x, y^{-1}]$ is the inverse of $[x, y]^{y^{-1}}$. $\blacksquare$

**Techniques.** None from the registry. Each rule is checked by writing out both sides as words and cancelling.

**Where else.** These rules are the content of [[grp.solvable.commutator]]. Rules (C2) and (C3) are what the technique [[tech.expand-a-commutator-of-products]] applies, for instance to show that a derived subgroup is generated by the conjugates of the commutators of generators ([[grp.solvable.derived-subgroup]]).

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.03 form=prove marking=judged level=2 check=none -->
**Exercise 3.** Some authors write $(x, y) = x y x^{-1} y^{-1}$ for the commutator and ${}^{g}a = g a g^{-1}$ for the conjugate, with $(x, y, z) = ((x, y), z)$. Find and prove an identity in this notation that holds in every group and has the same shape as the Hall–Witt identity: a product of three factors equal to $e$, each a conjugate of a triple commutator, each obtained from the one before by the substitution $x \to y \to z \to x$.

<details>
<summary>Solution</summary>

**Answer.** For all $x, y, z$ in a group,

$${}^{y}(y^{-1}, x, z)\cdot{}^{z}(z^{-1}, y, x)\cdot{}^{x}(x^{-1}, z, y) = e .$$

*Translation between the notations.* For all $a, b$: $(a, b) = a b a^{-1} b^{-1} = [a^{-1}, b^{-1}]$, and ${}^{g}a = a^{g^{-1}}$. Also $(a, b)^{-1} = b a b^{-1} a^{-1} = (b, a)$.

*Proof.* Apply [[grp.nilpotent.hall-witt]] to the elements $x^{-1}, y^{-1}, z^{-1}$:

$$[x^{-1}, y, z^{-1}]^{y^{-1}}\,[y^{-1}, z, x^{-1}]^{z^{-1}}\,[z^{-1}, x, y^{-1}]^{x^{-1}} = e .$$

Translate the first factor. Inside, $[x^{-1}, y] = (x, y^{-1})$. Then $[c, z^{-1}] = (c^{-1}, z)$ with $c = (x, y^{-1})$, and $c^{-1} = (y^{-1}, x)$. So $[x^{-1}, y, z^{-1}] = ((y^{-1}, x), z) = (y^{-1}, x, z)$, and conjugating by $y^{-1}$ in the first notation is ${}^{y}(\ )$ in the second. The first factor is ${}^{y}(y^{-1}, x, z)$. The other two factors come from the first by the substitution $x \to y \to z \to x$, in both notations. $\blacksquare$

Other correct answers exist; for instance, reading the Hall–Witt identity in the group with the opposite multiplication gives ${}^{x}(y, (x^{-1}, z))\cdot{}^{z}(x, (z^{-1}, y))\cdot{}^{y}(z, (y^{-1}, x)) = e$, in which the substitution runs the other way round. An answer is correct if it is an identity; a first test is to try it on three transpositions of $S_4$.

**Techniques.** None from the registry. The known identity is applied to the inverses of the three elements and the result is rewritten.

**Where else.** The two conventions also give the two forms of rule (C2): here $[xy, z] = [x, z]^y [y, z]$, there $(xy, z) = {}^{x}(y, z)\,(x, z)$. Sources differ, so a formula from [[grp.solvable.commutator]] should be checked against the convention before it is quoted.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.04 form=true-false marking=rule level=2 check=script -->
**Exercise 4.** True or false? Give a proof or a witness for each.

(a) For every group $G$, the derived subgroup of $\gamma_2(G)$ equals $\gamma_4(G)$.

(b) In every group $G$, each element of $Z_2(G)$ commutes with each element of $G'$.

(c) If $H$ is a normal subgroup of $G$ and $K$ is a subgroup of $G$, then $[H, K]$ is a normal subgroup of $G$.

(d) If $\gamma_4(G) = 1$ then $G'$ is abelian.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False. (d) True.

(a) The derived subgroup of $\gamma_2$ is $[\gamma_2, \gamma_2]$. In $S_3$ it is $[A_3, A_3] = 1$, while $\gamma_4(S_3) = A_3$. A nilpotent witness is $D_{16}$: $\gamma_2 = \langle r^2 \rangle$ is abelian and $\gamma_4 = \langle r^8 \rangle$ has order $2$. What is true is the inclusion $[\gamma_2, \gamma_2] \le \gamma_4$ ([[grp.nilpotent.commutators-of-series-terms]]).

(b) This is [[grp.nilpotent.lower-against-upper]] with $i = j = 2$: $[\gamma_2, Z_2] \le Z_0 = 1$. Directly: for $x \in Z_2$ the map $g \mapsto [x, g]$ takes values in $Z(G)$ and is a homomorphism, because by (C3) $[x, gh] = [x, h]\,[x, g]^h = [x, h]\,[x, g]$ when $[x, g]$ is central; a homomorphism to an abelian group is trivial on $G'$.

(c) In $S_4$ let $H = V_4$ and $K = \langle (1\,2) \rangle$. For $v \in V_4$, $[v, (1\,2)] = v^{-1} v^{(1\,2)}$: this is $e$ for $v = (1\,2)(3\,4)$, and it is $(1\,2)(3\,4)$ for $v = (1\,3)(2\,4)$ and for $v = (1\,4)(2\,3)$, since conjugation by $(1\,2)$ exchanges these two and their product is $(1\,2)(3\,4)$. So $[H, K] = \langle (1\,2)(3\,4) \rangle$, which is not normal in $S_4$: its conjugate by $(1\,2\,3)$ is $\langle (1\,3)(2\,4) \rangle$. What is true: $[H, K]$ is normal in $HK$ and lies in $H$ (parts 2 and 3 of [[grp.nilpotent.commutator-subgroup-basics]]).

(d) $G'' \le \gamma_4$ by [[grp.nilpotent.derived-length-bound]], so $G'' = 1$.

**Techniques.** [[tech.search-the-small-groups-first]] for (a) and (c); [[tech.commutator-map-is-a-homomorphism]] for the direct argument in (b).

**Where else.** The homomorphism $g \mapsto [x, g]$ for $x \in Z_2$ is how [[grp.nilpotent.grun-lemma]] is proved. The witness $S_3$ in (a) is also the witness for [[grp.nilpotent.false-lower-series-reaches-g-or-1]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.05 form=fill-step marking=rule level=1 check=none -->
**Exercise 5.** Let $H$, $K$, $L$ be subgroups of a group $G$. Suppose it has been shown that $[l, h^{-1}, k] = e$ for all $h \in H$, $k \in K$, $l \in L$. Supply the missing step (2) in the following proof that $[L, H, K] = 1$, with its reasons.

> (1) Let $C = C_G(K)$ be the set of elements of $G$ that commute with every element of $K$. By hypothesis every element $[l, h^{-1}]$, with $l \in L$ and $h \in H$, lies in $C$.
> (2) …
> (3) So $[c, k] = e$ for every $c \in [L, H]$ and every $k \in K$.
> (4) The elements $[c, k]$ with $c \in [L, H]$ and $k \in K$ generate $[L, H, K]$, so $[L, H, K] = 1$.

<details>
<summary>Solution</summary>

**Answer.** (2) Therefore $[L, H] \le C$.

*Reasons.* Two facts are needed. First, the elements $[l, h^{-1}]$ with $l \in L$, $h \in H$ are exactly the elements $[l, h']$ with $l \in L$, $h' \in H$, because $h \mapsto h^{-1}$ maps $H$ onto itself; these generate $[L, H]$ by definition. Second, $C$ is a subgroup of $G$ ([[grp.cosets.centraliser]]), and a subgroup that contains a set contains the subgroup generated by the set ([[grp.foundations.generated-subgroup]]).

Step (3) then follows from the definition of $C$. Without step (2), line (1) gives $[c, k] = e$ only for those $c$ that are themselves commutators $[l, h']$, and not every element of $[L, H]$ is one ([[grp.nilpotent.false-commutators-form-a-subgroup]]).

**Techniques.** [[tech.check-on-generators]].

**Where else.** The same step ends both proofs of [[grp.nilpotent.three-subgroups-lemma]]. It is how one shows that a subgroup is central or normal from its generators, as for the normal closure in [[grp.cosets.normal-closure]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.06 form=order-lines marking=rule level=2 check=script -->
**Exercise 6.** The lines below, put in the right order, prove the Hall–Witt identity. Two lines do not belong to the proof. Give the order and name the two lines.

- **A.** Applying the substitution once more gives $[z, x^{-1}, y]^x = w^{-1} u$, because it turns $v$ into $w$ and $w$ into $u$.
- **B.** So $[x, y^{-1}, z] = y x^{-1} y^{-1} x \cdot z^{-1} \cdot x^{-1} y x y^{-1} \cdot z$, by the definition of a commutator applied to $[x, y^{-1}]$ and $z$.
- **C.** Since $u$, $v$ and $w$ commute with one another, the three factors may be multiplied in any order.
- **D.** Put $u = x z x^{-1} y x$, $v = y x y^{-1} z y$ and $w = z y z^{-1} x z$. The expression just found for $[x, y^{-1}, z]^y$ is $u^{-1} v$.
- **E.** First, $[x, y^{-1}] = x^{-1} y x y^{-1}$, and its inverse is $y x^{-1} y^{-1} x$.
- **F.** Therefore the product of the three factors is $u^{-1} v \cdot v^{-1} w \cdot w^{-1} u = e$.
- **G.** Since $[x, y^{-1}] = [x, y]^{-1}$, the inverse on $y$ may be moved outside the bracket.
- **H.** The equation $[x, y^{-1}, z]^y = u^{-1} v$ holds for all $x, y, z$, so it holds after the substitution $x \to y \to z \to x$, which turns $u$ into $v$ and $v$ into $w$: $[y, z^{-1}, x]^z = v^{-1} w$.
- **I.** Multiplying that expression for $[x, y^{-1}, z]$ by $y^{-1}$ on the left and by $y$ on the right gives $[x, y^{-1}, z]^y = x^{-1} y^{-1} x z^{-1} x^{-1} \cdot y x y^{-1} z y$.

<details>
<summary>Solution</summary>

**Answer.** E, B, I, D, H, A, F. Lines C and G do not belong.

E computes the inner commutator and its inverse, which B needs. I conjugates the expression found in B. D names the two halves of the expression found in I. H needs the equation of D, and A needs the result of H, since it applies the substitution "once more". F multiplies the three results. So each line uses the one before it and the order is forced.

Line C is false in general and is not needed: the product telescopes in the given order, and no commuting is used. In the example with three transpositions of $S_4$, $u = (1\,4\,2\,3)$ and $v = (1\,2\,3\,4)$ do not commute. Line G is false in general: by (C6), $[x, y^{-1}]$ is the inverse of the conjugate $[x, y]^{y^{-1}}$, and that conjugation is exactly why the identity has conjugations in it.

**Techniques.** None from the registry. The proof is a computation with words, organised by a cyclic substitution.

**Where else.** The statement is [[grp.nilpotent.hall-witt]]. Proving one case and obtaining the others by a symmetry of the statement is also how the three parts of an argument about $x, y, z$ are reduced to one in [[grp.nilpotent.eg-jacobi-in-class-three]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.07 form=find-flaw marking=rule level=2 check=script -->
**Exercise 7.** The following argument claims to prove the three subgroups lemma with $N = 1$: if $[H, K, L] = 1$ and $[K, L, H] = 1$ then $[L, H, K] = 1$. The claim is true, but exactly one step of the argument is wrong. Which, and why? How should the argument be repaired?

> (1) Let $h \in H$, $k \in K$, $l \in L$. Since $[h, k^{-1}] \in [H, K]$ and $[H, K, L] = 1$, we have $[h, k^{-1}, l] = e$.
> (2) Likewise $[k, l^{-1}, h] = e$, since $[k, l^{-1}] \in [K, L]$ and $[K, L, H] = 1$.
> (3) By the Hall–Witt identity, $[l, h^{-1}, k]^h = e$, hence $[l, h^{-1}, k] = e$.
> (4) Every element of $[L, H]$ has the form $[l, h^{-1}]$ for some $l \in L$ and $h \in H$.
> (5) So, by (3) and (4), $[c, k] = e$ for every $c \in [L, H]$ and every $k \in K$.
> (6) The elements $[c, k]$ with $c \in [L, H]$, $k \in K$ generate $[L, H, K]$. Hence $[L, H, K] = 1$.

<details>
<summary>Solution</summary>

**Answer.** Step (4).

The subgroup $[L, H]$ is generated by the commutators $[l, h']$; its elements are products of such commutators and their inverses, and such a product need not be a commutator of an element of $L$ with an element of $H$. In $S_3$ with $L = \langle (1\,2) \rangle$ and $H = \langle (1\,3) \rangle$, the commutators $[l, h]$ are $e$ and $(1\,2\,3)$ only, while $[L, H] = A_3$ also contains $(1\,3\,2)$. (In $S_4$ with $L = \langle (1\,2)(3\,4) \rangle$ and $H = \langle (1\,2\,3) \rangle$ the commutators are $e$, $(1\,4)(2\,3)$, $(1\,3)(2\,4)$, and $[L, H] = V_4$ contains $(1\,2)(3\,4)$, a product of two commutators that is not a commutator $[l, h]$.)

Steps (1), (2), (3) and (6) are correct, and (5) follows from (3) and (4) as stated.

*Repair.* Replace (4) by: "By (3), every generator $[l, h']$ of $[L, H]$ lies in the centraliser $C_G(K)$, which is a subgroup; so $[L, H] \le C_G(K)$." Then (5) follows.

**Techniques.** [[tech.check-on-generators]], in the repair.

**Where else.** The false step is [[grp.nilpotent.false-commutators-form-a-subgroup]]. The same care is needed with the derived subgroup: an element of $G'$ is a product of commutators, not always a commutator, which is why statements about $G'$ are proved on generators ([[grp.solvable.derived-subgroup]]).

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.08 form=prove marking=judged level=2 check=none -->
**Exercise 8.** Let $H$ and $K$ be subgroups of a group $G$ with $[H, K, K] = 1$.

(a) Prove that every element of $H$ commutes with every element of the derived subgroup $K'$.

(b) Deduce that if a subgroup $K$ of $G$ satisfies $[G, K, K] = 1$ then $K' \le Z(G)$, and that $Z_2(G)$ is such a subgroup.

<details>
<summary>Solution</summary>

(a) Apply [[grp.nilpotent.three-subgroups-lemma]] with $N = 1$ to the three subgroups $K, H, K$ in this order. Its hypotheses are $[K, H, K] = 1$ and $[H, K, K] = 1$. The second is given. For the first, $[K, H] = [H, K]$ by part 1 of [[grp.nilpotent.commutator-subgroup-basics]], so $[K, H, K] = [[H, K], K] = 1$ as well. The conclusion is $[K, K, H] = 1$, that is $[K', H] = 1$, and by part 4 of the same lemma every element of $K'$ commutes with every element of $H$. $\blacksquare$

(b) Take $H = G$ in (a): every element of $K'$ commutes with every element of $G$. For $K = Z_2(G)$: $[G, Z_2] \le Z_1$ by the definition of the upper central series, and $[Z_1, Z_2] = 1$ because $Z_1$ is the centre. So $[G, Z_2, Z_2] = 1$. (For this $K$ the conclusion $Z_2' \le Z(G)$ is also immediate from $[Z_2, Z_2] \le [Z_2, G] \le Z_1$.) $\blacksquare$

**Techniques.** [[tech.rotate-with-three-subgroups-lemma]].

**Where else.** With $H$ a group and $K$ a group of its automorphisms, placed in one group as in Exercise 9, the same argument shows that automorphisms that induce the identity on $H/M$ and on $M$, for a normal subgroup $M$, commute with one another. The rotation with $K = G$ and $H = Z_2$ gives $[G', Z_2] = 1$, the case $i = 2$ of [[grp.nilpotent.lower-against-upper]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.09 form=prove marking=judged level=3 check=script -->
**Exercise 9.** Let $N$ be a normal subgroup of a group $G$, and let $A$ be a group of automorphisms of $G$ such that, for every $\alpha \in A$,

$$\alpha(n) = n \ \text{ for all } n \in N, \qquad \text{and} \qquad g^{-1}\alpha(g) \in N \ \text{ for all } g \in G .$$

(a) Prove that $A$ is abelian.

(b) Prove that $g^{-1}\alpha(g) \in [N, G]$ for every $g \in G'$ and every $\alpha \in A$. Deduce that if $N \le Z(G)$ then every $\alpha \in A$ fixes every element of $G'$.

(c) Show by an example that in (b) the automorphisms need not fix every element of $G'$ when $N$ is not central.

<details>
<summary>Solution</summary>

*One group containing $G$ and $A$.* Let $\Gamma = G \rtimes A$ be the semidirect product for the action of $A$ on $G$ ([[grp.products.semidirect-product]]). It contains $G$ as a normal subgroup and $A$ as a subgroup, with $\Gamma = GA$ and $G \cap A = 1$, and conjugation by $\alpha \in A$ acts on $G$ as the automorphism: $\alpha g \alpha^{-1} = \alpha(g)$. So for $g \in G$ and $\alpha \in A$, computing in $\Gamma$,

$$[g, \alpha] = g^{-1}\alpha^{-1} g\,\alpha = g^{-1}\cdot\alpha^{-1}(g) .$$

As $\alpha$ runs over $A$ so does $\alpha^{-1}$. So the hypotheses say: $[n, \alpha] = e$ for $n \in N$, and $[g, \alpha] \in N$ for $g \in G$. In terms of subgroups of $\Gamma$:

$$[N, A] = 1, \qquad [G, A] \le N .$$

(a) By part 6 of [[grp.nilpotent.commutator-subgroup-basics]], $[G, A, A] \le [N, A] = 1$, and $[A, G, A] = [[G, A], A] = 1$ too. Apply [[grp.nilpotent.three-subgroups-lemma]] in $\Gamma$ with trivial normal subgroup to the subgroups $A, G, A$ in this order: from $[A, G, A] = 1$ and $[G, A, A] = 1$ it follows that $[A, A, G] = 1$. So every $\delta \in A'$ commutes in $\Gamma$ with every $g \in G$, that is $\delta(g) = \delta g \delta^{-1} = g$. An automorphism that fixes every element is the identity, so $A' = 1$. $\blacksquare$

(b) Put $M = [N, G]$. It is normal in $G$ by [[grp.nilpotent.commutator-of-normal-products]]. It is normalised by $A$: for $\alpha \in A$, $n \in N$, $g \in G$ we have $\alpha[n, g]\alpha^{-1} = [\alpha(n), \alpha(g)] = [n, \alpha(g)] \in M$, so conjugation by $\alpha$ maps the generators of $M$ into $M$, and the same for $\alpha^{-1}$. Since $\Gamma = GA$, $M$ is normal in $\Gamma$. Now $[G, A, G] \le [N, G] = M$ and $[A, G, G] = [[G, A], G] \le M$. Apply the three subgroups lemma in $\Gamma$ with the normal subgroup $M$ to $G, A, G$ in this order: from $[G, A, G] \le M$ and $[A, G, G] \le M$ it follows that $[G, G, A] \le M$. So for $g \in G'$ and $\alpha \in A$, $g^{-1}\alpha^{-1}(g) = [g, \alpha] \in [N, G]$; replace $\alpha$ by $\alpha^{-1}$. If $N$ is central then $[N, G] = 1$ and $\alpha(g) = g$. $\blacksquare$

(c) Let $G = S_4$, $N = V_4$, and let $\alpha$ be conjugation by $v = (1\,2)(3\,4)$: $\alpha(g) = v g v^{-1}$. It fixes every element of $V_4$, because $V_4$ is abelian, and $g^{-1}\alpha(g) = g^{-1} v g \cdot v^{-1} \in V_4$, because $V_4$ is normal. So $A = \lbrace \mathrm{id}, \alpha \rbrace$ satisfies the hypotheses. But $(1\,2\,3) \in A_4 = G'$ and $\alpha((1\,2\,3)) = (2\,1\,4) = (1\,4\,2)$. Here $[N, G] = V_4$, and indeed $(1\,2\,3)^{-1}(1\,4\,2) \in V_4$.

**Techniques.** [[tech.translate-into-commutator-language]], [[tech.rotate-with-three-subgroups-lemma]]. The first step, placing a group and its automorphisms in one group so that the commutator calculus applies to both, is not in the registry; it is described under "Techniques in this lesson".

**Where else.** The group $\Gamma$ for $A = \mathrm{Aut}(G)$ is the holomorph ([[grp.products.holomorph]]). Part (a) is the case $n = 2$ of Exercise 18. Automorphisms that induce the identity on $G/Z(G)$ are the central automorphisms; by (b) with $N = Z(G)$, those that also fix $Z(G)$ elementwise fix $G'$ elementwise.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.10 form=prove marking=judged level=3 check=none -->
**Exercise 10.** Let $G$ be a group whose derived subgroup $G'$ is abelian. Prove that for all $x, y, z \in G$,

$$[x, y, z]\,[y, z, x]\,[z, x, y] = e .$$

<details>
<summary>Solution</summary>

All commutators lie in $G'$, and any two elements of $G'$ commute. Two consequences, for $c \in G'$ and $g, g' \in G$:

- (i) $[c^{-1}, g] = [c, g]^{-1}$. By (C6), $[c^{-1}, g]$ is the inverse of $[c, g]^{c^{-1}}$, and conjugating the element $[c, g]$ of $G'$ by $c^{-1} \in G'$ does nothing.
- (ii) $[c, g\,d] = [c, g]$ for $d \in G'$. By (C3), $[c, g d] = [c, d]\,[c, g]^d$; here $[c, d] = e$ and $[c, g]^d = [c, g]$, again because $G'$ is abelian.

Now fix $x, y, z$ and put $c = [x, y]$. By (C6), $[x, y^{-1}] = \bigl(c^{y^{-1}}\bigr)^{-1} = (c^{-1})^{y^{-1}}$. Conjugation by $y$ is an automorphism, so by (C5)

$$[x, y^{-1}, z]^y = \bigl[(c^{-1})^{y^{-1}},\ z\bigr]^y = [c^{-1}, z^y] .$$

By (C4), $z^y = z\,[z, y]$ with $[z, y] \in G'$, so by (ii) and then (i),

$$[c^{-1}, z^y] = [c^{-1}, z] = [c, z]^{-1} = [x, y, z]^{-1} .$$

So the first factor of the Hall–Witt identity equals $[x, y, z]^{-1}$. The argument used nothing special about $x, y, z$, so the second factor equals $[y, z, x]^{-1}$ and the third $[z, x, y]^{-1}$. By [[grp.nilpotent.hall-witt]],

$$[x, y, z]^{-1}\,[y, z, x]^{-1}\,[z, x, y]^{-1} = e .$$

The three elements lie in the abelian group $G'$, so the inverse of this equation, with the factors reordered, is the claim. $\blacksquare$

It follows that in any group $G$ the product $[x, y, z][y, z, x][z, x, y]$ lies in $G''$: apply the result to $G/G''$.

**Techniques.** [[tech.expand-a-commutator-of-products]].

**Where else.** The same simplification of the Hall–Witt identity, with "central" in place of "in an abelian normal subgroup", is [[grp.nilpotent.eg-jacobi-in-class-three]]. Groups with abelian derived subgroup are the solvable groups of derived length at most $2$ ([[grp.solvable.derived-series]]); the statement fails at derived length $3$ ([[grp.nilpotent.false-jacobi-without-conjugates]]).

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.11 form=prove marking=judged level=3 check=none -->
**Exercise 11.** Prove that if $G$ is a group of order less than $24$ then $[x, y, z]\,[y, z, x]\,[z, x, y] = e$ for all $x, y, z \in G$.

<details>
<summary>Solution</summary>

By [[grp.nilpotent.eg-jacobi-in-class-three]] the equation holds in every group with $\gamma_4 = 1$, and by Exercise 10 in every group with abelian derived subgroup. So it is enough to show that every group $G$ of order $n < 24$ is of one of these two kinds.

*$n$ a prime power.* The prime powers below $24$ are $p^m$ with $m \le 4$. A group of order $p^m$ with $m \ge 2$ is nilpotent of class at most $m - 1 \le 3$ ([[grp.nilpotent.class-bound-for-p-groups]]), and a group of order $1$ or $p$ is abelian. So $\gamma_4 = 1$.

*$n$ not a prime power.* Then $n$ is one of $6, 10, 12, 14, 15, 18, 20, 21, 22$. In each case we find a normal subgroup $P$ such that $P$ and $G/P$ are abelian. Then $G' \le P$, because $G/P$ is abelian ([[grp.solvable.derived-subgroup]]), so $G'$ is abelian. Recall that a group of order $p$ or $p^2$ is abelian ([[grp.pgroups.order-p-squared]]), and that the number $n_p$ of Sylow $p$-subgroups divides the index of one of them and is congruent to $1$ modulo $p$ ([[grp.sylow.counting]]); if $n_p = 1$ the Sylow $p$-subgroup is normal ([[grp.sylow.normal-iff-unique]]).

- $n = 2p$ with $p \in \lbrace 3, 5, 7, 11 \rbrace$, and $n = 18$: a Sylow subgroup $P$ for the odd prime has index $2$, so it is normal ([[grp.cosets.index-two-normal]]); it has order $p$ or $9$, and $G/P$ has order $2$.
- $n = 15$: $n_5$ divides $3$ and is $1$ modulo $5$, so $n_5 = 1$; $P$ has order $5$ and $G/P$ order $3$.
- $n = 20$: $n_5$ divides $4$ and is $1$ modulo $5$, so $n_5 = 1$; $P$ has order $5$ and $G/P$ order $4$.
- $n = 21$: $n_7$ divides $3$ and is $1$ modulo $7$, so $n_7 = 1$; $P$ has order $7$ and $G/P$ order $3$.
- $n = 12$: $n_3$ divides $4$ and is $1$ modulo $3$, so $n_3$ is $1$ or $4$. If $n_3 = 1$, take $P$ the Sylow $3$-subgroup; $G/P$ has order $4$. If $n_3 = 4$, the four subgroups of order $3$ meet pairwise in $e$, so they contain $8$ elements of order $3$. The remaining $4$ elements must be the elements of every Sylow $2$-subgroup, which has order $4$ and contains no element of order $3$. So there is one Sylow $2$-subgroup $P$; it is normal of order $4$, and $G/P$ has order $3$.

In every case $P$ and $G/P$ have order $p$ or $p^2$ for a prime $p$, so both are abelian. $\blacksquare$

The bound $24$ is sharp: $S_4$ has order $24$ and contains a triple for which the product is not $e$ ([[grp.nilpotent.false-jacobi-without-conjugates]]).

**Techniques.** [[tech.narrow-the-sylow-count]]; for $n = 12$ also [[tech.count-elements-until-no-room]].

**Where else.** The case $n = 12$ is the argument of [[grp.sylow.order-p2q]]. The same sorting of small orders shows that every group of order less than $24$ is solvable of derived length at most $2$, and the smallest groups of derived length $3$, among them $S_4$ and $SL_2(\mathbb{F}_3)$ ([[grp.zoo.sl2-f3]]), have order $24$.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.12 form=compute marking=rule level=2 check=none -->
**Exercise 12.** (a) Let $G = D_{2^k} = \langle r, s \rangle$ with $k \ge 2$, where $r$ has order $2^k$, $s$ has order $2$ and $s r s = r^{-1}$. For each $i \ge 1$ find the order of $\gamma_i/\gamma_{i+1}$, and for each $i \ge 2$ with $\gamma_i \ne \gamma_{i+1}$ find a commutator $[x_1, \dots, x_i]$ with every $x_m \in \lbrace r, s \rbrace$ whose coset generates $\gamma_i/\gamma_{i+1}$.

(b) Let $H$ be the group of $3 \times 3$ upper unitriangular matrices with integer entries, and put $x = 1 + e_{12}$ and $y = 1 + e_{23}$. Describe $\gamma_1/\gamma_2$, $\gamma_2/\gamma_3$ and $\gamma_3$ up to isomorphism, with generators.

<details>
<summary>Solution</summary>

**Answer.** (a) $|\gamma_1/\gamma_2| = 4$; $|\gamma_i/\gamma_{i+1}| = 2$ for $2 \le i \le k$; $\gamma_i = 1$ for $i > k$. For $2 \le i \le k$ the coset of $[r, s, \dots, s]$, with $i - 1$ entries $s$, generates; this commutator equals $r^{(-2)^{i-1}}$. (b) $\gamma_1/\gamma_2 \cong \mathbb{Z}^2$ on the cosets of $x$ and $y$; $\gamma_2 = \gamma_2/\gamma_3 \cong \mathbb{Z}$ on $[x, y] = 1 + e_{13}$; $\gamma_3 = 1$.

(a) As in the pair, $[r^m, s] = r^{-2m}$ and $[r^m, r^l] = e$, and for $a \in \langle r \rangle$, $[a, r^l s] = [a, s] = a^{-2}$. So $[\langle a \rangle, G] = \langle a^2 \rangle$ for $a \in \langle r \rangle$. Also $\gamma_2 = \langle r^2 \rangle$: it contains $[r, s] = r^{-2}$, and $\langle r^2 \rangle$ is normal with quotient of order $4$, which is abelian. Hence $\gamma_i = \langle r^{2^{i-1}} \rangle$ for $i \ge 2$, of order $2^{k-i+1}$ for $i \le k + 1$. So $\gamma_1/\gamma_2$ has order $2^{k+1}/2^{k-1} = 4$, each $\gamma_i/\gamma_{i+1}$ with $2 \le i \le k$ has order $2$, and $\gamma_{k+1} = 1$.

By part 2 of [[grp.nilpotent.lower-factors-from-generators]], $\gamma_i/\gamma_{i+1}$ is generated by the cosets of the commutators of length $i$ in $r$ and $s$. Put $c_2 = [r, s] = r^{-2}$ and $c_{i+1} = [c_i, s] = c_i^{-2}$, so that $c_i = r^{(-2)^{i-1}}$. Since $[c_i, r] = e$, the only commutators $[x_1, \dots, x_{i+1}]$ that are not $e$ are those that extend a non-trivial commutator of length $i$ by $s$. For length $2$ these are $[r, s]$ and $[s, r] = [r, s]^{-1}$; and $[s, r, s] = [c_2^{-1}, s] = c_2^{2} = c_3^{-1}$, so by induction every non-trivial commutator of length $i$ is $c_i$ or $c_i^{-1}$. The element $c_i = r^{\pm 2^{i-1}}$ generates $\gamma_i$, so its coset generates the factor. For $i = 1$ the factor $G/\langle r^2 \rangle$ is generated by the cosets of $r$ and $s$, each of order $2$, so it is $C_2 \times C_2$. The class is $k$, as in [[grp.nilpotent.dihedral-nilpotent]].

(b) The elements $x$ and $y$ generate $H$: with $w = [x, y] = 1 + e_{13}$, a direct multiplication gives $x^a y^b w^{c - ab} = 1 + a e_{12} + b e_{23} + c e_{13}$ for all integers $a, b, c$. Every commutator in $H$ is of the form $1 + t e_{13}$ and is central (Exercise 1(b)), so $\gamma_3 = [\gamma_2, H] = 1$. By the theorem, $\gamma_2 = \gamma_2/\gamma_3$ is generated by the cosets of the commutators of two generators, that is by $[x, y] = 1 + e_{13}$ and its inverse; $(1 + e_{13})^n = 1 + n e_{13}$, so $\gamma_2 = \lbrace 1 + n e_{13} : n \in \mathbb{Z} \rbrace \cong \mathbb{Z}$. The map $H \to \mathbb{Z}^2$ sending a matrix to its entries in places $(1,2)$ and $(2,3)$ is a surjective homomorphism, and its kernel is the set of matrices $1 + n e_{13}$, which is $\gamma_2$. So $H/\gamma_2 \cong \mathbb{Z}^2$, on the cosets of $x$ and $y$.

**Techniques.** [[tech.check-on-generators]], [[tech.expand-a-commutator-of-products]].

**Where else.** For the unitriangular group of degree $4$ the same method is [[grp.nilpotent.eg-factors-of-unitriangular-four]]. That every factor below the first has order $p$ is part of the definition of maximal class ([[grp.nilpotent.maximal-class]]). The group $H$ is the largest group of class $2$ on two generators, in the sense that every group of class at most $2$ generated by two elements is a quotient of it; this is a statement about free groups and is not proved here.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.13 form=prove marking=judged level=2 check=none -->
**Exercise 13.** Let $G$ be a group.

(a) Suppose $n \ge 1$ is an integer with $g^n \in G'$ for every $g \in G$. Prove that $a^n \in \gamma_{i+1}$ for every $i \ge 1$ and every $a \in \gamma_i$.

(b) Suppose $G/G'$ is cyclic. Prove that $G' = \gamma_3$, and that $\gamma_i = G'$ for every $i \ge 2$.

(c) Deduce that a nilpotent group with cyclic $G/G'$ is cyclic. Give a group with cyclic $G/G'$ that is not abelian.

<details>
<summary>Solution</summary>

Throughout, $\beta_i$ is the map of [[grp.nilpotent.lower-factors-from-generators]], a homomorphism in each variable whose image generates $\gamma_{i+1}/\gamma_{i+2}$.

(a) For $i = 1$ this is the hypothesis. Let $i \ge 1$; we show that $\gamma_{i+1}/\gamma_{i+2}$ has exponent dividing $n$. For $a \in \gamma_i$ and $g \in G$,

$$\beta_i(a\gamma_{i+1}, gG')^n = \beta_i\bigl(a\gamma_{i+1}, (gG')^n\bigr) = \beta_i(a\gamma_{i+1}, G'),$$

and a homomorphism in the second variable sends the identity $G'$ of $G/G'$ to the identity. So every element of the image of $\beta_i$ has $n$-th power trivial. These elements generate the abelian group $\gamma_{i+1}/\gamma_{i+2}$, and in an abelian group the elements with trivial $n$-th power form a subgroup. So every element of $\gamma_{i+1}/\gamma_{i+2}$ has trivial $n$-th power, that is $c^n \in \gamma_{i+2}$ for $c \in \gamma_{i+1}$. $\blacksquare$

(b) Let $xG'$ generate $G/G'$. Then $\gamma_2/\gamma_3$ is generated by the elements $\beta_1(x^k G', x^m G') = \beta_1(xG', xG')^{km}$, and $\beta_1(xG', xG') = [x, x]\gamma_3$ is the identity. So $\gamma_2/\gamma_3$ is trivial: $\gamma_2 = \gamma_3$. If $\gamma_i = \gamma_{i+1}$ then $\gamma_{i+1} = [\gamma_i, G] = [\gamma_{i+1}, G] = \gamma_{i+2}$, so by induction all $\gamma_i$ with $i \ge 2$ are equal. $\blacksquare$

(c) If $G$ is nilpotent then $\gamma_{c+1} = 1$ for some $c$, and by (b) $G' = \gamma_2 = \gamma_{\max(c+1,\,2)} = 1$. So $G \cong G/G'$ is cyclic. The group $S_3$ has $G/G' = S_3/A_3$ of order $2$ and is not abelian; its lower central series is constant at $A_3$ from the second term on, as (b) says. $\blacksquare$

**Techniques.** [[tech.check-on-generators]]: the factor is controlled by the values of a map that is multiplicative in each variable on generators.

**Where else.** Statement (c) is proved in another way, by writing $G = \langle x \rangle G'$ and inducting on the class, among the exercises on [[grp.nilpotent.nilpotent-group]]; it is the counterpart for $G/G'$ of [[grp.cosets.quotient-by-centre-cyclic]] for $G/Z(G)$. Part (a) for a finite $p$-group says that if $G/G'$ has exponent $p$ then so has every factor of the lower central series.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.14 form=prove marking=judged level=3 check=none -->
**Exercise 14.** Let $G$ be a nilpotent group such that $G/G'$ is finite.

(a) Prove that $G$ is finite, and that every prime dividing $|G|$ divides $|G/G'|$.

(b) Show that the hypothesis that $G$ is nilpotent cannot be dropped from the first assertion of (a).

<details>
<summary>Solution</summary>

(a) Put $n = |G/G'|$. We prove by induction on the class $c$ of $G$ that $G$ is finite and $|G|$ divides a power of $n$, assuming this for all nilpotent groups of smaller class with finite quotient by the derived subgroup; the statement about primes follows.

If $c \le 1$ then $G' = 1$ and $|G| = n$.

Let $c \ge 2$ and put $\bar{G} = G/\gamma_c$. The image of $\gamma_i(G)$ in $\bar{G}$ is $\gamma_i(\bar{G})$ ([[grp.nilpotent.series-terms-characteristic]]), so $\gamma_c(\bar{G}) = 1$ and $\bar{G}$ has class at most $c - 1$. Since $c \ge 2$ we have $\gamma_c \le G'$, so $\bar{G}' = G'/\gamma_c$ and $\bar{G}/\bar{G}' \cong G/G'$ by [[grp.homs.third-isomorphism]]. By the induction hypothesis $\bar{G}$ is finite of order dividing a power of $n$. In particular its subgroup $\gamma_{c-1}/\gamma_c$ is finite.

Now consider $\beta_{c-1} \colon \gamma_{c-1}/\gamma_c \times G/G' \to \gamma_c/\gamma_{c+1} = \gamma_c$ from [[grp.nilpotent.lower-factors-from-generators]]. Its domain is a finite set, so its image is a finite set $t_1, \dots, t_m$, and the image generates $\gamma_c$. The group $\gamma_c$ is abelian, being central. Each $t_l$ satisfies $t_l^n = e$: by Lagrange's theorem $g^n \in G'$ for every $g \in G$, and then $\beta_{c-1}(\bar{a}, gG')^n = \beta_{c-1}(\bar{a}, g^n G')$ is the identity, as in Exercise 13(a). So the rule $(k_1, \dots, k_m) \mapsto t_1^{k_1} \cdots t_m^{k_m}$ is a well-defined homomorphism from $(\mathbb{Z}/n)^m$ onto $\gamma_c$, and by [[grp.homs.first-isomorphism]] and [[grp.cosets.lagrange]] the order of $\gamma_c$ divides $n^m$. Therefore $|G| = |\bar{G}| \cdot |\gamma_c|$ is finite and divides a power of $n$. $\blacksquare$

(b) Let $G$ be the infinite dihedral group: the group of maps of $\mathbb{Z}$ to itself generated by $a \colon k \mapsto k + 1$ and $s \colon k \mapsto -k$. Then $s^2 = e$, $s a s = a^{-1}$, every element is $a^m$ or $a^m s$, and $G$ is infinite. We have $[a, s] = a^{-1} s a s = a^{-2}$, so $\langle a^2 \rangle \le G'$. The subgroup $\langle a^2 \rangle$ is normal, since $s a^2 s = a^{-2}$, and it has the four cosets of $e, a, s, as$; a group of order $4$ is abelian, so $G' \le \langle a^2 \rangle$. Hence $G' = \langle a^2 \rangle$ and $G/G'$ has order $4$, while $G$ is infinite. (So $G$ is not nilpotent; indeed $\gamma_i = \langle a^{2^{i-1}} \rangle \ne 1$ for all $i \ge 2$, by the computation of the pair.) $\blacksquare$

**Techniques.** [[tech.induct-on-nilpotency-class]], with the central piece $\gamma_c$ handled by the bilinear map; [[tech.test-against-infinite-groups]] for (b).

**Where else.** The group in (b) is [[grp.zoo.infinite-dihedral]]. The same induction, with "finitely generated" in place of "finite", shows that every term $\gamma_i$ of a finitely generated nilpotent group is finitely generated. Bounding a group through a bilinear map out of finite abelian groups is also how the finiteness of $G'$ is obtained when $G/Z(G)$ is finite ([[grp.extensions.schur-centre-finite-index]]), though that proof needs more than bilinearity.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.15 form=compute marking=rule level=3 check=script -->
**Exercise 15.** Let $x, y$ be elements of a group $G$ and $n \ge 1$.

(a) Show that if $\gamma_3(G) = 1$ then $[x^n, y] = [x, y]^n$.

(b) Show by an example that this can fail when $\gamma_4(G) = 1$.

(c) When $\gamma_4(G) = 1$ there is a function $f$ of $n$ alone such that $[x^n, y] = [x, y]^n\,[x, y, x]^{f(n)}$ for all $x, y$. Find $f$, and find the corresponding formula for $[x, y^n]$.

<details>
<summary>Solution</summary>

**Answer.** (c) $f(n) = n(n-1)/2$: when $\gamma_4 = 1$,

$$[x^n, y] = [x, y]^n\,[x, y, x]^{n(n-1)/2}, \qquad [x, y^n] = [x, y]^n\,[x, y, y]^{n(n-1)/2} .$$

Write $c = [x, y]$.

(a) Here $c$ and all commutators are central. By (C2), $[x^{n+1}, y] = [x^n \cdot x, y] = [x^n, y]^x\,[x, y] = [x^n, y]\,c$, since the central element $[x^n, y]$ is not changed by conjugation. Induction on $n$ from $[x^1, y] = c$ gives $[x^n, y] = c^n$.

(b) In $D_8 = \langle r, s \rangle$, of class $3$, take $x = s$, $y = r$, $n = 2$. Then $[x^2, y] = [e, r] = e$, but $[s, r] = [r, s]^{-1} = r^2$ and $[s, r]^2 = r^4 \ne e$.

(c) Now $\gamma_4 = 1$, so $d = [c, x] = [x, y, x]$ lies in $\gamma_3$ and is central. By (C4), $c^x = c\,d$. Claim: $[x^n, y] = c^n d^{f(n)}$ with $f(1) = 0$ and $f(n+1) = f(n) + n$. For $n = 1$ this is $[x, y] = c$. If it holds for $n$ then by (C2)

$$[x^{n+1}, y] = [x^n, y]^x\,[x, y] = \bigl(c^n d^{f(n)}\bigr)^x c = (c\,d)^n\, d^{f(n)}\, c = c^{n+1} d^{\,n + f(n)},$$

using that $d$ is central, so that $(cd)^n = c^n d^n$ and the powers of $d$ can be collected. The recurrence gives $f(n) = 0 + 1 + \dots + (n-1) = n(n-1)/2$.

For the second variable put $d' = [c, y] = [x, y, y]$, central, so $c^y = c\,d'$. By (C3), $[x, y^{n+1}] = [x, y^n \cdot y] = [x, y]\,[x, y^n]^y = c\,\bigl(c^n d'^{\,f(n)}\bigr)^y = c\,(c\,d')^n d'^{\,f(n)} = c^{n+1} d'^{\,n + f(n)}$, the same recurrence.

*Check on (b).* With $x = s$, $y = r$: $c = r^2$, $d = [r^2, s] = r^{-4} = r^4$, and $c^2 d^{1} = r^4 \cdot r^4 = e = [s^2, r]$.

**Techniques.** [[tech.expand-a-commutator-of-products]], with an induction on $n$.

**Where else.** Part (a) is the first formula of [[tech.compute-with-central-commutators]], used for the groups of order $p^3$ ([[grp.pgroups.order-p-cubed]]). The exponent $n(n-1)/2$ is the same binomial coefficient that appears in $(xy)^n = x^n y^n [y, x]^{n(n-1)/2}$ for a group of class $2$, and for the same reason: each of the $n$ copies of $x$ has to be moved past the copies before it.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.16 form=explore marking=judged level=3 check=script -->
**Exercise 16.** This exercise looks at the operation $(H, K) \mapsto [H, K]$ on the subgroups of a group.

(a) List the six subgroups of $S_3$ and find $[H, K]$ for every pair of them. State the result as a rule.

(b) For how many of the $216$ ordered triples $(H, K, L)$ of subgroups of $S_3$ is $[[H, K], L] \ne [H, [K, L]]$? Give one such triple in which all three subgroups are normal.

(c) Associativity fails even for normal subgroups. Find a statement relating $[H, K, L]$, $[K, L, H]$ and $[L, H, K]$ that holds for all normal subgroups of any group, and prove it. Test it on the normal subgroups of $S_4$.

(d) Does your statement in (c) hold for subgroups that are not normal?

<details>
<summary>Solution</summary>

One line of development follows.

(a) The subgroups are $1$, the three subgroups $T_1 = \langle (1\,2) \rangle$, $T_2 = \langle (1\,3) \rangle$, $T_3 = \langle (2\,3) \rangle$ of order $2$, $A_3$ and $S_3$. Every $[H, K]$ lies in $S_3' = A_3$, which has prime order, so $[H, K]$ is $1$ or $A_3$, and it is $1$ exactly when every element of $H$ commutes with every element of $K$ (part 4 of [[grp.nilpotent.commutator-subgroup-basics]]). The centraliser of a transposition is the subgroup it generates, and the centraliser of a $3$-cycle is $A_3$. So the rule is:

$$[H, K] = 1 \ \text{ if } H = 1, \text{ or } K = 1, \text{ or } H = K = T_m, \text{ or } H = K = A_3; \qquad [H, K] = A_3 \ \text{ otherwise.}$$

That is $15$ ordered pairs with $[H, K] = 1$ and $21$ with $[H, K] = A_3$.

(b) Call a subgroup *large* if it does not centralise $A_3$: the large subgroups are $T_1, T_2, T_3, S_3$. By (a), $[[H, K], L] = A_3$ exactly when $[H, K] = A_3$ and $L$ is large, which happens for $21 \times 4 = 84$ triples; and $[H, [K, L]] = A_3$ exactly when $[K, L] = A_3$ and $H$ is large, again $84$ triples. Both hold when $H$ and $L$ are large and neither commutes elementwise with $K$. Count these by $K$: none for $K = 1$; for $K = T_m$ the large subgroups not commuting with $K$ are the other two $T$'s and $S_3$, giving $3 \times 3 = 9$ pairs $(H, L)$, and there are three such $K$; for $K = A_3$ and for $K = S_3$ all four large subgroups qualify, giving $16$ each. That is $27 + 16 + 16 = 59$ triples. So the two sides differ for $84 + 84 - 2 \times 59 = 50$ triples. One with all three normal: $(S_3, S_3, A_3)$, where $[[S_3, S_3], A_3] = [A_3, A_3] = 1$ and $[S_3, [S_3, A_3]] = [S_3, A_3] = A_3$.

(c) *Statement.* For normal subgroups $H, K, L$ of a group $G$,

$$[H, K, L] \le [K, L, H]\,[L, H, K] .$$

Each of the three triple commutators lies in the product of the other two, since the statement may be applied to $(K, L, H)$ and to $(L, H, K)$ as well. This is the form of [[grp.nilpotent.three-subgroups-lemma]] for normal subgroups, proved at the end of its Proof A: the right side is a normal subgroup $N$ containing $[K, L, H]$ and $[L, H, K]$, and the lemma for the triple $(K, L, H)$ gives $[H, K, L] \le N$.

*Test.* The normal subgroups of $S_4$ are $1, V_4, A_4, S_4$, with $[S_4, S_4] = [S_4, A_4] = A_4$, $[S_4, V_4] = [A_4, A_4] = [A_4, V_4] = V_4$ and $[V_4, V_4] = 1$. For $(H, K, L) = (S_4, S_4, A_4)$: $[H, K, L] = [A_4, A_4] = V_4$, $[K, L, H] = [A_4, S_4] = A_4$, $[L, H, K] = [A_4, S_4] = A_4$. So $V_4 \le A_4$, an inclusion that is strict; the two bracketings $[[H, K], L] = V_4$ and $[H, [K, L]] = A_4$ differ here too. The check script confirms the inclusion for all $64$ triples.

(d) No. In $S_4$ take $H = \langle (2\,3) \rangle$, $K = \langle (1\,2) \rangle$, $L = \langle (1\,4)(2\,3) \rangle$, the subgroups of [[grp.nilpotent.false-three-subgroups-without-normality]] in another order. Then $[H, K, L] = V_4$, while $[K, L, H] = \langle (1\,4)(2\,3) \rangle$ and $[L, H, K] = 1$, so the product of the other two is a subgroup of order $2$ and does not contain $V_4$.

*What else a reader might find.* That $[H, K] = [K, H]$, so the operation is commutative though not associative. That for normal subgroups it is monotone and distributes over products ([[grp.nilpotent.commutator-of-normal-products]]). That the terms of the lower central series are what one gets by bracketing $G$ with itself repeatedly from the left, and that other bracketings give smaller subgroups, as $[[G, G], [G, G]] = G'' \le \gamma_4$.

**Techniques.** [[tech.tabulate-and-guess]] in (a) and (b); [[tech.search-the-small-groups-first]] in (b) and (d); [[tech.rotate-with-three-subgroups-lemma]] in (c).

**Where else.** The inclusion in (c) stands to the operation $[H, K]$ on normal subgroups as the Jacobi identity stands to a Lie bracket; for elements the corresponding statement is [[grp.nilpotent.hall-witt]]. The lattice of normal subgroups with this operation is where the proofs of [[grp.nilpotent.commutators-of-series-terms]] and [[grp.nilpotent.lower-against-upper]] take place.

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.17 form=example-hunt marking=rule level=2 check=script -->
**Exercise 17.** (a) For each $c \ge 1$ give a finite nilpotent group of class $c$ whose derived length is exactly $\lfloor \log_2 c \rfloor + 1$.

(b) For each $c \ge 2$ give a finite nilpotent group of class $c$ whose derived length is $2$.

<details>
<summary>Solution</summary>

**Answer.** (a) The group $U_n$ of $n \times n$ upper unitriangular matrices over $\mathbb{F}_2$ (or any field), with $n = c + 1$. (b) The dihedral group $D_{2^c}$ of order $2^{c+1}$.

(a) By [[grp.nilpotent.unitriangular-nilpotent]], $U_n$ has class $n - 1 = c$. By [[grp.nilpotent.derived-length-bound]] its derived length is at most $\lfloor \log_2 c \rfloor + 1$. For the other direction we show by induction on $k$ that $U_n^{(k)}$ contains $1 + e_{i,\,i+2^k}$ for every $i$ with $i + 2^k \le n$. For $k = 0$ these are the matrices $1 + e_{i,\,i+1}$, which lie in $U_n$. If the claim holds for $k$ and $i + 2^{k+1} \le n$, then $1 + e_{i,\,i+2^k}$ and $1 + e_{i+2^k,\,i+2^{k+1}}$ lie in $U_n^{(k)}$, and their commutator, which lies in $U_n^{(k+1)}$, is $1 + e_{i,\,i+2^{k+1}}$ by the formula $[1 + e_{ij}, 1 + e_{jl}] = 1 + e_{il}$ for $i < j < l$. So $U_n^{(k)} \ne 1$ whenever $1 + 2^k \le n$, that is whenever $2^k \le c$, that is whenever $k \le \lfloor \log_2 c \rfloor$. So the derived length is at least $\lfloor \log_2 c \rfloor + 1$. For $c = 4$ this is the group of the pair.

(b) By Exercise 12(a), $D_{2^c}$ has class $c$. Its derived subgroup $\langle r^2 \rangle$ is cyclic, hence abelian, and it is not trivial because $c \ge 2$. So the derived length is $2$.

For $c \le 3$ the two answers agree in derived length, as they must: the bound is $2$ and a non-abelian group has derived length at least $2$. They first differ at $c = 4$, where $U_5$ has order $2^{10}$ and derived length $3$ and $D_{16}$ has order $32$ and derived length $2$.

**Techniques.** [[tech.filter-by-superdiagonals]] in (a).

**Where else.** In $U_n$ one has $[\gamma_i, \gamma_j] = \gamma_{i+j}$ for all $i, j$, the opposite extreme from [[grp.nilpotent.false-series-commutator-equality]]: each matrix $1 + t e_{ab}$ with $b - a \ge i + j$ is the commutator of $1 + t e_{a,\,a+i}$ and $1 + e_{a+i,\,b}$, and such matrices generate $\gamma_{i+j}$ (a fact about unitriangular matrices that this lesson does not prove). The family in (b) is the family of [[grp.nilpotent.false-class-equals-derived-length]] and of [[grp.nilpotent.false-derived-length-equals-log-class]].

</details>

<!-- unit: kind=exercise id=x.grp.nilpotent.commutator-calculus.18 form=prove marking=judged level=4 check=none -->
**Exercise 18.** Let $G$ be a group with a chain of normal subgroups

$$G = G_0 \ge G_1 \ge \dots \ge G_n = 1 \qquad (n \ge 1),$$

and let $A$ be a group of automorphisms of $G$ such that $g^{-1}\alpha(g) \in G_{i+1}$ for all $\alpha \in A$, all $i$ with $0 \le i < n$ and all $g \in G_i$. Prove that $A$ is nilpotent of class at most $n - 1$.

<details>
<summary>Solution</summary>

*Setting up.* For $g \in G_i$ and $\alpha \in A$ we have $\alpha(g) = g \cdot g^{-1}\alpha(g) \in G_i G_{i+1} = G_i$; applying this to $\alpha^{-1}$ as well, $\alpha(G_i) = G_i$. As in Exercise 9, let $\Gamma = G \rtimes A$ ([[grp.products.semidirect-product]]), in which $\alpha g \alpha^{-1} = \alpha(g)$ and $[g, \alpha] = g^{-1}\alpha^{-1}(g)$. Each $G_i$ is normal in $\Gamma$: it is normal in $G$ by hypothesis, it is normalised by $A$ because $\alpha G_i \alpha^{-1} = \alpha(G_i) = G_i$, and $\Gamma = GA$. The hypothesis, applied to $\alpha^{-1}$, says that $[g, \alpha] \in G_{i+1}$ for $g \in G_i$; so

$$[G_i, A] \le G_{i+1} \qquad (0 \le i < n).$$

Put $G_m = 1$ for $m > n$; then the inclusion holds for every $i \ge 0$. The terms $\gamma_j(A)$ of the lower central series of $A$ are subgroups of $\Gamma$.

*Claim.* $[G_i, \gamma_j(A)] \le G_{i+j}$ for all $i \ge 0$ and $j \ge 1$.

Induct on $j$, for all $i$ at once. For $j = 1$ the claim is the inclusion above. Assume it for $j$ and fix $i$. Apply [[grp.nilpotent.three-subgroups-lemma]] in $\Gamma$, with the normal subgroup $G_{i+j+1}$, to the subgroups $A$, $G_i$, $\gamma_j(A)$ in this order. Its two hypotheses hold:

$$[A, G_i, \gamma_j(A)] = [[G_i, A], \gamma_j(A)] \le [G_{i+1}, \gamma_j(A)] \le G_{i+j+1}$$

by the induction hypothesis for the index $i + 1$, and

$$[G_i, \gamma_j(A), A] \le [G_{i+j}, A] \le G_{i+j+1}$$

by the induction hypothesis for $i$ and the case $j = 1$. The conclusion of the lemma is $[\gamma_j(A), A, G_i] \le G_{i+j+1}$, and $[\gamma_j(A), A] = \gamma_{j+1}(A)$. By part 1 of [[grp.nilpotent.commutator-subgroup-basics]] this is the claim for $j + 1$.

*Conclusion.* With $i = 0$ and $j = n$: $[G, \gamma_n(A)] \le G_n = 1$. So every $\delta \in \gamma_n(A)$ commutes in $\Gamma$ with every $g \in G$, that is $\delta(g) = \delta g \delta^{-1} = g$ for all $g$, and $\delta$ is the identity automorphism. Hence $\gamma_n(A) = 1$, and $A$ is nilpotent of class at most $n - 1$ ([[grp.nilpotent.nilpotent-group]]). $\blacksquare$

**Techniques.** [[tech.translate-into-commutator-language]], [[tech.rotate-with-three-subgroups-lemma]], [[tech.induct-along-a-series]]. Placing $G$ and $A$ in one group is the move described under "Techniques in this lesson".

**Where else.** The induction is Proof A of [[grp.nilpotent.commutators-of-series-terms]] with the chain $G_i$ and the series $\gamma_j(A)$ in place of two copies of the lower central series. The case $n = 2$ is Exercise 9(a). For a field $F$, let $G$ be the group of column vectors $F^n$ under addition and $G_i$ the subgroup of vectors whose last $i$ coordinates vanish; an upper unitriangular matrix $u$ satisfies $uv - v \in G_{i+1}$ for $v \in G_i$, so the group of such matrices has class at most $n - 1$, in agreement with [[grp.nilpotent.unitriangular-nilpotent]].

</details>

## Techniques in this lesson

**[[tech.rotate-with-three-subgroups-lemma]]: to bound $[[A, B], C]$, bound the other two bracketings.** To show that $[[A, B], C]$ lies in a normal subgroup $N$, show that $[[B, C], A]$ and $[[C, A], B]$ do. Used here in Proof A of [[grp.nilpotent.commutators-of-series-terms]] and in the proof of [[grp.nilpotent.lower-against-upper]] (one rotation per step of an induction), and in Exercises 8, 9, 16(c) and 18. The move pays when one of the three subgroups is itself a commutator, so that one bracketing can be rewritten: $\gamma_{j+1} = [\gamma_j, G]$, or $K' = [K, K]$. Where else: in the comparison of the two central series ([[grp.nilpotent.central-series]]); with $[Z_2, G, G] = 1$ it gives $[G', Z_2] = 1$ and so another proof of [[grp.nilpotent.grun-lemma]].

**[[tech.expand-a-commutator-of-products]]: rules (C2) and (C3).** A commutator of a product is a product of conjugates of commutators of the factors. Used here in Proof A of [[grp.nilpotent.commutator-of-normal-products]], in the proof of [[grp.nilpotent.lower-factors-from-generators]] (where the conjugations vanish modulo the next term), and in Exercises 10, 12 and 15. Where else: generators for a derived subgroup ([[grp.solvable.derived-subgroup]]); the finiteness of $G'$ when the centre has finite index ([[grp.extensions.schur-centre-finite-index]]).

**[[tech.work-in-a-quotient]]: make the subgroup you are working modulo disappear.** Used here in Proof A of [[grp.nilpotent.three-subgroups-lemma]] (to reduce to $N = 1$), in Proof B of [[grp.nilpotent.commutator-of-normal-products]], and, written as cosets of the next term, throughout the proofs of [[grp.nilpotent.lower-factors-from-generators]] and Proof B of [[grp.nilpotent.commutators-of-series-terms]]. It is the step that needs normality, which is what [[grp.nilpotent.false-three-subgroups-without-normality]] shows. Where else: [[grp.homs.correspondence]]; [[grp.nilpotent.central-quotient-criterion]].

**[[tech.check-on-generators]]: prove it on a generating set, inside a subgroup.** The elements with the wanted property form a subgroup (a centraliser, a normaliser, a kernel, the elements of exponent dividing $n$ in an abelian group), so it is enough that the generators have it. Used here at the end of both proofs of the three subgroups lemma, in the lemma on commutator subgroups, in Proof B of [[grp.nilpotent.commutators-of-series-terms]], and in Exercises 5, 7, 12 and 13. It is what replaces the false belief that every element of $[H, K]$ is a commutator. Where else: [[grp.cosets.normal-closure]]; [[grp.linear.centre-of-gl]].

**[[tech.commutator-map-is-a-homomorphism]]: fix one entry of the commutator and study the map in the other.** When the values are central, or central modulo a term of a series, $a \mapsto [a, b]$ is a homomorphism. Used here in Proof B of [[grp.nilpotent.commutators-of-series-terms]], in the second proof of [[grp.nilpotent.lower-against-upper]] and in Exercise 4(b); the map $\beta_i$ of [[grp.nilpotent.lower-factors-from-generators]] is the same idea in both variables at once. Where else: [[grp.nilpotent.grun-lemma]].

**[[tech.evaluate-a-product-two-ways]].** Used once, in Proof B of the three subgroups lemma, where the conjugate of $k$ by $hl$ is computed with one hypothesis and its conjugate by $lh$ with the other.

**[[tech.translate-into-commutator-language]]: say it with commutators.** "Fixes every element of $N$" becomes $[N, A] = 1$; "induces the identity on $G/N$" becomes $[G, A] \le N$; "normalises" becomes $[H, K] \le K$. Used here in Exercises 9 and 18, after the group and its automorphisms have been put inside one group. Where else: [[grp.solvable.derived-subgroup]]; [[grp.nilpotent.class-via-inner-automorphisms]].

**A move not in the registry: put a group and its automorphisms in one group.** Form the semidirect product of $G$ by a group $A$ of its automorphisms. Then the effect $g^{-1}\alpha(g)$ of an automorphism is a commutator $[g, \alpha^{-1}]$, and everything in this lesson applies to $G$ and $A$ together. Used here in Exercises 9 and 18. Where else: [[grp.products.holomorph]].

**[[tech.induct-on-nilpotency-class]].** Used in Exercise 14: the quotient by the last non-trivial term $\gamma_c$ has smaller class and the same quotient by the derived subgroup, and the central piece $\gamma_c$ is handled by the map $\beta_{c-1}$. Where else: [[grp.nilpotent.normal-meets-centre]]; [[grp.nilpotent.closure-properties]].

**[[tech.induct-along-a-series]].** Used in Exercise 18, along the chain $G_i$ and the lower central series of $A$ at once. The inductions in the proofs of the theorems on $\gamma_i$ and $Z_j$ are of the same kind. Where else: [[grp.solvable.solvable-group]]; [[grp.nilpotent.normaliser-condition]].

**[[tech.filter-by-superdiagonals]].** Used in the pair, in the two examples with unitriangular matrices and in Exercise 17(a): the depth of a matrix adds under multiplication, which gives the commutators of the terms of the series at sight. Where else: [[grp.nilpotent.unitriangular-nilpotent]]; [[grp.sylow.sylow-of-gl]].

**[[tech.search-the-small-groups-first]], [[tech.tabulate-and-guess]], [[tech.test-against-infinite-groups]].** Every witness in this lesson lives in $S_3$, $S_4$, a dihedral $2$-group or the infinite dihedral group: Exercises 4 and 16, Exercise 14(b), and all seven false statements. The table of $[H, K]$ for $S_3$ in Exercise 16 is what suggests the rule there. Where else: [[grp.zoo.counterexamples]].

**[[tech.narrow-the-sylow-count]], [[tech.count-elements-until-no-room]].** Used only in Exercise 11, to show that a group of order less than $24$ that is not a $p$-group has an abelian normal subgroup with abelian quotient. Where else: [[grp.sylow.order-p2q]]; [[grp.sylow.order-pq]].

Exercises 1, 2, 3 and 6 use no technique from the registry; each says so in its solution, with what it does instead.

## Connections

- **What the results use.** The Hall–Witt identity uses nothing but the definitions. The three subgroups lemma uses the identity (Proof A) or rule (C4) alone (Proof B), and in either case the passage to the quotient by $N$ and the fact that a centraliser is a subgroup. The theorems on the terms of the series use the lemma, or, by the second proofs, only the rules (C2) to (C5); they also use the definitions of the two central series ([[grp.nilpotent.lower-central-series]], [[grp.nilpotent.upper-central-series]]). The bound on the derived length uses $[\gamma_i, \gamma_j] \le \gamma_{i+j}$ with $i = j$. The theorem on the factors uses it with $j = 2$, to see that the map $\beta_i$ depends on the second variable only modulo $G'$.
- **What they generalise.** $G^{(k)} \le \gamma_{2^k}$ sharpens the inclusion $G^{(k)} \le \gamma_{k+1}$ by which a nilpotent group is seen to be solvable ([[grp.nilpotent.nilpotent-implies-solvable]]). The inclusion $[\gamma_i, Z_j] \le Z_{j-i}$ contains, for $j = i$, the fact $[\gamma_i, Z_i] = 1$ used when the two central series are compared ([[grp.nilpotent.central-series]]), and for $i = 1$ the definition of the upper central series.
- **What is the same idea.** In a group of unitriangular matrices, $[\gamma_i, \gamma_j] \le \gamma_{i+j}$ is the statement that depths add under multiplication ([[grp.nilpotent.unitriangular-nilpotent]]). The Hall–Witt identity is to the commutator what the Jacobi identity is to a Lie bracket; modulo the next term of the lower central series it becomes the Jacobi identity ([[grp.nilpotent.eg-jacobi-in-class-three]]). No unit of the library records Lie rings, so this connection is made in words only.
- **What uses them.** The comparison of class and derived length ([[grp.nilpotent.false-class-equals-derived-length]]). The description of the factors by generators is the starting point for finitely generated nilpotent groups: all their factors $\gamma_i/\gamma_{i+1}$ are finitely generated abelian groups ([[grp.abelian.finitely-generated-structure]]). Exercise 18, on automorphisms stabilising a chain of normal subgroups, is one of the standard uses of the three subgroups lemma; another, not treated here, is the theorem that $G$ is nilpotent when a normal subgroup $N$ and the quotient $G/N'$ are nilpotent, which bears on [[grp.nilpotent.fitting-subgroup]].
- **What they are easily confused with.** The commutator of subgroups is not associative; the set of commutators is not a subgroup; the inclusion $[\gamma_i, \gamma_j] \le \gamma_{i+j}$ is not an equality; the bound on the derived length is not a formula; the Jacobi identity without conjugations is false in $S_4$; the three subgroups lemma needs $N$ normal. Each of these is a false statement above with a witness.
- **Looked for and not found.** A proof of the Hall–Witt identity that is not a cancellation of words; second proofs, by a different idea, of the bound on the derived length and of the theorem on the factors.

## Check record

**Attack.** None yet. No second agent has read this lesson, no unit is marked `attacked`, and the front matter records no objections. Every proof and every solution here is as its writer left it.

**Script.** `checks/commutator_calculus.py` builds every group concretely, as permutations (the symmetric and dihedral groups, $Q_8$ in its regular representation, and unitriangular matrices over $\mathbb{F}_2$ and $\mathbb{F}_3$ acting on column vectors) or as integer matrices, with the lesson's conventions for commutators, conjugates and products of permutations. It asserts:

- for the pair: the lower central series of $D_8$ (orders $16, 4, 2, 1$, the generators of the terms, the formula $[r^k, s] = r^{-2k}$ in the cases used) and of the unitriangular group of degree $5$ over $\mathbb{F}_2$ (orders $2^{10}, 2^6, 2^3, 2, 1$, each term equal to the set of matrices of the stated depth), the commutator $[1 + e_{13}, 1 + e_{35}] = 1 + e_{15}$, and every entry of the table of $[\gamma_i, \gamma_j]$;
- for the examples: every permutation named in the example in $S_4$, including the three words and the unconjugated product; the three triple commutators in $D_8$; the derived series of the unitriangular group of degree $5$ over $\mathbb{F}_2$ and the commutator with a scalar over $\mathbb{F}_3$;
- for each of the seven false statements: that the witness satisfies the hypotheses and fails the conclusion, with every subgroup and element named in the text; that no triple of subgroups with a fourth subgroup $N$ is a witness against the three subgroups lemma in $S_3$, $D_4$, $Q_8$, $D_5$, $D_6$, $A_4$; the lower central series and derived series of $D_{16}$ (cross-checked against sympy);
- the answers and witnesses of Exercises 1, 4, 6, 7, 9(c), 15, 16 and 17: for Exercise 15 the two formulas for all pairs of elements of $D_8$ and of the unitriangular group of degree $4$ over $\mathbb{F}_2$ with $n \le 6$, and for $300$ random pairs over $\mathbb{F}_3$; for Exercise 16 the table for $S_3$, the counts $15$, $84$, $59$ and $50$, and the inclusion for all $64$ triples of normal subgroups of $S_4$; for Exercise 17 the class and derived length of the unitriangular groups of degree $2$ to $5$ over $\mathbb{F}_2$ and of the dihedral groups of order $8$ to $64$, and the commutators of elementary matrices used in the proof, in degree $8$.

It also asserts instances only, which do not earn the mark `script` for the units concerned: rules (C1) to (C3), the Hall–Witt identity with its three words, and the identity of Exercise 3, for every triple of elements of $S_4$; the three subgroups lemma, the lemma on commutator subgroups and the theorem on products for all subgroups of $S_4$ (with $N$ and the three subgroups of the theorem on products running over the normal ones); the inclusions $[\gamma_i, \gamma_j] \le \gamma_{i+j}$, $[\gamma_i, Z_j] \le Z_{j-i}$ and $G^{(k)} \le \gamma_{2^k}$ in $D_8$, $D_{16}$, $C_2 \times D_4$, $S_3$, $S_4$ and the unitriangular group of degree $4$ over $\mathbb{F}_2$; the equation of Exercise 10 for every triple in $S_3$, $A_4$, $D_5$, $D_6$; parts (a) and (b) of Exercise 9 for $D_4$ with its centre; for the example over $\mathbb{Z}$, the commutators of the integer matrices and the lower central series of the reductions modulo $2$ and $3$; and, for Exercise 12, the lower central series and the commutators $[r, s, \dots, s]$ of the dihedral groups of order $16$, $32$ and $64$, and the commutators and normal form of the integer matrices of degree $3$. Exercise 12 is marked `none`, because its part (b) is about an infinite group and its part (a) about every $k$.

**Not checked by the script.** The proofs; the claims about infinite groups (the example over $\mathbb{Z}$, Exercise 12(b) beyond the matrix identities, Exercise 14(b)); Exercise 11, which is an argument over all groups of order less than $24$ and was not confirmed by enumerating those groups; and the remarks, in "Where else" lines and in Connections, that state known results without proof and say so.
