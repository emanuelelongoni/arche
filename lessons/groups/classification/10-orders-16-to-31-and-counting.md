---
id: lesson.grp.classification.orders-16-to-31-and-counting
title: Orders 16 to 31, order 27, and how many groups there are of each order
cluster: grp.classification
state: draft
assumes:
  - id: grp.classification.order-statistics
    reason: The number gnu(n) of groups of order n is defined there and used throughout; the order statistics are used in the opening pair and in Exercises 2, 5 and 12.
  - id: grp.classification.order-up-to-15
    reason: The census below 16 (28 groups, and the values gnu(1) to gnu(15)) is taken from it in the theorem on orders 16 to 31, in the false statement on orders with one group, and in Exercises 6 and 9.
  - id: grp.classification.eg-census-of-small-groups
    reason: The example on powers of 2 points to its figures for order 1024 and for all orders up to 2000 instead of repeating them.
  - id: grp.pgroups.centre-nontrivial
    reason: Both proofs of the theorem on order 27 start from a non-trivial centre.
  - id: grp.pgroups.order-p-squared
    reason: The proofs of the theorem on order 27 use that G/Z(G), of order 9, is abelian; the false statement on exponent 3 uses that groups of order 9 are abelian.
  - id: grp.pgroups.order-p-cubed
    reason: The theorem on order 27 is its case p = 3, proved here in full; the false statement on groups of order p^3 compares with its case p = 2.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: The proofs of the theorem on order 27 use it to show that the centre of a non-abelian group of order 27 has order 3; Exercise 10 uses it at order 255.
  - id: grp.classification.eg-order-9
    reason: The proofs of the theorem on order 27 identify G/Z(G) as C_3 x C_3 through it.
  - id: grp.classification.twist-congruence
    reason: Both proofs of the theorem on order 27 use part 3 for a twist to exist; Proof A uses part 2 for t^3 = 1 mod 9, and Proof B and Exercise 12 use part 1 to compute b^k a b^-k and to solve the congruence for a twist.
  - id: grp.classification.twist-determines-the-group
    reason: Both proofs of the theorem on order 27 identify the group of exponent 9 by its twist.
  - id: grp.classification.twist-up-to-generator-change
    reason: Proof A of the theorem on order 27 replaces b by b^2 to turn the twist 7 into 4; Proof B does the same with part 1 of the twist congruence.
  - id: grp.free.metacyclic-by-generators
    reason: The group C_9 x| C_3 of the theorem on order 27, the groups of Exercise 12 and the models of the examples on orders 16 and 24 exist by it.
  - id: grp.zoo.heisenberg-p
    reason: The Heisenberg group over F_3 is one of the five groups of order 27.
  - id: grp.abelian.finite-structure
    reason: The abelian groups of orders 16, 24 and 27 in the theorem, the table and the examples, and Exercise 1.
  - id: grp.products.cancellation
    reason: Proof A of the theorem that gnu(n) is at most gnu(nm) is cancellation of C_m.
  - id: grp.products.direct-product
    reason: The map G -> G x C_m, the direct products in the lists of orders 16 and 24, and the constructions of Exercises 4 and 13.
  - id: grp.products.semidirect-product
    reason: The models of the examples on orders 16 and 24, and the constructions of Exercises 4 and 13.
  - id: grp.products.crt
    reason: The arithmetic that n coprime to phi(n) forces a direct product of cyclic groups of coprime orders to be cyclic, in Proof A of the theorem on cyclic orders.
  - id: grp.homs.aut-of-cyclic
    reason: The proofs of the theorem on cyclic orders use that the automorphism group of C_m has order phi(m); so does Exercise 10.
  - id: grp.homs.n-over-c
    reason: Proof B of the theorem on cyclic orders, and Exercise 10, embed N_G(P)/C_G(P) in Aut(P).
  - id: grp.homs.correspondence
    reason: The proofs of the theorem on order 27 show that a subgroup of index 3 containing the centre is normal; the proof of the theorem on orders 16 to 31 passes to a simple quotient.
  - id: grp.foundations.commuting-coprime-orders
    reason: Proof A of the theorem on cyclic orders multiplies commuting generators of coprime orders; so do Exercises 10 and 13.
  - id: grp.foundations.exponent-two-abelian
    reason: The false statement on exponent 3 starts from it.
  - id: grp.actions.cauchy
    reason: Exercises 10 and 13 and the false statement on exponent 3 take elements of prime order.
  - id: grp.actions.orbit-stabiliser
    reason: Proof A of the theorem on cyclic orders counts the conjugates of a self-normalising subgroup as an index.
  - id: grp.cosets.lagrange
    reason: Every proof here bounds orders of subgroups and elements by it; groups of prime order are cyclic by it in the table.
  - id: grp.cosets.product-formula
    reason: The proofs of the theorem on order 27 and Proof A of the theorem on cyclic orders compute |HK|.
  - id: grp.sylow.counting
    reason: The opening pair, Exercises 10 and 14 count Sylow subgroups.
  - id: grp.sylow.order-pq
    reason: The rows 21, 22 and 26 of the table, the opening pair, and Exercises 7 and 14.
  - id: grp.sylow.no-simple-below-60
    reason: The proof of the theorem on orders 16 to 31 uses it to show that every group of order between 2 and 52 has a normal subgroup of prime index, which is what makes the search of the script exhaustive.
  - id: grp.sylow.sylow-of-gl
    reason: Exercise 8 identifies a Sylow 3-subgroup of GL_3(F_3) as the upper unitriangular matrices.
  - id: grp.linear.order-of-gl
    reason: Exercise 8 computes the order of GL_3(F_3).
  - id: grp.classification.order-2p
    reason: The rows 22 and 26 of the table, Exercises 9 and 14.
  - id: grp.classification.order-18
    reason: The row 18 of the table and the opening pair's prediction for order 18.
  - id: grp.classification.order-4p
    reason: The rows 20 and 28 of the table and Exercise 14 at orders 44 and 52.
  - id: grp.classification.order-p-squared-q-scheme
    reason: Exercise 14 at order 50.
  - id: grp.classification.order-30
    reason: The row 30 of the table and Exercise 9.
  - id: grp.classification.twice-odd-with-cyclic-half
    reason: Exercise 9 explains the count at order 2n through it.
  - id: grp.classification.eg-order-21
    reason: The row 21 of the table and Exercise 7.
  - id: grp.classification.eg-orders-22-25-26
    reason: The row 25 of the table.
  - id: grp.classification.dih-cp-cp
    reason: The group Dih(C_3 x C_3) in the row 18 of the table.
  - id: grp.classification.f4p
    reason: The group F_20 in the row 20 of the table.
  - id: grp.classification.eg-s3-times-c2-is-d6
    reason: The example on order 24 rewrites C_2 x D_6 as C_2 x C_2 x S_3.
  - id: grp.zoo.dn
    reason: The dihedral groups in the table, the examples and Exercises 11 and 12.
  - id: grp.zoo.dicn
    reason: The dicyclic groups Dic_4 = Q_16, Dic_5, Dic_6, Dic_7 and Q_32 in the examples and Exercise 12.
  - id: grp.zoo.q8
    reason: Q_8 as a factor at orders 16 and 24, and in the false statement on order p^3.
  - id: grp.zoo.d4
    reason: D_4 as a factor at orders 16 and 24, and in the false statement on order p^3.
  - id: grp.zoo.a4
    reason: C_2 x A_4 at order 24 and in Exercise 2.
  - id: grp.zoo.s4
    reason: S_4 at order 24 and in Exercise 2.
  - id: grp.zoo.sl2-f3
    reason: SL_2(F_3) at order 24 and in Exercise 2.
  - id: grp.zoo.dic3
    reason: C_2 x Dic_3 at order 24.
  - id: grp.zoo.elementary-abelian
    reason: C_2^4 and C_3^3 in the table.
  - id: grp.extensions.burnside-normal-complement
    reason: Proof B of the theorem on cyclic orders quotes it. That proof is not on the default route; this cluster does not depend on the cluster on extensions, and no other unit uses it.
techniques:
  - tech.tabulate-and-guess
  - tech.separate-existence-completeness-distinctness
  - tech.distinguish-by-an-invariant
  - tech.take-a-minimal-counterexample
  - tech.build-a-semidirect-product
  - tech.compute-with-central-commutators
  - tech.induct-through-the-centre
  - tech.ask-for-the-converse
  - tech.eliminate-from-a-complete-list
  - tech.rule-out-cyclic-central-quotient
  - tech.split-cases-by-largest-element-order
  - tech.take-an-outside-element-and-find-its-relations
  - tech.act-on-normal-subgroup-by-automorphisms
  - tech.squeeze-by-coprime-divisibility
  - tech.map-into-a-product-by-components
  - tech.list-the-possible-kernels
  - tech.narrow-the-sylow-count
  - tech.argue-one-prime-at-a-time
  - tech.expand-one-plus-nilpotent-binomially
  - tech.search-the-small-groups-first
  - tech.classify-actions-up-to-equivalence
connections:
  - from: grp.classification.order-27
    rel: specialises
    to: grp.pgroups.order-p-cubed
    reason: The five groups of order 27 are the case p = 3 of the classification of the groups of order p^3, and the proof here is that proof with p = 3 written out.
  - from: grp.classification.order-27
    rel: contrasts-with
    to: grp.classification.order-8
    reason: At p = 2 one non-abelian group of order p^3 (Q_8) has no complement to its cyclic subgroup of index p; at p = 3 both non-abelian groups have a complemented normal subgroup of index 3, elementary abelian in H_3 and cyclic in the twist model. The cube map is a homomorphism there, unlike the square map in Q_8.
  - from: grp.classification.cyclic-orders
    rel: generalises
    to: grp.classification.eg-order-15
    reason: Order 15 is n = 3 x 5 with 3 not dividing 5 - 1, so gcd(15, phi(15)) = gcd(15, 8) = 1 and the theorem gives the one group of order 15 at once.
  - from: grp.classification.cyclic-orders
    rel: contrasts-with
    to: grp.classification.false-squarefree-cyclic
    reason: A squarefree order is not enough for every group to be cyclic; the theorem names the extra condition, that no prime factor divides another prime factor minus 1.
  - from: grp.classification.gnu-doubling
    rel: uses
    to: grp.products.cancellation
    reason: Injectivity of G -> G x C_m on isomorphism classes is cancellation of the factor C_m; Proof B proves the cancellation it needs by counting homomorphisms.
  - from: grp.classification.cyclic-orders.proof-normal-complement
    rel: uses
    to: grp.extensions.burnside-normal-complement
    reason: Proof B splits off a Sylow subgroup of prime order, which is central in its normaliser by the coprimality condition, with Burnside's theorem.
  - from: grp.classification.eg-table-16-to-31
    rel: uses
    to: grp.sylow.no-simple-below-60
    reason: The counts at orders 16 and 24 come from a search over groups with a normal subgroup of prime index, and the search misses nothing because no group of order below 60 has a non-abelian simple quotient.
checks:
  scripts: [checks/orders_16_to_31.py]
  attack: {date: 2026-12-10, objections: 10, open: 0, note: "first mathematical attack and independent recheck in SageMath"}
---

# Orders 16 to 31, order 27, and how many groups there are of each order

Lesson 7 of this cluster ([[lesson.grp.classification.list-up-to-15]]) listed the $28$ groups of order at most $15$. This lesson goes on to order $31$, proves the classification of order $27$ here, and then turns from listing to counting: for which $n$ is there only one group of order $n$, why the number never drops when $n$ is multiplied, and why orders divisible by a high power of $2$ carry most of the groups.

Notation. $\operatorname{gnu}(n)$ is the number of groups of order $n$ up to isomorphism ([[grp.classification.order-statistics]]). $\varphi$ is Euler's function: $\varphi(n)$ is the number of integers $k$ with $1 \le k \le n$ and $\gcd(k, n) = 1$, so $\varphi(n) = \prod_{p} p^{a_p - 1}(p - 1)$ over the primes $p$ dividing $n$, where $p^{a_p}$ is the exact power of $p$ dividing $n$. $D_n$ is the dihedral group of order $2n$ and $\mathrm{Dic}_n$ the dicyclic group of order $4n$, given by $a^{2n} = e$, $b^2 = a^n$, $b a b^{-1} = a^{-1}$ ([[grp.zoo.dicn]]); $\mathrm{Dic}_2 = Q_8$ and $Q_{16} = \mathrm{Dic}_4$. A twist is written $b a b^{-1} = a^t$, as in [[grp.classification.twist-congruence]]. $C_p^k$ is the direct product of $k$ copies of $C_p$.

## Two cases first

<!-- unit: kind=pair id=grp.classification.pair-order-15-and-order-16 check=attacked,script -->
**One group of order 15, fourteen of order 16.**

*Case 1: order 15.* Let $G$ have order $15 = 3 \cdot 5$. The number of subgroups of order $5$ divides $3$ and is congruent to $1$ modulo $5$, so it is $1$ ([[grp.sylow.counting]]); let $a$ generate that subgroup, which is then normal. Take $b$ of order $3$. Its twist on $a$ satisfies $t^3 \equiv 1 \pmod 5$ ([[grp.classification.twist-congruence]]). The cubes of $1, 2, 3, 4$ modulo $5$ are $1, 3, 2, 4$, so $t = 1$: $b$ commutes with $a$, $ab$ has order $15$, and $G \cong C_{15}$ ([[grp.classification.eg-order-15]]). The reason there is no other solution is that the units modulo $5$ form a group of order $4$, and $3$ does not divide $4$: an element of order $3$ has no non-trivial way to act on $C_5$.

*Case 2: order 16.* The abelian groups of order $16 = 2^4$ correspond to the ways of writing $4$ as a sum of positive integers, $4$, $3 + 1$, $2 + 2$, $2 + 1 + 1$ and $1 + 1 + 1 + 1$ ([[grp.abelian.finite-structure]]):

$$C_{16}, \qquad C_8 \times C_2, \qquad C_4 \times C_4, \qquad C_4 \times C_2 \times C_2, \qquad C_2^4 .$$

There are non-abelian ones as well. The symmetries of a regular octagon form $D_8$, with nine involutions (eight reflections and the half turn), and $Q_{16} = \mathrm{Dic}_4$ has one involution, $a^4$. They are different from each other, since their numbers of involutions differ, and different from the five abelian groups, since they are not abelian. So $\operatorname{gnu}(16) \ge 7$; the search described in [[grp.classification.eg-table-16-to-31]] finds $14$.

**Prompt.** Which feature of the factorisations $15 = 3 \times 5$ and $16 = 2^4$ accounts for the difference? What does it predict for the orders $17$, $18$ and $32$?

<details>
<summary>What the two cases share, and where they part</summary>

In both cases the work is the same: find a normal cyclic subgroup and ask how the rest of the group can act on it, then ask how many abelian groups there are. Order $15$ leaves no room for either kind of variety, and order $16$ leaves room for both.

- *A repeated prime.* If $p^2$ divides $n$, then $C_p \times C_{n/p}$ is abelian and not cyclic, and the abelian groups of order $p^k$ are as many as the ways of writing $k$ as a sum. $15$ has no repeated prime; $16$ has $2$ four times.
- *Room for a twist.* An element of prime order $p$ can act on a cyclic group, other than by the identity, $C_m$ only if $p$ divides the order $\varphi(m)$ of $\mathrm{Aut}(C_m)$ ([[grp.homs.aut-of-cyclic]]). For $15$: $3$ does not divide $\varphi(5) = 4$ and $5$ does not divide $\varphi(3) = 2$. For $16$: $2$ divides $\varphi(8) = 4$.

Both ingredients are measured by one number, $\gcd(n, \varphi(n))$: it is $\gcd(15, 8) = 1$ and $\gcd(16, 8) = 8$. The theorem [[grp.classification.cyclic-orders]] says that $\gcd(n, \varphi(n)) = 1$ is exactly the condition for $C_n$ to be the only group of order $n$.

*Predictions.* $17$ is prime and $\gcd(17, 16) = 1$: one group. $18 = 2 \cdot 3^2$ has both a repeated prime and $2$ dividing $\varphi(9) = 6$, so several groups; there are five ([[grp.classification.order-18]]). $32 = 2^5$ has seven abelian groups, one for each way of writing $5$ as a sum, and much more room for twists than $16$; the search of the script finds $51$ groups of order $32$.

</details>

## Statements

<!-- unit: kind=theorem id=grp.classification.order-27 check=attacked -->
**Theorem (the groups of order 27).** Every group of order $27$ is isomorphic to exactly one of

$$C_{27}, \qquad C_9 \times C_3, \qquad C_3^3, \qquad H_3, \qquad C_9 \rtimes C_3 .$$

Here $H_3$, the Heisenberg group over $\mathbb{F}_3$ ([[grp.zoo.heisenberg-p]]), is the set of triples $(a, b, c)$ of integers modulo $3$ with the product

$$(a, b, c)(a', b', c') = (a + a',\ b + b',\ c + c' + a b') ,$$

and $C_9 \rtimes C_3$ is the group of order $27$ generated by $a$ of order $9$ and $b$ of order $3$ with $b a b^{-1} = a^4$ (it exists since $4^3 = 64 \equiv 1 \pmod 9$, by [[grp.free.metacyclic-by-generators]]). The first three are abelian. The last two are not; their exponents are $3$ and $9$. In each of the two non-abelian groups the centre has order $3$ and the quotient by it is $C_3 \times C_3$.

<!-- unit: kind=theorem id=grp.classification.cyclic-orders check=attacked -->
**Theorem (the orders with only one group).** For an integer $n \ge 1$ the following are equivalent.

1. Every group of order $n$ is cyclic; that is, $\operatorname{gnu}(n) = 1$.
2. $\gcd(n, \varphi(n)) = 1$.
3. $n$ is squarefree, and no two primes $p$, $q$ dividing $n$ satisfy $p \mid q - 1$.

The equivalence of 2 and 3 is arithmetic. The step from 1 to 2 builds a non-cyclic group whenever $\gcd(n, \varphi(n)) > 1$. The step from 2 to 1 is the substance: no group of such an order can fail to be cyclic. For $n = pq$ with primes $p < q$ the theorem says what [[grp.sylow.order-pq]] says about cyclicity: every group of order $pq$ is cyclic exactly when $p \nmid q - 1$.

<!-- unit: kind=theorem id=grp.classification.gnu-doubling check=attacked -->
**Theorem (the count does not drop when the order is multiplied).** Let $G$ and $H$ be finite groups and $m \ge 1$. If $G \times C_m \cong H \times C_m$, then $G \cong H$. Consequently $G \mapsto G \times C_m$ is an injective map from the isomorphism classes of groups of order $n$ to those of order $nm$, and

$$\operatorname{gnu}(n) \le \operatorname{gnu}(nm) \qquad \text{for all } n, m \ge 1 .$$

In particular $\operatorname{gnu}(n) \le \operatorname{gnu}(2n)$. The hypothesis that $G$ and $H$ are finite is used in both proofs below.

<!-- unit: kind=theorem id=grp.classification.orders-16-to-31 check=attacked -->
**Theorem (orders 16 to 31).** The numbers of groups of orders $16, 17, \dots, 31$ are

$$14,\ 1,\ 5,\ 1,\ 5,\ 2,\ 2,\ 1,\ 15,\ 2,\ 2,\ 5,\ 4,\ 1,\ 4,\ 1 ,$$

$65$ groups in all; with the $28$ of order at most $15$ ([[grp.classification.order-up-to-15]]) that makes $93$ groups of order at most $31$. The groups are listed in [[grp.classification.eg-table-16-to-31]]. For every order except $16$ and $24$ the list is proved complete in this cluster, with the unit named in the table. For orders $16$ and $24$ the lists are given with a model of each group ([[grp.classification.eg-order-16-families]], [[grp.classification.eg-order-24-families]]) and are **not proved complete by a written argument in this library**: the counts $14$ and $15$ are the result of the exhaustive search in the script, whose completeness rests on the argument in the proof below.

## Proofs

<!-- unit: kind=proof id=grp.classification.order-27.proof-centre-and-cube-map of=grp.classification.order-27 check=attacked -->
**Proof A of the theorem on order 27: through the centre, and the cube map.**

*Idea.* A non-abelian group of order $27$ has a centre of order $3$ with quotient $C_3 \times C_3$, so all its commutators are central. Then cubing is a homomorphism, and its kernel decides between the two non-abelian groups.

*Existence.* The five groups exist: the abelian ones as products of cyclic groups ([[grp.products.direct-product]]), $C_9 \rtimes C_3$ as stated, and $H_3$ because the product rule is associative (both ways of bracketing $(a, b, c)(a', b', c')(a'', b'', c'')$ give third coordinate $c + c' + c'' + a b' + a b'' + a' b''$), has identity $(0, 0, 0)$, and gives $(a, b, c)$ the inverse $(-a, -b, -c + ab)$.

*Abelian groups.* By [[grp.abelian.finite-structure]] an abelian group of order $27$ is a product of cyclic $3$-groups whose orders multiply to $27$, in exactly one way up to order: $27$, $9 \cdot 3$ or $3 \cdot 3 \cdot 3$. So it is $C_{27}$, $C_9 \times C_3$ or $C_3^3$, and these three are different.

*The centre of a non-abelian group.* Let $G$ be non-abelian of order $27$ and $Z = Z(G)$. Then $Z \ne \lbrace e \rbrace$ ([[grp.pgroups.centre-nontrivial]]) and $Z \ne G$. If $|Z| = 9$, then $G/Z$ has order $3$, so it is cyclic and $G$ is abelian ([[grp.cosets.quotient-by-centre-cyclic]]), which is false. So $|Z| = 3$ and $G/Z$ has order $9$; it is abelian ([[grp.pgroups.order-p-squared]]) and not cyclic, by the same theorem, so $G/Z \cong C_3 \times C_3$ ([[grp.classification.eg-order-9]]). Two consequences: every commutator $y^{-1} x^{-1} y x$ lies in $Z$, because its image in the abelian group $G/Z$ is trivial; and $x^3 \in Z$ for every $x$, because $G/Z$ has exponent $3$.

*Cubing is a homomorphism.* Let $x, y \in G$ and $w = y^{-1} x^{-1} y x$, so $yx = xyw$ with $w$ central and $w^3 = e$ (as $|Z| = 3$). Then

$$(xy)^3 = x (yx)(yx) y = x (xyw)(xyw) y = w^2 x^2 (yx) y^2 = w^2 x^2 (xyw) y^2 = w^3 x^3 y^3 = x^3 y^3 .$$

So $\kappa(x) = x^3$ is a homomorphism from $G$ to $Z$. Its kernel $K = \lbrace x : x^3 = e \rbrace$ has order $27 / |\kappa(G)|$, which is $27$ or $9$.

*Exponent 3: $K = G$.* Choose $x, y$ with $c = x y x^{-1} y^{-1} \ne e$; then $c \in Z$ generates $Z$. The cosets $xZ$, $yZ$ generate $G/Z$: if $yZ$ were a power of $xZ$, then $y = x^i z$ with $z \in Z$ would commute with $x$. So every element of $G$ is $x^a y^b c^k$ for some $a, b, k$, and the $27$ choices with $a, b, k \in \lbrace 0, 1, 2 \rbrace$ give $27$ different elements: if $x^a y^b c^k = x^{a'} y^{b'} c^{k'}$ then, in $G/Z$, $(xZ)^{a - a'} (yZ)^{b - b'} = Z$, so $a = a'$ and $b = b'$, and then $c^k = c^{k'}$. From $xy = c\, yx$ we get $yx = c^{-1} xy$, and moving each of $b$ factors $y$ past each of $d$ factors $x$ gives $y^b x^d = x^d y^b c^{-bd}$, since $c$ is central. Hence

$$(x^a y^b c^k)(x^d y^f c^l) = x^{a + d}\, y^{b + f}\, c^{\,k + l - bd} ,$$

with exponents read modulo $3$, since $x^3 = y^3 = c^3 = e$. This rule does not depend on $G$. So if $G'$ is another non-abelian group of order $27$ and exponent $3$, with $x', y', c'$ chosen the same way, then $x^a y^b c^k \mapsto x'^a y'^b c'^k$ is an isomorphism. The group $H_3$ is one such: it is not abelian, as $(1, 0, 0)(0, 1, 0) = (1, 1, 1)$ and $(0, 1, 0)(1, 0, 0) = (1, 1, 0)$, and it has exponent $3$, as $(a, b, c)^2 = (2a, 2b, 2c + ab)$ and $(a, b, c)^3 = (3a, 3b, 3c + 3ab) = (0, 0, 0)$. So $G \cong H_3$.

*Exponent 9: $|K| = 9$.* Choose $a$ with $a^3 \ne e$; it has order $9$. Then $a^3$ is a non-trivial element of $Z$, so $Z = \langle a^3 \rangle \le A = \langle a \rangle$. The subgroup $A/Z$ of the abelian group $G/Z$ is normal, so $A$ is normal in $G$ ([[grp.homs.correspondence]]). The elements of $A$ in $K$ are the $a^i$ with $3i \equiv 0 \pmod 9$, three of them, and $K$ has nine, so some $b \in K$ lies outside $A$; it has order $3$. Then $A \cap \langle b \rangle = \lbrace e \rbrace$ and $|A \langle b \rangle| = 9 \cdot 3 = 27$ ([[grp.cosets.product-formula]]), so $G = A \langle b \rangle$. The twist $t$ of $b$ on $a$ exists ([[grp.classification.twist-congruence]], part 3) and satisfies $t^3 \equiv 1 \pmod 9$ (part 2, as $b^3 = e$), so $t \in \lbrace 1, 4, 7 \rbrace$; $t \ne 1$ because $G$ is not abelian. If $t = 7$, replace $b$ by $b^2$, whose twist is $7^2 = 49 \equiv 4$ ([[grp.classification.twist-up-to-generator-change]]). With twist $4$, [[grp.classification.twist-determines-the-group]] gives $G \cong C_9 \rtimes C_3$.

*Distinct.* The three abelian groups are different from each other and from the two others; $H_3$ has exponent $3$ and $C_9 \rtimes C_3$ has an element of order $9$. $\blacksquare$

*Uses.* [[grp.abelian.finite-structure]], [[grp.pgroups.centre-nontrivial]], [[grp.cosets.quotient-by-centre-cyclic]], [[grp.pgroups.order-p-squared]], [[grp.classification.eg-order-9]], [[grp.homs.correspondence]], [[grp.cosets.product-formula]], [[grp.classification.twist-congruence]], [[grp.classification.twist-up-to-generator-change]], [[grp.classification.twist-determines-the-group]], [[grp.free.metacyclic-by-generators]].
*Packaging.* Existence, completeness, distinctness; completeness by cases, first abelian or not, then by the exponent.

<!-- unit: kind=proof id=grp.classification.order-27.proof-twist-for-exponent-nine of=grp.classification.order-27 check=attacked -->
**Proof B of the theorem on order 27: find the complement by a twist computation.**

*Idea.* Proof A finds an element of order $3$ outside $\langle a \rangle$ as a kernel element of the cube map. Here it is found by correcting an arbitrary outside element $b$ by a power of $a$, using the twist. Everything else is as in Proof A.

Existence, the abelian groups, the centre, and the case of exponent $3$ are as in Proof A; the case of exponent $3$ uses the formula $(x^a y^b c^k)(x^d y^f c^l) = x^{a+d} y^{b+f} c^{k+l-bd}$, which needs only that $c$ is central and $x^3 = y^3 = e$, and in that case every element has order dividing $3$ by assumption.

*An element of order 9.* Let $a$ have order $9$. As in Proof A, $Z = \langle a^3 \rangle$ and $A = \langle a \rangle$ is normal of index $3$. Take any $b \notin A$. Its twist $t$ exists ([[grp.classification.twist-congruence]], part 3). Now $b^3 \in A$, because $G/A$ has order $3$, so $b^3$ commutes with $a$, and part 1 of the same theorem gives $a = b^3 a b^{-3} = a^{t^3}$: so $t^3 \equiv 1 \pmod 9$ and $t \in \lbrace 1, 4, 7 \rbrace$. As before $t \ne 1$. If $t = 7$, replace $b$ by $b^2$, which also lies outside $A$ and whose twist is $t^2 = 49 \equiv 4$ by part 1. So $t = 4$. Again $b^3 \in A$, and $b^3$ commutes with $b$, so $b^3 = b\, b^3 b^{-1}$; writing $b^3 = a^j$ this says $a^j = a^{4j}$, so $3j \equiv 0 \pmod 9$ and $b^3 = a^{3k}$ for some $k$. By part 1 of [[grp.classification.twist-congruence]], $b^l a^i b^{-l} = a^{i 4^l}$, so for any $i$

$$(b a^i)^3 = (b a^i b^{-1})(b^2 a^i b^{-2})(b^3 a^i b^{-3})\, b^3 = a^{\,i(4 + 16 + 64)}\, b^3 = a^{84 i} a^{3k} = a^{3i + 3k} ,$$

since $84 \equiv 3 \pmod 9$. With $i = -k$ the element $b' = b a^{-k}$ satisfies $b'^3 = e$; it lies outside $A$, so it has order $3$, and its twist on $a$ is still $4$ (conjugating by $a^{-k}$ fixes $a$). Then $A \cap \langle b' \rangle = \lbrace e \rbrace$, and [[grp.classification.twist-determines-the-group]] gives $G \cong C_9 \rtimes C_3$. $\blacksquare$

*Uses.* As Proof A, without the cube map and without [[grp.classification.twist-up-to-generator-change]]; [[grp.classification.twist-congruence]] parts 1 and 3.
*Packaging.* As Proof A; in the case of exponent $9$, a direct construction of the complement.

**Comparing the two proofs.** They agree except in one step, finding an element of order $3$ outside the cyclic subgroup of order $9$. Proof A gets it from a structural fact, that $x \mapsto x^3$ is a homomorphism whose kernel is too large to fit inside $\langle a \rangle$. Proof B gets it from a computation with the twist. Both generalise to every odd prime $p$: the $p$-th power map is a homomorphism because $p$ divides $p(p-1)/2$, and in Proof B the sum $t + t^2 + \cdots + t^p$ with $t = 1 + p$ is divisible by $p$ but not by $p^2$. Both fail at $p = 2$, and they fail for the same reason: $2$ does not divide $2 \cdot 1 / 2 = 1$, and the sum $t + t^2$ with $t = 3$ is $12$, divisible by $4$. That failure is where $Q_8$ comes from ([[grp.classification.false-p-cubed-same-shape]]). Proof A shows more: the number of elements of order dividing $3$, which separates the two groups at once.

<!-- unit: kind=proof id=grp.classification.cyclic-orders.proof-minimal-counterexample of=grp.classification.cyclic-orders check=attacked -->
**Proof A of the theorem on cyclic orders: a minimal counterexample.**

*Idea.* A smallest group that satisfies the condition and is not cyclic has all its proper subgroups and quotients cyclic. A normal subgroup would split it as a direct product of cyclic groups of coprime orders, so it has none; then its maximal subgroups are self-normalising and meet only in $e$, and their conjugates need more elements than the group has.

*2 and 3 are equivalent.* Write $\varphi(n) = \prod_p p^{a_p - 1}(p - 1)$. If $p^2 \mid n$ for a prime $p$, then $p \mid p^{a_p - 1}$ divides $\varphi(n)$, and $p$ is a common factor. If $p \mid q - 1$ with primes $p, q \mid n$, then $p$ divides $\varphi(n)$ and $n$. Conversely, if a prime $r$ divides $n$ and $\varphi(n)$, then $r$ divides some factor $p^{a_p - 1}$, which forces $r = p$ and $p^2 \mid n$, or some factor $p - 1$ with $p \mid n$.

*1 implies 2.* This is [[x.grp.classification.orders-16-to-31-and-counting.13]]: whenever $\gcd(n, \varphi(n)) > 1$, its solution builds a group of order $n$ that is not cyclic.

*2 implies 1.* Suppose not, and let $G$ be a group of least order $n$ with $\gcd(n, \varphi(n)) = 1$ that is not cyclic. Then $n > 1$, and $n$ is squarefree by the equivalence of 2 and 3.

*Step 1: the condition passes to divisors.* Let $d \mid n$. As $n$ is squarefree, $\varphi(d) = \prod_{p \mid d} (p - 1)$ divides $\prod_{p \mid n}(p - 1) = \varphi(n)$, so a common factor of $d$ and $\varphi(d)$ is a common factor of $n$ and $\varphi(n)$, and $\gcd(d, \varphi(d)) = 1$. A proper subgroup of $G$ has order a proper divisor of $n$ ([[grp.cosets.lagrange]]), and so does a quotient $G/K$ with $K \ne \lbrace e \rbrace$. By the minimality of $n$, every proper subgroup of $G$ and every such quotient is cyclic.

*Step 2: no normal subgroup other than $\lbrace e \rbrace$ and $G$.* Suppose $K \trianglelefteq G$ with $1 < |K| = m < n$, and let $k = n/m$. Then $\gcd(m, k) = 1$, as $n$ is squarefree. $K$ and $G/K$ are cyclic by Step 1; let $gK$ generate $G/K$. The order of $gK$ is $k$, so $k$ divides the order $|g|$, and $j = |g|/k$ is coprime to $k$ because $|g|$ divides the squarefree $n$. So $h = g^j$ has order $k$, and $hK = (gK)^j$ still generates $G/K$. Let $H = \langle h \rangle$. Then $|H \cap K|$ divides $\gcd(k, m) = 1$, so $|HK| = km = n$ and $G = HK$ ([[grp.cosets.product-formula]]). Conjugation by elements of $H$ maps $K$ to itself and gives a homomorphism from $H$ to $\mathrm{Aut}(K)$, a group of order $\varphi(m)$ ([[grp.homs.aut-of-cyclic]]). Its image has order dividing $k$ and $\varphi(m)$. Both divide numbers with no common factor, $k \mid n$ and $\varphi(m) \mid \varphi(n)$ (Step 1), so the image is trivial and $h$ commutes with every element of $K$. A generator $x$ of $K$ and $h$ commute and have coprime orders $m$ and $k$, so $xh$ has order $mk = n$ ([[grp.foundations.commuting-coprime-orders]]) and $G$ is cyclic, a contradiction.

*Step 3: $G$ is not abelian, and $Z(G) = \lbrace e \rbrace$.* Take $g \ne e$. As $G$ is not cyclic, $\langle g \rangle \ne G$. If $G$ were abelian, $\langle g \rangle$ would be a normal subgroup other than $\lbrace e \rbrace$ and $G$, against Step 2. So $Z(G) \ne G$; the centre is normal, so $Z(G) = \lbrace e \rbrace$ by Step 2.

*Step 4: two different maximal subgroups meet in $e$.* A maximal subgroup is a proper subgroup contained in no larger proper subgroup. Let $M_1 \ne M_2$ be maximal and $x \in M_1 \cap M_2$. Both are cyclic by Step 1, hence abelian, so the centraliser $C_G(x)$ contains $M_1$ and $M_2$. It is a subgroup containing $M_1$ and the element of $M_2$ outside $M_1$ (one exists, as $M_2 \not\le M_1$ by maximality of $M_2$), so it is larger than $M_1$, hence equal to $G$. So $x \in Z(G) = \lbrace e \rbrace$.

*Step 5: count.* Every $g \ne e$ lies in a maximal subgroup: $\langle g \rangle$ is proper, and a proper subgroup of largest order containing it is maximal. A maximal subgroup $M$ is not $\lbrace e \rbrace$ (any $g \ne e$ generates a proper subgroup larger than it), so it is not normal, by Step 2. Its normaliser $N_G(M)$ contains $M$ and is not $G$, so it is $M$. So $M$ has $[G : M]$ conjugates ([[grp.actions.orbit-stabiliser]], for the action by conjugation on subgroups), each maximal, distinct, and meeting the others in $e$ by Step 4. With $|M| = a \ge 2$, their union holds $\frac{n}{a}(a - 1) = n - \frac{n}{a} \ge \frac{n}{2}$ elements other than $e$. That is fewer than $n - 1$, as $\frac{n}{a} \ge 2$, so some $g \ne e$ lies in no conjugate of $M$. Let $M'$ be a maximal subgroup containing $g$; it is not a conjugate of $M$. The conjugates of $M'$ hold at least $\frac{n}{2}$ further elements other than $e$, none of them in a conjugate of $M$ by Step 4. So $G$ has at least $\frac{n}{2} + \frac{n}{2} = n$ elements other than $e$, which is impossible. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.cosets.product-formula]], [[grp.homs.aut-of-cyclic]], [[grp.foundations.commuting-coprime-orders]], [[grp.actions.orbit-stabiliser]], and for 1 implies 2 [[x.grp.classification.orders-16-to-31-and-counting.13]].
*Packaging.* Minimal counterexample, ending in a contradiction by counting.

<!-- unit: kind=proof id=grp.classification.cyclic-orders.proof-normal-complement of=grp.classification.cyclic-orders check=attacked -->
**Proof B of 2 implies 1: split off one Sylow subgroup at a time.** *Not on the default route: it quotes a theorem from the cluster on extensions, on which this cluster does not depend.*

*Idea.* Under the condition, a Sylow subgroup of prime order is central in its normaliser, so Burnside's theorem gives it a normal complement; the complement is cyclic by induction, and the Sylow subgroup can act on it only by the identity.

Induct on $n$; $n = 1$ is clear. Let $n > 1$ with $\gcd(n, \varphi(n)) = 1$, so $n$ is squarefree, and let $p$ be a prime dividing $n$. A Sylow $p$-subgroup $P$ of $G$ has order $p$. The group $N_G(P)/C_G(P)$ embeds in $\mathrm{Aut}(P)$, of order $p - 1$ ([[grp.homs.n-over-c]], [[grp.homs.aut-of-cyclic]]); its order divides $n$ and $p - 1$, and $p - 1$ divides $\varphi(n)$, so it is $1$. Thus $N_G(P) = C_G(P)$: $P$ lies in the centre of its normaliser. By Burnside's normal complement theorem ([[grp.extensions.burnside-normal-complement]]) $G$ has a normal subgroup $K$ of order $n/p$ with $K \cap P = \lbrace e \rbrace$, and $G = KP$. By Step 1 of Proof A, $\gcd(n/p, \varphi(n/p)) = 1$, so $K$ is cyclic by induction. Conjugation by $P$ gives a homomorphism from $P$ to $\mathrm{Aut}(K)$, of order $\varphi(n/p)$, which divides $\varphi(n)$ and so is prime to $p$; the homomorphism is trivial. So a generator of $K$ commutes with a generator of $P$, their orders $n/p$ and $p$ are coprime, and their product generates $G$ ([[grp.foundations.commuting-coprime-orders]]). $\blacksquare$

*Uses.* [[grp.homs.n-over-c]], [[grp.homs.aut-of-cyclic]], [[grp.extensions.burnside-normal-complement]], [[grp.foundations.commuting-coprime-orders]], Step 1 of Proof A.
*Packaging.* Induction on $n$.

**Comparing the two proofs.** Both end in the same move: a cyclic normal subgroup of order $m$ and a cyclic complement of coprime order $k$ commute, because $\gcd(k, \varphi(m)) = 1$; that is Step 2 of Proof A and the last step of Proof B. They differ in how the normal subgroup is found. Proof B gets it in one stroke from a deep theorem, proved with the transfer. Proof A does without it: it lets the minimal counterexample have no normal subgroup at all and then counts, using only that its maximal subgroups are abelian. So Proof A is elementary and self-contained in this library, and Proof B shows the structure: a group of order $n$ is built one prime at a time, and the condition forbids every non-trivial action at every step. Proof B generalises further: run with $p$ the smallest prime dividing $|G|$ and any cyclic Sylow $p$-subgroup, it shows that such a group has a normal $p$-complement, without the condition on $n$.

<!-- unit: kind=proof id=grp.classification.gnu-doubling.proof-cancellation of=grp.classification.gnu-doubling check=attacked -->
**Proof A of the theorem on multiplying the order: cancellation.**

*Idea.* This is the cancellation theorem for finite direct products, applied to the factor $C_m$.

Finite direct factors cancel: if $A$, $B$, $C$ are finite groups and $A \times C \cong B \times C$, then $A \cong B$ ([[grp.products.cancellation]]). With $C = C_m$ this is the first statement. Since $G \times C_m$ has order $|G| \cdot m$, the map $G \mapsto G \times C_m$ sends groups of order $n$ to groups of order $nm$, and it sends isomorphic groups to isomorphic groups; by cancellation it sends non-isomorphic groups to non-isomorphic groups. So it is an injective map between the two sets of isomorphism classes, and $\operatorname{gnu}(n) \le \operatorname{gnu}(nm)$. $\blacksquare$

*Uses.* [[grp.products.cancellation]], [[grp.products.direct-product]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.classification.gnu-doubling.proof-count-homomorphisms of=grp.classification.gnu-doubling check=attacked -->
**Proof B: count homomorphisms.**

*Idea.* A finite group is determined by how many homomorphisms there are into it from every finite group, and a direct factor multiplies those numbers by a fixed non-zero amount.

For finite groups $X$ and $A$ write $\hom(X, A)$ for the number of homomorphisms $X \to A$ and $\operatorname{inj}(X, A)$ for the number of injective ones.

*Products.* A homomorphism into $A \times C$ is the same as a pair of homomorphisms, one into $A$ and one into $C$, so $\hom(X, A \times C) = \hom(X, A) \hom(X, C)$.

*Kernels.* Every homomorphism $f : X \to A$ has a kernel $K \trianglelefteq X$ and factors as $X \to X/K \to A$ with the second map injective; conversely each normal $K$ and each injective $X/K \to A$ give one $f$. So $\hom(X, A) = \sum_{K \trianglelefteq X} \operatorname{inj}(X/K, A)$.

*From hom to inj.* Suppose $\hom(Y, A) = \hom(Y, B)$ for every finite group $Y$. Then $\operatorname{inj}(X, A) = \operatorname{inj}(X, B)$ for every finite $X$, by strong induction on $|X|$: the term $K = \lbrace e \rbrace$ of the sum is $\operatorname{inj}(X, A)$, and every other term is $\operatorname{inj}(X/K, A)$ with $|X/K| < |X|$, equal to $\operatorname{inj}(X/K, B)$ by induction; subtracting from the equal totals gives $\operatorname{inj}(X, A) = \operatorname{inj}(X, B)$.

*Cancel.* Now let $G \times C_m \cong H \times C_m$. For every finite $Y$, $\hom(Y, G) \hom(Y, C_m) = \hom(Y, H) \hom(Y, C_m)$, and $\hom(Y, C_m) \ge 1$ (the trivial homomorphism), so $\hom(Y, G) = \hom(Y, H)$. Hence $\operatorname{inj}(G, H) = \operatorname{inj}(G, G) \ge 1$: there is an injective homomorphism $G \to H$. As $|G| m = |H| m$, the groups have the same order, so it is an isomorphism. The count of classes follows as in Proof A. $\blacksquare$

*Uses.* [[grp.products.direct-product]].
*Packaging.* Direct, with a strong induction on $|X|$ inside.

**Comparing the two proofs.** Proof A quotes cancellation, which in its usual form comes from the uniqueness of a decomposition into indecomposable factors. Proof B proves the cancellation it needs from scratch and works for any finite factor $C$ in place of $C_m$. Both use finiteness: Proof B at the induction and at the last step, where an injection between groups of the same finite order is a bijection. Neither shows that $\operatorname{gnu}(n) < \operatorname{gnu}(nm)$; for that one needs a group of order $nm$ that is not of the form $G \times C_m$, as in [[x.grp.classification.orders-16-to-31-and-counting.11]].

<!-- unit: kind=proof id=grp.classification.orders-16-to-31.proof-assemble of=grp.classification.orders-16-to-31 check=attacked -->
**Proof of the theorem on orders 16 to 31: assemble the orders, and search where no proof is written.**

*Idea.* Each order other than $16$ and $24$ is an instance of a theorem of this cluster. For $16$ and $24$ the script builds every group that has a normal subgroup of prime index from the groups of smaller order, and sorts what it builds up to isomorphism.

*Orders with a written proof.* A group of prime order is cyclic, by Lagrange's theorem ([[grp.cosets.lagrange]]): orders $17, 19, 23, 29, 31$. Order $2p$ for an odd prime $p$, [[grp.classification.order-2p]]: orders $22$ and $26$. Order $pq$ with $3 \mid 7 - 1$, [[grp.classification.eg-order-21]]: order $21$. Order $p^2$, [[grp.classification.eg-orders-22-25-26]]: order $25$. Order $4p$, [[grp.classification.order-4p]]: orders $20$ ($5 \equiv 1 \pmod 4$, five groups) and $28$ ($7 \equiv 3 \pmod 4$, four groups). Order $18$, [[grp.classification.order-18]]. Order $27$, [[grp.classification.order-27]]. Order $30$, [[grp.classification.order-30]]. Adding the counts: $1 \cdot 5 + 2 \cdot 4 + 4 \cdot 2 + 5 \cdot 3 = 36$ for these fourteen orders, then $14 + 15$ for the other two, $65$ in all.

*Orders 16 and 24: the search, and why it misses nothing.* Every group $G$ of order $n$ with $1 < n < 60$ has a normal subgroup of prime index. Take a normal subgroup $M \ne G$ of largest order. By [[grp.homs.correspondence]] the normal subgroups of $G/M$ correspond to the normal subgroups of $G$ containing $M$, so $G/M$ is simple. It has order less than $60$, so it is abelian ([[grp.sylow.no-simple-below-60]]); an abelian simple group has no subgroup other than itself and $\lbrace e \rbrace$, so it is cyclic of prime order $p$. Choose $x$ with $xM$ generating $G/M$. Then the multiplication of $G$ is determined by that of $M$, by the automorphism $\varphi : y \mapsto x y x^{-1}$ of $M$ and by the element $z = x^p$ of $M$ ([[x.grp.classification.orders-16-to-31-and-counting.03]]), and these satisfy $\varphi(z) = z$ and $\varphi^p(y) = z y z^{-1}$ for all $y \in M$. The script runs through $n = 2, 3, \dots$; for each prime $p \mid n$, each group $M$ on its list of order $n/p$, each automorphism $\varphi$ of $M$ and each $z \in M$ satisfying the two conditions, it builds the multiplication table that the rule gives, checks the group axioms for each group it keeps, and keeps one table from each isomorphism class. By the argument just given, every group of order $n$ is isomorphic to one of the tables built. The script tells tables apart by isomorphism invariants and merges them only on finding an explicit isomorphism. It finds $14$ classes at order $16$ and $15$ at order $24$, and at every other order up to $52$ it finds the number that the theorems of this cluster give or that [[grp.classification.eg-census-of-small-groups]] reports. That last agreement is a check on the search, not part of the proof. $\blacksquare$

*Uses.* The units named, and for the search [[grp.homs.correspondence]], [[grp.sylow.no-simple-below-60]] and [[x.grp.classification.orders-16-to-31-and-counting.03]].
*Packaging.* Assembly of cited results; for two orders, an exhaustive computer search whose completeness is argued above. This is not a proof a reader can check line by line, and the lesson does not claim one.

## Examples and false neighbours

<!-- unit: kind=example id=grp.classification.eg-table-16-to-31 check=attacked,script -->
**Example (the groups of orders 16 to 31).**

| $n$ | $\operatorname{gnu}(n)$ | The groups | The list is complete by |
|---|---|---|---|
| $16$ | $14$ | see [[grp.classification.eg-order-16-families]] | the search of the script; not proved here |
| $17$ | $1$ | $C_{17}$ | prime order |
| $18$ | $5$ | $C_{18}$, $C_6 \times C_3$, $D_9$, $S_3 \times C_3$, $\mathrm{Dih}(C_3 \times C_3)$ | [[grp.classification.order-18]] |
| $19$ | $1$ | $C_{19}$ | prime order |
| $20$ | $5$ | $C_{20}$, $C_{10} \times C_2$, $D_{10}$, $\mathrm{Dic}_5$, $F_{20}$ | [[grp.classification.order-4p]] |
| $21$ | $2$ | $C_{21}$, $C_7 \rtimes C_3$ | [[grp.classification.eg-order-21]] |
| $22$ | $2$ | $C_{22}$, $D_{11}$ | [[grp.classification.order-2p]] |
| $23$ | $1$ | $C_{23}$ | prime order |
| $24$ | $15$ | see [[grp.classification.eg-order-24-families]] | the search of the script; not proved here |
| $25$ | $2$ | $C_{25}$, $C_5 \times C_5$ | [[grp.classification.eg-orders-22-25-26]] |
| $26$ | $2$ | $C_{26}$, $D_{13}$ | [[grp.classification.order-2p]] |
| $27$ | $5$ | $C_{27}$, $C_9 \times C_3$, $C_3^3$, $H_3$, $C_9 \rtimes C_3$ | [[grp.classification.order-27]] |
| $28$ | $4$ | $C_{28}$, $C_{14} \times C_2$, $D_{14}$, $\mathrm{Dic}_7$ | [[grp.classification.order-4p]] |
| $29$ | $1$ | $C_{29}$ | prime order |
| $30$ | $4$ | $C_{30}$, $D_{15}$, $C_5 \times S_3$, $C_3 \times D_5$ | [[grp.classification.order-30]] |
| $31$ | $1$ | $C_{31}$ | prime order |

$\mathrm{Dih}(C_3 \times C_3)$ is the group of [[grp.classification.dih-cp-cp]], $F_{20}$ that of [[grp.classification.f4p]], $C_7 \rtimes C_3$ the non-abelian group of order $21$ with twist $2$, and $H_3$ and $C_9 \rtimes C_3$ are as in [[grp.classification.order-27]].

*What the script checks.* It builds every group named in the table, and the fourteen and fifteen of the two examples that follow, as multiplication tables, and checks the group axioms. Within each order it finds the named groups pairwise non-isomorphic, and finds each class of its own search isomorphic to exactly one named group. So at each order from $16$ to $31$ the named list and the search agree, and the column $\operatorname{gnu}(n)$ is the number of classes the search finds. The column on the right says where a written proof of completeness is; for $16$ and $24$ there is none in this library, and the count rests on the search alone (see the proof of [[grp.classification.orders-16-to-31]]).

The numbers already show the pattern of the rest of this lesson: $1$ at every prime, small numbers at products of two primes, and the two large values at $16 = 2^4$ and $24 = 2^3 \cdot 3$.

<!-- unit: kind=example id=grp.classification.eg-order-16-families check=attacked,script -->
**Example (the fourteen groups of order 16, by how they arise).**

1. *Abelian, five:* $C_{16}$, $C_8 \times C_2$, $C_4 \times C_4$, $C_4 \times C_2 \times C_2$, $C_2^4$, one for each way of writing $4$ as a sum ([[grp.abelian.finite-structure]]).
2. *A non-abelian group of order 8 times $C_2$, two:* $C_2 \times D_4$ and $C_2 \times Q_8$.
3. *Non-abelian with a cyclic subgroup of index 2, four.* Each is generated by $a$ of order $8$ and $b \notin \langle a \rangle$:
   - $D_8$: $b^2 = e$, $b a b^{-1} = a^{-1}$ (the symmetries of a regular octagon);
   - $Q_{16} = \mathrm{Dic}_4$, the generalised quaternion group: $b^2 = a^4$, $b a b^{-1} = a^{-1}$;
   - $SD_{16}$, the semidihedral group: $b^2 = e$, $b a b^{-1} = a^3$;
   - $M_{16}$, sometimes called the modular group of order $16$: $b^2 = e$, $b a b^{-1} = a^5$.
4. *Three more.*
   - $C_4 \rtimes C_4$: $a^4 = b^4 = e$, $b a b^{-1} = a^{-1}$.
   - $(C_4 \times C_2) \rtimes C_2$: the product of $\langle a \rangle \times \langle c \rangle$, with $a$ of order $4$ and $c$ of order $2$, by $\langle d \rangle$ of order $2$, where $d$ acts by $a \mapsto ac$, $c \mapsto c$. (This is an automorphism of order $2$: applied twice it sends $a$ to $a c c = a$.)
   - $C_4 \circ D_4$, the central product: the group of $2 \times 2$ complex matrices generated by $X$ with rows $(0, 1)$ and $(1, 0)$, $Z$ with rows $(1, 0)$ and $(0, -1)$, and $iI$. Here $\langle X, Z \rangle \cong D_4$ (two involutions whose product has order $4$), $\langle iI \rangle \cong C_4$ commutes with everything, and the two meet in $\lbrace I, -I \rbrace$, so the group has $8 \cdot 4 / 2 = 16$ elements: $C_4$ and $D_4$ glued along their central involutions.

*Facts about these models, each checked by the script.* Every presentation above defines a group of order $16$ ([[grp.free.metacyclic-by-generators]] for the metacyclic ones). Exactly six of the fourteen have an element of order $8$: $C_{16}$, $C_8 \times C_2$ and the four of family 3. None of the seven groups of families 3 and 4 is the direct product of two proper subgroups, and the groups of families 2, 3 and 4 are not abelian. The fourteen are pairwise non-isomorphic, and the search of the script finds exactly fourteen classes, each isomorphic to one of them.

*What is not proved here.* That every group of order $16$ is one of these fourteen. The cluster on $p$-groups treats order $16$ in outline; in this library the count rests on the search. Exercise 5 shows how close the simplest invariants come to separating the fourteen by hand.

<!-- unit: kind=example id=grp.classification.eg-order-24-families check=attacked,script -->
**Example (the fifteen groups of order 24, by how they arise).**

1. *Abelian, three:* $C_{24}$, $C_{12} \times C_2$ and $C_6 \times C_2 \times C_2$ ($24 = 2^3 \cdot 3$, and $3$ is written as a sum in three ways; [[grp.abelian.finite-structure]]). The last is also written $C_3 \times C_2^3$.
2. *Direct products of non-abelian groups with smaller ones, six:* $C_2 \times A_4$, $C_2 \times D_6$, $C_2 \times \mathrm{Dic}_3$, $C_3 \times D_4$, $C_3 \times Q_8$, $C_4 \times S_3$. Since $D_6 \cong S_3 \times C_2$ ([[grp.classification.eg-s3-times-c2-is-d6]]), the second is also $C_2 \times C_2 \times S_3$.
3. *Not the direct product of two proper subgroups, six:*
   - $S_4$ ([[grp.zoo.s4]]) and $SL_2(\mathbb{F}_3)$ ([[grp.zoo.sl2-f3]]);
   - $D_{12}$ and $\mathrm{Dic}_6$ ($a^{12} = e$, $b^2 = a^6$, $b a b^{-1} = a^{-1}$);
   - $C_3 \rtimes C_8$: $a^3 = b^8 = e$, $b a b^{-1} = a^{-1}$;
   - $C_3 \rtimes D_4$: with $D_4 = \langle r, s \rangle$, $r^4 = s^2 = e$, $s r s^{-1} = r^{-1}$, acting on $C_3 = \langle a \rangle$ by $r a r^{-1} = a^{-1}$ and $s a s^{-1} = a$. The kernel of this action is $\langle r^2, s \rangle$, a Klein four-group. (With the cyclic kernel $\langle r \rangle$ instead, that is $r a r^{-1} = a$ and $s a s^{-1} = a^{-1}$, the same construction gives $D_{12}$, not a new group.)

*Facts about these models, each checked by the script.* All fifteen have order $24$, the twelve groups of families 2 and 3 are not abelian, and none of the six of family 3 is the direct product of two proper subgroups. The fifteen are pairwise non-isomorphic; indeed, their order statistics are fifteen different lists, so the order statistics alone tell any two groups of order $24$ apart. The search of the script finds exactly fifteen classes, each isomorphic to one of them.

*What is not proved here.* That every group of order $24$ is one of these fifteen. No lesson of this library proves it; a proof by hand would start from the Sylow subgroups (one or three of order $8$, one or four of order $3$) and run to many cases.

<!-- unit: kind=example id=grp.classification.eg-order-27-invariants check=attacked,script -->
**Example (telling the five groups of order 27 apart).**

| Group | Abelian | Exponent | Order of centre | Elements of order $3$ | Subgroups of order $3$ |
|---|---|---|---|---|---|
| $C_{27}$ | yes | $27$ | $27$ | $2$ | $1$ |
| $C_9 \times C_3$ | yes | $9$ | $27$ | $8$ | $4$ |
| $C_3^3$ | yes | $3$ | $27$ | $26$ | $13$ |
| $H_3$ | no | $3$ | $3$ | $26$ | $13$ |
| $C_9 \rtimes C_3$ | no | $9$ | $3$ | $8$ | $4$ |

The columns "abelian" and "exponent" separate all five, as the theorem says. The last two columns pair each non-abelian group with an abelian one: $H_3$ and $C_3^3$ have the same order statistics, and so do $C_9 \rtimes C_3$ and $C_9 \times C_3$ (eighteen elements of order $9$ each). So order statistics do not separate the groups of order $27$, as they did not at order $16$ ([[grp.classification.false-order-statistics-complete]]).

<!-- unit: kind=example id=grp.classification.eg-why-powers-of-two check=attacked -->
**Example (why orders divisible by a high power of 2 carry so many groups in the census).**

*What the table says.* The search of the script gives $\operatorname{gnu}(n)$ for every $n \le 52$, and adding them up to $50$ gives $257$ groups of order at most $50$. Of these, $14 + 51 + 52 = 117$ have order $16$, $32$ or $48$, the orders up to $50$ divisible by $16$: almost half. The orders divisible by $8$ ($8, 16, 24, 32, 40, 48$) carry $5 + 14 + 15 + 51 + 14 + 52 = 151$, more than half. At the other end, every one of the $15$ primes up to $50$ carries a single group.

*Why, in outline.* A group of order $p^k$ has a non-trivial centre ([[grp.pgroups.centre-nontrivial]]), so it has a central subgroup $Z$ of order $p$, and $G/Z$ has order $p^{k-1}$. Run backwards: every group of order $p^k$ is obtained from one of order $p^{k-1}$ by adding a central subgroup of order $p$, and there are in general several ways to add it, which depend on more and more data as $k$ grows. This explains the abundance of prime-power groups, not by itself the proportions at mixed orders. Exercise 15 builds a large family of groups of order $2^k$ in this way and counts it.

*The known growth rate, reported and not proved here.* For a fixed prime $p$, the lower bound of Higman and the upper bound of Sims together give $p^{(2/27) k^3 + O(k^{8/3})}$ as $k$ grows. The asymptotic is cited, not proved here; Exercise 15 proves a lower bound with the leading cubic term for $p=2$. The number of abelian groups of order $p^k$, by contrast, is the number of ways of writing $k$ as a sum, which grows more slowly than any $c^k$ with $c > 1$. So almost all groups of order $p^k$ are non-abelian, and $\log_p\operatorname{gnu}(p^k)$ grows cubically in $k$. The census reported in [[grp.classification.eg-census-of-small-groups]] shows the concentration at another cutoff: more than $99$ per cent of the groups of order at most $2000$ have order $1024 = 2^{10}$.

This unit is marked `none` because of the reported growth rate and the heuristic; the script asserts its sums.

<!-- unit: kind=false-statement id=grp.classification.false-one-group-iff-prime check=attacked -->
**False: "there is exactly one group of order $n$ only when $n$ is prime."** (The order $n = 1$ aside.)

*Why it is tempting.* For $n \le 14$ it is true: the orders with one group are $1, 2, 3, 5, 7, 11, 13$ ([[grp.classification.order-up-to-15]]). And the natural argument looks general: a composite $n = ab$ with $a, b > 1$ gives the group $C_a \times C_b$, which "should" not be cyclic.

*Witness.* $n = 15$: every group of order $15$ is cyclic ([[grp.classification.eg-order-15]]), and $15$ is not prime. It is the smallest witness, by the list up to $15$.

*Where the argument fails.* $C_a \times C_b$ is cyclic when $\gcd(a, b) = 1$ ([[grp.products.crt]]): $C_3 \times C_5 \cong C_{15}$. A non-cyclic group of order $n$ needs a repeated prime or a prime $p$ dividing $q - 1$ for another prime $q \mid n$, and $15$ has neither. The correct statement is [[grp.classification.cyclic-orders]].

<!-- unit: kind=false-statement id=grp.classification.false-exponent-three-abelian check=attacked -->
**False: "a group in which $x^3 = e$ for every $x$ is abelian."**

*Why it is tempting.* The same statement with $2$ in place of $3$ is true ([[grp.foundations.exponent-two-abelian]]), and the groups of exponent $3$ met first, $C_3$ and $C_3 \times C_3$, are abelian.

*Witness.* $H_3$, of order $27$. Its elements satisfy $(a, b, c)^3 = (0, 0, 0)$, and $(1, 0, 0)$ does not commute with $(0, 1, 0)$ ([[grp.classification.order-27.proof-centre-and-cube-map]]). No smaller witness exists: a group of exponent $3$ has no element of prime order other than $3$, so its order is a power of $3$ by Cauchy's theorem ([[grp.actions.cauchy]]), and groups of order $1$, $3$ and $9$ are abelian ([[grp.pgroups.order-p-squared]]).

*Where the argument fails.* The proof for exponent $2$ uses $x = x^{-1}$ for every $x$: then $xy = (xy)^{-1} = y^{-1} x^{-1} = yx$. With exponent $3$ the inverse of $x$ is $x^2$, not $x$, and the step has no analogue.

<!-- unit: kind=false-statement id=grp.classification.false-p-cubed-same-shape check=attacked,script -->
**False: "for every prime $p$, the two non-abelian groups of order $p^3$ look like $D_4$ and $Q_8$: one has a cyclic subgroup of index $p$ with a complement, the other has a unique subgroup of order $p$."**

*Why it is tempting.* At $p = 2$ it is exactly right: $D_4$ is $C_4 \rtimes C_2$, and $Q_8$ has a single subgroup of order $2$, $\lbrace \pm 1 \rbrace$, so no complement to any subgroup of order $4$ ([[grp.zoo.d4]], [[grp.zoo.q8]]).

*Witness.* $p = 3$. Both non-abelian groups of order $27$ are semidirect products: in $C_9 \rtimes C_3$, $\langle b \rangle$ is a complement to the normal subgroup $\langle a \rangle$; in $H_3$, the subgroup $\lbrace (a, 0, 0) \rbrace$ is a complement to the normal subgroup $\lbrace (0, b, c) \rbrace$. Neither has a unique subgroup of order $3$: $H_3$ has $13$ and $C_9 \rtimes C_3$ has $4$ ([[grp.classification.eg-order-27-invariants]]).

*Where the argument fails.* What makes $Q_8$ possible is that squaring in a group of order $8$ need not be a homomorphism: every element outside $\langle i \rangle$ squares to $-1$. For odd $p$ the $p$-th power map of a non-abelian group of order $p^3$ is a homomorphism, by the computation in [[grp.classification.order-27.proof-centre-and-cube-map]], so its kernel has at least $p^2$ elements and there are many elements of order $p$. The analogy between $p = 2$ and odd $p$ breaks at the factor $p(p-1)/2$.

<!-- unit: kind=false-statement id=grp.classification.false-all-abelian-means-cyclic check=attacked -->
**False: "if every group of order $n$ is abelian, then every group of order $n$ is cyclic."**

*Why it is tempting.* It reads like the theorem on cyclic orders with "abelian" in place of "cyclic", and it holds whenever $n$ is squarefree, since an abelian group of squarefree order is cyclic ([[grp.products.crt]]).

*Witness.* $n = 4$: both groups of order $4$ are abelian, and $V_4$ is not cyclic. Also $n = 9$, and $n = 45$, where every group is abelian ([[grp.classification.eg-order-45-and-75]]) and $C_{15} \times C_3$ is not cyclic.

*Where the argument fails.* In Step 2 of [[grp.classification.cyclic-orders.proof-minimal-counterexample]] the last step combines two cyclic groups of coprime orders. Coprimality came from $n$ being squarefree. When $p^2 \mid n$ the abelian group $C_p \times C_{n/p}$ is not cyclic, and that has nothing to do with commutativity. The orders $n$ for which every group is abelian form a larger set than those with only one group.

## Exercises

<!-- unit: kind=exercise id=x.grp.classification.orders-16-to-31-and-counting.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** How many abelian groups are there of each of the orders $36$, $40$, $45$, $48$ and $50$? List those of order $36$.

<details>
<summary>Solution</summary>

**Answer.** $4$, $3$, $2$, $5$ and $2$. Those of order $36$ are $C_4 \times C_9$, $C_2 \times C_2 \times C_9$, $C_4 \times C_3 \times C_3$ and $C_2 \times C_2 \times C_3 \times C_3$.

By [[grp.abelian.finite-structure]], a finite abelian group is a product of cyclic groups of prime power order, uniquely up to the order of the factors. Group the factors by prime: the factors for $p$ have orders $p^{k_1}, p^{k_2}, \dots$ with $k_1 + k_2 + \cdots = a_p$, where $p^{a_p}$ is the exact power of $p$ in the order. So the number of abelian groups of order $n$ is the product, over the primes $p \mid n$, of the number $\pi(a_p)$ of ways of writing $a_p$ as a sum of positive integers, without regard to order. These are $\pi(1) = 1$, $\pi(2) = 2$ ($2$ and $1 + 1$), $\pi(3) = 3$ ($3$, $2 + 1$, $1 + 1 + 1$) and $\pi(4) = 5$ ($4$, $3 + 1$, $2 + 2$, $2 + 1 + 1$, $1 + 1 + 1 + 1$).

- $36 = 2^2 \cdot 3^2$: $\pi(2) \pi(2) = 4$; the four groups pair $C_4$ or $C_2 \times C_2$ with $C_9$ or $C_3 \times C_3$.
- $40 = 2^3 \cdot 5$: $\pi(3) \pi(1) = 3$.
- $45 = 3^2 \cdot 5$: $\pi(2) \pi(1) = 2$.
- $48 = 2^4 \cdot 3$: $\pi(4) \pi(1) = 5$.
- $50 = 2 \cdot 5^2$: $\pi(1) \pi(2) = 2$.

**Techniques.** [[tech.argue-one-prime-at-a-time]].

**Where else.** The same count by primes gives the abelian groups in [[grp.classification.eg-table-16-to-31]] and in the opening pair; splitting a finite abelian group by primes is [[grp.abelian.primary-decomposition]]. Comparing these numbers with $\operatorname{gnu}(n)$ is the start of [[grp.classification.eg-why-powers-of-two]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-16-to-31-and-counting.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** The groups $S_4$, $SL_2(\mathbb{F}_3)$ and $C_2 \times A_4$ all have order $24$. Show that no two of them are isomorphic.

<details>
<summary>Solution</summary>

**Answer.** They have $9$, $1$ and $7$ elements of order $2$.

*$S_4$.* The elements of order $2$ are the $6$ transpositions and the $3$ products of two disjoint transpositions: $9$.

*$SL_2(\mathbb{F}_3)$.* Let $A \in SL_2(\mathbb{F}_3)$ with $A^2 = I$. Then $A$ satisfies $x^2 - 1 = (x - 1)(x + 1)$, a product of two different linear factors over $\mathbb{F}_3$, so $A$ is diagonalisable with eigenvalues in $\lbrace 1, -1 \rbrace$; their product is $\det A = 1$, so both are $1$ or both are $-1$, and $A = I$ or $A = -I$. So $-I$ is the only element of order $2$: $1$.

*$C_2 \times A_4$.* Write $C_2 = \lbrace e, c \rbrace$. An element $(u, v)$ has order $2$ when the least common multiple of the orders of $u$ and $v$ is $2$. In $A_4$ the elements of order dividing $2$ are $e$ and the three products of two disjoint transpositions. So the elements of order $2$ are $(e, v)$ and $(c, v)$ with $v$ one of those three, and $(c, e)$: $3 + 3 + 1 = 7$.

The number of elements of order $2$ is preserved by isomorphisms ([[grp.classification.standard-invariants]]), so the three groups are pairwise non-isomorphic.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** The same count separates $D_4$ from $Q_8$ in [[grp.classification.order-8]]. $S_4$ and $SL_2(\mathbb{F}_3)$ are also told apart by their centres (orders $1$ and $2$) and $C_2 \times A_4$ from $SL_2(\mathbb{F}_3)$ by the absence of elements of order $4$; the data sheets are [[grp.zoo.s4]] and [[grp.zoo.sl2-f3]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-16-to-31-and-counting.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Let $M$ be a normal subgroup of a group $G$ with $G/M$ cyclic of order $k$, and let $x \in G$ be such that $xM$ generates $G/M$. Put $\varphi(y) = x y x^{-1}$ for $y \in M$, an automorphism of $M$ since $M$ is normal, and $z = x^k$, which lies in $M$ since $(xM)^k = M$. Supply the missing step (2) in this proof that the multiplication of $G$ is determined by that of $M$, by $\varphi$ and by $z$.

> (1) Every element of $G$ is $y x^i$ with $y \in M$ and $0 \le i < k$, in exactly one way, because $M, Mx, \dots, Mx^{k-1}$ are the $k$ cosets of $M$, each listed once (left and right cosets of the normal subgroup $M$ agree, and $Mx^i$ corresponds to $(xM)^i$).
> (2) $\underline{\qquad\qquad}$ for every $y \in M$ and every $i \ge 0$.
> (3) Hence $(y x^i)(y' x^j) = y\, \varphi^i(y')\, x^{i + j}$.
> (4) If $i + j < k$ this is already in the form of (1). If $i + j \ge k$, then $x^{i+j} = x^k x^{i + j - k} = z\, x^{i+j-k}$, and the product is $\big(y\, \varphi^i(y')\, z\big)\, x^{i + j - k}$.
>
> So the product of any two elements, written as in (1), is computed from the multiplication of $M$, the map $\varphi$ and the element $z$.

<details>
<summary>Solution</summary>

**Answer.** Step (2) is $x^i y = \varphi^i(y)\, x^i$.

It holds for $i = 0$. If $x^i y = \varphi^i(y) x^i$, then $x^{i+1} y = x (x^i y) = x\, \varphi^i(y)\, x^i = \big(x\, \varphi^i(y)\, x^{-1}\big) x\, x^i = \varphi^{i+1}(y)\, x^{i+1}$, using $\varphi^i(y) \in M$. So it holds for every $i \ge 0$ by induction on $i$. Step (3) follows: $(y x^i)(y' x^j) = y (x^i y') x^j = y\, \varphi^i(y')\, x^i x^j$.

Two more facts belong with this rule, though the step does not need them. Conjugating $z = x^k$ by $x$ gives $z$, so $\varphi(z) = z$; and $\varphi^k(y) = x^k y x^{-k} = z y z^{-1}$. These are the two conditions under which the search in [[grp.classification.orders-16-to-31.proof-assemble]] builds a table.

**Techniques.** None from the registry. The step is the definition of $\varphi$, applied $i$ times by induction.

**Where else.** The same rule, with $M = \langle a \rangle$ cyclic and $z = e$, is part 2 of [[grp.classification.twist-determines-the-group]]; with $z \ne e$ it is used in Exercise 12 for the group with $b^2 = a^8$. In general it describes the extensions of $M$ by a cyclic group, a topic of the cluster on extensions ([[grp.extensions.extension]]).

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-16-to-31-and-counting.04 form=true-false marking=rule level=1 check=attacked -->
**Exercise 4.** True or false? Give a proof or a witness.

(a) Every group of order $561$ is cyclic.
(b) Every group of order $2015$ is cyclic.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False.

(a) $561 = 3 \cdot 11 \cdot 17$, so $\varphi(561) = 2 \cdot 10 \cdot 16 = 320 = 2^6 \cdot 5$, which shares no prime with $561$. By [[grp.classification.cyclic-orders]] every group of order $561$ is cyclic. In the form of condition 3: $561$ is squarefree, and none of $3, 11, 17$ divides $2$, $10$ or $16$.

(b) $2015 = 5 \cdot 13 \cdot 31$ and $5 \mid 30 = 31 - 1$. Build a witness. Modulo $31$, $2^5 = 32 \equiv 1$ and $2 \not\equiv 1$, so $2$ has order $5$. The rule $b^j \mapsto (a^i \mapsto a^{i 2^j})$ is then a homomorphism from $C_5 = \langle b \rangle$ to $\mathrm{Aut}(C_{31})$, and the semidirect product $C_{31} \rtimes C_5$ ([[grp.products.semidirect-product]]) has order $155$, with $b a b^{-1} = a^2 \ne a$, so it is not abelian. Then $(C_{31} \rtimes C_5) \times C_{13}$ has order $2015$ and is not abelian, so not cyclic.

**Techniques.** [[tech.build-a-semidirect-product]].

**Where else.** The construction in (b) is the general step from 1 to 2 of [[grp.classification.cyclic-orders]], in Exercise 13. Groups of order $pq$ are built the same way in [[grp.classification.eg-affine-model]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-16-to-31-and-counting.05 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 5.** Find two non-isomorphic groups of order $16$ that have the same order statistics and centres of the same order, and an invariant that separates them.

<details>
<summary>Solution</summary>

**Answer.** $C_2 \times Q_8$ and $C_4 \rtimes C_4 = \langle a, b \mid a^4 = b^4 = e,\ b a b^{-1} = a^{-1} \rangle$. Each has $3$ elements of order $2$, $12$ of order $4$, and a centre of order $4$. The set of squares $\lbrace g^2 : g \in G \rbrace$ has $2$ elements in the first and $3$ in the second.

*$C_2 \times Q_8$.* With $C_2 = \lbrace e, c \rbrace$ and $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$, an element $(u, q)$ has $(u, q)^2 = (e, q^2)$ with $q^2 \in \lbrace 1, -1 \rbrace$. So the squares are $(e, 1)$ and $(e, -1)$, two of them. The elements of order $2$ are $(c, 1)$, $(e, -1)$, $(c, -1)$; the other twelve, those with $q \ne \pm 1$, have order $4$. The centre is $C_2 \times \lbrace \pm 1 \rbrace$, of order $4$, since $Z(Q_8) = \lbrace \pm 1 \rbrace$.

*$C_4 \rtimes C_4$.* Every element is $a^i b^j$ with $0 \le i, j < 4$ ([[grp.classification.twist-determines-the-group]]), and $b^j a^i b^{-j} = a^{(-1)^j i}$. So $(a^i b^j)^2 = a^{i + (-1)^j i} b^{2j}$, which is $a^{2i} b^{2j}$ for $j$ even and $b^{2j} = b^2$ for $j$ odd. The squares are therefore $e, a^2, b^2$: three. An element has order $2$ exactly when it is not $e$ and its square is $e$: for $j$ odd the square $b^2 \ne e$, and for $j \in \lbrace 0, 2 \rbrace$ the square is $a^{2i}$, which is $e$ for $i$ even; so the elements of order $2$ are $a^2, b^2, a^2 b^2$, and the other twelve elements other than $e$ have order $4$, since every square has order at most $2$. The centre: $a^2$ and $b^2$ commute with $a$ and $b$ (as $b a^2 b^{-1} = a^{-2} = a^2$), and $a$ does not commute with $b$; the elements $a^i b^j$ with $i$ odd do not commute with $b$, and those with $j$ odd do not commute with $a$ (as $b^j a b^{-j} = a^{-1}$). So $Z = \lbrace e, a^2, b^2, a^2 b^2 \rbrace$, of order $4$.

The number of squares is an isomorphism invariant, so the groups are not isomorphic. Another pair works too: $(C_4 \times C_2) \rtimes C_2$ and $C_4 \circ D_4$ from [[grp.classification.eg-order-16-families]] both have $7$ elements of order $2$, $8$ of order $4$ and a centre of order $4$, but the centre of the second is cyclic (it contains $iI$, of order $4$) and that of the first is not.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** [[grp.classification.false-order-statistics-complete]] has the pair $C_4 \times C_4$ and $C_2 \times Q_8$, told apart by being abelian; here that is not available, since both groups are non-abelian with centres of the same order. The number of squares also separates groups in [[grp.classification.order-statistics-complete-up-to-15]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-16-to-31-and-counting.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** List the $n \le 50$ with $\gcd(n, \varphi(n)) = 1$. Then compare the list with the values of $\operatorname{gnu}(n)$ in the census of [[grp.classification.eg-census-of-small-groups]] and the value at 50 in Exercise 14. What do you notice about the even numbers on the list?

<details>
<summary>Solution</summary>

**Answer.** $1, 2, 3, 5, 7, 11, 13, 15, 17, 19, 23, 29, 31, 33, 35, 37, 41, 43, 47$: nineteen numbers. They are exactly the $n \le 50$ with $\operatorname{gnu}(n) = 1$ in the census, as [[grp.classification.cyclic-orders]] predicts. The only even one is $2$.

*The list.* Use condition 3 of the theorem: $n$ squarefree with no prime factor $p$ dividing $q - 1$ for another prime factor $q$. All primes qualify. The composite squarefree $n \le 50$ are $6, 10, 14, 15, 21, 22, 26, 30, 33, 34, 35, 38, 39, 42, 46$. Those with a factor $2$ fail, since $2$ divides $q - 1$ for every odd prime $q$. Of the odd ones: $15$ ($3 \nmid 4$, $5 \nmid 2$) passes; $21$ ($3 \mid 6$) fails; $33$ ($3 \nmid 10$) passes; $35$ ($5 \nmid 6$, $7 \nmid 4$) passes; $39$ ($3 \mid 12$) fails. Adding $1$ gives the list.

*Even numbers.* For $n > 2$ the number $\varphi(n)$ is even: if an odd prime $q$ divides $n$ then $q - 1$ divides $\varphi(n)$, and otherwise $n = 2^a$ with $a \ge 2$ and $\varphi(n) = 2^{a - 1}$. So an even $n > 2$ shares the factor $2$ with $\varphi(n)$, and there is a non-cyclic group of order $n$ (a dihedral group $D_{n/2}$, for instance).

*Comparison.* The census gives $\operatorname{gnu}(n) = 1$ at exactly these nineteen numbers up to $49$, and the script's search gives $\operatorname{gnu}(50) = 5$.

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** The same arithmetic decides cyclicity at order $pq$ in [[grp.sylow.order-pq]]. Asking which $n$ have only abelian groups leads to [[grp.classification.false-all-abelian-means-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-16-to-31-and-counting.07 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 7.** The argument below claims to show that every group of order $21$ is cyclic. Exactly one step is wrong. Which, and why?

> (1) $21 = 3 \cdot 7$, so $21$ is squarefree.
> (2) The primes dividing $21$ are $3$ and $7$, and $\varphi(21) = 2 \cdot 6 = 12$.
> (3) By the theorem on cyclic orders, every group of order $n$ is cyclic when $n$ is squarefree and no prime $p$ dividing $n$ divides $q - 1$ for a prime $q$ dividing $n$.
> (4) Take $p = 7$ and $q = 3$: $7$ does not divide $3 - 1 = 2$.
> (5) So no prime dividing $21$ divides another such prime minus $1$, and every group of order $21$ is cyclic by (1), (3) and (4).

<details>
<summary>Solution</summary>

**Answer.** Step (5).

Steps (1) to (4) are correct. Step (5) concludes from one ordered pair $(p, q) = (7, 3)$ that no pair works, but the condition must be checked for both orders. With $p = 3$ and $q = 7$, $3$ divides $7 - 1 = 6$, so the hypothesis of (3) fails. The figure in step (2) shows it too: $\gcd(21, 12) = 3$. The conclusion is false: $C_7 \rtimes C_3$, with twist $2$, is a non-abelian group of order $21$ ([[grp.classification.eg-order-21]]).

**Techniques.** None from the registry. Each step is tested against the hypotheses of the theorem it cites.

**Where else.** The order of $p$ and $q$ matters in the same way in [[grp.sylow.order-pq]], where the smaller prime must divide the larger minus $1$ for a non-abelian group to exist, and in [[grp.classification.twist-congruence]], part 4.

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-16-to-31-and-counting.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** A Sylow $3$-subgroup of $GL_3(\mathbb{F}_3)$ has order $27$. Which of the five groups of order $27$ is it?

<details>
<summary>Solution</summary>

**Answer.** $H_3$, the non-abelian group of exponent $3$.

*Order.* $|GL_3(\mathbb{F}_3)| = (3^3 - 1)(3^3 - 3)(3^3 - 9) = 26 \cdot 24 \cdot 18 = 11232 = 2^5 \cdot 3^3 \cdot 13$ ([[grp.linear.order-of-gl]]), so a Sylow $3$-subgroup has order $27$.

*A Sylow subgroup.* Let $U$ be the set of upper triangular matrices with $1$ on the diagonal. They have three free entries above the diagonal, so $|U| = 27$; products and inverses of such matrices are again such matrices, so $U$ is a subgroup, and it is a Sylow $3$-subgroup ([[grp.sylow.sylow-of-gl]]). All Sylow $3$-subgroups are conjugate, so all are isomorphic to $U$.

*$U$ is not abelian.* Let $E_{12}$ and $E_{23}$ be the matrices with a single $1$ in places $(1, 2)$ and $(2, 3)$. Then $E_{12} E_{23} = E_{13}$ and $E_{23} E_{12} = 0$, so $(I + E_{12})(I + E_{23}) = I + E_{12} + E_{23} + E_{13}$ while $(I + E_{23})(I + E_{12}) = I + E_{12} + E_{23}$.

*$U$ has exponent $3$.* Write an element as $I + N$ with $N$ strictly upper triangular; then $N^3 = 0$. As $I$ and $N$ commute, the binomial theorem gives $(I + N)^3 = I + 3N + 3N^2 + N^3 = I$, since $3 = 0$ in $\mathbb{F}_3$.

By [[grp.classification.order-27]], the only non-abelian group of order $27$ and exponent $3$ is $H_3$. (In fact $U$ is $H_3$ in coordinates: the matrix with entries $a, c$ in the first row and $b$ in the second row above the diagonal multiplies as the triples $(a, b, c)$.)

**Techniques.** [[tech.expand-one-plus-nilpotent-binomially]], [[tech.eliminate-from-a-complete-list]].

**Where else.** The comparison of orders in [[grp.sylow.sylow-of-gl]] identifies the upper unitriangular Sylow subgroup for every $p$ and $n$. The binomial step gives exponent dividing $p$ when $n\le p$, since then $N^p=0$. Identifying a group by eliminating candidates from a complete list is used throughout [[lesson.grp.classification.list-up-to-15]], for instance in [[grp.classification.eg-recognise-from-order-statistics]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-16-to-31-and-counting.09 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 9.** True or false? If $n > 1$ is odd and there is only one group of order $n$, then there are exactly two groups of order $2n$.

<details>
<summary>Solution</summary>

**Answer.** False. The smallest witness is $n = 15$: $\operatorname{gnu}(15) = 1$ and $\operatorname{gnu}(30) = 4$.

*Why it is tempting.* For $n$ an odd prime $p$ it is true: the groups of order $2p$ are $C_{2p}$ and $D_p$ ([[grp.classification.order-2p]]). The odd $n > 1$ below $15$ with one group are $3, 5, 7, 11, 13$, all prime ([[grp.classification.order-up-to-15]]).

*Witness.* $15$ is odd with $\operatorname{gnu}(15) = 1$ ([[grp.classification.eg-order-15]]), and there are four groups of order $30$: $C_{30}$, $D_{15}$, $C_5 \times S_3$, $C_3 \times D_5$ ([[grp.classification.order-30]]).

*What is true.* When every group of odd order $m$ is cyclic, the groups of order $2m$ correspond to the solutions of $t^2 \equiv 1 \pmod m$, and there are $2^k$ of them, where $k$ is the number of primes dividing $m$ ([[grp.classification.twice-odd-with-cyclic-half]]). For $m = 15$: $t \in \lbrace 1, 4, 11, 14 \rbrace$, four groups. So, among odd $n>1$ with $\operatorname{gnu}(n)=1$, the conclusion holds exactly when $n$ is prime.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The count $2^k$ comes from the Chinese remainder theorem ([[grp.products.crt]]), as in [[grp.classification.order-30.proof-through-twice-odd]]. A lower bound in the same direction, for every odd $n \ge 3$, is Exercise 11.

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-16-to-31-and-counting.10 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 10.** The lines below, put in the right order, prove that every group $G$ of order $255 = 3 \cdot 5 \cdot 17$ is cyclic, without the theorem on cyclic orders. Two lines do not belong. Give the order and name the two.

- **A.** So the image of $G$ in $\mathrm{Aut}(P)$ is trivial: $P$ lies in the centre of $G$.
- **B.** Every group of order $15$ is cyclic, so $G/Z(G)$ is cyclic, and $G$ is abelian.
- **C.** The number of subgroups of order $3$ divides $85$ and is congruent to $1$ modulo $3$, so it is $1$.
- **D.** Conjugation gives a homomorphism from $G$ to $\mathrm{Aut}(P)$, whose order is $16$; the order of the image divides both $255$ and $16$.
- **E.** The number of subgroups of order $17$ divides $15$ and is congruent to $1$ modulo $17$, so it is $1$: $G$ has a normal subgroup $P$ of order $17$.
- **F.** An abelian group of order $255$ has elements of orders $3$, $5$ and $17$; they commute, so their product has order $255$.
- **G.** As $P$ lies in the centre of $G$, the group $G/Z(G)$ is a quotient of $G/P$, which has order $15$.
- **H.** Since $17$ is the largest prime factor of $255$, the class equation puts $P$ in the centre.

<details>
<summary>Solution</summary>

**Answer.** E, D, A, G, B, F. Lines C and H do not belong.

E finds the normal subgroup $P$ ([[grp.sylow.counting]]): the divisors of $15$ are $1, 3, 5, 15$, and only $1$ is congruent to $1$ modulo $17$. D lets $G$ act on $P$ by conjugation; the image is a subgroup of $\mathrm{Aut}(P) \cong (\mathbb{Z}/17)^\times$, of order $16$ ([[grp.homs.aut-of-cyclic]]), and a quotient of $G$, so its order divides $\gcd(255, 16) = 1$. That gives A. G needs A: since $P \le Z(G)$, the map $gP \mapsto gZ(G)$ from $G/P$ onto $G/Z(G)$ is well defined, so $G/Z(G)$ is a quotient of $G/P$. B needs G: $G/P$ is cyclic by [[grp.classification.eg-order-15]], so its quotient $G/Z(G)$ is cyclic, and [[grp.cosets.quotient-by-centre-cyclic]] applies. F needs B, and finishes, with [[grp.actions.cauchy]] for the elements and [[grp.foundations.commuting-coprime-orders]] for the product.

Line C makes an invalid inference (its conclusion is true): $85 \equiv 1 \pmod 3$, so the count could be $85$ as far as the congruence goes; it is not needed anyway. Line H has no basis: the class equation does not single out the largest prime.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.rule-out-cyclic-central-quotient]].

**Where else.** The same three moves, with the largest prime factor in place of $17$, prove [[grp.sylow.order-pq]] in the cyclic case; Proof B of [[grp.classification.cyclic-orders]] uses the action on a Sylow subgroup of prime order in the same way.

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-16-to-31-and-counting.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Prove that $\operatorname{gnu}(2n) \ge \operatorname{gnu}(n) + 1$ for every odd $n \ge 3$. Does it hold for $n = 1$?

<details>
<summary>Solution</summary>

By [[grp.classification.gnu-doubling]], the groups $G \times C_2$, for $G$ running over the $\operatorname{gnu}(n)$ groups of order $n$, are pairwise non-isomorphic groups of order $2n$. Each has a non-trivial centre: if $C_2 = \lbrace e, c \rbrace$, the element $(e, c)$ commutes with everything.

The dihedral group $D_n = \langle r, s \rangle$, with $r$ of order $n$, $s$ of order $2$ and $s r s^{-1} = r^{-1}$, has order $2n$ and trivial centre when $n$ is odd and at least $3$ ([[grp.zoo.dn]]). A rotation $r^i$ with $0 < i < n$ satisfies $s r^i s^{-1} = r^{-i}$, and $r^{-i} = r^i$ would need $n \mid 2i$, impossible for odd $n$ and $0 < i < n$. A reflection $r^i s$ satisfies $r (r^i s) r^{-1} = r^{i + 1} (s r^{-1} s^{-1}) s = r^{i+1} r s = r^{i + 2} s$, which is not $r^i s$ because $r^2 \ne e$ when $n \ge 3$. So no element other than $e$ is central.

Hence $D_n$ is not isomorphic to any $G \times C_2$, and it is a group of order $2n$ beyond the $\operatorname{gnu}(n)$ products: $\operatorname{gnu}(2n) \ge \operatorname{gnu}(n) + 1$. $\blacksquare$

For $n = 1$ it fails: $\operatorname{gnu}(2) = 1 = \operatorname{gnu}(1)$, and $D_1$ is $C_2$.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** The same comparison of centres shows $D_{15} \not\cong C_2 \times G$ in [[grp.classification.order-30]]. For even $n$ the dihedral group can be a product, $D_6 \cong S_3 \times C_2$ ([[grp.classification.eg-s3-times-c2-is-d6]]), and another group must be found.

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-16-to-31-and-counting.12 form=compute marking=rule level=3 check=attacked -->
**Exercise 12.** Find, up to isomorphism, all groups of order $32$ that have an element of order $16$, and show that the groups you list are pairwise non-isomorphic.

<details>
<summary>Solution</summary>

**Answer.** Six: $C_{32}$, $C_{16} \times C_2$, $D_{16}$, $Q_{32} = \mathrm{Dic}_8$, and the two groups $\langle a, b \mid a^{16} = b^2 = e,\ b a b^{-1} = a^t \rangle$ with $t = 7$ (semidihedral, $SD_{32}$) and $t = 9$ ($M_{32}$).

*Set-up.* Let $a \in G$ have order $16$ and $A = \langle a \rangle$, of index $2$ and so normal. Take $b \notin A$. Then $b a b^{-1} = a^t$ for some $t$ ([[grp.classification.twist-congruence]], part 3), and $b^2 \in A$ since $G/A$ has order $2$; as $b^2$ commutes with $a$, part 1 of the same theorem gives $a = b^2 a b^{-2} = a^{t^2}$, so $t^2 \equiv 1 \pmod{16}$: $t \in \lbrace 1, 7, 9, 15 \rbrace$. Write $b^2 = a^s$. Since $b$ commutes with $b^2$, $a^s = b a^s b^{-1} = a^{st}$, so $s(t - 1) \equiv 0 \pmod{16}$. Replacing $b$ by $b a^i$ keeps the twist and changes the square: $(b a^i)^2 = (b a^i b^{-1}) b^2 a^i = a^{ti + s + i}$. By Exercise 3 the multiplication of $G$ is determined by $t$ and $s$.

- $t = 1$: $(ba^i)^2 = a^{s + 2i}$. If $s$ is odd, $b^2 = a^s$ has order $16$, so $b$ has order $32$ and $G \cong C_{32}$. If $s$ is even, $i = -s/2$ gives an involution $b' \notin A$ commuting with $a$, and $G \cong C_{16} \times C_2$.
- $t = 15$: $14 s \equiv 0$ forces $s \in \lbrace 0, 8 \rbrace$, and $(ba^i)^2 = a^{s + 16 i} = a^s$ for every $i$. So $s = 0$ gives $D_{16}$ and $s = 8$ gives $Q_{32}$; no choice of $b$ moves one to the other.
- $t = 7$: $6 s \equiv 0$ forces $s \in \lbrace 0, 8 \rbrace$, and $(ba^i)^2 = a^{s + 8 i}$; take $i = 0$ if $s = 0$ and $i = 1$ if $s = 8$. So $b$ can be taken of order $2$: $SD_{32}$.
- $t = 9$: $8 s \equiv 0$ forces $s$ even, and $(ba^i)^2 = a^{s + 10 i}$. As $5$ is invertible modulo $8$, the congruence $5i \equiv -s/2 \pmod 8$ has a solution, and then $s + 10i \equiv 0 \pmod{16}$. So $b$ can be taken of order $2$: $M_{32}$.

Each of the six exists by [[grp.free.metacyclic-by-generators]] (the conditions are $t^2 \equiv 1$ and $s t \equiv s$ modulo $16$).

*Distinct.* $C_{32}$ has an element of order $32$ and $C_{16} \times C_2$ is abelian without one. For the four non-abelian groups, count involutions. In each, the only involution in $A$ is $a^8$, and $(a^i b)^2 = a^i (b a^i b^{-1}) b^2 = a^{i + ti + s}$. For $D_{16}$ ($t = 15$, $s = 0$) all $16$ elements $a^i b$ are involutions: $17$ in all. For $SD_{32}$ ($t = 7$, $s = 0$), $a^{8i} = e$ for the $8$ even $i$: $9$. For $M_{32}$ ($t = 9$, $s = 0$), $a^{10 i} = e$ for $i \in \lbrace 0, 8 \rbrace$: $3$. For $Q_{32}$ ($t = 15$, $s = 8$), $a^{8} \ne e$ for every $i$: $1$. The numbers $17, 9, 3, 1$ differ.

**Techniques.** [[tech.take-an-outside-element-and-find-its-relations]], [[tech.distinguish-by-an-invariant]].

**Where else.** The same analysis at order $8$ is [[grp.classification.order-8]], and at order $16$ it gives family 3 of [[grp.classification.eg-order-16-families]]. The general result, that a $2$-group with a cyclic subgroup of index $2$ is one of these kinds, is part of the cluster on $p$-groups ([[grp.pgroups.unique-subgroup-of-order-p]] treats the case of a single involution).

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-16-to-31-and-counting.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $n \ge 1$ with $\gcd(n, \varphi(n)) > 1$. Prove that there is a group of order $n$ that is not cyclic.

<details>
<summary>Solution</summary>

Let $r$ be a prime dividing $n$ and $\varphi(n) = \prod_p p^{a_p - 1}(p - 1)$. Then $r$ divides one of the factors, so one of two cases holds.

*Case 1: $r$ divides some $p^{a_p - 1}$ with $a_p \ge 2$.* Then $p^2 \mid n$. Let $G = C_p \times C_{n/p}$, of order $n$ ([[grp.products.direct-product]]). Since $p \mid n/p$, every element $g$ of $G$ satisfies $g^{n/p} = e$: the first coordinate has order dividing $p$, which divides $n/p$, and the second has order dividing $n/p$. So no element has order $n$, and $G$ is not cyclic.

*Case 2: $r$ divides $p - 1$ for some prime $p \mid n$.* The units modulo $p$ form an abelian group of order $p - 1$, which $r$ divides, so it has an element $u$ of order $r$ by Cauchy's theorem ([[grp.actions.cauchy]]). The rule $b^j \mapsto (a^i \mapsto a^{i u^j})$ is a homomorphism from $C_r = \langle b \rangle$ to $\mathrm{Aut}(C_p)$, since $u^r \equiv 1$; let $S = C_p \rtimes C_r$ be the semidirect product ([[grp.products.semidirect-product]]). Then $b a b^{-1} = a^u \ne a$, so $S$ is not abelian, and it has order $pr$. Since $r \mid p - 1$, the primes $r$ and $p$ are different, and both divide $n$, so $pr \mid n$. Then $S \times C_{n/(pr)}$ has order $n$ and is not abelian, so it is not cyclic. $\blacksquare$

**Techniques.** [[tech.build-a-semidirect-product]].

**Where else.** This is the step from 1 to 2 of [[grp.classification.cyclic-orders]]. Case 2 at $n = pr$ is the construction of the non-abelian group of order $pq$ in [[grp.classification.eg-affine-model]], and Exercise 4(b) is an instance.

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-16-to-31-and-counting.14 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 14.** Find $\operatorname{gnu}(n)$ for $n = 33, 34, 35, 38, 39, 44, 46, 50, 51, 52$, naming for each a result of this cluster, or of the Sylow cluster, that gives it.

<details>
<summary>Solution</summary>

**Answer.**

| $n$ | $\operatorname{gnu}(n)$ | Reason |
|---|---|---|
| $33 = 3 \cdot 11$ | $1$ | $3 \nmid 10$: [[grp.classification.cyclic-orders]] |
| $34 = 2 \cdot 17$ | $2$ | [[grp.classification.order-2p]] |
| $35 = 5 \cdot 7$ | $1$ | $5 \nmid 6$ and $7 \nmid 4$: [[grp.classification.cyclic-orders]] |
| $38 = 2 \cdot 19$ | $2$ | [[grp.classification.order-2p]] |
| $39 = 3 \cdot 13$ | $2$ | $3 \mid 12$: [[grp.sylow.order-pq]] |
| $44 = 4 \cdot 11$ | $4$ | $11 \equiv 3 \pmod 4$: [[grp.classification.order-4p]] |
| $46 = 2 \cdot 23$ | $2$ | [[grp.classification.order-2p]] |
| $50 = 2 \cdot 5^2$ | $5$ | [[grp.classification.order-p-squared-q-scheme]], as below |
| $51 = 3 \cdot 17$ | $1$ | $3 \nmid 16$: [[grp.classification.cyclic-orders]] |
| $52 = 4 \cdot 13$ | $5$ | $13 \equiv 1 \pmod 4$: [[grp.classification.order-4p]] |

*Order 50.* Here $p = 5$, $q = 2$. Run 1 of the scheme takes $N$ of order $25$ and $H = C_2$, and lists the elements of order at most $2$ in $\mathrm{Aut}(N)$ up to conjugacy. For $N = C_{25}$, $\mathrm{Aut}(N) \cong (\mathbb{Z}/25)^\times$ is cyclic of order $20$, with one element of order $2$, $x \mapsto x^{-1}$: two classes, giving $C_{50}$ and $D_{25}$. For $N = C_5 \times C_5$, $\mathrm{Aut}(N) = GL_2(\mathbb{F}_5)$; a matrix $A$ with $A^2 = I$ is diagonalisable with eigenvalues $\pm 1$ (as $x^2 - 1$ has two different roots in $\mathbb{F}_5$), so up to conjugacy it is $I$, $-I$ or the diagonal matrix with entries $1, -1$: three classes, giving $C_5 \times C_5 \times C_2$, $\mathrm{Dih}(C_5 \times C_5)$ and $C_5 \times D_5$. Run 2 takes $N = C_2$, whose automorphism group is trivial, and gives only the two abelian groups again. So $\operatorname{gnu}(50) = 2 + 3 = 5$.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.classify-actions-up-to-equivalence]].

**Where else.** The orders of this exercise continue [[grp.classification.eg-table-16-to-31]]; the scheme for $p^2 q$ was run at orders $18$, $45$ and $75$ in [[lesson.grp.classification.orders-4p-and-p-squared-q]].

</details>

<!-- unit: kind=exercise id=x.grp.classification.orders-16-to-31-and-counting.15 form=explore marking=judged level=4 check=attacked -->
**Exercise 15.** Let $V = \mathbb{F}_2^r$ and $W = \mathbb{F}_2^s$, and let $\beta : V \times V \to W$ be bilinear. On the set $V \times W$ define

$$(v, w)(v', w') = (v + v',\ w + w' + \beta(v, v')) .$$

(a) Show that this makes $V \times W$ a group $G(\beta)$ of order $2^{r+s}$, that the elements $(0, w)$ are central, and that every element has order dividing $4$.
(b) Which groups of order $8$ arise as $G(\beta)$ with $r + s = 3$? Which of order $16$ with $r + s = 4$?
(c) How many maps $\beta$ are there for given $r$ and $s$? Compare the growth with the number of abelian groups of order $2^k$ and with $\operatorname{gnu}(2^k)$ for $k \le 5$. What does it suggest about why groups of order $2^k$ are so many?

<details>
<summary>Solution</summary>

(a) *Associativity.* The first coordinates add. For the second, bracketing on the left gives $w + w' + w'' + \beta(v, v') + \beta(v + v', v'')$, and on the right $w + w' + w'' + \beta(v', v'') + \beta(v, v' + v'')$. Expanding by bilinearity, both are $w + w' + w'' + \beta(v, v') + \beta(v, v'') + \beta(v', v'')$. *Identity:* $(0, 0)$, since $\beta(0, v) = \beta(v, 0) = 0$. *Inverses:* $(v, w)(v, w + \beta(v, v)) = (2v, 2w + 2\beta(v, v)) = (0, 0)$, and likewise in the other order. So $G(\beta)$ is a group with $2^r 2^s$ elements. *Centre:* $(0, w)(v, w') = (v, w + w')$ and $(v, w')(0, w) = (v, w' + w)$. *Orders:* $(v, w)^2 = (0, \beta(v, v))$, which is central of order dividing $2$, so $(v, w)^4 = (0, 0)$.

(b) *Order 8.* With $\beta = 0$ the group is $C_2^3$. With $r = 2$, $s = 1$ and $v = (v_1, v_2)$: $\beta(v, v') = v_1 v'_1$ gives $C_4 \times C_2$; $\beta(v, v') = v_1 v'_2$ gives $D_4$ (the elements $(e_1, 0)$ and $(e_2, 0)$ are involutions and their product $(e_1 + e_2, 1)$ squares to $(0, 1)$, so it has order $4$); $\beta(v, v') = v_1 v'_1 + v_1 v'_2 + v_2 v'_2$ gives $Q_8$ (the three elements $(v, 0)$ with $v \ne 0$ all square to $(0, 1)$, so $(0, 1)$ is the only involution, and a non-cyclic group of order $8$ with one involution is $Q_8$). $C_8$ never arises, by (a). So exactly four of the five groups of order $8$ arise. *Order 16.* By (a), no group with an element of order $8$ arises. The script runs through all $\beta$ with $r + s = 4$ and finds that the other eight groups of order $16$, those of exponent dividing $4$, all arise.

(c) A bilinear $\beta$ is fixed by the $r^2$ values $\beta(e_i, e_j) \in W$, each chosen freely, so there are $2^{r^2 s}$ of them. With $k = r + s$ fixed, $r^2 s$ is largest near $r = 2k/3$, $s = k/3$, where it is about $4k^3/27$. Many maps give the same group: changing bases of $V$ and of $W$, or adding to $\beta$ a map of the form $q(v + v') - q(v) - q(v')$ for a quadratic map $q : V \to W$ (which corresponds to the relabelling $(v, w) \mapsto (v, w + q(v))$), does not change the group. Restrict to maps with $\beta(e_i,e_j)=0$ for $i>j$. There are $2^{sr(r+1)/2}$ such maps. In each group mark the $r$ elements $(e_i,0)$ and the $s$ elements $(0,f_j)$ for the standard basis $f_j$ of $W$. Their squares determine the diagonal coefficients of $\beta$ and their commutators determine the strictly upper triangular coefficients, expressed in the marked $W$ basis. Thus an ordered tuple of these $k$ images under an isomorphism into a fixed group determines the map. There are at most $(2^k)^k=2^{k^2}$ possible tuples in a group of order $2^k$, so at least $2^{sr(r+1)/2-k^2}$ isomorphism types occur. Taking $r$ to be the nearest integer to $2k/3$ and $s=k-r$ gives a lower bound $2^{(2/27)k^3-O(k^2)}$. By contrast, the number of abelian groups of order $2^k$ is $1, 2, 3, 5, 7$ for $k = 1, \dots, 5$, while $\operatorname{gnu}(2^k)$ is $1, 2, 5, 14, 51$. The family $G(\beta)$ shows where the extra groups come from: a central subgroup $W$ with quotient $V$ elementary abelian, glued by a bilinear map, and the number of gluings grows like $2^{c k^3}$ while the abelian groups grow more slowly than any $c^k$ with $c>1$.

*What else a reader might find.* For an odd prime $p$ the same construction over $\mathbb{F}_p$ gives a group for every bilinear $\beta$, and by induction $(v, w)^k = (kv,\ kw + \tbinom{k}{2} \beta(v, v))$, so every element has order dividing $p$, as $p$ divides $\binom{p}{2}$: the exponent is $p$ when $r+s>0$, and $1$ when $r+s=0$. $H_3$ is the case $p = 3$, $r = 2$, $s = 1$, $\beta(v, v') = v_1 v'_2$. Over $\mathbb{F}_2$ the binomial coefficient $\binom{2}{2} = 1$ is not even, which is why exponent $4$ appears in (a).

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** The product rule of $H_3$ in [[grp.classification.order-27]] is of this shape, and so is the normal form in Proof A of that theorem. The growth rate is discussed in [[grp.classification.eg-why-powers-of-two]].

</details>

## Techniques in this lesson

- [[tech.tabulate-and-guess]]: compute a quantity for a run of cases, tabulate, and look for the pattern. Used in the opening pair and the table of orders $16$ to $31$, in Exercise 6 (which $n$ have one group) and Exercise 15 (growth of $\operatorname{gnu}(2^k)$). Elsewhere: [[x.grp.classification.list-up-to-15.15]] and the census [[grp.classification.eg-census-of-small-groups]].
- [[tech.separate-existence-completeness-distinctness]]: split a classification into existence, completeness and distinctness. Used in both proofs of [[grp.classification.order-27]] and in Exercise 12. Elsewhere: [[grp.classification.order-up-to-15.proof-assemble]], [[grp.classification.order-18]].
- [[tech.distinguish-by-an-invariant]]: separate groups by something every isomorphism preserves. Used in [[grp.classification.eg-order-27-invariants]] and Exercises 2, 5, 11 and 12. Elsewhere: [[grp.classification.order-12-five-distinct]], [[grp.classification.order-4p-distinct]].
- [[tech.take-a-minimal-counterexample]]: a smallest failing group has all proper subgroups and quotients good. Used in Proof A of [[grp.classification.cyclic-orders]]. Elsewhere: [[grp.solvable.schur-zassenhaus]], [[grp.sylow.existence]].
- [[tech.build-a-semidirect-product]]: choose $N$, $H$ and a non-trivial action. Used in Exercises 4(b) and 13. Elsewhere: [[grp.classification.eg-affine-model]], [[grp.classification.f4p]].
- [[tech.compute-with-central-commutators]]: with central commutators, $(xy)^n = x^n y^n$ times a commutator to the power $n(n-1)/2$. Used for the cube map in Proof A of [[grp.classification.order-27]] and for the normal form there. Elsewhere: [[grp.pgroups.order-p-cubed]] for every odd $p$.
- [[tech.induct-through-the-centre]]: pass to $G/Z$ for a central $Z$, use what is known there, and lift. Used in both proofs of [[grp.classification.order-27]], where $G/Z(G)$ of order $9$ is known and its generators are lifted; the outline in [[grp.classification.eg-why-powers-of-two]] runs the same move backwards. Elsewhere: [[grp.pgroups.subgroups-of-every-order]].
- [[tech.ask-for-the-converse]]: [[grp.classification.false-one-group-iff-prime]] is the converse of "a prime order has one group", tested and refuted; [[grp.classification.false-all-abelian-means-cyclic]] asks the same of a weaker hypothesis. Elsewhere: [[grp.classification.false-order-statistics-complete]].
- [[tech.eliminate-from-a-complete-list]] (proposed in this cluster): identify an unknown group from a complete list by invariants. Used in Exercise 8. Elsewhere: [[x.grp.classification.order-8.01]], [[grp.classification.eg-recognise-from-order-statistics]].
- [[tech.rule-out-cyclic-central-quotient]]: a group with cyclic quotient by a central subgroup is abelian. Used for the centre in both proofs of [[grp.classification.order-27]] and in Exercise 10. Elsewhere: [[grp.classification.nonabelian-order-8]].
- [[tech.split-cases-by-largest-element-order]]: split by the largest element order, which equals the exponent in these finite $p$-groups. Used in both proofs of [[grp.classification.order-27]] (exponent $3$ or $9$). Elsewhere: [[grp.classification.order-8.proof-largest-element-order]].
- [[tech.take-an-outside-element-and-find-its-relations]]: take $b$ outside a normal cyclic subgroup and pin down its twist and its power. Used in Proof B of [[grp.classification.order-27]] and in Exercise 12. Elsewhere: [[grp.classification.order-8]], [[grp.classification.order-4p.proof-semidirect-cases]].
- [[tech.act-on-normal-subgroup-by-automorphisms]]: let the group act on a normal subgroup and bound the image in its automorphism group. Used in Step 2 of Proof A and in Proof B of [[grp.classification.cyclic-orders]], and in Exercise 10. Elsewhere: [[grp.classification.order-30]], [[grp.sylow.order-pq]].
- [[tech.squeeze-by-coprime-divisibility]]: an order dividing two coprime numbers is $1$. Used in Step 2 of Proof A of [[grp.classification.cyclic-orders]], in Proof B, and in Exercise 10. Elsewhere: [[grp.foundations.commuting-coprime-orders]].
- [[tech.map-into-a-product-by-components]]: a homomorphism into $A \times C$ is a pair of homomorphisms. Used in Proof B of [[grp.classification.gnu-doubling]]. Elsewhere: [[grp.products.crt]].
- [[tech.list-the-possible-kernels]]: sort homomorphisms out of $X$ by their kernels. Used in Proof B of [[grp.classification.gnu-doubling]]. Elsewhere: [[grp.sylow.simple-of-order-60]], [[grp.permutations.normal-subgroups-of-sn]].
- [[tech.narrow-the-sylow-count]]: the divisors of the index congruent to $1$ modulo $p$. Used in the opening pair and Exercises 10 and 14. Elsewhere: [[grp.sylow.order-pq]], [[grp.classification.order-30.proof-by-counting]].
- [[tech.argue-one-prime-at-a-time]]: split a finite abelian group into its primary parts. Used in Exercise 1. Elsewhere: [[grp.abelian.primary-decomposition]].
- [[tech.expand-one-plus-nilpotent-binomially]]: $(I + N)^p = I + N^p$ in characteristic $p$. Used in Exercise 8. Elsewhere: [[grp.sylow.sylow-of-gl]].
- [[tech.search-the-small-groups-first]]: test a statement on the smallest cases in turn. Used in Exercise 9, where the odd orders $3, 5, 7, 11, 13$ pass and $15$ is the first failure. Elsewhere: [[grp.classification.false-same-order-isomorphic]], [[grp.classification.false-proper-subgroups-abelian]].
- [[tech.classify-actions-up-to-equivalence]]: list the semidirect products of $N$ by $H$ by listing actions up to automorphisms of $N$ and of $H$. Used at order $50$ in Exercise 14. Elsewhere: [[grp.classification.order-p-squared-q-scheme]], [[grp.classification.order-18]].

## Connections

- **What the results use.** The theorem on order $27$ uses the centre of a $p$-group ([[grp.pgroups.centre-nontrivial]]), the cyclic quotient by the centre ([[grp.cosets.quotient-by-centre-cyclic]]) and the twist theorems of [[lesson.grp.classification.orders-2p-pq-and-p-squared]]. The theorem on cyclic orders uses the automorphism group of a cyclic group ([[grp.homs.aut-of-cyclic]]) and, in Proof B only, Burnside's normal complement theorem ([[grp.extensions.burnside-normal-complement]]). The theorem on multiplying the order is cancellation ([[grp.products.cancellation]]). The census of orders $16$ and $24$ uses [[grp.sylow.no-simple-below-60]] to make the search exhaustive.
- **What they specialise and generalise.** The theorem on order $27$ is the case $p = 3$ of [[grp.pgroups.order-p-cubed]], and at $p = 2$ it changes shape ([[grp.classification.false-p-cubed-same-shape]]). The theorem on cyclic orders generalises the cyclic case of [[grp.sylow.order-pq]] and the example of order $15$ ([[grp.classification.eg-order-15]]) from two primes to any number. It can also be reached through the theorem that a group whose Sylow subgroups are all cyclic is metacyclic ([[grp.extensions.all-sylow-cyclic]]): when $\gcd(n, \varphi(n)) = 1$ the Sylow subgroups have prime order, so the group is an extension of a cyclic group by a cyclic group, and the condition forbids a non-trivial action of the one on the other, as in Step 2 of Proof A.
- **What it is easily confused with.** A squarefree order is not enough ([[grp.classification.false-squarefree-cyclic]], [[grp.classification.false-pq-cyclic]]); having only abelian groups is weaker than having only one group ([[grp.classification.false-all-abelian-means-cyclic]]); and order statistics do not separate the groups of order $27$, as they did not at order $16$ ([[grp.classification.false-order-statistics-complete]]).
- **What uses these results.** The lesson on simple groups of order at most $200$ ([[lesson.grp.classification.simple-groups-up-to-200]]) must rule out each order in turn, and an order with a single group needs no further argument to exclude non-abelian simple groups. The theorem on multiplying the order gives at once that every multiple of an order with a non-cyclic group has one too, which the arithmetic condition of the theorem on cyclic orders also shows.

## Check record

**Attack, 10 December 2026.** Two independent reviews examined all 36 units and re-derived the proofs and solutions. SageMath 10.10 with GAP 4.15.1 recomputed the finite claims. The mathematical objections and their resolutions follow.

1. Connections (error, CAS and reading): the complemented subgroup in $H_3$ is elementary abelian, not cyclic of order nine. Corrected.
2. Example on order 24 (error, CAS): twelve groups in families 2 and 3 are non-abelian, not nine. Corrected.
3. Assumption on the normal prime-index subgroup (nit): excluded the trivial group.
4. False statement on order $p^3$ (unclear): squaring need not be a homomorphism at order 8, but is in the abelian cases. Qualified.
5. Exercise 8 (gap): the binomial computation gives exponent dividing $p$ only for $n\le p$; Sylow identification uses the order comparison. Corrected.
6. Exercise 10 (unclear): line C has an invalid inference, not a false conclusion. Corrected.
7. Example on growth and Exercise 15 (gap): distinguished maps from types, supplied a bound by counting marked group generators, qualified the census observations and the partition comparison. In the odd-prime construction the exponent is $1$ in the trivial case.
8. Exercise 9 (unclear): stated the scope of the conclusion and clarified the script rule for finite exhaustive search.
9. Exercise 6 (nit): cited Exercise 14 for the value at 50.
10. Techniques, connections, Exercise 7 and cyclic orders (unclear): qualified the exponent, non-abelian simplicity, prime divisibility and cyclicity statements.

**Independent computations.** GAP confirmed the named isomorphism types, the census counts through 2000, all bilinear maps in the stated small dimensions, and finite samples of the general statements. The independent SageMath checks are `lessons/audit/cas/sage/classification-10.py` and `lessons/audit/cas/sage/classification-10-census.py`. General proofs were checked by reading, not proved by these computations.

**The rule for `script` used in this cluster.** A unit keeps `script` only when the script asserts every concrete claim it makes about named finite groups; general facts it merely cites do not take `script` away. A unit whose own statement is general (about every $n$ or $p$, about every group of an order, "no smaller witness", or a complete list resting on a classification proof, unless the finite cases are exhaustively asserted), or that proves a general claim by its own argument, is `none`. In this lesson one kind of claim needs a word: a value $\operatorname{gnu}(n)$ is a claim about every group of order $n$, but for every $n \le 52$ the script computes it by an exhaustive search (described in [[grp.classification.orders-16-to-31.proof-assemble]]) whose completeness rests on two cited facts, [[grp.sylow.no-simple-below-60]] and [[x.grp.classification.orders-16-to-31-and-counting.03]], with the correspondence theorem. Such values are treated as concrete claims asserted by the script. The theorems themselves, whose proofs are general, stay `none`.

**Units marked `script`.** The pair [[grp.classification.pair-order-15-and-order-16]]; the examples [[grp.classification.eg-table-16-to-31]], [[grp.classification.eg-order-16-families]], [[grp.classification.eg-order-24-families]] and [[grp.classification.eg-order-27-invariants]]; the false statement [[grp.classification.false-p-cubed-same-shape]]; and Exercises 1, 2, 5, 6, 8, 9 and 14. Every other unit is `none`: the four theorems and their seven proofs; [[grp.classification.eg-why-powers-of-two]] (reported growth rate); [[grp.classification.false-one-group-iff-prime]], [[grp.classification.false-exponent-three-abelian]] and [[grp.classification.false-all-abelian-means-cyclic]] (minimality claims, or claims about every group of an order resting on proofs); and Exercises 3, 4, 7, 10, 11, 12, 13 and 15 (arguments, or claims about every group of an order proved by the solution). The script still checks the instances in many of these, as listed below.

**Script.** `checks/orders_16_to_31.py`, plain Python, builds groups as multiplication tables and asserts, unit by unit:

- *The search.* For every $n \le 52$ it builds all groups with a normal subgroup of prime index from its own lists of smaller order, as in the proof of [[grp.classification.orders-16-to-31]], checks the group axioms on every table it keeps, and asserts the number of classes found: the values of the theorem for $16 \le n \le 31$, the totals $65$ and $93$, the values $1$ to $15$ of [[grp.classification.order-up-to-15]], and the values up to $49$ reported in [[grp.classification.eg-census-of-small-groups]], with $\operatorname{gnu}(50) = 5$, $\operatorname{gnu}(51) = 1$, $\operatorname{gnu}(52) = 5$. Isomorphism is decided by invariants (order, class size and number of square roots of each element, order of the derived subgroup) and, where they agree, by an explicit search for an isomorphism on a generating set.
- *The pair.* The Sylow counts and cubes modulo $5$; the five abelian groups of order $16$ and the partitions of $4$; the involution counts $9$ of $D_8$ and $1$ of $Q_{16}$; that these seven are pairwise non-isomorphic; $\gcd(15, 8) = 1$, $\gcd(16, 8) = 8$, $\varphi(5) = \varphi(8) = 4$, $\varphi(9) = 6$; $\operatorname{gnu}(16) = 14$, $\operatorname{gnu}(17) = 1$, $\operatorname{gnu}(18) = 5$, $\operatorname{gnu}(32) = 51$, and seven abelian groups of order $32$.
- *The table and the examples on orders 16, 24 and 27.* Every named group is built, has the stated order, and the named groups of each order are pairwise non-isomorphic and match the classes of the search one to one. For order $16$: the six with an element of order $8$, the non-abelian ones, that $\langle X, Z \rangle$ has order $8$ and is $D_4$, that $\langle iI \rangle$ is central of order $4$ and meets it in $\lbrace \pm I \rbrace$, that the automorphism of $C_4 \times C_2$ has order $2$, and that none of the seven groups of families 3 and 4 is a direct product of two proper subgroups (by a search over pairs of normal subgroups). For order $24$: the same for the six of family 3, that $C_2 \times D_6 \cong C_2 \times C_2 \times S_3$, that $C_3 \rtimes D_4$ with cyclic kernel is $D_{12}$, the kernel $\langle r^2, s \rangle$ of the other action, and that the fifteen order statistics are distinct. For order $27$: every entry of the table.
- *The false statements.* For [[grp.classification.false-p-cubed-same-shape]]: the complements in both groups, the normality of the subgroups named, the counts $13$ and $4$, and that $Q_8$ has one subgroup of order $2$ and no complement to a subgroup of order $4$. As instances only: $\operatorname{gnu}(n) = 1$ at $15$, $33$, $35$, $51$ and at no composite $n < 15$; that $H_3$ has exponent $3$ and is non-abelian; that every group of order $1$, $3$, $9$ is abelian (by the search); that groups of orders $4$, $9$ and $45$ are all abelian (by the search) and $V_4$, $C_3 \times C_3$ and $C_{15} \times C_3$ are not cyclic.
- *The exercises.* Exercise 1: the partition counts, the number of abelian classes the search finds at orders $36, 40, 45, 48, 50$, and the four groups of order $36$. Exercise 2: the involution counts and centres. Exercise 5: the order statistics, centres and numbers of squares of the four groups named, and the cyclic and non-cyclic centres. Exercise 6: the list of $n \le 50$ and its agreement with the search. Exercise 8: the order $11232$ of $GL_3(\mathbb{F}_3)$ by counting matrices, and that the unitriangular group has order $27$, is not abelian, has exponent $3$ and is isomorphic to $H_3$. Exercise 9: $\operatorname{gnu}(2p) = 2$ for $p = 3, 5, 7, 11, 13$, $\operatorname{gnu}(30) = 4$, and the four solutions of $t^2 \equiv 1 \pmod{15}$. Exercise 14: every value in the table, and for order $50$ the three conjugacy classes of elements of order at most $2$ in $GL_2(\mathbb{F}_5)$ and the two in $(\mathbb{Z}/25)^\times$, and that the five groups named are pairwise non-isomorphic and match the five classes of the search. As instances only, for units marked `none`: Exercise 4 (the arithmetic, that $2$ has order $5$ modulo $31$, and that $C_{31} \rtimes C_5$ is not abelian); Exercise 10 (the divisor arithmetic, $85 \equiv 1 \pmod 3$ and $\gcd(255, 16) = 1$); Exercise 11 (the inequality for odd $n \le 25$ from the search, and the centres of $D_n$ for odd $n \le 25$); Exercise 12 (the six groups of order $32$, their involution counts $17, 9, 3, 1$, that they are pairwise non-isomorphic, and that the search's $51$ classes of order $32$ contain exactly six with an element of order $16$); Exercise 13 (the two constructions for every $n \le 40$ with $\gcd(n, \varphi(n)) > 1$, each giving a non-cyclic group of order $n$); Exercise 15 (the group axioms, central $W$ and exponent dividing $4$ for every $\beta$ with $r + s \le 4$, the three maps named in (b), the four classes of order $8$ and the eight of order $16$ that arise, and the partition numbers).

What the script does not check: the proofs, the reported growth rate of Higman and Sims, and the completeness of the search beyond the argument that the lesson gives for it.

