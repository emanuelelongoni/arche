---
id: lesson.grp.abelian.finite-structure
title: "The structure theorem for finite abelian groups: uniqueness and the isomorphism test"
cluster: grp.abelian
state: draft
assumes:
  - id: grp.products.internal-product-of-many
    reason: Every decomposition in the lesson is an internal direct product of a family of subgroups, used in the form that each element is in exactly one way a product of one element from each; the step from equal elementary divisors to an isomorphism uses that such a product is isomorphic to the external product of the factors.
  - id: grp.products.direct-product
    reason: The isomorphism criterion compares a group with an external product of cyclic groups, and Exercise 11 forms products G x H and computes (x, y)^n coordinatewise.
  - id: grp.products.crt
    reason: The example of three groups of order 5400, the example after the definition of elementary divisors and Exercise 1 split a cyclic group of order mn, with m and n coprime, as C_m x C_n; the solution of Exercise 6(c) uses the same fact to show that a product of cyclic groups of pairwise coprime orders is cyclic.
  - id: grp.homs.first-isomorphism
    reason: Proof B of uniqueness for p-groups uses that the p-th power map carries P[p^k] onto the elements of order dividing p^{k-1} in P^p, with kernel P[p], to compare their sizes; Proof A of the theorem on subgroups and quotients turns an injective map out of H[p^k]/H[p^{k-1}] and a surjective map onto a quotient of powers into inequalities of orders, and its construction identifies G/N with a product of cyclic quotients; Proof B on subgroups and quotients uses it at k = 1 to bound |Q|/|Q^p| by |G|/|G^p| through a surjection of G onto Q/Q^p that kills G^p, where Q = G/H, and for k at least 2 to identify the image of G^p in G/H with the quotient of G^p by its intersection with H; Exercise 10 uses it for G/G^n.
  - id: grp.homs.correspondence
    reason: The solution of Exercise 12 matches the subgroups of index p in G with the subgroups of index p in G/G^p.
  - id: grp.foundations.order-of-element
    reason: The proof of the size of G[n] uses that z^m = e exactly when the order of z divides m; the criterion uses that g lies in G[n] exactly when its order divides n.
  - id: grp.foundations.order-of-power
    reason: Proof B of uniqueness, Proof B on subgroups and quotients, the construction in Proof A on subgroups and quotients, and the solution of Exercise 9(c) use that a power z^c of a generator of a cyclic group of order N has order N / gcd(N, c).
  - id: grp.foundations.subgroups-of-cyclic
    reason: The solution of Exercise 10 uses that a subgroup of a cyclic group is cyclic, and the false statement on decompositions with different orders says where the fact that a cyclic group has one subgroup of each order stops applying.
  - id: grp.foundations.cyclic-classification
    reason: The step from equal elementary divisors to an isomorphism uses that two cyclic groups of the same finite order are isomorphic.
  - id: grp.cosets.lagrange
    reason: The criterion uses g^{|G|} = e to recover the order of G from the sizes of the G[n]; Proof B on subgroups and quotients and the solution of Exercise 12 use that the order of a subgroup or a quotient divides the order of the group; the solution of Exercise 10(b) uses it to show that the four elements of S_3 with g^2 = e do not form a subgroup, since 4 does not divide 6.
  - id: grp.products.cancellation
    reason: Exercise 11 proves cancellation for finite abelian groups by counting, and its remark compares this with cancellation for all finite groups. Cited, not used in a proof.
  - id: grp.pgroups.elementary-abelian
    reason: The remark comparing the two proofs of uniqueness, and the solution of Exercise 12, treat a group of exponent p as a vector space over the field with p elements. This cluster does not depend on grp.pgroups, so no default proof uses it.
  - id: grp.linear.order-of-gl
    reason: The remark at the end of the solution of Exercise 15 counts the decompositions of an elementary abelian group through the number of ordered bases of a vector space over the field with p elements. Not used in a proof.
  - id: grp.series.krull-remak-schmidt
    reason: Connections names the uniqueness of the orders as a case of the Krull-Remak-Schmidt theorem, and Exercise 11 cites it for the remark on all finite groups. Not used in a proof.
  - id: grp.zoo.heisenberg-p
    reason: The Heisenberg group of order 27 is a witness for the false statement that element orders determine a group. Outside this cluster's dependencies; a witness only.
  - id: grp.zoo.q8
    reason: Q_8 x C_2 is a second witness for the same false statement, and Exercise 13 uses Q_8. Outside this cluster's dependencies; witnesses only.
techniques: [tech.study-the-nth-power-map, tech.distinguish-by-an-invariant, tech.count-elements-by-order,
             tech.argue-one-prime-at-a-time, tech.induct-on-the-order, tech.separate-existence-completeness-distinctness,
             tech.do-linear-algebra-over-fp, tech.identify-a-quotient-by-a-surjection, tech.lift-from-a-quotient,
             tech.pin-down-a-map-by-generator-images, tech.compare-sizes-to-force-equality,
             tech.count-by-successive-choices, tech.tabulate-and-guess, tech.drop-a-hypothesis,
             tech.test-against-infinite-groups]
connections:
  - from: grp.abelian.finite-structure
    rel: uses
    to: grp.abelian.primary-decomposition
    reason: The proof of the structure theorem finds the cyclic factors of p-power order inside the primary component G_p, and shows that in any decomposition those factors generate G_p, by the uniqueness of the primary decomposition.
  - from: grp.abelian.finite-structure
    rel: uses
    to: grp.abelian.p-group-product-of-cyclics
    reason: Existence in the structure theorem is existence for each primary component, which is the theorem of the lesson on abelian p-groups.
  - from: grp.abelian.type-of-p-group-unique
    rel: specialises
    to: grp.series.krull-remak-schmidt
    reason: A cyclic group of prime power order is not a direct product of two non-trivial subgroups, since any two of its non-trivial subgroups share its subgroup of order p; so a primary cyclic decomposition is a decomposition into indecomposable factors, and the Krull-Remak-Schmidt theorem says those are determined up to isomorphism and order.
  - from: grp.abelian.type-of-p-group-unique
    rel: contrasts-with
    to: grp.abelian.primary-decomposition-unique
    reason: The primary components are determined as subgroups; the cyclic factors inside them are determined only through their orders (grp.abelian.false-cyclic-decomposition-unique-as-subgroups).
  - from: grp.abelian.isomorphism-criterion
    rel: contrasts-with
    to: grp.abelian.false-order-statistics-determine-nonabelian
    reason: For two finite abelian groups the number of elements of each order decides isomorphism; C_4 x C_4 and Q_8 x C_2 have the same numbers and are not isomorphic.
  - from: grp.abelian.subgroup-and-quotient-types
    rel: illuminates
    to: grp.abelian.subgroups-and-quotients-match
    reason: Subgroups and quotients of G have the same possible types, namely those dominated by the type of G (Exercise 13), which is the matching of subgroups with quotients that duality gives by another route.
  - from: grp.abelian.invariant-factors
    rel: uses
    to: grp.abelian.finite-structure
    reason: The invariant factors are formed by multiplying together the largest elementary divisor for each prime, then the next largest, and so on; their uniqueness is the uniqueness of the elementary divisors.
checks:
  scripts: [checks/finite_structure.py]
  attack: {date: 2026-12-05, objections: 22, open: 0, note: "two rounds: round 1 read the whole lesson (2 errors, 2 gaps, 2 unclear, 11 nits; all fixed); round 2 the units changed in round 1 (1 unclear, 4 nits; all fixed)"}
---

# The structure theorem for finite abelian groups: uniqueness and the isomorphism test

Throughout, groups are written multiplicatively with identity $e$. For an abelian group $G$ and a positive integer $n$,

$$G[n] = \lbrace g \in G : g^n = e \rbrace, \qquad G^n = \lbrace g^n : g \in G \rbrace ,$$

the kernel and the image of the $n$-th power map. Both are subgroups, and $|G| = |G[n]| \cdot |G^n|$ when $G$ is finite ([[grp.abelian.power-and-torsion-subgroups]]). For a prime $p$, $G_p$ is the $p$-primary component, the set of elements of $p$-power order ([[grp.abelian.primary-component]]). To say that $G$ is the *internal direct product* of subgroups $Z_1, \dots, Z_s$ is to say that every element of $G$ is $z_1 z_2 \cdots z_s$ with $z_i \in Z_i$, in exactly one way ([[grp.products.internal-product-of-many]]); then $|G| = |Z_1| \cdots |Z_s|$.

The lessons on the primary decomposition and on abelian $p$-groups show that every finite abelian group is such a product of cyclic subgroups of prime power order. This lesson asks what in that product is determined by the group.

## Two cases first

<!-- unit: kind=pair id=grp.abelian.pair-counting-solutions check=attacked,script -->
**Two pairs of groups that the first invariants do not separate.**

*Case 1.* Let $A = C_4 \times C_4 = \langle a \rangle \times \langle b \rangle$ with $|a| = |b| = 4$, and $B = C_4 \times C_2 \times C_2 = \langle c \rangle \times \langle d \rangle \times \langle f \rangle$ with $|c| = 4$ and $|d| = |f| = 2$. Both have order $16$. In both the fourth power of every element is $e$, and $a$ and $c$ have order $4$, so both have exponent $4$. Count the solutions of $x^2 = e$. An element of $A$ is $a^i b^j$ with $i, j$ taken modulo $4$, and $(a^i b^j)^2 = a^{2i} b^{2j}$, which is $e$ exactly when $4$ divides $2i$ and $2j$, that is when $i$ and $j$ are even: $2 \times 2 = 4$ solutions. In $B$, $(c^i d^j f^l)^2 = c^{2i}$, which is $e$ exactly when $i$ is even, whatever $j$ and $l$ are: $2 \times 2 \times 2 = 8$ solutions. An isomorphism carries solutions of $x^2 = e$ to solutions, so $A$ and $B$ are not isomorphic.

*Case 2.* Let $C = C_8 \times C_2 \times C_2$ and $D = C_4 \times C_4 \times C_2$, both of order $32$. In a cyclic factor of order $8$, $4$ or $2$, exactly $2$ elements satisfy $x^2 = e$, so both $C$ and $D$ have $2 \times 2 \times 2 = 8$ solutions of $x^2 = e$. For $x^4 = e$: a cyclic group of order $8$ has $4$ solutions, one of order $4$ has $4$, one of order $2$ has $2$. So $C$ has $4 \times 2 \times 2 = 16$ solutions and $D$ has $4 \times 4 \times 2 = 32$.

The number of solutions of $x^{2^k} = e$ for $k = 0, 1, 2, 3, 4$, found coordinate by coordinate in the same way:

| Group | Orders of the factors | $k = 0$ | $k = 1$ | $k = 2$ | $k = 3$ | $k = 4$ |
|---|---|---|---|---|---|---|
| $A$ | $4, 4$ | $1$ | $4$ | $16$ | $16$ | $16$ |
| $B$ | $4, 2, 2$ | $1$ | $8$ | $16$ | $16$ | $16$ |
| $C$ | $8, 2, 2$ | $1$ | $8$ | $16$ | $32$ | $32$ |
| $D$ | $4, 4, 2$ | $1$ | $8$ | $32$ | $32$ | $32$ |

**Prompt.** In each row, divide each count by the count to its left. Each quotient is a power of $2$; how can the orders of the factors be read off these quotients? Could two different lists of orders give the same counts for every $k$?

<details>
<summary>What the two cases share</summary>

In a cyclic group of order $2^f$, the equation $x^{2^k} = e$ has $2^{\min(k, f)}$ solutions, and a product is counted coordinate by coordinate, so for a product of cyclic factors of orders $2^{f_1}, \dots, 2^{f_s}$ the count is $2$ to the power $\sum_i \min(k, f_i)$. Passing from $k - 1$ to $k$, a factor with $f_i \ge k$ adds one to the exponent and a factor with $f_i \le k - 1$ adds nothing. So the quotient is $2^{c_k}$, where $c_k$ is the number of factors of order at least $2^k$. The numbers $c_1 \ge c_2 \ge \cdots$ never rise as $k$ grows, so once one of them is $0$ all later ones are $0$.

Row $A$: quotients $4, 4, 1, 1$, so $c_1 = 2$, $c_2 = 2$, $c_3 = c_4 = 0$: two factors, both of order $4$. Row $B$: $8, 2, 1, 1$, so three factors, one of order at least $4$, none of order $8$: orders $4, 2, 2$. Row $C$: $8, 2, 2, 1$: three factors, one of order at least $4$, that one of order at least $8$, and none of order $16$ since $c_4 = 0$: orders $8, 2, 2$. Row $D$: $8, 4, 1, 1$: orders $4, 4, 2$. In every row the last quotient is $1$, so every later one is $1$ too, and the table holds all the information in the whole sequence of counts.

So the sequence of counts for all $k \ge 0$ determines the list of orders: the list has $c_k - c_{k+1}$ entries equal to $2^k$. Two different lists therefore give different sequences. A table cut off too early can hide the difference: $C_8 \times C_2 \times C_2$ and $C_{16} \times C_2 \times C_2$ both have the counts $1, 8, 16, 32$ for $k \le 3$, and differ only at $k = 4$, with $32$ against $64$. Since the counts are defined from the group alone, without any decomposition, two decompositions of one group cannot have different lists, and two groups with different lists cannot be isomorphic. Those are the uniqueness theorem and the isomorphism test below.

</details>

## Statements

<!-- unit: kind=definition id=grp.abelian.elementary-divisors check=attacked,script -->
**Definition (primary cyclic decomposition, elementary divisors, type).** Let $G$ be a finite abelian group.

1. A *primary cyclic decomposition* of $G$ is a finite family of subgroups $Z_1, \dots, Z_s$ of $G$, each cyclic of prime power order greater than $1$, such that $G$ is their internal direct product. The trivial group has one, with $s = 0$.
2. The *elementary divisors* of $G$ are the orders $|Z_1|, \dots, |Z_s|$ of the factors of a primary cyclic decomposition, listed with multiplicity and in no particular order. That a primary cyclic decomposition exists, and that the list does not depend on which one is taken, is the content of [[grp.abelian.finite-structure]]; until it is proved, the phrase means the list of a given decomposition. Since $|G| = |Z_1| \cdots |Z_s|$, the elementary divisors multiply to $|G|$.
3. For a prime $p$ and an integer $k \ge 1$, $r_{p,k}(G)$ is the number of elementary divisors of $G$ divisible by $p^k$.
4. If $G$ is a $p$-group of order $p^n$, its elementary divisors are $p^{e_1}, \dots, p^{e_m}$ with $e_1 \ge \cdots \ge e_m \ge 1$, and the list $(e_1, \dots, e_m)$ is the *type* of $G$, a partition of $n$. Then $r_{p,k}(G)$ is the number of $i$ with $e_i \ge k$.

For instance, splitting each factor of $C_{12} \times C_{18} \times C_{30}$ by [[grp.products.crt]] gives $C_4 \times C_3 \times C_2 \times C_9 \times C_2 \times C_3 \times C_5$, whose coordinate subgroups form a primary cyclic decomposition. So the elementary divisors are $4, 3, 2, 9, 2, 3, 5$; the $2$-power ones are $4, 2, 2$, so $r_{2,1} = 3$, $r_{2,2} = 1$ and $r_{2,3} = 0$.

<!-- unit: kind=theorem id=grp.abelian.size-of-killed-subgroup check=attacked -->
**Theorem (the size of $G[n]$ and of $G^n$ in a product of cyclic groups).** Let $G$ be an abelian group that is the internal direct product of cyclic subgroups $Z_1, \dots, Z_s$ of finite orders $n_1, \dots, n_s$, and let $n$ be a positive integer. Then $G[n]$ is the internal direct product of the subgroups $Z_i[n]$, $G^n$ is the internal direct product of the subgroups $Z_i^n$, and

$$|G[n]| = \prod_{i=1}^{s} \gcd(n, n_i), \qquad |G^n| = \prod_{i=1}^{s} \frac{n_i}{\gcd(n, n_i)} .$$

In particular, if every $n_i$ is a prime power, then for each prime $p$ and each $k \ge 1$

$$\frac{|G[p^k]|}{|G[p^{k-1}]|} = p^{c_k}, \qquad c_k = \text{the number of } i \text{ such that } p^k \text{ divides } n_i .$$

<!-- unit: kind=theorem id=grp.abelian.type-of-p-group-unique check=attacked -->
**Theorem (the orders of the cyclic factors of an abelian $p$-group are determined).** Let $P$ be a finite abelian $p$-group that is the internal direct product of non-trivial cyclic subgroups $Z_1, \dots, Z_m$, with $|Z_i| = p^{e_i}$. Then for every $k \ge 1$

$$\#\lbrace i : e_i \ge k \rbrace = \log_p \frac{|P[p^k]|}{|P[p^{k-1}]|} ,$$

and the right side is defined from $P$ alone. Consequently any two decompositions of $P$ into non-trivial cyclic subgroups have the same number of factors, namely $\log_p |P[p]|$, and the same orders, counted with multiplicity.

The factors must be non-trivial: a trivial factor changes the number of factors without changing anything else.

<!-- unit: kind=theorem id=grp.abelian.finite-structure check=attacked -->
**Theorem (structure of finite abelian groups).** Let $G$ be a finite abelian group.

1. *Existence.* $G$ has a primary cyclic decomposition.
2. *Uniqueness of the orders.* Any two primary cyclic decompositions of $G$ have the same orders, counted with multiplicity. Precisely, for every prime $p$ and every $k \ge 1$, the number of factors whose order is divisible by $p^k$ is

$$r_{p,k}(G) = \log_p \frac{|G[p^k]|}{|G[p^{k-1}]|} .$$

So the elementary divisors of $G$ are well defined, and they multiply to $|G|$.

*What is not determined.* The factors themselves are not. The primary components $G_p$ are determined as subgroups ([[grp.abelian.primary-decomposition-unique]]), but the cyclic factors inside a non-cyclic $G_p$ are not: $C_2 \times C_2$ has three primary cyclic decompositions ([[grp.abelian.false-cyclic-decomposition-unique]]), and even when the elementary divisors are all different the decomposition can fail to be unique ([[grp.abelian.false-cyclic-decomposition-unique-as-subgroups]]). Only the orders are determined, together with the subgroups defined from $G$ alone, such as $G_p$, $G[n]$ and $G^n$. Exercise 15 shows that the decomposition is unique exactly when every $G_p$ is cyclic.

<!-- unit: kind=theorem id=grp.abelian.isomorphism-criterion check=attacked -->
**Theorem (when two finite abelian groups are isomorphic).** Let $G$ and $H$ be finite abelian groups. The following are equivalent.

- (a) $G \cong H$.
- (b) $G$ and $H$ have the same elementary divisors, counted with multiplicity.
- (c) $|G[n]| = |H[n]|$ for every positive integer $n$.
- (d) $|G| = |H|$, and $|G[p^k]| = |H[p^k]|$ for every prime power $p^k$ with $k \ge 1$ that divides $|G|$.
- (e) For every positive integer $d$, $G$ and $H$ have the same number of elements of order $d$.

So a finite abelian group is determined up to isomorphism by its elementary divisors, and finitely many counts decide whether two finite abelian groups are isomorphic. Both groups must be abelian ([[grp.abelian.false-order-statistics-determine-nonabelian]]) and finite ([[grp.abelian.false-killed-subgroups-determine-infinite]]).

<!-- unit: kind=theorem id=grp.abelian.subgroup-and-quotient-types check=attacked -->
**Theorem (the elementary divisors of subgroups and quotients).** Let $G$ be a finite abelian group and $p$ a prime, and let the elementary divisors of $G$ that are powers of $p$ be $p^{\lambda_1}, \dots, p^{\lambda_m}$ with $\lambda_1 \ge \cdots \ge \lambda_m \ge 1$.

1. Let $H \le G$, and let the elementary divisors of $H$ that are powers of $p$ be $p^{\mu_1}, \dots, p^{\mu_l}$ with $\mu_1 \ge \cdots \ge \mu_l \ge 1$. Then $l \le m$ and $\mu_i \le \lambda_i$ for every $i \le l$. The same holds with the quotient group $G/H$ in place of $H$.
2. Conversely, let $K$ be a finite abelian group such that, for every prime $p$, the $p$-power elementary divisors of $K$ stand in the relation of part 1 to those of $G$. Then $G$ has a subgroup isomorphic to $K$ and a quotient group isomorphic to $K$.

In terms of the counts of the definition, the relation of part 1 between $H$ and $G$ says $r_{p,k}(H) \le r_{p,k}(G)$ for every $k \ge 1$ (step 4 of Proof A shows the two forms agree). Part 1 bounds the elementary divisors of $H$ and of $G/H$ by those of $G$; it does not say that those of $G/H$ are determined by those of $H$ ([[grp.abelian.false-quotient-type-determined]]).

## Proofs

<!-- unit: kind=proof id=grp.abelian.size-of-killed-subgroup.proof-count-in-each-factor of=grp.abelian.size-of-killed-subgroup check=attacked -->
**Proof of the size of $G[n]$ and $G^n$.**

*Idea.* The $n$-th power map acts on each factor separately, and in a cyclic group of order $N$ the equation $x^n = e$ has $\gcd(n, N)$ solutions.

*One cyclic factor.* Let $Z = \langle z \rangle$ have order $N$, and put $d = \gcd(n, N)$, $N = d N'$ and $n = d n'$, so that $N'$ and $n'$ are coprime. The elements of $Z$ are $z^a$ with $0 \le a < N$. By [[grp.foundations.order-of-element]], $(z^a)^n = z^{an} = e$ exactly when $N$ divides $an$, that is when $N'$ divides $a n'$, that is when $N'$ divides $a$, because $N'$ is coprime to $n'$. The multiples of $N'$ in the range $0 \le a < N$ are $0, N', 2N', \dots, (d-1)N'$. So $|Z[n]| = d$. By [[grp.abelian.power-and-torsion-subgroups]], $|Z^n| = |Z| / |Z[n]| = N / d$.

*The product.* Each $g \in G$ is $z_1 \cdots z_s$ with $z_i \in Z_i$, in exactly one way. Since $G$ is abelian, $g^n = z_1^n \cdots z_s^n$ with $z_i^n \in Z_i$. The identity is $e \cdots e$, and expressions are unique, so $g^n = e$ exactly when every $z_i^n = e$. Hence $G[n]$ is the set of products $z_1 \cdots z_s$ with $z_i \in Z_i[n]$. Such a product determines its factors, because it determines them as an element of $G$; so $G[n]$ is the internal direct product of the $Z_i[n]$ and $|G[n]| = \prod_i |Z_i[n]| = \prod_i \gcd(n, n_i)$. In the same way, $G^n$ is the set of products $z_1^n \cdots z_s^n$, that is the set of products of one element from each $Z_i^n$; these subgroups lie in the $Z_i$, so the expressions are unique, and $|G^n| = \prod_i n_i / \gcd(n, n_i)$.

*The quotient of consecutive counts.* Let every $n_i$ be a prime power. If $n_i = p^{f}$ then $\gcd(p^k, n_i) = p^{\min(k, f)}$, and if $n_i$ is a power of a prime other than $p$ then $\gcd(p^k, n_i) = 1$. So

$$\frac{|G[p^k]|}{|G[p^{k-1}]|} = p^{\sum (\min(k, f_i) - \min(k - 1, f_i))},$$

the sum running over the $i$ with $n_i = p^{f_i}$. A term is $1$ if $f_i \ge k$, since then the two minima are $k$ and $k - 1$, and $0$ if $f_i \le k - 1$, since then both minima are $f_i$. So the exponent is $c_k$. $\blacksquare$

*Uses.* [[grp.foundations.order-of-element]], [[grp.abelian.power-and-torsion-subgroups]], [[grp.products.internal-product-of-many]].
*Packaging.* Direct: compute in one factor, then multiply.

No proof by a different idea is given. The count in one cyclic factor can also be had from [[grp.foundations.subgroups-of-cyclic]], since $Z[n]$ is the subgroup of order $\gcd(n, N)$, but that is the same computation.

<!-- unit: kind=proof id=grp.abelian.type-of-p-group-unique.proof-count-killed-elements of=grp.abelian.type-of-p-group-unique check=attacked -->
**Proof A of uniqueness for $p$-groups: read the orders off the sizes of $P[p^k]$.**

*Idea.* The number of factors of order at least $p^k$ is the exponent of $|P[p^k]| / |P[p^{k-1}]|$, and $P[p^k]$ is defined without any decomposition.

By [[grp.abelian.size-of-killed-subgroup]], applied with $n_i = p^{e_i}$, for every $k \ge 1$

$$\log_p \frac{|P[p^k]|}{|P[p^{k-1}]|} = \#\lbrace i : e_i \ge k \rbrace .$$

The set $P[p^k]$ is the set of $g \in P$ with $g^{p^k} = e$, which does not refer to the $Z_i$. Let $P$ also be the internal direct product of non-trivial cyclic subgroups $W_1, \dots, W_l$ with $|W_j| = p^{f_j}$. The same computation gives $\#\lbrace j : f_j \ge k \rbrace = \log_p (|P[p^k]| / |P[p^{k-1}]|)$. So

$$\#\lbrace i : e_i \ge k \rbrace = \#\lbrace j : f_j \ge k \rbrace \qquad \text{for every } k \ge 1 .$$

The number of $i$ with $e_i = k$ exactly is $\#\lbrace i : e_i \ge k \rbrace - \#\lbrace i : e_i \ge k + 1 \rbrace$, and likewise for the $f_j$. So each value occurs equally often among the $e_i$ and among the $f_j$, which is to say the two lists of orders agree up to order. For $k = 1$, every $e_i \ge 1$, so $m = \log_p |P[p]| = l$. $\blacksquare$

*Uses.* [[grp.abelian.size-of-killed-subgroup]].
*Packaging.* Direct: an invariant of $P$ is computed in two decompositions.

<!-- unit: kind=proof id=grp.abelian.type-of-p-group-unique.proof-induct-through-pth-powers of=grp.abelian.type-of-p-group-unique check=attacked -->
**Proof B of uniqueness for $p$-groups: take $p$-th powers and induct.**

*Idea.* The kernel $P[p]$ of the $p$-th power map counts the factors, and the map carries $P[p^k]$ onto the corresponding subgroup of the smaller group $P^p$, whose factors are those of $P$ shortened by one step. So the formula for $P$ at level $k$ is the formula for $P^p$ at level $k - 1$, and an induction on $|P|$ does the rest.

We prove the formula of the statement, for every finite abelian $p$-group $P$, every decomposition of $P$ into non-trivial cyclic subgroups $Z_1, \dots, Z_m$ with $|Z_i| = p^{e_i}$, and every $k \ge 1$, by strong induction on $|P|$ ([[tech.induct-on-the-order]]).

If $|P| = 1$, then $m = 0$, because a product of integers greater than $1$ equals $1$ only when it is empty; and $P[p^k] = P[p^{k-1}] = P$, so both sides of the formula are $0$. Let $|P| > 1$, and suppose the formula holds for every decomposition of every abelian $p$-group of smaller order into non-trivial cyclic subgroups.

*Level $1$: the number of factors.* By [[grp.abelian.size-of-killed-subgroup]] with $n = p$, $|P[p]| = \prod_i \gcd(p, p^{e_i}) = p^m$, and $P[1] = \lbrace e \rbrace$. So $\log_p (|P[p]| / |P[1]|) = m = \#\lbrace i : e_i \ge 1 \rbrace$, and $m \ge 1$ because $|P| > 1$.

*The $p$-th powers.* By the same theorem, $P^p$ is the internal direct product of the subgroups $Z_i^p$. If $Z_i = \langle z_i \rangle$, then $Z_i^p = \langle z_i^p \rangle$, since $(z_i^a)^p = (z_i^p)^a$, and $z_i^p$ has order $p^{e_i} / \gcd(p, p^{e_i}) = p^{e_i - 1}$ by [[grp.foundations.order-of-power]]. So $Z_i^p$ is trivial exactly when $e_i = 1$. Leaving out the trivial factors does not change an internal direct product, so $P^p$ is the internal direct product of non-trivial cyclic subgroups of orders $p^{e_i - 1}$, one for each $i$ with $e_i \ge 2$. By [[grp.abelian.power-and-torsion-subgroups]], $|P^p| = |P| / |P[p]| = |P| / p^m < |P|$.

*One level down.* Let $j \ge 1$. The map $x \mapsto x^p$ is a homomorphism of $P$, since $P$ is abelian. It sends $P[p^j]$ into $P^p[p^{j-1}]$, the set of elements of $P^p$ whose $p^{j-1}$-th power is $e$, because $(x^p)^{p^{j-1}} = x^{p^j}$. It is onto: if $y = g^p$ lies in $P^p[p^{j-1}]$, then $g^{p^j} = y^{p^{j-1}} = e$, so $g \in P[p^j]$. Its kernel on $P[p^j]$ is $P[p]$. By [[grp.homs.first-isomorphism]],

$$|P^p[p^{j-1}]| = \frac{|P[p^j]|}{|P[p]|} \qquad \text{for every } j \ge 1 .$$

*Level $k \ge 2$.* Apply the induction hypothesis to $P^p$, with the decomposition just found, at level $k - 1 \ge 1$. The number of its factors of order at least $p^{k-1}$ is the number of $i$ with $e_i - 1 \ge k - 1$, that is with $e_i \ge k$. So, using the display with $j = k$ and $j = k - 1$,

$$\#\lbrace i : e_i \ge k \rbrace = \log_p \frac{|P^p[p^{k-1}]|}{|P^p[p^{k-2}]|} = \log_p \frac{|P[p^k]| / |P[p]|}{|P[p^{k-1}]| / |P[p]|} = \log_p \frac{|P[p^k]|}{|P[p^{k-1}]|} .$$

This proves the formula. *Consequently.* The right side is defined from $P$ alone, so a second decomposition into non-trivial cyclic subgroups $W_1, \dots, W_l$ with $|W_j| = p^{f_j}$ has $\#\lbrace j : f_j \ge k \rbrace = \#\lbrace i : e_i \ge k \rbrace$ for every $k \ge 1$. The number of $i$ with $e_i = k$ exactly is $\#\lbrace i : e_i \ge k \rbrace - \#\lbrace i : e_i \ge k + 1 \rbrace$, and likewise for the $f_j$, so the two lists of orders agree up to order; and $k = 1$ gives $m = l = \log_p |P[p]|$. $\blacksquare$

*Uses.* [[grp.abelian.size-of-killed-subgroup]] (with $n = p$ only), [[grp.foundations.order-of-power]], [[grp.abelian.power-and-torsion-subgroups]], [[grp.homs.first-isomorphism]].
*Packaging.* Strong induction on $|P|$, through $P^p$.

**Comparing the two proofs.** Proof A reads the whole list of orders off the sizes of the kernels $P[p], P[p^2], P[p^3], \dots$ at once, by one computation in each factor. Proof B computes only the kernel $P[p]$, which counts the factors, and the image $P^p$, whose list of exponents is $e_1 - 1, \dots, e_m - 1$ with the zeros dropped (each order of a factor of $P$ divided by $p$, and the resulting $1$s dropped); the fact that the $p$-th power map carries $P[p^k]$ onto $P^p[p^{k-1}]$ with kernel $P[p]$ then moves the formula down one level, and the list is peeled one layer at a time. They read different things off the decomposition (Proof A the sizes of the kernels of all the maps $x \mapsto x^{p^k}$; Proof B only the kernel and the image of the one map $x \mapsto x^p$, iterated), so they count as two ideas. Unrolled, Proof B gives a second formula: the number of factors of order at least $p^k$ is $\log_p |P^{p^{k-1}} \cap P[p]|$, since $P^{p^{k-1}}$ has one non-trivial cyclic factor for each $e_i \ge k$, and its elements of order dividing $p$ are $P^{p^{k-1}} \cap P[p]$. Proof B carries over to the theorem on subgroups and quotients (Proof B there), and Proof A to the isomorphism criterion.

Each of the groups $P[p^k] / P[p^{k-1}]$ and $P^{p^{k-1}} / P^{p^k}$ has exponent dividing $p$ (the $p$-th power of an element of $P[p^k]$ lies in $P[p^{k-1}]$, and that of an element of $P^{p^{k-1}}$ lies in $P^{p^k}$), so it is a vector space over the field with $p$ elements ([[grp.pgroups.elementary-abelian]]). Proof A says that the first has dimension $\#\lbrace i : e_i \ge k \rbrace$, and so does the second, since $|P^{p^{k-1}}| / |P^{p^k}| = |P[p^k]| / |P[p^{k-1}]|$ by $|P^n| = |P| / |P[n]|$ ([[grp.abelian.power-and-torsion-subgroups]]). That is Proof A with "$\log_p$ of the order" read as "dimension": the same idea, in the language of linear algebra. This cluster does not depend on the cluster on $p$-groups, so the default proofs compare orders.

<!-- unit: kind=proof id=grp.abelian.finite-structure.proof-prime-by-prime of=grp.abelian.finite-structure check=attacked -->
**Proof of the structure theorem: one prime at a time.**

*Idea.* Both existence and uniqueness reduce to the primary components, which are determined as subgroups; inside each, use the theorem for $p$-groups ([[tech.argue-one-prime-at-a-time]]).

*Existence.* Let $p_1, \dots, p_t$ be the primes dividing $|G|$. By [[grp.abelian.primary-decomposition]], $G$ is the internal direct product of $G_{p_1}, \dots, G_{p_t}$, and each $G_{p_j}$ is a finite abelian $p_j$-group ([[grp.abelian.primary-component]]). By [[grp.abelian.p-group-product-of-cyclics]], each $G_{p_j}$ is the internal direct product of non-trivial cyclic subgroups of $p_j$-power order. Every element of $G$ is in exactly one way a product of one element from each $G_{p_j}$, and each of those is in exactly one way a product of one element from each of its cyclic factors. So every element of $G$ is in exactly one way a product of one element from each of the cyclic factors of all the $G_{p_j}$ together: these factors form a primary cyclic decomposition of $G$. If $G$ is trivial, $t = 0$ and the decomposition is empty.

*Uniqueness.* Let $Z_1, \dots, Z_s$ be a primary cyclic decomposition of $G$. For each prime $p$ that occurs among the orders, let $P_p$ be the set of products of elements of the $Z_i$ of $p$-power order. Grouping the factors of an expression $z_1 \cdots z_s$ by prime writes every element of $G$ as a product of one element from each $P_p$; and two such products, each expanded into elements of the $Z_i$, are two expressions in the $Z_i$, so they agree. So $G$ is the internal direct product of the subgroups $P_p$, and each $P_p$ is the internal direct product of its own $Z_i$, so $|P_p|$ is a power of $p$ and $P_p$ is not trivial. By [[grp.abelian.primary-decomposition-unique]], the primes that occur are the primes dividing $|G|$, and $P_p = G_p$ for each of them. So the $Z_i$ of $p$-power order form a decomposition of $G_p$ into non-trivial cyclic subgroups, and by [[grp.abelian.type-of-p-group-unique]] their number and orders are determined by $G_p$, which is determined by $G$.

*The formula.* An element $g$ with $g^{p^k} = e$ has order dividing $p^k$, so it lies in $G_p$; hence $G[p^k] = G_p[p^k]$ for every $k \ge 0$. The factors $Z_i$ whose order is divisible by $p^k$ are the factors of $G_p$ of order at least $p^k$, and by [[grp.abelian.type-of-p-group-unique]] there are $\log_p (|G_p[p^k]| / |G_p[p^{k-1}]|) = \log_p (|G[p^k]| / |G[p^{k-1}]|)$ of them. $\blacksquare$

*Uses.* [[grp.abelian.primary-decomposition]], [[grp.abelian.primary-component]], [[grp.abelian.p-group-product-of-cyclics]], [[grp.abelian.primary-decomposition-unique]], [[grp.abelian.type-of-p-group-unique]].
*Packaging.* Direct, one prime at a time.

The formula can also be had without the uniqueness of the primary decomposition: [[grp.abelian.size-of-killed-subgroup]] applies to the whole decomposition $Z_1, \dots, Z_s$ at once, and a factor whose order is a power of a prime other than $p$ contributes $\gcd(p^k, n_i) = 1$. That is Proof A for $p$-groups with the primes left mixed, so the same idea; no proof of existence by a different idea is given here, since existence is the work of the two lessons before this one.

<!-- unit: kind=proof id=grp.abelian.isomorphism-criterion.proof-cycle-of-implications of=grp.abelian.isomorphism-criterion check=attacked -->
**Proof of the isomorphism criterion.**

*Idea.* An isomorphism preserves the orders of elements; the orders of elements give the sizes $|G[n]|$; the sizes give the elementary divisors; and the elementary divisors give the group.

*(a) implies (e).* Let $\varphi : G \to H$ be an isomorphism. For $g \in G$ and $m \ge 1$, $\varphi(g)^m = \varphi(g^m)$, and this is $e$ exactly when $g^m = e$, because $\varphi$ is injective. So $\varphi(g)$ has the same order as $g$, and $\varphi$, being a bijection, matches the elements of order $d$ in $G$ with those in $H$.

*(e) implies (c).* By [[grp.foundations.order-of-element]], $g^n = e$ exactly when the order of $g$ divides $n$. So $|G[n]| = \sum_{d \mid n} N_G(d)$, where $N_G(d)$ is the number of elements of $G$ of order $d$, and likewise for $H$. The two sums agree term by term ([[tech.count-elements-by-order]]).

*(c) implies (d).* By [[grp.cosets.lagrange]], $g^{|G|} = e$ for every $g \in G$, so $G[|G|] = G$. Taking $n = |G|$ in (c) gives $|G| = |H[\,|G|\,]| \le |H|$, and taking $n = |H|$ gives $|H| \le |G|$. So $|G| = |H|$, and the rest of (d) is a case of (c).

*(d) implies (b).* Let $p$ be a prime and $k \ge 1$. If $p^k$ divides $|G|$, then so does $p^{k-1}$, and (d) gives $|G[p^j]| = |H[p^j]|$ for $j = k$ and $j = k - 1$ (for $j = 0$ both sides are $1$). By [[grp.abelian.finite-structure]], $r_{p,k}(G) = r_{p,k}(H)$. If $p^k$ does not divide $|G| = |H|$, then no elementary divisor of $G$ or of $H$ is divisible by $p^k$, because they multiply to $|G|$; so $r_{p,k}(G) = 0 = r_{p,k}(H)$. The number of elementary divisors equal to $p^k$ is $r_{p,k} - r_{p,k+1}$, so $G$ and $H$ have the same elementary divisors.

*(b) implies (a).* Let $q_1, \dots, q_s$ be the common list. By [[grp.abelian.finite-structure]] choose primary cyclic decompositions $G = \langle g_1 \rangle \times \cdots \times \langle g_s \rangle$ and $H = \langle h_1 \rangle \times \cdots \times \langle h_s \rangle$, numbered so that $|g_i| = |h_i| = q_i$; this is possible because the two lists of orders agree up to order. By [[grp.products.internal-product-of-many]], $G$ is isomorphic to the external product of the $\langle g_i \rangle$, and $H$ to that of the $\langle h_i \rangle$. By [[grp.foundations.cyclic-classification]], $\langle g_i \rangle \cong C_{q_i} \cong \langle h_i \rangle$, and isomorphisms of the factors, applied coordinate by coordinate, give an isomorphism of the external products ([[grp.products.direct-product]]). So $G \cong C_{q_1} \times \cdots \times C_{q_s} \cong H$. Exercise 8 writes this isomorphism out. $\blacksquare$

*Uses.* [[grp.foundations.order-of-element]], [[grp.cosets.lagrange]], [[grp.abelian.finite-structure]], [[grp.products.internal-product-of-many]], [[grp.foundations.cyclic-classification]], [[grp.products.direct-product]].
*Packaging.* A cycle of implications, (a) to (e) to (c) to (d) to (b) to (a).

No proof by a different idea is given. The step from (d) to (b) can be made with either proof of uniqueness. With Proof B it becomes an induction on the order from (c) to (b), after which (b) implies (a) as above. The $p$-th power map sends $G[pn]$ onto $G^p \cap G[n] = G^p[n]$ with kernel $G[p]$ (if $y = g^p$ lies in $G[n]$ then $g^{pn} = e$), so $|G^p[n]| = |G[pn]| / |G[p]|$, and equal counts for $G$ and $H$ pass to $G^p$ and $H^p$. The induction is on $|G|$. By the step (c) implies (d), $|G| = |H|$. If $|G| = 1$, both groups are trivial and both lists of elementary divisors are empty. Otherwise let $p$ be a prime dividing $|G|$. Some elementary divisor of $G$ is a power of $p$, because they multiply to $|G|$, so $|G[p]| \ge p$ by fact (i) in Proof B on subgroups and quotients, and $|G^p| = |G| / |G[p]| < |G|$ by [[grp.abelian.power-and-torsion-subgroups]]; so by induction $G^p$ and $H^p$ have the same elementary divisors. Taking $p$-th powers lowers each $p$-power elementary divisor by one step, drops those equal to $p$, and leaves the others unchanged (fact (ii) in Proof B on subgroups and quotients), so $G$ and $H$ have the same $p$-power elementary divisors of order at least $p^2$; and $|G[p]| = |H[p]|$ says they have the same number of $p$-power elementary divisors. So the $p$-power elementary divisors agree, one prime at a time, which is (b).

<!-- unit: kind=proof id=grp.abelian.subgroup-and-quotient-types.proof-kernels-and-images-of-powers of=grp.abelian.subgroup-and-quotient-types check=attacked -->
**Proof A of the theorem on subgroups and quotients: kernels for subgroups, images for quotients.**

*Idea.* For a subgroup, compare kernels of power maps: $H[p^k] / H[p^{k-1}]$ sits inside $G[p^k] / G[p^{k-1}]$. For a quotient, compare images: $G^{p^{k-1}} / G^{p^k}$ maps onto the corresponding group for $G/H$. A short lemma turns the resulting inequalities of counts into the termwise comparison, and an explicit construction gives the converse.

*Step 1: two formulas for $r_{p,k}$.* For a finite abelian group $X$ and $k \ge 1$, [[grp.abelian.finite-structure]] gives $r_{p,k}(X) = \log_p (|X[p^k]| / |X[p^{k-1}]|)$. Since $|X^n| = |X| / |X[n]|$ for every $n$ ([[grp.abelian.power-and-torsion-subgroups]]), also

$$r_{p,k}(X) = \log_p \frac{|X^{p^{k-1}}|}{|X^{p^k}|} .$$

*Step 2: subgroups.* Let $H \le G$ and $k \ge 1$. The quotient map $G[p^k] \to G[p^k] / G[p^{k-1}]$, restricted to the subgroup $H[p^k]$ of $G[p^k]$, has kernel $H[p^k] \cap G[p^{k-1}]$, the set of elements of $H$ whose $p^{k-1}$-th power is $e$, which is $H[p^{k-1}]$. By [[grp.homs.first-isomorphism]], $H[p^k] / H[p^{k-1}]$ is isomorphic to a subgroup of $G[p^k] / G[p^{k-1}]$, so its order is at most the order of that group. By Step 1, $r_{p,k}(H) \le r_{p,k}(G)$.

*Step 3: quotients.* Let $Q = G/H$ and let $\pi : G \to Q$ be the quotient map. For $n \ge 1$, $\pi(g^n) = \pi(g)^n$ and $\pi$ is onto, so $\pi(G^n) = Q^n$. Hence the composite of $\pi$, restricted to $G^{p^{k-1}}$, with the quotient map $Q^{p^{k-1}} \to Q^{p^{k-1}} / Q^{p^k}$ is onto, and it sends $G^{p^k}$ into $Q^{p^k}$, that is to the identity. By [[grp.homs.first-isomorphism]], $Q^{p^{k-1}} / Q^{p^k}$ is isomorphic to $G^{p^{k-1}} / L$, where the kernel $L$ contains $G^{p^k}$. So $|Q^{p^{k-1}}| / |Q^{p^k}| = |G^{p^{k-1}}| / |L| \le |G^{p^{k-1}}| / |G^{p^k}|$, and by Step 1, $r_{p,k}(Q) \le r_{p,k}(G)$.

*Step 4: from counts to termwise comparison.* Lemma: let $\lambda_1 \ge \cdots \ge \lambda_m \ge 1$ and $\mu_1 \ge \cdots \ge \mu_l \ge 1$ be integers with $\#\lbrace i : \mu_i \ge k \rbrace \le \#\lbrace i : \lambda_i \ge k \rbrace$ for every $k \ge 1$. Then $l \le m$ and $\mu_i \le \lambda_i$ for every $i \le l$. Indeed, $k = 1$ gives $l \le m$. Suppose $\mu_i > \lambda_i$ for some $i \le l$, and put $k = \mu_i$. Then $\mu_1, \dots, \mu_i$ are all at least $k$, so $\#\lbrace j : \mu_j \ge k \rbrace \ge i$; and $\lambda_j \le \lambda_i < k$ for every $j \ge i$, so $\#\lbrace j : \lambda_j \ge k \rbrace \le i - 1$. That contradicts the hypothesis. Conversely, if $l \le m$ and $\mu_i \le \lambda_i$ for every $i \le l$, then every $i$ with $\mu_i \ge k$ also has $\lambda_i \ge k$, so the counts compare. Apply the lemma with the $\lambda_i$ of $G$ and the $\mu_i$ of $H$, or of $G/H$: the counts are $r_{p,k}(G)$ and $r_{p,k}(H)$, or $r_{p,k}(G/H)$, so Steps 2 and 3 prove part 1.

*Step 5: the converse, by construction.* Fix a primary cyclic decomposition of $G$, and for each prime $p$ number its factors of $p$-power order $Z_{p,1}, \dots, Z_{p,m_p}$, with $Z_{p,i} = \langle z_{p,i} \rangle$ of order $p^{\lambda_{p,i}}$ and $\lambda_{p,1} \ge \lambda_{p,2} \ge \cdots$. Let the $p$-power elementary divisors of $K$ be $p^{\mu_{p,1}} \ge \cdots \ge p^{\mu_{p,l_p}}$; by hypothesis $l_p \le m_p$ and $\mu_{p,i} \le \lambda_{p,i}$. Put $\mu_{p,i} = 0$ for $l_p < i \le m_p$.

For a subgroup, let $Y_{p,i} = \langle z_{p,i}^{c} \rangle$ with $c = p^{\lambda_{p,i} - \mu_{p,i}}$. By [[grp.foundations.order-of-power]] it has order $p^{\lambda_{p,i}} / c = p^{\mu_{p,i}}$, and it lies in $Z_{p,i}$. Let $S$ be the set of products of one element from each $Y_{p,i}$. Since $G$ is abelian and each $Y_{p,i}$ is a subgroup, $S$ is a subgroup: the product of two such products, and the inverse of one, is again a product of one element from each $Y_{p,i}$. Since the $Z_{p,i}$ are the factors of an internal direct product and $Y_{p,i} \le Z_{p,i}$, each element of $S$ is such a product in exactly one way. So $S$ is the internal direct product of the $Y_{p,i}$. Its non-trivial factors are cyclic of orders $p^{\mu_{p,i}}$ for $i \le l_p$, which are the elementary divisors of $K$. By [[grp.abelian.isomorphism-criterion]], $S \cong K$.

For a quotient, let $N_{p,i} = \langle z_{p,i}^{d} \rangle$ with $d = p^{\mu_{p,i}}$, and let $N$ be the internal direct product of the $N_{p,i}$, formed in the same way. Define $f$ from $G$ to the external product of the groups $Z_{p,i} / N_{p,i}$ by sending an element to the cosets of its components. Components multiply when elements do, so $f$ is a homomorphism; it is onto, because every family of components occurs; and its kernel is the set of elements all of whose components lie in the $N_{p,i}$, which is $N$. By [[grp.homs.first-isomorphism]], $G/N$ is isomorphic to the product of the $Z_{p,i} / N_{p,i}$ ([[tech.identify-a-quotient-by-a-surjection]]). Each $Z_{p,i} / N_{p,i}$ is cyclic, generated by the coset of $z_{p,i}$, of order $|Z_{p,i}| / |N_{p,i}| = p^{\lambda_{p,i}} / p^{\lambda_{p,i} - \mu_{p,i}} = p^{\mu_{p,i}}$. So $G/N$ is isomorphic to a product of cyclic groups whose non-trivial orders are the elementary divisors of $K$, and by [[grp.abelian.isomorphism-criterion]], $G/N \cong K$. $\blacksquare$

*Uses.* [[grp.abelian.finite-structure]], [[grp.abelian.power-and-torsion-subgroups]], [[grp.homs.first-isomorphism]], [[grp.foundations.order-of-power]], [[grp.abelian.isomorphism-criterion]].
*Packaging.* Direct; the lemma in Step 4 by contradiction; part 2 by construction.

<!-- unit: kind=proof id=grp.abelian.subgroup-and-quotient-types.proof-induct-through-pth-powers of=grp.abelian.subgroup-and-quotient-types check=attacked -->
**Proof B of part 1 of the theorem on subgroups and quotients: take $p$-th powers and induct.**

*Idea.* At the first level the claim is that $G[p]$ is at least as large for $G$ as for $H$ and for $G/H$. Passing to $p$-th powers lowers every level by one, and $H^p \le G^p$ while $(G/H)^p$ is a quotient of $G^p$; so induct on $|G|$.

Fix the prime $p$. Two facts about a finite abelian group $X$, both from a primary cyclic decomposition $X = Z_1 \times \cdots \times Z_s$ and [[grp.abelian.size-of-killed-subgroup]]:

- (i) $r_{p,1}(X) = \log_p |X[p]|$, since $|X[p]| = \prod_i \gcd(p, |Z_i|)$ and each factor of $p$-power order contributes $p$, each other factor $1$.
- (ii) $r_{p,k}(X^p) = r_{p,k+1}(X)$ for $k \ge 1$. Indeed $X^p$ is the internal direct product of the $Z_i^p$. A factor of order $p^f$ becomes cyclic of order $p^{f-1}$ ([[grp.foundations.order-of-power]]), and a factor of order a power of another prime $q$ is unchanged, because $\gcd(p, |Z_i|) = 1$ gives $|Z_i^p| = |Z_i|$. Leaving out the trivial factors gives a primary cyclic decomposition of $X^p$ in which the factors of order divisible by $p^k$ come from the factors of $X$ of order divisible by $p^{k+1}$.

We prove, by strong induction on $|G|$, that $r_{p,k}(H) \le r_{p,k}(G)$ and $r_{p,k}(G/H) \le r_{p,k}(G)$ for every subgroup $H$ of $G$ and every $k \ge 1$ ([[tech.induct-on-the-order]]). Write $Q = G/H$ and $\pi : G \to Q$ for the quotient map.

*If $p$ does not divide $|G|$.* Then $p$ divides neither $|H|$ nor $|Q|$, which divide $|G|$ by [[grp.cosets.lagrange]]. A finite abelian group $X$ with $r_{p,1}(X) \ge 1$ has an elementary divisor divisible by $p$, so $p$ divides $|X|$. So all the counts are $0$.

*If $p$ divides $|G|$.* Some elementary divisor of $G$ is divisible by $p$, so $|G[p]| \ge p$ by (i), and $|G^p| = |G| / |G[p]| < |G|$ by [[grp.abelian.power-and-torsion-subgroups]].

For $k = 1$: $H[p] \le G[p]$, so $r_{p,1}(H) \le r_{p,1}(G)$ by (i). For $Q$: $|Q[p]| = |Q| / |Q^p|$ by [[grp.abelian.power-and-torsion-subgroups]]; the composite of $\pi$ with the quotient map $Q \to Q / Q^p$ is onto and kills $G^p$, because $\pi(G^p) = Q^p$; so by [[grp.homs.first-isomorphism]], $|Q| / |Q^p| \le |G| / |G^p| = |G[p]|$. By (i), $r_{p,1}(Q) \le r_{p,1}(G)$.

For $k \ge 2$: $H^p$ is a subgroup of $G^p$, and $\pi$ restricted to $G^p$ maps onto $Q^p$ with kernel $G^p \cap H$, so $Q^p \cong G^p / (G^p \cap H)$ by [[grp.homs.first-isomorphism]]. Since $|G^p| < |G|$, the induction hypothesis gives $r_{p,k-1}(H^p) \le r_{p,k-1}(G^p)$ and $r_{p,k-1}(Q^p) \le r_{p,k-1}(G^p)$. By (ii) these say $r_{p,k}(H) \le r_{p,k}(G)$ and $r_{p,k}(Q) \le r_{p,k}(G)$.

The lemma of Step 4 of Proof A turns these inequalities into part 1. Part 2 is proved by the construction of Step 5 of Proof A; the two proofs differ only in part 1. $\blacksquare$

*Uses.* [[grp.abelian.finite-structure]], [[grp.abelian.size-of-killed-subgroup]], [[grp.foundations.order-of-power]], [[grp.cosets.lagrange]], [[grp.abelian.power-and-torsion-subgroups]], [[grp.homs.first-isomorphism]], and Steps 4 and 5 of [[grp.abelian.subgroup-and-quotient-types.proof-kernels-and-images-of-powers]].
*Packaging.* Strong induction on $|G|$, for one prime at a time.

**Comparing the two proofs.** Proof A works at every level $k$ at once and shows the duality plainly: subgroups are controlled by the kernels $G[p^k]$, through an injective map, and quotients by the images $G^{p^k}$, through a surjective map. Proof B needs only the first level, where the same two maps appear with $k = 1$, and gets the higher levels by passing to $p$-th powers; it is the induction of Proof B of uniqueness, carried from one group to a group and its subgroups and quotients. A third route handles subgroups alone. The remark after the proofs of uniqueness gives $r_{p,k}(X) = \log_p |X^{p^{k-1}} \cap X[p]|$ for a $p$-group, and it holds for every finite abelian group $X$: if $X$ is the internal direct product of cyclic subgroups $Z_i$ of prime power orders $n_i$, then by [[grp.abelian.size-of-killed-subgroup]] $X^{p^{k-1}}$ is the internal direct product of the cyclic subgroups $Z_i^{p^{k-1}}$, of orders $n_i / \gcd(p^{k-1}, n_i)$, and the same theorem with $n = p$ shows that its elements of order dividing $p$, which form $X^{p^{k-1}} \cap X[p]$, number $p$ to the power of the number of those orders divisible by $p$, that is of the $i$ with $p^k$ dividing $n_i$. Then $H^{p^{k-1}} \cap H[p] \le G^{p^{k-1}} \cap G[p]$ gives the bound for $H$ in one line; the one-line comparison does not carry over to quotients, because an element of order $p$ in $G/H$ need not be the image of an element of order $p$ in $G$ (in $C_4 = \langle x \rangle$ modulo $\langle x^2 \rangle$, the coset $x\langle x^2 \rangle = \lbrace x, x^3 \rbrace$ has order $2$ while both its elements have order $4$). The character group of [[grp.abelian.dual-group]] exchanges subgroups and quotients, and gives the bound for quotients from the bound for subgroups.

## Examples and false neighbours

<!-- unit: kind=example id=grp.abelian.eg-three-products-of-order-5400 check=attacked,script -->
**Example (deciding isomorphism by splitting into prime powers).** Let

$$G_1 = C_6 \times C_{20} \times C_{45}, \qquad G_2 = C_{10} \times C_{60} \times C_9, \qquad G_3 = C_{15} \times C_{30} \times C_{12} .$$

Each has order $6 \cdot 20 \cdot 45 = 10 \cdot 60 \cdot 9 = 15 \cdot 30 \cdot 12 = 5400$. Split each cyclic factor into factors of prime power order by [[grp.products.crt]], which gives $C_{mn} \cong C_m \times C_n$ when $m$ and $n$ are coprime:

- $G_1$: $C_6 \cong C_2 \times C_3$, $C_{20} \cong C_4 \times C_5$, $C_{45} \cong C_9 \times C_5$. Elementary divisors $2, 4$; $3, 9$; $5, 5$.
- $G_2$: $C_{10} \cong C_2 \times C_5$, $C_{60} \cong C_4 \times C_3 \times C_5$, $C_9$. Elementary divisors $2, 4$; $3, 9$; $5, 5$.
- $G_3$: $C_{15} \cong C_3 \times C_5$, $C_{30} \cong C_2 \times C_3 \times C_5$, $C_{12} \cong C_4 \times C_3$. Elementary divisors $2, 4$; $3, 3, 3$; $5, 5$.

By [[grp.abelian.isomorphism-criterion]], $G_1 \cong G_2$ and $G_3$ is isomorphic to neither. A count shows the difference at once: by [[grp.abelian.size-of-killed-subgroup]], $|G_1[3]| = \gcd(3, 6) \gcd(3, 20) \gcd(3, 45) = 3 \cdot 1 \cdot 3 = 9$, while $|G_3[3]| = 3 \cdot 3 \cdot 3 = 27$. Collecting the largest elementary divisor for each prime, then the next largest, gives $G_1 \cong C_{180} \times C_{30}$, the form studied in [[grp.abelian.invariant-factors]].

<!-- unit: kind=example id=grp.abelian.eg-no-c4-x-c4-in-c8-x-c2-x-c2 check=attacked,script -->
**Example (a group whose order and exponent divide, but which is not a subgroup).** Let $G = C_8 \times C_2 \times C_2 = \langle x \rangle \times \langle y \rangle \times \langle w \rangle$ with $|x| = 8$, and $K = C_4 \times C_4$. The order $16$ of $K$ divides the order $32$ of $G$, and the exponent $4$ of $K$ divides the exponent $8$ of $G$. Yet $G$ has no subgroup isomorphic to $K$, and no quotient isomorphic to $K$.

By [[grp.abelian.subgroup-and-quotient-types]]: the type of $G$ is $(3, 1, 1)$ and that of $K$ is $(2, 2)$, and $2 > 1$ in the second place. Directly, with the formula in the remark comparing the two proofs of uniqueness, which counts the factors of order at least $p^k$ as $\log_p |X^{p^{k-1}} \cap X[p]|$: $G^2 = \langle x^2 \rangle$ is cyclic of order $4$ (squares in the factors $\langle y \rangle$ and $\langle w \rangle$ are trivial), so $G^2 \cap G[2] = \langle x^4 \rangle$ has order $2$. In $K$, $K^2$ is the product of the two subgroups of order $2$ of the factors, so $K^2 \cap K[2] = K^2$ has order $4$. A subgroup $H \cong K$ of $G$ would have $H^2 \cap H[2]$ of order $4$ inside $G^2 \cap G[2]$, of order $2$. For a quotient $Q \cong K$, Step 3 of Proof A gives $|Q^2| / |Q^4| \le |G^2| / |G^4| = 4 / 2 = 2$, but $|K^2| / |K^4| = 4 / 1 = 4$.

<!-- unit: kind=false-statement id=grp.abelian.false-cyclic-decomposition-unique-as-subgroups check=attacked,script -->
**False: "if the elementary divisors of a finite abelian group are all different, its primary cyclic decomposition is unique as a set of subgroups."**

*Why it is tempting.* In $C_2 \times C_2$ the three decompositions come from interchangeable factors of equal order ([[grp.abelian.false-cyclic-decomposition-unique]]). When the orders differ, each factor seems to be pinned down by its order, and the primary components are unique as subgroups ([[grp.abelian.primary-decomposition-unique]]).

*Witness.* $G = C_4 \times C_2 = \langle x \rangle \times \langle y \rangle$ with $|x| = 4$ and $|y| = 2$; its elementary divisors $4$ and $2$ are different. Its cyclic subgroups of order $4$ are $\langle x \rangle = \lbrace e, x, x^2, x^3 \rbrace$ and $\langle xy \rangle = \lbrace e, xy, x^2, x^3 y \rbrace$, and its subgroups of order $2$ not contained in them are $\langle y \rangle$ and $\langle x^2 y \rangle$. Each of the four pairs $\lbrace \langle x \rangle, \langle y \rangle \rbrace$, $\lbrace \langle x \rangle, \langle x^2 y \rangle \rbrace$, $\lbrace \langle xy \rangle, \langle y \rangle \rbrace$, $\lbrace \langle xy \rangle, \langle x^2 y \rangle \rbrace$ meets only in $e$ and has $4 \cdot 2 = 8$ products, so each is a decomposition. Not even the factor of largest order is determined. A count by computer of the decompositions into two cyclic factors gives: $C_8 \times C_2$, $4$; $C_8 \times C_4$, $16$; $C_9 \times C_3$, $9$; and for comparison $C_4 \times C_4$, $12$; $C_3 \times C_3$, $6$; and $C_2 \times C_2 \times C_2$ has $28$ decompositions into three. Exercise 15 finds the general count.

*Where the argument fails.* "Pinned down by its order" assumes that $G$ has only one cyclic subgroup of each order. That holds inside a cyclic group ([[grp.foundations.subgroups-of-cyclic]]), and it is why the decomposition is unique when every $G_p$ is cyclic (the cyclic case in [[grp.abelian.primary-decomposition-unique]]). Here $G_2 = G$ is not cyclic, and it has two cyclic subgroups of order $4$.

*What is determined.* Every subgroup defined from $G$ alone, without choices. In $C_4 \times C_2$, $G^2 = \langle x^2 \rangle$ and $G[2] = \lbrace e, x^2, y, x^2 y \rbrace$. So whichever decomposition is taken, its factor of order $4$ meets $G[2]$ in exactly $G^2 = \langle x^2 \rangle$: the factors move, the subgroups $G[2^k]$ and $G^{2^k}$ do not.

<!-- unit: kind=false-statement id=grp.abelian.false-same-order-and-exponent-isomorphic check=attacked,script -->
**False: "two finite abelian groups with the same order and the same exponent are isomorphic."**

*Why it is tempting.* It holds for every order below $16$, and for cyclic groups the exponent is the order.

*Witness.* Case 1 of the opening pair: $C_4 \times C_4$ and $C_4 \times C_2 \times C_2$ have order $16$ and exponent $4$, and $4$ against $8$ solutions of $x^2 = e$.

*No smaller witness.* The exponent of a finite abelian group is the least common multiple of its elementary divisors: an element $z_1 \cdots z_s$ of a primary cyclic decomposition has $(z_1 \cdots z_s)^n = e$ exactly when every $z_i^n = e$, and a generator of each factor has order that factor's order. So the largest power of $p$ dividing the exponent is the largest $p$-power elementary divisor. If two finite abelian groups with the same order and exponent are not isomorphic, then by [[grp.abelian.isomorphism-criterion]] some prime $p$ has different $p$-power elementary divisors in the two groups. Their types are then two different partitions of the same $n$, where $p^n$ is the largest power of $p$ dividing the order, with the same largest part. The partitions of $1$, $2$, $3$ are $(1)$; $(2), (1, 1)$; $(3), (2, 1), (1, 1, 1)$, and no two partitions of the same number in this list share a largest part. So $n \ge 4$ and the order is at least $2^4 = 16$.

*Where the argument fails.* The exponent records only the largest elementary divisor for each prime. The counts $|G[p^k]|$ for all $k$ record all of them.

<!-- unit: kind=false-statement id=grp.abelian.false-order-statistics-determine-nonabelian check=attacked,script -->
**False: "two finite groups with the same number of elements of each order are isomorphic"** (the hypothesis that the groups are abelian, dropped).

*Why it is tempting.* It is statement (e) of [[grp.abelian.isomorphism-criterion]] without the word "abelian", and nothing in (e) mentions commutativity.

*Witness, order 27.* $C_3 \times C_3 \times C_3$ and the Heisenberg group of order $27$ ([[grp.zoo.heisenberg-p]]), the group of $3 \times 3$ upper triangular matrices over the field with $3$ elements with every diagonal entry $1$. Such a matrix is $I + N$ with $N$ strictly upper triangular, so $N^3 = 0$, and $(I + N)^3 = I + 3N + 3N^2 + N^3 = I$ because $3 = 0$ in the field. So in both groups the $26$ elements other than the identity have order $3$. The Heisenberg group is not abelian: the two matrices with a single entry $1$ above the diagonal, one in position $(1, 2)$ and the other in position $(2, 3)$, give products in the two orders that differ in position $(1, 3)$.

*Witness, order 16, one group abelian.* $C_4 \times C_4$, the group $Q_8 \times C_2$ ([[grp.zoo.q8]]), and the group of pairs $(a, b)$ of integers modulo $4$ with $(a, b)(c, d) = (a + (-1)^b c,\ b + d)$, which is $C_4$ with a second $C_4$ acting by inversion. In $Q_8 \times C_2$, $(q, t)^2 = (q^2, e)$, which is the identity exactly when $q = \pm 1$, and $q^4 = 1$ for every $q$; so it has $3$ elements of order $2$ and $12$ of order $4$, as $C_4 \times C_4$ has. It is not abelian: in $Q_8$, $ij = k$ and $ji = -k$, so $(i, e)(j, e) \ne (j, e)(i, e)$. A computer count gives the same numbers for the third group, and checks that it is not abelian.

*Where the argument fails.* In the proof of the criterion, (e) implies (c) for any two finite groups. The step to (b) and (a) uses a decomposition into cyclic subgroups, which a non-abelian group does not have; there the sets $G[n]$ need not even be subgroups ([[grp.abelian.false-power-map-homomorphism-nonabelian]]).

<!-- unit: kind=false-statement id=grp.abelian.false-killed-subgroups-determine-infinite check=attacked -->
**False: "two abelian groups $G, H$ with $|G[n]| = |H[n]|$, finite, for every $n$ are isomorphic"** (the hypothesis that the groups are finite, dropped).

*Why it is tempting.* Statement (c) of [[grp.abelian.isomorphism-criterion]] is a list of counts, and here the counts are finite.

*Witness.* Write the groups additively. In $\mathbb{Z}$ and in $\mathbb{Z} \times \mathbb{Z}$ the only element of finite order is $0$, so every $G[n]$ is $\lbrace 0 \rbrace$. They are not isomorphic: an isomorphism $\mathbb{Z} \to \mathbb{Z} \times \mathbb{Z}$ would carry $2\mathbb{Z}$ onto $2(\mathbb{Z} \times \mathbb{Z})$ and so give a bijection between the quotients, which have $2$ and $4$ elements. Adding the indices of the subgroups of multiples does not rescue the statement: $\mathbb{Q}$ and $\mathbb{Q} \times \mathbb{Q}$ have every $G[n] = \lbrace 0 \rbrace$ and every $nG = G$, since $x = n \cdot (x / n)$. They are not isomorphic: any two elements $x = a/b$ and $y = c/d$ of $\mathbb{Q}$ satisfy a relation $mx + m'y = 0$ with integers $m, m'$ not both $0$: if one of $x, y$ is $0$, put coefficient $1$ on it and $0$ on the other; if neither is, then $a, c \ne 0$ and $m = bc$, $m' = -ad$ give $ac - ac = 0$. But $m(1, 0) + m'(0, 1) = (m, m')$ is $0$ only when $m = m' = 0$; an isomorphism would carry relations to relations.

*Where the argument fails.* The first step of the proof of the criterion that fails is (c) implies (d): it takes $n = |G|$ and uses $g^{|G|} = e$, from Lagrange's theorem, to recover the order from the counts, and for an infinite group there is no such $n$. The next step, (d) implies (b), uses a primary cyclic decomposition: finitely many factors, each of finite order. $\mathbb{Z}$ is cyclic of infinite order, which no $G[n]$ detects, and $\mathbb{Q}$ is not a direct product of cyclic groups at all ([[grp.abelian.q-not-sum-of-cyclics]]). For finitely generated abelian groups the rank must be added to the counts ([[grp.abelian.finitely-generated-invariants-unique]]).

<!-- unit: kind=false-statement id=grp.abelian.false-quotient-type-determined check=attacked,script -->
**False: "if $H$ and $K$ are isomorphic subgroups of a finite abelian group $G$, then $G/H \cong G/K$."**

*Why it is tempting.* Finite abelian groups can be cancelled from direct products (Exercise 11), so one expects $G/H$ to be "$G$ with $H$ removed", whichever copy of $H$ is removed.

*Witness.* $G = C_4 \times C_2 = \langle x \rangle \times \langle y \rangle$, with $H = \langle x^2 \rangle$ and $K = \langle y \rangle$, both of order $2$. The coset $xK$ has order $4$ in $G/K$, since $x^2 \notin K$; so $G/K$ is cyclic of order $4$. But $g^2 \in G^2 = \langle x^2 \rangle = H$ for every $g$, so every element of $G/H$ has order at most $2$, and $G/H \cong C_2 \times C_2$.

*Where the argument fails.* Cancellation is about direct factors. $K$ is a direct factor, $G = \langle x \rangle \times K$, so $G/K \cong \langle x \rangle$. $H$ is not: a complement would be a subgroup of order $4$ meeting $H$ only in $e$, and all three subgroups of order $4$, namely $\langle x \rangle$, $\langle xy \rangle$ and $\lbrace e, x^2, y, x^2 y \rbrace$, contain $x^2$. The theorem [[grp.abelian.subgroup-and-quotient-types]] bounds $G/H$ by $G$; it does not compute $G/H$ from $H$.

<!-- unit: kind=false-statement id=grp.abelian.false-subgroup-and-quotient-determine-group check=attacked,script -->
**False: "if $H \le G$ and $H' \le G'$ are finite abelian groups with $H \cong H'$ and $G/H \cong G'/H'$, then $G \cong G'$."**

*Why it is tempting.* $|G| = |H| \cdot |G/H|$, and in the examples one meets first $G$ is $H \times G/H$.

*Witness.* $G = C_4 = \langle x \rangle$ with $H = \langle x^2 \rangle$, and $G' = C_2 \times C_2$ with $H'$ any subgroup of order $2$. Then $H \cong H' \cong C_2$ and $G/H \cong G'/H' \cong C_2$, being groups of order $2$. But $C_4$ has an element of order $4$ and $C_2 \times C_2$ has none.

*Where the argument fails.* $G \cong H \times G/H$ only when $H$ is a direct factor of $G$, and $\langle x^2 \rangle$ is not a direct factor of $C_4$: its only possible complement would have order $2$, and the only subgroup of order $2$ is $\langle x^2 \rangle$ itself.

<!-- unit: kind=false-statement id=grp.abelian.false-subgroup-is-product-of-intersections check=attacked,script -->
**False: "if $G$ is the internal direct product of $Z_1, \dots, Z_s$, every subgroup $H$ of $G$ is the internal direct product of the subgroups $H \cap Z_i$."**

*Why it is tempting.* Each $H \cap Z_i$ is a subgroup of the cyclic group $Z_i$, so it is cyclic of order dividing $|Z_i|$, and part 1 of [[grp.abelian.subgroup-and-quotient-types]] would follow at once.

*Witness.* $G = C_2 \times C_2 = \langle a \rangle \times \langle b \rangle$ and $H = \langle ab \rangle$. Then $H \cap \langle a \rangle = H \cap \langle b \rangle = \lbrace e \rbrace$, and their product is $\lbrace e \rbrace \ne H$.

*Where the argument fails.* A subgroup need not line up with a given decomposition. The proofs of [[grp.abelian.subgroup-and-quotient-types]] avoid the question: they compare the sizes of $H[p^k]$ and $G[p^k]$, which are defined without any decomposition.

## Exercises

<!-- unit: kind=exercise id=x.grp.abelian.finite-structure.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Sort these six groups into isomorphism classes: (a) $C_6 \times C_{10}$; (b) $C_2 \times C_{30}$; (c) $C_{60}$; (d) $C_4 \times C_{15}$; (e) $C_2 \times C_2 \times C_{15}$; (f) $C_{12} \times C_5$.

<details>
<summary>Solution</summary>

**Answer.** Two classes: (a), (b), (e); and (c), (d), (f).

Split each cyclic factor into factors of prime power order, using $C_{mn} \cong C_m \times C_n$ for coprime $m$ and $n$ ([[grp.products.crt]]):

- (a) $C_2 \times C_3 \times C_2 \times C_5$: elementary divisors $2, 2, 3, 5$.
- (b) $C_2 \times C_2 \times C_3 \times C_5$: $2, 2, 3, 5$.
- (c) $C_4 \times C_3 \times C_5$: $4, 3, 5$.
- (d) $C_4 \times C_3 \times C_5$: $4, 3, 5$.
- (e) $C_2 \times C_2 \times C_3 \times C_5$: $2, 2, 3, 5$.
- (f) $C_4 \times C_3 \times C_5$: $4, 3, 5$.

By [[grp.abelian.isomorphism-criterion]], groups with the same list are isomorphic and groups with different lists are not. One count separates the classes: the first class has $3$ elements of order $2$ and the second has $1$.

**Techniques.** [[tech.argue-one-prime-at-a-time]], [[tech.distinguish-by-an-invariant]].

**Where else.** The same splitting is [[grp.abelian.eg-cyclic-primary-parts]]; the reverse step, collecting prime powers into as few cyclic factors as possible, is [[grp.abelian.invariant-factors]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.finite-structure.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $G = C_2 \times C_4 \times C_8$. Find the number of elements of order $2$, of order $4$ and of order $8$, the number of subgroups of order $2$, and the number of cyclic subgroups of order $4$.

<details>
<summary>Solution</summary>

**Answer.** $7$, $24$ and $32$ elements; $7$ subgroups of order $2$; $12$ cyclic subgroups of order $4$.

By [[grp.abelian.size-of-killed-subgroup]], $|G[2]| = 2 \cdot 2 \cdot 2 = 8$, $|G[4]| = 2 \cdot 4 \cdot 4 = 32$ and $|G[8]| = 2 \cdot 4 \cdot 8 = 64$. An element has order exactly $2^k$ when it lies in $G[2^k]$ and not in $G[2^{k-1}]$. So there are $8 - 1 = 7$ elements of order $2$, $32 - 8 = 24$ of order $4$, and $64 - 32 = 32$ of order $8$; with the identity, $1 + 7 + 24 + 32 = 64 = |G|$.

A subgroup of order $2$ is $\lbrace e, t \rbrace$ with $t$ of order $2$, and different $t$ give different subgroups: $7$. A cyclic subgroup of order $4$ contains exactly $2$ elements of order $4$, its two generators, and each element of order $4$ generates exactly one such subgroup; so there are $24 / 2 = 12$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** [[grp.foundations.totient-sum]] is the same count in a cyclic group; Exercise 7 of the lesson on the primary decomposition ([[x.grp.abelian.primary-decomposition.07]]) counts elements of a given order in a group with several primes.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.finite-structure.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Here $P$ is the internal direct product of cyclic subgroups of orders $p^{e_1}, \dots, p^{e_m}$, each $e_i \ge 1$, and $k \ge 1$. Supply the missing expression, and the reason for the first equality.

> $\log_p |P[p^k]| - \log_p |P[p^{k-1}]| = \sum_{i=1}^{m} \bigl( \min(k, e_i) - \min(k - 1, e_i) \bigr) = \underline{\qquad}$, so this number does not depend on the decomposition.

<details>
<summary>Solution</summary>

**Answer.** The number of $i$ with $e_i \ge k$.

Look at one term. If $e_i \ge k$, then $\min(k, e_i) = k$ and $\min(k - 1, e_i) = k - 1$, so the term is $1$. If $e_i \le k - 1$, then both minima equal $e_i$, so the term is $0$. The sum therefore counts the $i$ with $e_i \ge k$. The first equality is [[grp.abelian.size-of-killed-subgroup]], which gives $|P[p^j]| = p^{\sum_i \min(j, e_i)}$.

**Techniques.** None from the registry. The step is arithmetic with minima, term by term.

**Where else.** The same computation is the answer to the prompt of [[grp.abelian.pair-counting-solutions]], and Step 1 of [[grp.abelian.subgroup-and-quotient-types.proof-kernels-and-images-of-powers]] rests on it.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.finite-structure.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Find the elementary divisors of the group of units modulo $n$, under multiplication, for $n = 15$, $n = 32$ and $n = 36$.

<details>
<summary>Solution</summary>

**Answer.** Modulo $15$: $4, 2$. Modulo $32$: $8, 2$. Modulo $36$: $2, 2, 3$.

*Modulo $15$.* The units are $1, 2, 4, 7, 8, 11, 13, 14$, so the group $U$ has order $8$ and is a $2$-group. Their squares modulo $15$ are $1, 4, 1, 4, 4, 1, 4, 1$. So $x^2 = 1$ has the $4$ solutions $1, 4, 11, 14$, and since $4^2 = 1$, every $x$ has $x^4 = 1$. By [[grp.abelian.finite-structure]], $r_{2,1} = \log_2 4 = 2$, $r_{2,2} = \log_2 (8 / 4) = 1$ and $r_{2,3} = 0$: two factors, one of order $4$ and one of order $2$.

*Modulo $32$.* The units are the $16$ odd residues. An odd square is $(2j + 1)^2 = 4j(j + 1) + 1$, and $j(j + 1)$ is even, so odd squares are $1$ modulo $8$: they lie among $1, 9, 17, 25$. Squaring $1, 3, 5, \dots, 15$ gives $1, 9, 25, 17, 17, 25, 9, 1$, and $(32 - a)^2 \equiv a^2$. So $x^2 = 1$ exactly for $x = 1, 15, 17, 31$. Next, $1^2 = 1$, $9^2 = 81 \equiv 17$, $17^2 = 289 \equiv 1$, $25^2 = 625 \equiv 17$; so $x^4 = (x^2)^2 = 1$ exactly when $x^2$ is $1$ or $17$, which happens for $1, 15, 17, 31$ and for $7, 9, 23, 25$: $8$ solutions. Every fourth power is $1$ or $17$, and $17^2 \equiv 1$, so $x^8 = 1$ for all $16$ units. The counts $|U[2]|, |U[4]|, |U[8]|$ are $4, 8, 16$, so $r_{2,1} = 2$, $r_{2,2} = 1$, $r_{2,3} = 1$, $r_{2,4} = 0$: two factors, of orders $8$ and $2$. Concretely, $5$ has order $8$ (its powers $5, 25, 29, 17, 21, 9, 13, 1$) and $-1 = 31$ is not among them, so $U = \langle 5 \rangle \times \langle 31 \rangle$.

*Modulo $36$.* The units are $1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35$: order $12 = 4 \cdot 3$. Their squares are $1, 25, 13, 13, 25, 1, 1, 25, 13, 13, 25, 1$, so $x^2 = 1$ has the $4$ solutions $1, 17, 19, 35$. The $2$-power elementary divisors multiply to the $2$-part of the order, which is $4$, and there are $r_{2,1} = 2$ of them: $2, 2$. The $3$-power ones multiply to $3$: just $3$.

**Techniques.** [[tech.study-the-nth-power-map]], [[tech.argue-one-prime-at-a-time]].

**Where else.** The unit groups modulo $16$, $20$ and $24$ are worked in [[grp.abelian.eg-units-mod-16]] and [[grp.abelian.eg-units-mod-20-and-24]]; the general pattern is [[grp.zoo.units-mod-n]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.finite-structure.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** (a) An abelian group $G$ of order $64$ has exactly $4$ solutions of $x^2 = e$, $16$ of $x^4 = e$ and $32$ of $x^8 = e$. Which group is it?
(b) List, up to isomorphism, the abelian groups of order $72$ with exactly three elements of order $2$.

<details>
<summary>Solution</summary>

**Answer.** (a) $C_{16} \times C_4$. (b) $C_4 \times C_2 \times C_9$ and $C_4 \times C_2 \times C_3 \times C_3$.

(a) By [[grp.abelian.finite-structure]], $r_{2,1} = \log_2 4 = 2$, $r_{2,2} = \log_2 (16 / 4) = 2$ and $r_{2,3} = \log_2 (32 / 16) = 1$. So $G$ has two cyclic factors, both of order at least $4$, and exactly one of order at least $8$: orders $2^{e_1}$ and $2^2$ with $e_1 \ge 3$. They multiply to $64$, so $e_1 = 4$. Check: $|G[2]| = 2 \cdot 2$, $|G[4]| = 4 \cdot 4$, $|G[8]| = 8 \cdot 4$. By [[grp.abelian.isomorphism-criterion]] no other group fits.

(b) *Completeness.* $72 = 8 \cdot 9$. Three elements of order $2$ means $|G[2]| = 4$, so $G$ has $r_{2,1} = 2$ factors of $2$-power order, with orders multiplying to $8$: these are $4$ and $2$. The $3$-power factors multiply to $9$: either $9$, or $3, 3$. *Existence.* Both groups listed have $|G[2]| = 2 \cdot 2 = 4$, since the factors of odd order contribute $1$. *Distinctness.* Their elementary divisors differ, so by [[grp.abelian.isomorphism-criterion]] they are not isomorphic.

**Techniques.** [[tech.separate-existence-completeness-distinctness]], [[tech.argue-one-prime-at-a-time]].

**Where else.** Counting all abelian groups of a given order is [[grp.abelian.number-of-abelian-groups]], and the order $72$ is worked in [[grp.abelian.eg-order-72]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.finite-structure.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** True or false? Give a proof or a witness for each.

(a) Two finite abelian groups of the same order with the same number of elements of order $2$ are isomorphic.
(b) Two finite abelian groups of the same order which, for every prime $p$, have the same number of elements of order $p$ and the same number of elements of order $p^2$, are isomorphic.
(c) A finite abelian group $G$ with exactly $p - 1$ elements of order $p$, for every prime $p$ dividing $|G|$, is cyclic.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True.

(a) $C_4 \times C_4$ and $C_8 \times C_2$ both have order $16$ and $|G[2]| = 2 \cdot 2 = 4$, so $3$ elements of order $2$ each. The second has an element of order $8$ and the first has none, since its exponent is $4$.

(b) $C_8 \times C_8$ and $C_{16} \times C_4$ both have order $64$. For $p = 2$: $|G[2]| = 2 \cdot 2 = 4$ in both, and $|G[4]| = 4 \cdot 4 = 16$ in both, so each has $3$ elements of order $2$ and $16 - 4 = 12$ of order $4$; for odd $p$ both have none. The second has an element of order $16$ and the first does not.

(c) Together with the identity, the elements of order $p$ form $G[p]$, so $|G[p]| = p$ and $r_{p,1}(G) = 1$ for every prime $p$ dividing $|G|$. So for each such $p$ there is exactly one elementary divisor that is a power of $p$, say $p^{a_p}$, and $G$ is isomorphic to the product of the cyclic groups $C_{p^{a_p}}$. These orders are pairwise coprime, so the product is cyclic by [[grp.products.crt]].

**Techniques.** [[tech.distinguish-by-an-invariant]], [[tech.argue-one-prime-at-a-time]].

**Where else.** The counts in (a) and (b) see only the first one or two levels of each prime; [[grp.abelian.false-same-order-and-exponent-isomorphic]] sees only the top. Part (c) is close to [[grp.abelian.unique-subgroup-of-order-p-cyclic]] and to [[grp.foundations.cyclic-by-counting]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.finite-structure.07 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 7.** The following argument claims to prove that the orders of the factors of a decomposition of a finite abelian $p$-group are determined. Exactly one step is wrong. Which, and why?

> Let $P = Z_1 \times \cdots \times Z_m = W_1 \times \cdots \times W_n$ be two decompositions into non-trivial cyclic subgroups, numbered so that $|Z_1| \ge |Z_2| \ge \cdots$ and $|W_1| \ge |W_2| \ge \cdots$. Induct on $|P|$.
> (1) An element $z_1 \cdots z_m$ with $z_i \in Z_i$ has order equal to the largest of the orders $|z_i|$, since these are powers of $p$ and the order of the product is their least common multiple.
> (2) So the largest order of an element of $P$ is $|Z_1|$, attained by a generator of $Z_1$.
> (3) In the same way it is $|W_1|$, so $|Z_1| = |W_1|$.
> (4) $Z_1$ and $W_1$ are cyclic subgroups of $P$ of the same order, so $Z_1 = W_1$, because a cyclic group has only one subgroup of each order.
> (5) Hence $Z_2 \times \cdots \times Z_m \cong P / Z_1 = P / W_1 \cong W_2 \times \cdots \times W_n$.
> (6) By the induction hypothesis, applied to this group of smaller order, the orders $|Z_2|, \dots, |Z_m|$ agree with $|W_2|, \dots, |W_n|$ up to order; with (3), all the orders agree.

<details>
<summary>Solution</summary>

**Answer.** Step (4).

The fact quoted in (4) is about the subgroups of one cyclic group. $P$ is not cyclic in general, and it can have several cyclic subgroups of the same order. In $C_4 \times C_2 = \langle x \rangle \times \langle y \rangle$, both $\lbrace \langle x \rangle, \langle y \rangle \rbrace$ and $\lbrace \langle xy \rangle, \langle y \rangle \rbrace$ are decompositions, and $\langle x \rangle \ne \langle xy \rangle$ although both have order $4$.

The other steps are sound. In (1), the order of a product of elements from the factors of an internal direct product is the least common multiple of their orders, since $(z_1 \cdots z_m)^n = e$ exactly when every $z_i^n = e$; for powers of $p$ that is the largest. (5) and (6) are correct once (4) is granted. The conclusion is true, by [[grp.abelian.type-of-p-group-unique]], but this argument does not prove it.

**Techniques.** None from the registry. Each step is tested against its warrant.

**Where else.** The same slip, treating a subgroup as determined by its order in a group that is not cyclic, is [[grp.abelian.false-subgroup-of-given-order-unique]] and [[grp.abelian.false-cyclic-decomposition-unique-as-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.finite-structure.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** The lines below, put in the right order, prove that two finite abelian groups with the same elementary divisors are isomorphic. Two lines do not belong. Give the order and name the two lines.

- **A.** Let $G$ and $H$ be finite abelian groups whose elementary divisors are the same list $q_1, \dots, q_s$.
- **B.** Then every element of $G$ is $g_1^{a_1} \cdots g_s^{a_s}$ for integers $a_i$, and the element determines each $a_i$ modulo $q_i$.
- **C.** This map $\varphi$ is a homomorphism: the product of $g_1^{a_1} \cdots g_s^{a_s}$ and $g_1^{b_1} \cdots g_s^{b_s}$ is $g_1^{a_1 + b_1} \cdots g_s^{a_s + b_s}$, because $G$ is abelian, and in the same way in $H$.
- **D.** Choose a primary cyclic decomposition $G = \langle g_1 \rangle \times \cdots \times \langle g_s \rangle$ and one $H = \langle h_1 \rangle \times \cdots \times \langle h_s \rangle$, numbered so that $g_i$ and $h_i$ both have order $q_i$; the numbering is possible because the two lists of orders agree.
- **E.** Since $G$ and $H$ have the same exponent, $\varphi$ is injective.
- **F.** So the rule $\varphi(g_1^{a_1} \cdots g_s^{a_s}) = h_1^{a_1} \cdots h_s^{a_s}$ defines a map $\varphi : G \to H$: changing $a_i$ by a multiple of $q_i$ does not change $h_i^{a_i}$, because $h_i^{q_i} = e$.
- **G.** Since $g_1$ has the largest order, $\langle g_1 \rangle$ is the only cyclic subgroup of $G$ of order $q_1$.
- **H.** The homomorphism $\varphi$ is onto, because every element of $H$ is $h_1^{a_1} \cdots h_s^{a_s}$; and $|G| = q_1 \cdots q_s = |H|$, so $\varphi$ is a bijection, hence an isomorphism.

<details>
<summary>Solution</summary>

**Answer.** A, D, B, F, C, H. Lines E and G do not belong.

A introduces $G$, $H$ and the list. D needs the list, and introduces the $g_i$ and $h_i$. B speaks of the $g_i$, and F defines $\varphi$ using the fact of B that each $a_i$ is determined modulo $q_i$. C refers to "this map $\varphi$", and H to "the homomorphism $\varphi$", which C establishes. In H, $|G| = q_1 \cdots q_s$ because the order of an internal direct product is the product of the orders of the factors.

Line E is not needed, since H gets injectivity by counting, and its reason is wrong: equal exponents do not make a map injective. Line G is false: in $C_4 \times C_2 = \langle x \rangle \times \langle y \rangle$ the element $x$ has the largest order and $\langle xy \rangle$ is another cyclic subgroup of order $4$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]], [[tech.compare-sizes-to-force-equality]].

**Where else.** Mapping a generator of a cyclic group to an element of the same order is [[grp.foundations.cyclic-classification]]; the same construction, one cyclic factor at a time, shows that a finite abelian group is isomorphic to its character group in [[grp.abelian.dual-group]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.finite-structure.09 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 9.** Let $G = C_8 \times C_4 \times C_2 = \langle x \rangle \times \langle y \rangle \times \langle w \rangle$ with $|x| = 8$, $|y| = 4$ and $|w| = 2$. Does $G$ have
(a) a subgroup isomorphic to $C_4 \times C_4 \times C_4$?
(b) a subgroup isomorphic to $C_8 \times C_8$?
(c) a subgroup isomorphic to $C_4 \times C_4 \times C_2$?
(d) a quotient group isomorphic to $C_2 \times C_2 \times C_2 \times C_2$?
(e) a quotient group isomorphic to $C_8 \times C_2$?
Where the answer is yes, give one.

<details>
<summary>Solution</summary>

**Answer.** (a) No. (b) No. (c) Yes: $\langle x^2 \rangle \times \langle y \rangle \times \langle w \rangle$. (d) No. (e) Yes: $G / \langle y \rangle$.

The type of $G$ is $(3, 2, 1)$. By [[grp.abelian.subgroup-and-quotient-types]], a type occurs among the subgroups, and among the quotients, exactly when it has at most $3$ parts and its parts, sorted downward, are at most $3$, $2$, $1$ in turn.

(a) Type $(2, 2, 2)$: the third part $2$ exceeds $1$. No.
(b) Type $(3, 3)$: the second part $3$ exceeds $2$. No.
(c) Type $(2, 2, 1)$: allowed. The subgroup $\langle x^2 \rangle \times \langle y \rangle \times \langle w \rangle$ has factors of orders $4$, $4$, $2$, by [[grp.foundations.order-of-power]].
(d) Type $(1, 1, 1, 1)$: four parts. No. Directly: a quotient $Q$ of exponent $2$ has $Q^2$ trivial, so $|Q| = |Q[2]| \le |G[2]| = 8$ by Proof B of the theorem.
(e) Type $(3, 1)$: allowed. The map $G \to \langle x \rangle \times \langle w \rangle$ that forgets the component in $\langle y \rangle$ is a surjective homomorphism with kernel $\langle y \rangle$, so $G / \langle y \rangle \cong C_8 \times C_2$.

**Techniques.** None from the registry. The solution applies [[grp.abelian.subgroup-and-quotient-types]] and writes down the subgroups of its construction.

**Where else.** [[grp.abelian.eg-no-c4-x-c4-in-c8-x-c2-x-c2]] is a case of (a) and (b) with the reason computed directly; that the subgroups and the quotients have the same possible types is Exercise 13 and [[grp.abelian.subgroups-and-quotients-match]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.finite-structure.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** Let $G$ be a finite abelian group and $n$ a positive integer.
(a) Prove that $G[n] \cong G / G^n$.
(b) Show that (a) fails for the additive group $\mathbb{Z}$ for every $n \ge 2$, and that for $G = S_3$ and $n = 2$ the set $G[n]$ is not even a subgroup.

<details>
<summary>Solution</summary>

(a) By [[grp.abelian.finite-structure]], $G$ is the internal direct product of cyclic subgroups $Z_1, \dots, Z_s$ of orders $n_1, \dots, n_s$. By [[grp.abelian.size-of-killed-subgroup]], $G[n]$ is the internal direct product of the $Z_i[n]$. Each $Z_i[n]$ is a subgroup of a cyclic group, hence cyclic ([[grp.foundations.subgroups-of-cyclic]]), of order $\gcd(n, n_i)$. So $G[n] \cong C_{\gcd(n, n_1)} \times \cdots \times C_{\gcd(n, n_s)}$.

For the quotient, the same theorem says $G^n$ is the internal direct product of the $Z_i^n$. Send $g = z_1 \cdots z_s$ to the family of cosets $(z_1 Z_1^n, \dots, z_s Z_s^n)$ in the external product of the groups $Z_i / Z_i^n$. This is a homomorphism, since components multiply when elements do; it is onto; and its kernel is the set of $g$ with every $z_i \in Z_i^n$, which is $G^n$. By [[grp.homs.first-isomorphism]], $G / G^n$ is isomorphic to the product of the $Z_i / Z_i^n$. Each $Z_i / Z_i^n$ is cyclic, generated by the coset of a generator of $Z_i$, of order $n_i / (n_i / \gcd(n, n_i)) = \gcd(n, n_i)$. So $G / G^n$ is isomorphic to the same product of cyclic groups, and $G[n] \cong G / G^n$. $\blacksquare$

The isomorphism depends on the decomposition chosen. Neither $G[n]$ nor $G^n$ need be a direct factor of $G$: in $C_4$ with $n = 2$ both are the subgroup of order $2$, which has no complement ([[grp.abelian.false-subgroup-and-quotient-determine-group]]).

(b) In $\mathbb{Z}$, written additively, the only element with $nx = 0$ is $0$, so $\mathbb{Z}[n] = \lbrace 0 \rbrace$, while $\mathbb{Z} / n\mathbb{Z}$ has $n \ge 2$ elements. (For $n = 1$ both sides are trivial.) In $S_3$, the elements with $g^2 = e$ are $e$ and the three transpositions: four elements, and $4$ does not divide $6$, so by Lagrange's theorem they do not form a subgroup.

**Techniques.** [[tech.study-the-nth-power-map]], [[tech.identify-a-quotient-by-a-surjection]], [[tech.test-against-infinite-groups]].

**Where else.** That $G[n]$ and $G^n$ have orders multiplying to $|G|$ is [[grp.abelian.power-and-torsion-subgroups]]; the character group turns $G[n]$ into the dual of $G/G^n$ in [[grp.abelian.dual-group]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.finite-structure.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** (a) Let $G$, $H$ and $K$ be finite abelian groups with $G \times H \cong G \times K$. Prove that $H \cong K$.
(b) Let $G$ and $H$ be finite abelian groups with $G \times G \cong H \times H$. Prove that $G \cong H$.
(c) Let $F$ be the additive group of sequences $(a_0, a_1, a_2, \dots)$ of integers with only finitely many non-zero terms. Show that $F \times \mathbb{Z} \cong F \cong F \times \lbrace 0 \rbrace$. What does this say about (a) for infinite groups?

<details>
<summary>Solution</summary>

For abelian groups $X$ and $Y$ and $n \ge 1$, an element $(x, y)$ of $X \times Y$ has $(x, y)^n = (x^n, y^n)$, which is the identity exactly when $x^n = e$ and $y^n = e$. So $(X \times Y)[n] = X[n] \times Y[n]$ and $|(X \times Y)[n]| = |X[n]| \cdot |Y[n]|$.

(a) An isomorphism preserves the sizes $|\,\cdot\,[n]|$, by [[grp.abelian.isomorphism-criterion]]. So $|G[n]| \cdot |H[n]| = |G[n]| \cdot |K[n]|$ for every $n$, and since $|G[n]| \ge 1$, $|H[n]| = |K[n]|$. By [[grp.abelian.isomorphism-criterion]] again, $H \cong K$. $\blacksquare$

(b) In the same way $|G[n]|^2 = |H[n]|^2$, so $|G[n]| = |H[n]|$ for every $n$, these being positive integers, and $G \cong H$. $\blacksquare$

(c) The map $F \times \mathbb{Z} \to F$, $((a_0, a_1, \dots), b) \mapsto (b, a_0, a_1, \dots)$, is a homomorphism, since addition is termwise; it is a bijection, with inverse $(c_0, c_1, c_2, \dots) \mapsto ((c_1, c_2, \dots), c_0)$. And $F \times \lbrace 0 \rbrace \cong F$. So $F \times \mathbb{Z} \cong F \times \lbrace 0 \rbrace$, while $\mathbb{Z} \not\cong \lbrace 0 \rbrace$: cancellation fails for infinite abelian groups. In $F$ every $F[n]$ is $\lbrace 0 \rbrace$, so the counting step of (a) still goes through; what fails is the criterion, which needs finite groups ([[grp.abelian.false-killed-subgroups-determine-infinite]]).

**Techniques.** [[tech.study-the-nth-power-map]], [[tech.test-against-infinite-groups]].

**Where else.** Cancellation holds for all finite groups, abelian or not ([[grp.products.cancellation]]), by a different argument; (b) also holds for all finite groups, by the Krull–Remak–Schmidt theorem ([[grp.series.krull-remak-schmidt]]), since squaring doubles the multiplicity of every indecomposable factor.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.finite-structure.12 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 12.** Let $G$ be a finite abelian group and $p$ a prime. Prove that $G$ has as many subgroups of order $p$ as subgroups of index $p$. Find both numbers for $G = C_9 \times C_3 \times C_3$, for each prime $p$.

<details>
<summary>Solution</summary>

Let $p^r = |G[p]|$; this is a power of $p$, since $G[p]$ is a product of cyclic groups of orders $\gcd(p, n_i)$, each $1$ or $p$ ([[grp.abelian.size-of-killed-subgroup]]).

*Subgroups of order $p$.* Such a subgroup is cyclic, and each of its $p - 1$ elements other than $e$ generates it and lies in $G[p]$. Conversely each of the $p^r - 1$ elements of $G[p]$ other than $e$ generates exactly one subgroup of order $p$. So there are $(p^r - 1)/(p - 1)$ of them.

*Subgroups of index $p$.* If $[G : M] = p$, then $G/M$ has order $p$, so $(gM)^p = M$, that is $g^p \in M$, for every $g$: $G^p \le M$. By the correspondence theorem ([[grp.homs.correspondence]]), the subgroups of index $p$ in $G$ correspond to the subgroups of index $p$ in $V = G / G^p$. By [[grp.abelian.power-and-torsion-subgroups]], $|V| = |G| / |G^p| = |G[p]| = p^r$, and every element of $V$ has $p$-th power the identity. So $V$ is a vector space of dimension $r$ over the field $\mathbb{F}_p$ with $p$ elements, with the group operation as addition and $v \mapsto v^c$ as multiplication by the scalar $c$ ([[grp.pgroups.elementary-abelian]]); its subgroups are its subspaces, because a subgroup is closed under taking powers. A subgroup of index $p$ is a subspace $W$ of dimension $r - 1$. Each such $W$ is the kernel of a non-zero linear map $f : V \to \mathbb{F}_p$: extend a basis of $W$ by one vector $v$ and let $f$ be $0$ on $W$ and $1$ at $v$. Two non-zero linear maps with the same kernel $W$ are multiples of one another, since each is determined by its value at $v$; and the kernel of a non-zero linear map to $\mathbb{F}_p$ has dimension $r - 1$. The non-zero linear maps $V \to \mathbb{F}_p$ form the dual space less $0$, which has $p^r - 1$ elements, falling into classes of $p - 1$ multiples. So there are $(p^r - 1)/(p - 1)$ subgroups of index $p$, the same number. $\blacksquare$

For $C_9 \times C_3 \times C_3$ and $p = 3$: $|G[3]| = 3 \cdot 3 \cdot 3 = 27$, so $r = 3$ and both numbers are $(27 - 1)/2 = 13$. For $p \ne 3$ both numbers are $0$, since $p$ does not divide $|G| = 81$ and the order and the index of a subgroup divide $|G|$ ([[grp.cosets.lagrange]]).

**Techniques.** [[tech.do-linear-algebra-over-fp]], [[tech.lift-from-a-quotient]], [[tech.study-the-nth-power-map]].

**Where else.** That the number of subgroups of order $p^k$ in a $p$-group is $1$ modulo $p$ is [[grp.pgroups.counting-subgroups]]; passing to $G / G^p$ and its linear algebra is the start of [[grp.pgroups.burnside-basis]]; the equality of the two numbers is a case of [[grp.abelian.subgroups-and-quotients-match]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.finite-structure.13 form=prove marking=judged level=2 check=attacked -->
**Exercise 13.** (a) Prove that every subgroup of a finite abelian group $G$ is isomorphic to a quotient group of $G$, and every quotient group of $G$ is isomorphic to a subgroup of $G$.
(b) Show that (a) fails for $Q_8$.

<details>
<summary>Solution</summary>

(a) Let $H \le G$. By part 1 of [[grp.abelian.subgroup-and-quotient-types]], for every prime $p$ the $p$-power elementary divisors of $H$ are dominated, term by term, by those of $G$. Part 2, applied with $K = H$, gives a quotient of $G$ isomorphic to $H$. In the same way, part 1 applied to $G/H$ and part 2 applied with $K = G/H$ give a subgroup of $G$ isomorphic to $G/H$. $\blacksquare$

(b) $Q_8$ has the cyclic subgroup $\langle i \rangle$ of order $4$. A quotient of order $4$ is $Q_8 / N$ with $|N| = 2$, and $N$ is then generated by an element of order $2$; the only such element is $-1$, so $N = \lbrace 1, -1 \rbrace$. Every square in $Q_8$ is $1$ or $-1$, so every element of $Q_8 / N$ has order at most $2$, and $Q_8 / N \cong C_2 \times C_2$. So $Q_8$ has a subgroup isomorphic to $C_4$ and no quotient isomorphic to $C_4$.

**Techniques.** None from the registry. Part (a) applies both parts of [[grp.abelian.subgroup-and-quotient-types]] in turn, and part (b) lists the quotients of order $4$.

**Where else.** The same matching is proved by characters in [[grp.abelian.subgroups-and-quotients-match]], and the failure for $Q_8$ is [[grp.abelian.false-quotient-is-a-subgroup-nonabelian]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.finite-structure.14 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 14.** Find two finite abelian groups that are not isomorphic but have the same order, the same exponent, and, for every prime $p$, the same number of elements of order $p$. Find the smallest order at which this happens.

<details>
<summary>Solution</summary>

**Answer.** $C_8 \times C_8 \times C_2$ and $C_8 \times C_4 \times C_4$; the smallest order is $128$.

*The example.* Both have order $128$ and exponent $8$, and both have $|G[2]| = 2 \cdot 2 \cdot 2 = 8$, so $7$ elements of order $2$, and none of odd prime order. They are not isomorphic: $|G[4]|$ is $4 \cdot 4 \cdot 2 = 32$ for the first and $4 \cdot 4 \cdot 4 = 64$ for the second.

*Translating the three invariants.* Let $G$ have elementary divisors $q_1, \dots, q_s$. For a prime $p$ with $p$-type $(\lambda_1, \dots, \lambda_m)$ and $p^n$ the largest power of $p$ dividing $|G|$: the number $n$ is $\lambda_1 + \cdots + \lambda_m$; the largest power of $p$ dividing the exponent is $p^{\lambda_1}$, because the exponent is the least common multiple of the $q_i$ (an element $z_1 \cdots z_s$ of the decomposition has order the least common multiple of the orders of its components); and the number of elements of order $p$ is $|G[p]| - 1 = p^m - 1$. So the three invariants give, for each prime, the sum, the largest part and the number of parts of the $p$-type.

*Why $128$ is least.* Let $G \not\cong H$ share the three invariants. By [[grp.abelian.isomorphism-criterion]] some prime $p$ has different $p$-types $\lambda \ne \mu$ in $G$ and $H$, with the same sum $n$, the same largest part $a$ and the same number of parts $m$. Remove the largest part from each: what is left are two different partitions of $n - a$ into $m - 1$ parts, all at most $a$. If all parts of both were $1$ or $2$, each would have exactly $(n - a) - (m - 1)$ parts equal to $2$ and the rest equal to $1$, and they would be equal. So one has a part of at least $3$, and $a \ge 3$. Two different partitions of $n - a$ into the same number of parts cannot have $n - a \le 3$ (the partitions of $0, 1, 2, 3$ into a given number of parts are unique), so $n - a \ge 4$. So $n \ge 7$ and $|G| \ge p^7 \ge 2^7 = 128$. The example attains it.

**Techniques.** [[tech.argue-one-prime-at-a-time]], [[tech.distinguish-by-an-invariant]].

**Where else.** With the order and the exponent alone the least order is $16$ ([[grp.abelian.false-same-order-and-exponent-isomorphic]]); the partitions that index the $p$-types are counted in [[grp.abelian.number-of-abelian-groups]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.finite-structure.15 form=explore marking=judged level=4 check=attacked -->
**Exercise 15.** A decomposition here means an unordered pair of cyclic subgroups whose internal direct product is the whole group.
(a) Count the decompositions of $C_4 \times C_2$, $C_8 \times C_2$, $C_4 \times C_4$ and $C_3 \times C_3$.
(b) Guess a formula for the number of decompositions of $C_{p^a} \times C_{p^b}$ with $a \ge b \ge 1$, and prove it.
(c) Prove that a finite abelian group has exactly one primary cyclic decomposition if and only if every primary component is cyclic.

<details>
<summary>Solution</summary>

(a) $4$, $4$, $12$, $6$. With $C_2 \times C_2$, which has $3$, these suggest the pattern below.

(b) *Conjecture.* $p^{2b}$ if $a > b$, and $p^{2a-1}(p+1)/2$ if $a = b$. The data fit: $2^2 = 4$ for $C_4 \times C_2$ and $C_8 \times C_2$, $2^3 \cdot 3 / 2 = 12$ for $C_4 \times C_4$, $3 \cdot 4 / 2 = 6$ for $C_3 \times C_3$, $2 \cdot 3 / 2 = 3$ for $C_2 \times C_2$.

*Proof.* Let $G = C_{p^a} \times C_{p^b}$. It is not cyclic, since every element has order dividing $p^a < p^{a+b}$; so in a decomposition $\lbrace X, Y \rbrace$ neither factor is trivial, for then the other would be $G$. Both factors are then cyclic of $p$-power order greater than $1$, so they form a primary cyclic decomposition, and by [[grp.abelian.finite-structure]] their orders are $p^a$ and $p^b$. Count ordered pairs $(X, Y)$ with $|X| = p^a$, $|Y| = p^b$ and $G = X \times Y$, choosing $X$ first and then $Y$.

*Choices of $X$.* The elements of order $p^a$ are those of $G$ outside $G[p^{a-1}]$; by [[grp.abelian.size-of-killed-subgroup]] there are $p^{a+b} - p^{a-1} p^{\min(a-1, b)}$ of them. A cyclic subgroup of order $p^a$ contains $p^{a-1}(p-1)$ of them, its generators. So the number of cyclic subgroups of order $p^a$ is $p^b$ if $a > b$, and $p^{a-1}(p+1)$ if $a = b$. Each is a direct factor, since $p^a$ is the largest order of an element of $G$ ([[grp.abelian.cyclic-of-maximal-order-is-direct-factor]]).

*Choices of $Y$, given $X$.* Fix one complement $Y_0$ of $X$, so that $G$ is the internal direct product of $X$ and $Y_0$, and $|Y_0| = |G| / |X| = p^b$. It is cyclic: $Y_0$ has a primary cyclic decomposition ([[grp.abelian.finite-structure]]), and together with $X$ its factors form one of $G$, whose orders must be $p^a$ and $p^b$; so $Y_0$ has exactly one factor, of order $p^b$, and $Y_0 = \langle y_0 \rangle$ for some $y_0$. For a homomorphism $f : Y_0 \to X$, the set $Y_f = \lbrace y f(y) : y \in Y_0 \rbrace$ is a subgroup, since $f$ is a homomorphism and $G$ is abelian; it meets $X$ only in $e$, since $y f(y) \in X$ forces $y \in X \cap Y_0$; and it has $|Y_0|$ elements, so $X Y_f = G$ by counting. Conversely, if $Y$ is a complement of $X$, write each $y \in Y$ as $x y_0'$ with $x \in X$, $y_0' \in Y_0$; the map $y \mapsto y_0'$ is an injective homomorphism $Y \to Y_0$ (its kernel is $Y \cap X$), hence a bijection, since $|Y| = |G|/|X| = |Y_0|$; inverting it and recording the $X$-component gives a homomorphism $f$ with $Y = Y_f$. Different $f$ give different $Y_f$, since $y f(y)$ determines $f(y)$. A homomorphism $Y_0 \to X$ is fixed by the image of $y_0$, which can be any $x$ with $x^{p^b} = e$, and $|X[p^b]| = p^{\min(a, b)} = p^b$. So $X$ has exactly $p^b$ complements, and each is cyclic, being isomorphic to $Y_0$.

*Total.* If $a > b$, there are $p^b \cdot p^b = p^{2b}$ ordered pairs, and each decomposition gives one, since $X$ is its factor of order $p^a$. If $a = b$, there are $p^{a-1}(p+1) \cdot p^a$ ordered pairs, and each decomposition gives two, as $X \ne Y$; so $p^{2a-1}(p+1)/2$. $\blacksquare$

(c) If every $G_p$ is cyclic, the decomposition is unique by the cyclic case of [[grp.abelian.primary-decomposition-unique]]. Suppose some $G_p$ is not cyclic. Then a primary cyclic decomposition of $G$ has at least two factors of $p$-power order: its factors of $p$-power order generate $G_p$ (as in the proof of uniqueness in [[grp.abelian.finite-structure]], by [[grp.abelian.primary-decomposition-unique]]), and with none of them $G_p$ would be trivial, with one cyclic. Let $X = \langle x \rangle$ and $Y = \langle y \rangle$ be two of them, with $|x| = p^a \ge |y| = p^b$. Put $y' = y x^{p^{a-b}}$. Then $(y')^{p^b} = y^{p^b} x^{p^a} = e$, while $(y')^{p^{b-1}} = y^{p^{b-1}} x^{p^{a-1}} \ne e$ because its $Y$-component is not $e$; so $|y'| = p^b$. An element $(y')^k = y^k x^{k p^{a-b}}$ lies in $X$ only if $y^k = e$, that is $p^b \mid k$, and then it is $e$. So $\langle y' \rangle$ meets $X$ only in $e$, and $X \langle y' \rangle = XY$ by counting. Replacing $Y$ by $\langle y' \rangle$ gives a second primary cyclic decomposition, different because $y' \notin Y$ (its $X$-component $x^{p^{a-b}}$ is not $e$, as $p^{a-b} < p^a$). $\blacksquare$

*What else a reader might find.* For more than two factors the count grows quickly: $C_2 \times C_2 \times C_2$ has $28$ decompositions into three subgroups of order $2$, which is the number of ordered bases of $\mathbb{F}_2^3$, namely $7 \cdot 6 \cdot 4 = 168$, divided by $3! = 6$. For an odd prime the division must also allow for the choice of generators: a subgroup of order $p$ has $p - 1$ generators, so a decomposition of $C_p^n$ into $n$ subgroups of order $p$ comes from $n! \, (p-1)^n$ ordered bases of $\mathbb{F}_p^n$, and the number of decompositions is $|GL_n(\mathbb{F}_p)| / (n! \, (p-1)^n)$, where $|GL_n(\mathbb{F}_p)| = (p^n - 1)(p^n - p) \cdots (p^n - p^{n-1})$ counts the ordered bases ([[grp.linear.order-of-gl]]). For $C_3 \times C_3$ that is $48 / (2 \cdot 4) = 6$, as in (a), and for $C_3^3$ it is $11232 / (6 \cdot 8) = 234$. When the factors have different orders a reader may look for a formula that combines this count with the count of complements in (b).

**Techniques.** [[tech.tabulate-and-guess]], [[tech.count-elements-by-order]], [[tech.count-by-successive-choices]], [[tech.pin-down-a-map-by-generator-images]], [[tech.compare-sizes-to-force-equality]].

**Where else.** Complements of a normal subgroup and how they are parametrised are the subject of [[grp.products.complement]]; the smallest case is [[grp.abelian.false-cyclic-decomposition-unique]].

</details>

## Techniques in this lesson

**[[tech.study-the-nth-power-map]]: on an abelian group, $x \mapsto x^n$ is a homomorphism; look at its kernel $G[n]$ and its image $G^n$.** Proposed by this cluster and not yet in the registry. It is the engine of the lesson: the theorem on the size of $G[n]$ and $G^n$, both proofs of uniqueness (Proof A through the kernels $P[p^k]$, Proof B through the image $P^p$), both proofs on subgroups and quotients, and Exercises 4, 10, 11 and 12. Where else: [[grp.abelian.power-and-torsion-subgroups]]; [[grp.abelian.coprime-splitting]]; [[grp.abelian.dual-group]].

**[[tech.distinguish-by-an-invariant]]: compute something every isomorphism preserves and find a difference.** The isomorphism criterion says that for finite abelian groups the counts $|G[n]|$ are a complete invariant. Used in the opening pair, the example of order $5400$, and Exercises 1, 6 and 14. Where else: [[grp.abelian.invariant-factors]]; [[grp.abelian.rank-well-defined]].

**[[tech.count-elements-by-order]]: sort elements by order, or count the solutions of $x^d = e$.** Used in the step (e) to (c) of the criterion, and in Exercises 2 and 15. Where else: [[grp.foundations.cyclic-by-counting]]; [[grp.abelian.exponent]].

**[[tech.argue-one-prime-at-a-time]]: split into primary components, work in each, reassemble.** Used in the proof of the structure theorem and in Exercises 1, 4, 5, 6 and 14. Where else: [[grp.abelian.primary-decomposition]]; [[grp.abelian.converse-of-lagrange]].

**[[tech.induct-on-the-order]]: strong induction on $|G|$ through a smaller group.** Used in Proof B of uniqueness and Proof B on subgroups and quotients, both through the group of $p$-th powers. Where else: [[grp.abelian.cauchy-abelian]]; [[grp.abelian.p-group-product-of-cyclics]].

**[[tech.separate-existence-completeness-distinctness]]: every listed group exists, every group is on the list, no two on the list are isomorphic.** The structure theorem and the criterion together are a classification of this shape; used explicitly in Exercise 5(b). Where else: [[grp.abelian.number-of-abelian-groups]]; [[grp.pgroups.order-p-cubed]].

**[[tech.do-linear-algebra-over-fp]]: treat a group of exponent $p$ as a vector space over $\mathbb{F}_p$.** Used in the solution of Exercise 12 (subspaces of codimension one as kernels of linear forms), and named in the remark after the proofs of uniqueness. Where else: [[grp.pgroups.burnside-basis]]; [[grp.abelian.divisible-structure]].

**[[tech.identify-a-quotient-by-a-surjection]]: realise a quotient as the image of a surjective homomorphism.** Used in Step 5 of Proof A on subgroups and quotients and in Exercise 10. Where else: [[grp.abelian.power-and-torsion-subgroups]]; [[grp.homs.first-isomorphism]].

**[[tech.lift-from-a-quotient]]: solve the problem in $G/N$ and take preimages.** Used in Exercise 12, where the subgroups of index $p$ are found in $G / G^p$. Where else: [[grp.abelian.converse-of-lagrange]]; [[grp.abelian.intermediate-subgroups]].

**[[tech.pin-down-a-map-by-generator-images]]: a homomorphism is fixed by the images of generators, which must have orders dividing theirs.** Used in Exercise 8 and in the count of complements in Exercise 15. Where else: [[grp.homs.aut-of-cyclic]]; [[grp.abelian.dual-group]].

**[[tech.compare-sizes-to-force-equality]]: prove one inclusion or one property of a map and let the count give the rest.** Used in Exercise 8 (onto and equal orders give a bijection) and in Exercise 15 (a subgroup of the right order meeting $X$ only in $e$ is a complement). Where else: [[grp.abelian.primary-decomposition-unique]]; [[grp.cosets.product-formula]].

**[[tech.count-by-successive-choices]]: build the object one piece at a time and multiply the options.** Used in Exercise 15, choosing the factor of largest order and then a complement. Where else: [[grp.linear.order-of-gl]]; [[grp.abelian.number-of-abelian-groups]].

**[[tech.tabulate-and-guess]].** Used in Exercise 15, from four counts to a formula. Where else: [[grp.abelian.number-of-abelian-groups]].

**[[tech.drop-a-hypothesis]].** The false statements drop in turn *abelian* from the criterion ([[grp.abelian.false-order-statistics-determine-nonabelian]]), *finite* ([[grp.abelian.false-killed-subgroups-determine-infinite]]), and *equal orders of the factors* from the case of $C_2 \times C_2$ ([[grp.abelian.false-cyclic-decomposition-unique-as-subgroups]]). Where else: [[grp.abelian.false-cyclic-decomposition-unique]].

**[[tech.test-against-infinite-groups]].** Used in [[grp.abelian.false-killed-subgroups-determine-infinite]] ($\mathbb{Z}$, $\mathbb{Z}^2$, $\mathbb{Q}$, $\mathbb{Q}^2$) and in Exercises 10(b) and 11(c). Where else: [[grp.abelian.eg-infinite-exponent-no-largest-order]].

Exercises 3, 7, 9 and 13 use none of these techniques; each says so in its solution, with what it does instead.

## Connections

- **What the lesson uses.** Existence of a primary cyclic decomposition is the work of the two lessons before: [[grp.abelian.primary-decomposition]] splits a finite abelian group into its primary components, which are unique as subgroups ([[grp.abelian.primary-decomposition-unique]]), and [[grp.abelian.p-group-product-of-cyclics]] splits each component into cyclic factors. Everything else rests on the $n$-th power map ([[grp.abelian.power-and-torsion-subgroups]]) and on counting in a cyclic group.
- **What uses it.** The invariant factor form and the count of abelian groups of a given order ([[grp.abelian.invariant-factors]], [[grp.abelian.number-of-abelian-groups]]) regroup the elementary divisors, and take their uniqueness from here. The character group ([[grp.abelian.dual-group]]) can be shown isomorphic to $G$ either through a decomposition or, without one, through the counts of the isomorphism criterion. The uniqueness of the invariants of a finitely generated abelian group ([[grp.abelian.finitely-generated-invariants-unique]]) applies the criterion to the torsion subgroup.
- **What generalises it.** A cyclic group of prime power order cannot be split as a direct product of two non-trivial subgroups, since any two of its non-trivial subgroups share its subgroup of order $p$. So the uniqueness of the orders is the case of finite abelian groups of the Krull–Remak–Schmidt theorem ([[grp.series.krull-remak-schmidt]]), which says that the indecomposable factors of a finite group are determined up to isomorphism; the proofs here are much shorter because counting $|G[n]|$ is available. The structure theory of finitely generated modules over a principal ideal domain is the same theorem one level up; no unit of the library covers it yet.
- **What it is easily confused with.** Uniqueness of the orders with uniqueness of the factors ([[grp.abelian.false-cyclic-decomposition-unique-as-subgroups]]). The criterion for abelian groups with a criterion for all groups ([[grp.abelian.false-order-statistics-determine-nonabelian]]). Bounds on subgroups and quotients with a formula for the quotient ([[grp.abelian.false-quotient-type-determined]], [[grp.abelian.false-subgroup-and-quotient-determine-group]]).
- **Subgroups against quotients.** [[grp.abelian.subgroup-and-quotient-types]] shows that subgroups and quotients of $G$ have the same possible types (Exercise 13); the lesson on characters reaches the same matching through duality ([[grp.abelian.subgroups-and-quotients-match]]). The two routes use different tools: here the counts of kernels and images of power maps, there the character group.

## Check record

**Attack, round 1 (5 December 2026).** A second agent, given only the lesson, read the whole of it, re-derived every proof and solution independently, and recomputed the concrete claims by brute-force script. It found every proof valid and every count reproduced except as noted below. It examined every unit, so every unit is marked `attacked`. It raised seventeen objections (2 errors, 2 gaps, 2 unclear, 11 nits); all were answered by changes to the text, and none is open. A second round, aimed at the changed units, follows.

1. `grp.abelian.pair-counting-solutions` (the answer in the details), error. "Each row determines the list of orders, and two different lists give different rows" was false for the table as printed, which stopped at $k = 3$: $C_{16} \times C_2 \times C_2$ has the row $1, 8, 16, 32$, as $C_8 \times C_2 \times C_2$ does, and $C_8$ and $C_{16}$ both give $1, 2, 4, 8$; reading off "orders $8, 2, 2$" for row $C$ silently used $|C| = 32$. Answer: fixed. The table now has a column $k = 4$; the answer notes that the $c_k$ never rise as $k$ grows, so the last quotient $1$ in each row forces all later ones to be $1$; row $C$ now reads off $c_4 = 0$; and the claim is stated for the whole sequence of counts over all $k$, with the attacker's pair as the warning that a table cut off too early can hide the difference. The prompt now asks about the counts for every $k$.
2. `x.grp.abelian.finite-structure.15` (What else a reader might find), error. "The same division gives the count for any elementary abelian group" was false for odd $p$: $C_3 \times C_3$ has $48$ ordered bases and $48 / 2! = 24$, but $6$ decompositions, since each subgroup of order $p$ has $p - 1$ generators. Answer: fixed. The remark now gives $|GL_n(\mathbb{F}_p)| / (n! \, (p-1)^n)$, with the reason, and the values $6$ for $C_3 \times C_3$ and $234$ for $C_3^3$; the script checks the formula against a search of decompositions for five elementary abelian groups.
3. `x.grp.abelian.finite-structure.15` (part (b), choices of $Y$), gap. "Fix one complement $Y_0 = \langle y_0 \rangle$" assumed that the complement is cyclic, which the theorem on cyclic subgroups of largest order does not give; and "every decomposition has orders $p^a$ and $p^b$" needed both factors to be non-trivial. Answer: fixed. The solution now shows that $G$ is not cyclic (its exponent $p^a$ is less than $p^{a+b}$), so neither factor is trivial; and that $Y_0$ is cyclic, because a primary cyclic decomposition of $Y_0$ together with $X$ is one of $G$, whose orders must be $p^a$ and $p^b$.
4. `grp.abelian.pair-counting-solutions`, `grp.abelian.subgroup-and-quotient-types.proof-induct-through-pth-powers` (fact (ii)) and `x.grp.abelian.finite-structure.06`, unclear. The letter $e$ named both an exponent and the identity. Answer: fixed. The exponents in the pair and in fact (ii) are now $f$ and $f_i$. Exercise 6(c) has no exponent called $e$; its "with $e$" now reads "together with the identity". Exponents with a subscript, $e_i$, are kept in the theorem on $p$-groups, its proofs and Exercise 3, where the subscript keeps them apart from the identity.
5. `grp.abelian.false-killed-subgroups-determine-infinite` (where the argument fails), unclear. For $\mathbb{Z}$ against $\mathbb{Z} \times \mathbb{Z}$ the first step of the criterion's proof that needs finiteness is (c) implies (d), which takes $n = |G|$; the unit named only (d) implies (b). Answer: fixed. Both steps are now named, (c) implies (d) first.
6. `grp.abelian.subgroup-and-quotient-types.proof-induct-through-pth-powers` (comparison of proofs, third route), gap. The formula $r_{p,k}(X) = \log_p |X^{p^{k-1}} \cap X[p]|$ was derived only for $p$-groups and applied to every finite abelian $X$. Answer: fixed. The paragraph now proves it for every finite abelian $X$, by applying [[grp.abelian.size-of-killed-subgroup]] to $X^{p^{k-1}}$ and then with $n = p$; the script checks it on four groups of mixed order.
7. `grp.abelian.type-of-p-group-unique.proof-induct-through-pth-powers` (the remark after the two proofs of uniqueness), nit. The two quotients $P[p^k] / P[p^{k-1}]$ and $P^{p^{k-1}} / P^{p^k}$ have exponent dividing $p$, not $p$, when trivial; and Proof A gives the dimension of the second only through $|P^n| = |P| / |P[n]|$. Answer: fixed. The remark says "exponent dividing $p$", gives the reason, and cites [[grp.abelian.power-and-torsion-subgroups]] for the second quotient.
8. `grp.abelian.isomorphism-criterion.proof-cycle-of-implications` (closing remark), nit. "With Proof B it becomes an induction straight from (c) to (a)" overstated: the induction gives that $G^p$ and $H^p$ have the same elementary divisors, and returning to $G$ needs $|G[p]| = |H[p]|$ prime by prime. Answer: fixed. The remark now says "from (c) to (b), after which (b) implies (a)", and writes out the return to $G$ through fact (ii) of Proof B on subgroups and quotients and $|G[p]| = |H[p]|$.
9. `grp.abelian.type-of-p-group-unique.proof-induct-through-pth-powers`, nit. Proof B proved only the "Consequently" part and borrowed the displayed formula from Proof A. Answer: fixed. Proof B now proves the formula itself, by strong induction on $|P|$: level $1$ from $|P[p]| = p^m$, and level $k$ from level $k - 1$ for $P^p$ through $|P^p[p^{j-1}]| = |P[p^j]| / |P[p]|$, which holds because the $p$-th power map carries $P[p^j]$ onto $P^p[p^{j-1}]$ with kernel $P[p]$. Its *Uses* now include [[grp.homs.first-isomorphism]], the front matter's reason for that entry says so, and the comparison of the two proofs was adjusted. The script checks the size identity on five $p$-groups.
10. `grp.abelian.subgroup-and-quotient-types.proof-kernels-and-images-of-powers` (Step 5), nit. "Each element of $S$ is such a product in exactly one way, so $S$ is a subgroup" was a non sequitur. Answer: fixed. $S$ is now a subgroup because $G$ is abelian and the $Y_{p,i}$ are subgroups; uniqueness of expressions then makes it the internal direct product.
11. `x.grp.abelian.finite-structure.10`, nit. Part (b) holds only for $n \ge 2$, since $\mathbb{Z}[1] = \mathbb{Z} / \mathbb{Z}$; and "neither is a direct factor" was loose for $G / G^n$, a quotient. Answer: fixed. Part (b) now says $n \ge 2$ and the solution notes the case $n = 1$; the remark now says that $G[n]$ and $G^n$ need not be direct factors, with $C_4$ and $n = 2$ as the witness, checked by the script.
12. `x.grp.abelian.finite-structure.03`, nit. "The reason for the equality before it" was ambiguous, since two equalities precede the blank. Answer: fixed. It now asks for the reason for the first equality, which is the one the solution explains.
13. `x.grp.abelian.finite-structure.15` (part (c)), nit. The part said "Deduce" but its solution does not use (b). Answer: fixed. It now says "Prove".
14. `grp.abelian.false-order-statistics-determine-nonabelian`, nit. The unit never said that $Q_8 \times C_2$ is non-abelian. Answer: fixed. It now gives $ij = k$ and $ji = -k$ in $Q_8$, and the script asserts both.
15. Front matter, `assumes`, nit. The reason for [[grp.products.crt]] omitted Exercise 6(c), and the reason for [[grp.foundations.order-of-power]] omitted Exercise 9(c). Answer: fixed. Both reasons now name them. The reasons for [[grp.cosets.lagrange]] and [[grp.homs.first-isomorphism]] were brought up to date with the changes for objections 9 and 17, and [[grp.linear.order-of-gl]] was added for the remark changed under objection 2.
16. `grp.abelian.pair-counting-solutions` (the heading), nit. The heading used a word of the kind the writing rules exclude. Answer: fixed. It now reads "the first invariants".
17. `x.grp.abelian.finite-structure.12`, nit. "Find both numbers for $G = C_9 \times C_3 \times C_3$" left the prime unnamed. Answer: fixed. It now says "for each prime $p$", and the solution gives the reason for the answer $0$ when $p \ne 3$. The script now asserts both answers, so the unit is marked `script`.

**Attack, round 2 (5 December 2026).** A second attacker examined the units changed in round 1, which include every unit that had an error or a gap, together with the reasons in `assumes`. It re-derived each of them independently, found Proof B of uniqueness sound and not circular (it proves the displayed formula by its own induction and borrows nothing from Proof A), recomputed the concrete claims of those units by brute-force script, with every result agreeing with the text, and confirmed the answers to objections 1 to 17. It raised five objections (1 unclear, 4 nits); all were answered by changes to the text, and none is open.

18. `grp.abelian.subgroup-and-quotient-types.proof-induct-through-pth-powers` (comparison of proofs, third route), unclear. The paragraph proved $r_{p,k}(X) = \log_p |X^{p^{k-1}} \cap X[p]|$ for every finite abelian $X$ and then said "the formula does not carry over to quotients", when what fails is the one-line inclusion argument; and its witness said only that $x$ has order $4$, which does not show that no element of order $2$ maps onto the coset. Answer: fixed. It now says "the one-line comparison does not carry over to quotients", and the witness reads: the coset $x\langle x^2 \rangle = \lbrace x, x^3 \rbrace$ has order $2$ while both its elements have order $4$.
19. `grp.abelian.type-of-p-group-unique.proof-induct-through-pth-powers` (comparing the two proofs), nit. "The list of orders of $P^p$ is the list of $P$ with every entry lowered by one and the zeros dropped" spoke of orders where only exponents are lowered by one. Answer: fixed. It now says that the list of exponents of $P^p$ is $e_1 - 1, \dots, e_m - 1$ with the zeros dropped, that is, each order divided by $p$ and the resulting $1$s dropped.
20. `grp.abelian.isomorphism-criterion.proof-cycle-of-implications` (closing remark), nit. "For a prime $p$ dividing it, $G^p$ is smaller than $G$" gave no reason, and the base case of the induction was not stated. Answer: fixed. The remark now says the induction is on $|G|$, settles $|G| = 1$ (both groups trivial, both lists empty), and gives the reason: some elementary divisor is a power of $p$, so $|G[p]| \ge p$ by fact (i) of Proof B on subgroups and quotients, and $|G^p| = |G| / |G[p]| < |G|$ by [[grp.abelian.power-and-torsion-subgroups]].
21. Front matter, `assumes`, nit. The reason for [[grp.cosets.lagrange]] omitted Exercise 10(b), where $4$ not dividing $6$ shows that the elements of $S_3$ with $g^2 = e$ are not a subgroup; the reason for [[grp.homs.first-isomorphism]] omitted Proof B on subgroups and quotients at $k = 1$, where $|Q| / |Q^p| \le |G| / |G^p|$. Answer: fixed. Both reasons now name these uses.
22. `x.grp.abelian.finite-structure.15` (part (c)), nit. "A primary cyclic decomposition of $G$ has at least two factors of $p$-power order" gave no reason. Answer: fixed. The solution now says that the factors of $p$-power order generate $G_p$, as in the proof of uniqueness in [[grp.abelian.finite-structure]] by [[grp.abelian.primary-decomposition-unique]], so that with none of them $G_p$ would be trivial and with one it would be cyclic.

**Script.** `checks/finite_structure.py` models every group by brute force: products of cyclic groups as tuples of residues, the unit groups modulo $15$, $32$ and $36$ as residues, $S_3$ by permutations, $Q_8$ and $Q_8 \times C_2$ by quaternion units, the Heisenberg group of order $27$ by its matrix multiplication, and $C_4$ acted on by $C_4$ by its multiplication rule. Decompositions, subgroups, quotients and isomorphisms are found by search, not by the theorems of the lesson. It asserts every concrete claim of the units marked `script`: the table of the opening pair with its column $k = 4$, that each count has reached the order of the group within the table, the quotients and the lists read off them, and that $C_8 \times C_2 \times C_2$ and $C_{16} \times C_2 \times C_2$ agree up to $k = 3$ and differ at $k = 4$; the example after the definition, with its splittings and its counts $r_{2,k}$ computed in the group of order $6480$; the three groups of order $5400$, with each splitting of a cyclic factor checked by an isomorphism found by search, the counts $|G[3]|$ computed in the groups themselves, and the splitting of $C_{180}$; the example in $C_8 \times C_2 \times C_2$, including the exponents, the types, $G^2 = \langle x^2 \rangle$ and $G^2 \cap G[2] = \langle x^4 \rangle$, and that no subgroup of order $16$ and no quotient by a subgroup of order $2$ has type $(2, 2)$; the decompositions of $C_4 \times C_2$ (its cyclic subgroups of orders $4$ and $2$, the four pairs, and $G[2]$) and the counts $3, 4, 4, 16, 12, 6, 9, 28$; the orders and exponents of the witness of order $16$ and the partitions of $n \le 4$ by largest part; the element orders of the Heisenberg group, $C_3^3$, $C_4 \times C_4$, $Q_8 \times C_2$ and the semidirect product, that the non-abelian ones are not abelian, and $ij = k$, $ji = -k$; the witnesses of the three other finite false statements; and the answers to Exercises 1, 2, 4, 5, 6, 7, 9, 12 and 14 (for 7, that both pairs named are decompositions; for 12, the two counts of $13$ for $p = 3$ and none for the primes $2$ to $13$ other than $3$; for 14, that partitions of $n \le 6$ are determined by their sum, largest part and number of parts, and the two partitions of $7$).

It also checks instances only, which do not earn the mark `script`: the formulas for $|G[n]|$ and $|G^n|$ on seven products and $n \le 24$; the identity $|P^p[p^{j-1}]| = |P[p^j]| / |P[p]|$ of Proof B of uniqueness on five $p$-groups; uniqueness of the orders, by listing every decomposition of eleven small groups; the formula $r_{p,k}(X) = \log_p |X^{p^{k-1}} \cap X[p]|$ of the third route on four groups of mixed order; the isomorphism criterion, by comparing all four conditions it can test, with isomorphisms found by search, on all pairs of products from two lists of orders $16$ and $24$; the theorem on subgroups and quotients, on every subgroup and quotient of six groups, including that every dominated type, the trivial type included, occurs for the five $p$-groups among them; Exercise 6(c) on every abelian group of order at most $72$; Exercise 10 on five groups and $n \le 12$, with $C_4[2] = C_4^2$ and its lack of a complement; Exercise 11 on one triple; the general claim of Exercise 12 on eleven groups; Exercise 13 on five groups, together with the facts about $Q_8$ in part (b); and Exercise 15: its formula on seven pairs $(a, b)$ with $p = 2, 3$, with the counts of cyclic subgroups and of complements behind it, that every complement is cyclic and the group is not cyclic on five pairs, and the formula $|GL_n(\mathbb{F}_p)| / (n! \, (p-1)^n)$ on five elementary abelian groups, with the ordered bases counted by search ($168$ for $\mathbb{F}_2^3$, $48$ for $\mathbb{F}_3^2$, $11232$ for $\mathbb{F}_3^3$).

Not checked by the script: the false statement about infinite groups, Exercise 3 and Exercise 8, and every general proof.
