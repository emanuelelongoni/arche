---
id: lesson.grp.solvable.mixed-sheet
title: Mixed sheet on commutators and solvable groups
cluster: grp.solvable
state: draft
assumes:
  - id: grp.solvable.solvable-group
    reason: Every unit uses the definition of a solvable group by the derived series, or by a series with abelian factors, and the derived length.
  - id: grp.solvable.closure-properties
    reason: Proof A of the theorem on abelian normal subgroups uses that a subgroup of a solvable group is solvable; Proof B of the theorem on triangular matrices uses that an extension of solvable groups is solvable, with the bounds dl(G) <= dl(N) + dl(G/N) (part 3) and dl(H) <= dl(G) for H <= G (part 1) on derived length; Exercises 1, 3, 5, 10, 14, 15 and 17, use that subgroups, quotients and extensions of solvable groups are solvable; Exercise 22 cites all three for its row on solvable groups.
  - id: grp.solvable.products-of-solvable-groups
    reason: Proof B of the theorem on triangular matrices uses that B_(n-1)(F) x F^x is solvable; Solution A of Exercise 15, Exercise 9 (S_3 x D_5 is solvable) and the entry for products in Exercise 22 use that a finite direct product of solvable groups is solvable.
  - id: grp.solvable.derived-series-functorial
    reason: Both proofs of the theorem on abelian normal subgroups use that each term of a derived series is characteristic; Exercise 22 uses that a homomorphism maps each term of the derived series into the corresponding term, for the projections of an infinite power.
  - id: grp.solvable.derived-subgroup-functorial
    reason: Step 4 of Proof A of the theorem on triangular matrices uses that H <= K implies H' <= K'.
  - id: grp.solvable.abelian-quotient-criterion
    reason: Proof A of the theorem on triangular matrices, and Exercises 3 and 11, bound a derived subgroup by the kernel of a homomorphism onto an abelian group.
  - id: grp.solvable.abelianisation-universal-property
    reason: Exercise 7 counts homomorphisms to C_6 through the abelianisation.
  - id: grp.solvable.order-below-60-solvable
    reason: Solution B of Exercise 5 and Exercise 17 (a), (c) use that groups of order less than 60 are solvable.
  - id: grp.solvable.orders-pq-p2q-pqr-solvable
    reason: Exercises 14 and 17 (a) use that groups of order p^2 q and pqr are solvable.
  - id: grp.solvable.burnside-paqb
    reason: Solution A of Exercise 5 and the remark on Exercise 17 (d) cite Burnside's theorem, stated without proof in lesson 5.
  - id: grp.solvable.minimal-normal-elementary-abelian
    reason: Exercise 4 and part (b) of Exercise 20 use that a minimal normal subgroup of a finite solvable group is elementary abelian.
  - id: grp.solvable.hall-existence
    reason: Exercise 9 compares its count of Hall subgroups with Hall's theorem.
  - id: grp.solvable.schur-zassenhaus-conjugacy
    reason: Exercise 13 compares its counts of complements with the Schur–Zassenhaus theorem.
  - id: grp.solvable.maximal-subgroup-prime-power-index
    reason: Exercise 16 compares the indices of the maximal subgroups of SL_2(F_3) with this theorem.
  - id: grp.solvable.supersolvable-group
    reason: The example of order 24 and Exercises 12, 18, 21, 22 and 23 use the definition of a supersolvable group (a series of subgroups normal in G with cyclic factors), and nothing else from lesson 9.
  - id: grp.sylow.counting
    reason: Exercises 5, 10 and 17 narrow the number of Sylow subgroups.
  - id: grp.sylow.conjugacy
    reason: The example of order 24 and Exercises 5 and 10 use that Sylow subgroups are conjugate.
  - id: grp.sylow.normal-iff-unique
    reason: Exercise 17 turns a unique Sylow subgroup into a normal one.
  - id: grp.actions.n-factorial
    reason: Exercises 5 and 10 let G act on four Sylow subgroups and get a homomorphism to S_4.
  - id: grp.actions.cauchy
    reason: The example of order 24 and Exercises 14 and 20 take an element of prime order.
  - id: grp.permutations.cayley
    reason: Exercise 14 embeds a group of order 90 in a symmetric group by left multiplication.
  - id: grp.permutations.sign
    reason: Exercise 14 composes the left regular representation with the sign.
  - id: grp.homs.characteristic-subgroup
    reason: Proof A of the theorem on abelian normal subgroups and Exercise 20 use that a characteristic subgroup of a normal subgroup is normal.
  - id: grp.homs.first-isomorphism
    reason: Proof B of the theorem on triangular matrices, Solution A of Exercise 15 and Exercise 19 identify a quotient with an image.
  - id: grp.homs.second-isomorphism
    reason: Solution B of Exercise 15 identifies M/(M cap N) with MN/N.
  - id: grp.homs.correspondence
    reason: Exercises 18, 21, 22 and 23 pass normal series between G and a quotient.
  - id: grp.cosets.index-two-normal
    reason: The example of order 24 and Exercise 1 (a) use that a subgroup of index 2 is normal.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: Exercise 22 uses that a group that is cyclic modulo a central subgroup is abelian.
techniques: [tech.compute-with-central-commutators, tech.translate-into-commutator-language, tech.expand-a-commutator-of-products, tech.abelianise, tech.pin-down-a-map-by-generator-images, tech.write-generators-as-commutators, tech.choose-an-extremal-object, tech.pass-through-a-characteristic-subgroup, tech.restrict-and-project-a-series, tech.induct-along-a-series, tech.assemble-from-normal-subgroup-and-quotient, tech.map-into-a-product-by-components, tech.slide-across-the-diamond, tech.do-linear-algebra-over-fp, tech.project-onto-a-factor, tech.list-the-possible-kernels, tech.narrow-the-sylow-count, tech.count-elements-until-no-room, tech.compare-the-order-with-n-factorial, tech.act-on-itself-by-translation, tech.track-a-parity-invariant, tech.stabilise-a-flag, tech.search-the-small-groups-first, tech.drop-a-hypothesis, tech.ask-for-the-converse]
connections:
  - from: grp.solvable.abelian-normal-subgroup-inside-normal
    rel: generalises
    to: grp.solvable.nontrivial-normal-p-subgroup
    reason: Part 2 of the theorem of lesson 6, that G^(n-1) is a non-trivial abelian characteristic subgroup of a finite solvable G of derived length n, is Proof A with N = G; the theorem here places such a subgroup inside any non-trivial normal subgroup and needs no finiteness.
  - from: grp.solvable.abelian-normal-subgroup-inside-normal
    rel: uses
    to: grp.solvable.derived-series-functorial
    reason: Proof A uses that the last non-trivial term of the derived series of N is characteristic in N; Proof B uses that the terms of the derived series of G are normal in G.
  - from: grp.solvable.false-cyclic-normal-subgroup-inside-normal
    rel: contrasts-with
    to: grp.solvable.supersolvable-group
    reason: In a supersolvable group every non-trivial normal subgroup contains a non-trivial cyclic subgroup normal in G (intersect a series with cyclic factors with it); in the solvable group A_4 the normal subgroup V_4 contains none.
  - from: grp.solvable.triangular-matrices-solvable
    rel: specialises
    to: grp.linear.triangular-group-solvable
    reason: The planned theorem of grp.linear says that the triangular group is solvable and gives its derived length exactly; the theorem here gives only an upper bound, the one Proof A reaches.
  - from: grp.solvable.triangular-matrices-solvable
    rel: uses
    to: grp.solvable.closure-properties
    reason: Proof B builds B_n(F) as an extension of an abelian group by B_(n-1)(F) x F^x and applies part 3 of the closure theorem.
  - from: grp.solvable.eg-solvable-not-supersolvable-of-order-24
    rel: illuminates
    to: grp.solvable.false-subgroups-of-every-order-implies-supersolvable
    reason: S_4 has a subgroup of every order dividing 24 and is not supersolvable; SL_2(F_3), also solvable and not supersolvable, has no subgroup of order 12, so the property of having subgroups of every order separates two groups that supersolvability does not.
checks:
  scripts: [checks/mixed_sheet.py]
  attack: {date: 2026-12-05, objections: 11, open: 0, note: "two rounds: round 1 read the whole lesson and re-derived every unit, raising 7 objections (0 error, 0 gap, 2 unclear, 5 nit), all accepted and fixed; round 2 re-examined the 7 units changed in round 1 (including the 2 with an unclear objection) and the assumes reasons, raising 4 objections (0 error, 0 gap, 0 unclear, 4 nit), all accepted and fixed; none rejected or disputed in either round; what changed in round 2 (the example of order 24, Exercise 23 and the assumes reasons) has not been re-examined"}
---

# Mixed sheet on commutators and solvable groups

Throughout, $e$ is the identity of a group, $1$ is the trivial subgroup, and conjugation is written out as $gxg^{-1}$ and $gHg^{-1}$. The commutator is $[a,b] = aba^{-1}b^{-1}$, and $G' = [G,G]$; the derived series is $G^{(0)} = G$, $G^{(i+1)} = (G^{(i)})'$, and $\operatorname{dl}(G)$ is the derived length ([[grp.solvable.derived-series]]). Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. $D_n$ has order $2n$. A group is **supersolvable** if it has a series $G = G_0 \ge G_1 \ge \dots \ge G_k = 1$ in which every $G_i$ is normal in $G$ and every factor $G_i/G_{i+1}$ is cyclic ([[grp.solvable.supersolvable-group]]); this sheet uses that definition and nothing else from lesson 9.

The sheet has two theorems of its own, which other clusters may cite, an example and three false statements; then twenty-three exercises drawn from the whole cluster and from earlier clusters. The exercises are in no order that follows the route, and their statements do not say where the method comes from. Which lessons each one draws on is listed after the exercises, under Techniques and Connections.

The group $SL_2(\mathbb{F}_3)$ of $2 \times 2$ matrices of determinant $1$ over the field with three elements appears often ([[grp.zoo.sl2-f3]]). In it, as in lessons 3, 4 and 7,

$$i = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}, \qquad j = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}, \qquad k = ij, \qquad u = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix},$$

$Q = \lbrace \pm I, \pm i, \pm j, \pm k \rbrace$ is a normal quaternion subgroup of order $8$ (the matrices of trace $0$ together with $\pm I$), $u$ has order $3$, and conjugation by $u$ permutes the three subgroups $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ cyclically ([[grp.solvable.eg-sl2-f3-complement-of-q8]]). Counting by order, $SL_2(\mathbb{F}_3)$ has one element of order $1$, one of order $2$ (namely $-I$), six of order $4$, eight of order $3$ and eight of order $6$ ([[grp.solvable.eg-sl2-f3-from-q8-and-c3]]).

## Two cases first

A mixed sheet has no single phenomenon to show, so it has no pair: its exercises draw on every lesson of the cluster, and a pair placed first would cue one method.

## Statements

<!-- unit: kind=theorem id=grp.solvable.abelian-normal-subgroup-inside-normal check=attacked -->
**Theorem (an abelian normal subgroup inside every normal subgroup).** Let $G$ be a solvable group, not necessarily finite, and $N$ a non-trivial normal subgroup of $G$. Then $N$ contains a non-trivial abelian subgroup $A$ that is normal in $G$. Moreover $A$ can be chosen characteristic in $N$.

Proof A uses only that $N$ is solvable, so the conclusion holds for every non-trivial solvable normal subgroup of any group. Solvability cannot be dropped altogether ([[grp.solvable.false-abelian-normal-subgroup-without-solvability]]), and "abelian" cannot be strengthened to "cyclic" ([[grp.solvable.false-cyclic-normal-subgroup-inside-normal]]).

<!-- unit: kind=theorem id=grp.solvable.triangular-matrices-solvable check=attacked -->
**Theorem (triangular matrices).** Let $F$ be a field, $n \ge 1$, and $B_n(F)$ the set of invertible upper triangular $n \times n$ matrices over $F$. Then $B_n(F)$ is a subgroup of $GL_n(F)$, and it is solvable, of derived length at most $1 + \lceil \log_2 n \rceil$.

The bound is attained when $F$ has more than two elements ([[x.grp.solvable.derived-series.15]] computes the derived length exactly). Proof B gives the weaker bound $n$.

## Proofs

<!-- unit: kind=proof id=grp.solvable.abelian-normal-subgroup-inside-normal.proof-last-term-of-the-derived-series-of-n of=grp.solvable.abelian-normal-subgroup-inside-normal check=attacked -->
**Proof A: the last non-trivial term of the derived series of $N$.**

*Idea.* The last non-trivial term of the derived series of $N$ is abelian, and, being defined from $N$ alone, it is characteristic in $N$, hence normal in $G$.

$N$ is solvable, being a subgroup of the solvable group $G$ (part 1 of [[grp.solvable.closure-properties]]). Let $d = \operatorname{dl}(N)$. Since $N \ne 1$ and only the trivial group has derived length $0$, $d \ge 1$. Put $A = N^{(d-1)}$. Then $A \ne 1$, because $d$ is the least index with $N^{(d)} = 1$; $A \le N$; and $A' = N^{(d)} = 1$, so $A$ is abelian. Every automorphism of $N$ maps each term of the derived series of $N$ onto itself ([[grp.solvable.derived-series-functorial]]), so $A$ is characteristic in $N$. For $g \in G$, the map $x \mapsto gxg^{-1}$ restricts to an automorphism of $N$, because $N$ is normal in $G$; so $gAg^{-1} = A$, and $A$ is normal in $G$ ([[grp.homs.characteristic-subgroup]]). $\blacksquare$

*Uses.* [[grp.solvable.closure-properties]] (part 1), [[grp.solvable.derived-series-functorial]], [[grp.homs.characteristic-subgroup]].

*Packaging.* Direct, with an extremal choice: the last non-trivial term of a descending series.

<!-- unit: kind=proof id=grp.solvable.abelian-normal-subgroup-inside-normal.proof-intersect-with-the-derived-series-of-g of=grp.solvable.abelian-normal-subgroup-inside-normal check=attacked -->
**Proof B: cut $N$ by the derived series of $G$.**

*Idea.* Intersect $N$ with the terms of the derived series of $G$ and take the last non-trivial intersection: its commutators lie in $N$ and in the next term of the series, whose intersection with $N$ is trivial.

Let $m = \operatorname{dl}(G)$, so $G^{(m)} = 1$. Each $G^{(i)}$ is characteristic in $G$ ([[grp.solvable.derived-series-functorial]]), so normal. Put $N_i = N \cap G^{(i)}$ for $0 \le i \le m$. Each $N_i$ is normal in $G$, as an intersection of two normal subgroups. $N_0 = N \ne 1$ and $N_m = N \cap 1 = 1$, so there is a largest $i$ with $N_i \ne 1$, and $i < m$. Put $A = N_i$. For $a, b \in A$, the commutator $[a,b]$ lies in $N$, because $a, b \in N$ and $N$ is a subgroup, and lies in $(G^{(i)})' = G^{(i+1)}$, because $a, b \in G^{(i)}$. So $[a,b] \in N_{i+1} = 1$, by the choice of $i$. Hence $A$ is abelian, non-trivial and normal in $G$. $\blacksquare$

*Uses.* [[grp.solvable.derived-series-functorial]], [[grp.solvable.solvable-group]].

*Packaging.* Direct, with an extremal choice: the largest index at which the intersection is non-trivial.

*Comparing the proofs.* The two ideas differ: A looks only at $N$, B at how $N$ sits in a series of $G$. Proof A gives a subgroup that is characteristic in $N$, which Exercise 20 needs, and it works whenever $N$ is solvable, even if $G$ is not. Proof B gives a subgroup of the form $N \cap G^{(i)}$, and it works for any series $G = G_0 \ge G_1 \ge \dots \ge G_m = 1$ of normal subgroups of $G$ with abelian factors in place of the derived series, since only $G_i' \le G_{i+1}$ was used. The two subgroups can differ: in $G = S_3 \times C_3$ with $N = A_3 \times C_3$, which is abelian, Proof A returns $N$ itself, while $G' = A_3 \times 1$ and $G'' = 1$, so Proof B returns $A_3 \times 1$. For finite $G$ a third route is to take a minimal normal subgroup of $G$ inside $N$, which is elementary abelian ([[grp.solvable.minimal-normal-elementary-abelian]]); it needs finiteness, and its subgroup need not be characteristic in $N$ (Exercise 20).

<!-- unit: kind=proof id=grp.solvable.triangular-matrices-solvable.proof-filtration-by-superdiagonals of=grp.solvable.triangular-matrices-solvable check=attacked -->
**Proof A: the filtration by superdiagonals.**

*Idea.* Reading off the diagonal is a homomorphism onto an abelian group, so the derived subgroup is unitriangular; in a unitriangular group, each commutator pushes the non-zero entries above the diagonal twice as far from it.

*Notation.* For $m \ge 0$ let $N(m)$ be the set of $n \times n$ matrices $X$ over $F$ with $X_{ab} = 0$ whenever $b - a < m$; so $N(0)$ is the set of upper triangular matrices, $N(1)$ the strictly upper triangular ones, and $N(m) = 0$ for $m \ge n$. For $m \ge 1$ let $U(m) = \lbrace I + X : X \in N(m) \rbrace$.

*Step 1: $N(r)N(s) \subseteq N(r+s)$.* For $X \in N(r)$ and $Y \in N(s)$, $(XY)_{ac} = \sum_b X_{ab} Y_{bc}$, and a term is non-zero only if $b - a \ge r$ and $c - b \ge s$, which forces $c - a \ge r + s$. In particular, for $X \in N(1)$, $X^n \in N(n) = 0$.

*Step 2: $B_n(F)$ is a group, and $B_n(F)' \le U(1)$.* By Step 1 with $r = s = 0$, a product of upper triangular matrices is upper triangular, and its $(a,a)$ entry is $\sum_b X_{ab}Y_{ba} = X_{aa}Y_{aa}$, since $X_{ab} = 0$ for $b < a$ and $Y_{ba} = 0$ for $b > a$. An invertible upper triangular $g$ has non-zero diagonal entries (its determinant is their product), so $g = D(I + X)$ with $D$ the diagonal part of $g$ and $X = D^{-1}g - I \in N(1)$. Then $(I + X)^{-1} = I - X + X^2 - \dots + (-1)^{n-1}X^{n-1}$, by Step 1, and $g^{-1} = (I+X)^{-1}D^{-1}$ is upper triangular. So $B_n(F)$ is a subgroup of $GL_n(F)$, and $\delta(g) = (g_{11}, \dots, g_{nn})$ is a homomorphism from $B_n(F)$ onto the abelian group $(F^\times)^n$, with kernel $U(1)$. Hence $B_n(F)' \le U(1)$ ([[grp.solvable.abelian-quotient-criterion]]).

*Step 3: $U(m)$ is a subgroup, and $U(m)' \le U(2m)$.* For $X, Y \in N(m)$, $(I + X)(I + Y) = I + (X + Y + XY)$ with $XY \in N(2m) \subseteq N(m)$, and $(I + X)^{-1} = I - X + X^2 - \dots$ lies in $U(m)$. So $U(m)$ is a subgroup. The map $\theta(I + X) = X + N(2m)$, from $U(m)$ to the additive group $N(m)/N(2m)$, is a homomorphism, since $X + Y + XY \equiv X + Y$ modulo $N(2m)$. Its image is abelian and its kernel is $U(2m)$, so $U(m)' \le U(2m)$.

*Step 4.* By induction on $k \ge 0$, $B_n(F)^{(k+1)} \le U(2^k)$: for $k = 0$ this is Step 2, and if it holds for $k$, then $B_n(F)^{(k+2)} = (B_n(F)^{(k+1)})' \le U(2^k)' \le U(2^{k+1})$, using that $H \le K$ implies $H' \le K'$ (the commutators of $H$ are among those of $K$; [[grp.solvable.derived-subgroup-functorial]]) and Step 3. Take $k = \lceil \log_2 n \rceil$; then $2^k \ge n$, so $U(2^k) = 1$ and $B_n(F)^{(1+k)} = 1$. $\blacksquare$

*Uses.* [[grp.solvable.abelian-quotient-criterion]], [[grp.solvable.derived-subgroup-functorial]], [[grp.solvable.solvable-group]].

*Packaging.* Direct; Step 4 is an induction on the number of derived subgroups taken.

<!-- unit: kind=proof id=grp.solvable.triangular-matrices-solvable.proof-induct-on-the-size-through-the-last-column of=grp.solvable.triangular-matrices-solvable check=attacked -->
**Proof B: delete the last row and column.**

*Idea.* Forgetting the last column, apart from its diagonal entry, is a homomorphism onto $B_{n-1}(F) \times F^\times$ whose kernel is abelian; solvability passes to extensions.

That $B_n(F)$ is a subgroup is Step 2 of Proof A. Induct on $n$. For $n = 1$, $B_1(F) = F^\times$ is abelian, of derived length at most $1$. Let $n \ge 2$ and write $g \in B_n(F)$ in blocks as

$$g = \begin{pmatrix} g_0 & v \\ 0 & a \end{pmatrix}, \qquad g_0 \in B_{n-1}(F),\ v \in F^{n-1} \text{ a column},\ a \in F^\times .$$

Block multiplication gives

$$\begin{pmatrix} g_0 & v \\ 0 & a \end{pmatrix} \begin{pmatrix} h_0 & w \\ 0 & b \end{pmatrix} = \begin{pmatrix} g_0h_0 & g_0w + vb \\ 0 & ab \end{pmatrix},$$

so $\varphi(g) = (g_0, a)$ is a homomorphism from $B_n(F)$ to $B_{n-1}(F) \times F^\times$, onto (take $v = 0$). Its kernel $K$ is the set of matrices with $g_0 = I$ and $a = 1$, and the same formula gives $\begin{pmatrix} I & v \\ 0 & 1 \end{pmatrix}\begin{pmatrix} I & w \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} I & v + w \\ 0 & 1 \end{pmatrix}$: $K$ is isomorphic to the additive group $F^{n-1}$, so it is abelian. By the first isomorphism theorem $B_n(F)/K \cong B_{n-1}(F) \times F^\times$ ([[grp.homs.first-isomorphism]]). By induction $B_{n-1}(F)$ is solvable, and $F^\times$ is abelian, so the product is solvable, of derived length $\max(\operatorname{dl}(B_{n-1}(F)), \operatorname{dl}(F^\times)) = \operatorname{dl}(B_{n-1}(F))$ ([[grp.solvable.products-of-solvable-groups]]; the maximum is the first term because $F^\times$ is isomorphic to the subgroup of diagonal matrices $\mathrm{diag}(t, 1, \dots, 1)$ of $B_{n-1}(F)$, and part 1 of [[grp.solvable.closure-properties]] applies). By part 3 of [[grp.solvable.closure-properties]], $B_n(F)$ is solvable with $\operatorname{dl}(B_n(F)) \le 1 + \operatorname{dl}(B_{n-1}(F)) \le 1 + (n - 1) = n$. $\blacksquare$

*Uses.* [[grp.homs.first-isomorphism]], [[grp.solvable.products-of-solvable-groups]], [[grp.solvable.closure-properties]] (parts 1 and 3).

*Packaging.* Induction on $n$.

*Comparing the proofs.* The two ideas differ. Proof A uses the multiplication of matrices in earnest, through the products $N(r)N(s) \subseteq N(r+s)$, and gives the logarithmic bound, which is sharp when $F$ has more than two elements. Proof B uses only block multiplication and the closure of solvability under extensions, and gives the bound $n$, which equals the logarithmic bound for $n \le 3$ (so it is sharp there when $F$ has more than two elements) and is worse from $n = 4$ on. Over $\mathbb{F}_2$, where $B_n(\mathbb{F}_2)$ is the unitriangular group, the bound is not attained in the cases the script computes: $B_1$, $B_2$, $B_3$, $B_4$ over $\mathbb{F}_2$ have derived lengths $0$, $1$, $2$, $2$, against logarithmic bounds $1$, $2$, $3$, $3$. Proof B generalises more readily: the same argument shows that block upper triangular matrices whose diagonal blocks run through solvable groups form a solvable group. In the language of flags, $B_n(F)$ is the stabiliser of the chain of subspaces $\langle e_1 \rangle < \langle e_1, e_2 \rangle < \dots$, and Proof B restricts to the hyperplane $\langle e_1, \dots, e_{n-1} \rangle$ and to the line it leaves ([[grp.linear.borel-subgroup]]). Proof A refines to the statement that the unitriangular group is nilpotent, the subject of [[grp.linear.unitriangular-group]].

## Examples and false neighbours

<!-- unit: kind=example id=grp.solvable.eg-solvable-not-supersolvable-of-order-24 check=attacked,script -->
**Example ($S_4$ and $SL_2(\mathbb{F}_3)$: two solvable groups of order $24$ that are not supersolvable).**

*Derived series.* For $S_4$ it is $S_4 > A_4 > V_4 > 1$, of orders $24, 12, 4, 1$ ([[grp.solvable.eg-derived-series-of-s4]]). For $SL_2(\mathbb{F}_3)$ it is $SL_2(\mathbb{F}_3) > Q > \lbrace \pm I \rbrace > 1$, of orders $24, 8, 2, 1$ ([[grp.solvable.eg-sl2-f3-from-q8-and-c3]]). Both groups are solvable of derived length $3$, and they are not isomorphic, since their derived subgroups have different orders.

*Sylow $2$-subgroups.* $S_4$ has three, each isomorphic to $D_4$, conjugate and not normal ([[grp.zoo.s4-sylow-subgroups]]). $SL_2(\mathbb{F}_3)$ has one, $Q \cong Q_8$, which is normal: its eight elements are exactly those of order $1$, $2$ or $4$, so every $2$-subgroup lies in $Q$ (Lagrange: a $2$-subgroup has elements of order $1$, $2$ or $4$ only, since there is no element of order $8$). $D_4$ has five elements of order $2$ and $Q_8$ has one.

*No subgroup of order $12$ in $SL_2(\mathbb{F}_3)$.* Suppose $H \le SL_2(\mathbb{F}_3)$ has order $12$. It has index $2$, so it is normal ([[grp.cosets.index-two-normal]]) and the quotient has order $2$; so $g^2 \in H$ for every $g$. An element $g$ of order $3$ satisfies $g = g^4 = (g^2)^2$, so it is a square, and $H$ contains all eight elements of order $3$. With $e$ that is nine elements. The square $i^2 = -I$ lies in $H$ as well, so for each element $g$ of order $3$ the product $-g = (-I)g$ lies in $H$. Since $-I$ is central of order $2$ and $g$ has order $3$, $(-g)^2 = g^2 \ne e$, $(-g)^3 = -I \ne e$ and $(-g)^6 = e$, so $-g$ has order $6$; and $g \mapsto -g$ is injective. So $H$ also contains eight elements of order $6$, and $|H| \ge 9 + 8 = 17 > 12$: a contradiction. $S_4$, by contrast, has $A_4$ of order $12$, and has a subgroup of every order dividing $24$ ([[grp.solvable.eg-s4-has-subgroups-of-every-order]]).

*Normal subgroups.* For $S_4$ they are $1$, $V_4$, $A_4$, $S_4$ ([[grp.permutations.normal-subgroups-of-sn]]). For $SL_2(\mathbb{F}_3)$ they are $1$, $\lbrace \pm I \rbrace$, $Q$ and the whole group. Indeed, let $M$ be normal. If $3$ divides $|M|$, then $M$ has an element of order $3$ ([[grp.actions.cauchy]]), so it contains a Sylow $3$-subgroup, hence all four, which are conjugate ([[grp.sylow.conjugacy]]); then $|M| \ge 9$ and $|M|$ divides $24$, so $|M|$ is $12$ or $24$, and $12$ is impossible. If $3$ does not divide $|M|$, then $M$ is a $2$-group, so $M \le Q$; of the six subgroups $1$, $\lbrace \pm I \rbrace$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$, $Q$ of $Q$, the three cyclic ones of order $4$ are moved by $u$.

*Neither is supersolvable.* Suppose $G = G_0 \ge \dots \ge G_k = 1$ is a series of subgroups normal in $G$ with cyclic factors, and let $G_j$ be its last non-trivial term. Then $G_j = G_j/G_{j+1}$ is a non-trivial cyclic normal subgroup of $G$. In $S_4$ there is none: $V_4$, $A_4$ and $S_4$ are not cyclic. In $SL_2(\mathbb{F}_3)$ the only one is $\lbrace \pm I \rbrace$, so $G_j = \lbrace \pm I \rbrace$. The smallest term of the series that properly contains $\lbrace \pm I \rbrace$ is a normal subgroup, so it is $Q$ or the whole group, and the factor at that step is $Q/\lbrace \pm I \rbrace$ or $SL_2(\mathbb{F}_3)/\lbrace \pm I \rbrace$. Neither is cyclic: every element of $Q$ squares into $\lbrace \pm I \rbrace$, so $Q/\lbrace \pm I \rbrace$ is a Klein four-group; and $SL_2(\mathbb{F}_3)/\lbrace \pm I \rbrace$ is not abelian, since otherwise $SL_2(\mathbb{F}_3)' \le \lbrace \pm I \rbrace$, while $SL_2(\mathbb{F}_3)' = Q$.

*What tells them apart, and what does not.* Derived series, Sylow $2$-subgroups, centres (trivial for $S_4$, $\lbrace \pm I \rbrace$ for $SL_2(\mathbb{F}_3)$) and the orders of subgroups all differ; solvability, derived length and the failure of supersolvability do not. In both groups a maximal subgroup has index $4$ (a point stabiliser $S_3$ in $S_4$; a cyclic subgroup of order $6$ in $SL_2(\mathbb{F}_3)$, Exercise 16), which gives a third reason why neither is supersolvable once one knows that the maximal subgroups of a finite supersolvable group have prime index ([[grp.solvable.supersolvable-maximal-subgroups-prime-index]]).

<!-- unit: kind=false-statement id=grp.solvable.false-abelian-normal-subgroup-without-solvability check=attacked,script -->
**False statement.** *Every non-trivial normal subgroup $N$ of a group $G$ contains a non-trivial abelian subgroup that is normal in $G$.*

*Why it is tempting.* It holds in every solvable group, and in every finite group one can take a minimal normal subgroup inside $N$, which looks like it should be small and so abelian.

*Witness.* $G = N = A_5$. It is simple ([[grp.permutations.a5-simple]]), so its normal subgroups are $1$ and $A_5$, and $A_5$ is not abelian. So no non-trivial abelian subgroup is normal.

*Where the argument fails.* Proof A needs $N$ solvable: here $N' = N$ ([[grp.solvable.an-perfect]]), so the derived series of $N$ never reaches $1$ and has no last non-trivial term. Proof B needs a term of the derived series of $G$ whose intersection with $N$ is $1$, and there is none. A minimal normal subgroup of a finite group is a product of isomorphic simple groups, abelian only when those are of prime order ([[grp.solvable.false-minimal-normal-subgroup-is-abelian]]).

<!-- unit: kind=false-statement id=grp.solvable.false-cyclic-normal-subgroup-inside-normal check=attacked,script -->
**False statement.** *Every non-trivial normal subgroup $N$ of a solvable group $G$ contains a non-trivial cyclic subgroup that is normal in $G$.*

*Why it is tempting.* An abelian group contains cyclic subgroups, and the theorem gives an abelian normal subgroup inside $N$; one expects to shrink it further.

*Witness.* $G = A_4$ and $N = V_4$. The normal subgroups of $A_4$ are $1$, $V_4$ and $A_4$, so the only non-trivial normal subgroup of $A_4$ inside $V_4$ is $V_4$ itself, which is not cyclic. Each subgroup of order $2$ of $V_4$ is moved by conjugation by a $3$-cycle, which permutes the three double transpositions cyclically.

*Where the argument fails.* A cyclic subgroup of the abelian group $A$ need not be normal in $G$: being normal in $A$ does not make it normal in $G$. The statement holds when $G$ is supersolvable: intersecting a series of subgroups normal in $G$ with cyclic factors with $N$ gives subgroups normal in $G$ whose factors are subgroups of cyclic groups, and the last non-trivial one is a cyclic normal subgroup inside $N$. That is how solvable and supersolvable groups differ here.

<!-- unit: kind=false-statement id=grp.solvable.false-upper-and-lower-unitriangular-generate-solvable check=attacked,script -->
**False statement.** *The subgroup of $GL_2(F)$ generated by the upper unitriangular matrices and the lower unitriangular matrices is solvable.*

*Why it is tempting.* Each of the two subgroups is abelian (each is isomorphic to the additive group of $F$), and they are conjugate: conjugating by $w = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ swaps them. The theorem on triangular matrices seems to apply to each "up to a change of basis".

*Witness.* $F = \mathbb{F}_5$, with $x = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $y = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$. Every unitriangular matrix over $\mathbb{F}_5$ is a power of $x$ or of $y$, since $x^z = \begin{pmatrix} 1 & z \\ 0 & 1 \end{pmatrix}$. These matrices generate $SL_2(\mathbb{F}_5)$ ([[grp.linear.transvections-generate]]), a group of order $120$. Its quotient by $\lbrace \pm I \rbrace$ is $PSL_2(\mathbb{F}_5)$, a non-abelian simple group of order $60$ ([[grp.linear.psl-simple]]), which is not solvable ([[grp.solvable.solvable-simple-is-prime-order]]); so $SL_2(\mathbb{F}_5)$ is not solvable. The script finds that $\langle x, y \rangle$ has order $120$ and equals its own derived subgroup.

*Where the argument fails.* Each subgroup lies in a conjugate of $B_2(F)$, but not in the same conjugate; the theorem says nothing about the subgroup generated by two solvable subgroups, which need not be solvable ([[grp.solvable.false-join-of-solvable-subgroups-is-solvable]]). Over $\mathbb{F}_2$ and $\mathbb{F}_3$ the same construction gives $SL_2(\mathbb{F}_2) \cong S_3$ and $SL_2(\mathbb{F}_3)$, both solvable. Over $\mathbb{F}_4$ the two subgroups generate $SL_2(\mathbb{F}_4)$, of order $60$, which is perfect, so not solvable either; the script checks this too.

## Exercises

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.01 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 1.** True or false?

(a) A group with a solvable subgroup of index $2$ is solvable.
(b) A group with a solvable subgroup of index $5$ is solvable.
(c) If $G/Z(G)$ is solvable, then $G$ is solvable.
(d) A finite group all of whose proper subgroups are solvable is solvable.
(e) $GL_2(\mathbb{F}_3)$ is solvable.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False. (e) True.

(a) A subgroup $H$ of index $2$ is normal ([[grp.cosets.index-two-normal]]) and $G/H$ has order $2$, so it is abelian. $H$ and $G/H$ are solvable, so $G$ is (part 3 of [[grp.solvable.closure-properties]]).

(b) In $S_5$ the stabiliser of the point $5$ is a copy of $S_4$, which is solvable, of index $5$. $S_5$ is not solvable: $S_5' = A_5$ and $A_5' = A_5$, so its derived series never reaches $1$ ([[grp.solvable.sn-not-solvable]]). Index $5$ does not make the subgroup normal, so part 3 of the closure theorem does not apply.

(c) $Z(G)$ is abelian, so solvable, and normal; with $G/Z(G)$ solvable, part 3 of the closure theorem applies.

(d) $A_5$: its proper subgroups have orders $1, 2, 3, 4, 5, 6, 10, 12$, all less than $60$, so they are solvable ([[grp.solvable.order-below-60-solvable]]), while $A_5$ is not ([[grp.solvable.false-solvable-proper-subgroups-imply-solvable]]).

(e) The determinant maps $GL_2(\mathbb{F}_3)$ onto the abelian group $\mathbb{F}_3^\times$ with kernel $SL_2(\mathbb{F}_3)$, which is solvable (it has the normal subgroup $Q$ of order $8$ with quotient of order $3$). By the closure theorem $GL_2(\mathbb{F}_3)$ is solvable; its derived series has orders $48, 24, 8, 2, 1$ ([[grp.solvable.eg-derived-series-of-gl2-f3]]).

**Techniques.** [[tech.assemble-from-normal-subgroup-and-quotient]] in (a), (c) and (e).

**Where else.** [[grp.solvable.eg-sl2-f3-from-q8-and-c3]]; [[grp.solvable.eg-s4-from-v4-and-s3]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** In a group $G$, let $x$ and $y$ be elements such that $c = [x,y]$ commutes with both $x$ and $y$ and has order $5$. Write each of $[x^4, y^9]$, $[x^{-1}, y^2]$ and $(xy)^4 y^{-4} x^{-4}$ as $c^r$ with $0 \le r < 5$. Check the answers in the group of upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_5$, with $x = I + E_{12}$ and $y = I + E_{23}$, where $E_{ab}$ has $1$ in place $(a,b)$ and $0$ elsewhere.

<details>
<summary>Solution</summary>

**Answer.** $[x^4, y^9] = c$, $[x^{-1}, y^2] = c^3$, $(xy)^4 y^{-4} x^{-4} = c^4$.

Since $x$ and $y$ commute with $c$, $[x^m, y^n] = c^{mn}$ for all integers $m, n$ ([[grp.solvable.central-commutator-powers]]), and $(xy)^n = x^n y^n [y,x]^{n(n-1)/2}$ ([[grp.solvable.power-of-product-with-central-commutator]]), where $[y,x] = c^{-1}$.

- $[x^4, y^9] = c^{36} = c^{36 - 35} = c$.
- $[x^{-1}, y^2] = c^{-2} = c^3$.
- $(xy)^4 = x^4 y^4 c^{-6}$, and $c^{-6} = c^4$ commutes with $x$ and $y$; so $(xy)^4 y^{-4} x^{-4} = x^4 y^4 c^4 y^{-4} x^{-4} = c^4$.

*The check.* Writing $(a, b, z)$ for $I + aE_{12} + bE_{23} + zE_{13}$, one has $(a,b,z)(a',b',z') = (a + a', b + b', z + z' + ab')$, and $[(a,b,z),(a',b',z')] = (0, 0, ab' - a'b)$ ([[grp.solvable.eg-commutators-in-heisenberg]]). So $c = [(1,0,0),(0,1,0)] = (0,0,1)$, which is central of order $5$. Then $x^4 = (4,0,0)$, $y^9 = (0,9,0) = (0,4,0)$, and $[x^4, y^9] = (0,0,16) = (0,0,1) = c$. Likewise $[x^{-1}, y^2] = (0, 0, -2) = (0,0,3) = c^3$. And $xy = (1,1,1)$; multiplying by $(1,1,1)$ three more times adds $1$ to the first two entries each time and adds $1 + k$ to the third, where $k = 1, 2, 3$ is the current first entry, so $(xy)^4 = (4, 4, 4 + 1 + 2 + 3) = (4,4,0)$, while $x^4y^4 = (4,0,0)(0,4,0) = (4,4,16) = (4,4,1)$; so $(xy)^4 = x^4y^4 \cdot (0,0,4)$, that is, $c^4$, as found.

**Techniques.** [[tech.compute-with-central-commutators]].

**Where else.** [[grp.solvable.central-commutator-powers.proof-commutator-map-is-a-homomorphism]]; [[grp.solvable.false-commutator-power-rule-without-centrality]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.03 form=prove marking=judged level=1 check=attacked,script -->
**Exercise 3.** Let $F$ be a field and let $\mathrm{Aff}(F)$ be the group of maps $F \to F$ of the form $t \mapsto at + b$ with $a \in F^\times$ and $b \in F$, under composition. Show that $\mathrm{Aff}(F)$ is metabelian. If $F$ has more than two elements, find its derived subgroup. Give two solutions.

<details>
<summary>Solution</summary>

Write $(a, b)$ for the map $t \mapsto at + b$. Then $(a,b) \circ (c,d)$ sends $t$ to $a(ct + d) + b$, so $(a,b)(c,d) = (ac, ad + b)$, the identity is $(1, 0)$, and $(a,b)^{-1} = (a^{-1}, -a^{-1}b)$.

*Solution A: a homomorphism onto an abelian group with abelian kernel.* By the product formula, $\tau(a, b) = a$ is a homomorphism from $\mathrm{Aff}(F)$ onto the abelian group $F^\times$. Its kernel is the group $T$ of translations $(1, b)$, and $(1,b)(1,d) = (1, b + d)$, so $T$ is isomorphic to the additive group of $F$, which is abelian. So $\mathrm{Aff}(F)' \le T$ ([[grp.solvable.abelian-quotient-criterion]]) and $\mathrm{Aff}(F)'' \le T' = 1$.

If $F$ has more than two elements, choose $s \in F^\times$ with $s \ne 1$. Then

$$[(s, 0), (1, b)] = (s,0)(1,b)(s^{-1},0)(1,-b) = (s, sb)(s^{-1}, 0)(1, -b) = (1, sb)(1, -b) = (1, (s - 1)b),$$

and $(s-1)b$ runs over $F$ as $b$ does. So every translation is a commutator, and $\mathrm{Aff}(F)' = T$. In particular $\mathrm{Aff}(F)$ is not abelian, and its derived length is exactly $2$. (For $F = \mathbb{F}_2$ the group has two elements and is abelian.)

*Solution B: inside the triangular matrices.* The map $(a, b) \mapsto \begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix}$ is injective, and it is a homomorphism, since

$$\begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix}\begin{pmatrix} c & d \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} ac & ad + b \\ 0 & 1 \end{pmatrix}.$$

So $\mathrm{Aff}(F)$ is isomorphic to a subgroup of $B_2(F)$, which has derived length at most $1 + \lceil \log_2 2 \rceil = 2$ ([[grp.solvable.triangular-matrices-solvable]]; for $2 \times 2$ matrices this is [[grp.solvable.eg-triangular-matrices-2x2]]). A subgroup has derived length at most that of the group (part 1 of [[grp.solvable.closure-properties]]). The derived subgroup is then found as in Solution A.

*Comparison.* Solution A finds the series inside the group; Solution B borrows it from a bigger group, at the cost of exhibiting the embedding. The script checks, for $F = \mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7$, that the derived series has orders $p(p-1), p, 1$ and that the map of Solution B is a homomorphism.

**Techniques.** [[tech.write-generators-as-commutators]] for $T \le \mathrm{Aff}(F)'$ in Solution A.

**Where else.** [[grp.solvable.eg-affine-group-f20]]; [[grp.solvable.eg-triangular-matrices-2x2]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Find all minimal normal subgroups of each of $SL_2(\mathbb{F}_3)$, $C_3 \times S_3$ and $C_2 \times A_4$, with their orders.

<details>
<summary>Solution</summary>

**Answer.** $SL_2(\mathbb{F}_3)$: one, $\lbrace \pm I \rbrace$, of order $2$. $C_3 \times S_3$: two, $C_3 \times 1$ and $1 \times A_3$, both of order $3$. $C_2 \times A_4$: two, $C_2 \times 1$ of order $2$ and $1 \times V_4$ of order $4$.

All three groups are solvable, so every minimal normal subgroup is an elementary abelian $p$-group ([[grp.solvable.minimal-normal-elementary-abelian]]), and every non-trivial normal subgroup contains one.

*$SL_2(\mathbb{F}_3)$.* Its normal subgroups are $1$, $\lbrace \pm I \rbrace$, $Q$ and the whole group ([[grp.solvable.eg-solvable-not-supersolvable-of-order-24]]); they form a chain, and the smallest non-trivial one is $\lbrace \pm I \rbrace$.

*$C_3 \times S_3$.* Write $C_3 = \langle c \rangle$ and $a = (1\,2\,3)$. A normal subgroup of order $2$ would be central, since conjugation fixes its only non-identity element; but the centre is $C_3 \times Z(S_3) = C_3 \times 1$, which has no element of order $2$. So a minimal normal subgroup is a $3$-group, and it lies in $P = C_3 \times A_3$, the normal Sylow $3$-subgroup, which contains every $3$-element. $P$ is not minimal, since it contains $C_3 \times 1$, which is normal. So the minimal normal subgroups have order $3$. $P$ has four subgroups of order $3$: $\langle (c, e) \rangle$, $\langle (e, a) \rangle$, $\langle (c, a) \rangle$, $\langle (c, a^2) \rangle$. The first two are normal ($c$ is central; $A_3$ is normal in $S_3$). Conjugation by $(e, (1\,2))$ fixes $c$ and sends $a$ to $a^{-1}$, so it sends $(c, a)$ to $(c, a^2)$, and the last two are not normal.

*$C_2 \times A_4$.* Write $C_2 = \lbrace 0, 1 \rbrace$ additively. The elements of order $3$ are the $(0, g)$ with $g$ a $3$-cycle, and the conjugacy class of $(0, g)$ is $\lbrace 0 \rbrace$ times the class of $g$ in $A_4$, which has $4$ elements ([[grp.zoo.a4]]). A normal subgroup of order $3$ would contain the whole class of its generator, so there is none. The elements of $2$-power order are the $(z, v)$ with $v \in V_4$; they form a normal subgroup $O = C_2 \times V_4$, elementary abelian of order $8$, and every normal $2$-subgroup lies in $O$. Order $2$: the centre is $C_2 \times Z(A_4) = C_2 \times 1$, so $C_2 \times 1$ is the only normal subgroup of order $2$. Order $4$: a normal subgroup $W$ of order $4$ that does not contain $C_2 \times 1$ meets $1 \times V_4$ in a subgroup of order at least $2$, because $O/(1 \times V_4)$ has order $2$. If $W = 1 \times V_4$, it is normal. Otherwise $W \cap (1 \times V_4) = \lbrace (0, e), (0, v) \rbrace$ for one double transposition $v$, and this intersection would be normal in $G$; but conjugation by a $3$-cycle moves $v$. So $1 \times V_4$ is the only one. $O$ itself contains $C_2 \times 1$, so it is not minimal.

In the language of [[grp.solvable.minimal-normal-irreducible-action]], $O$ is a $3$-dimensional vector space over $\mathbb{F}_2$ on which $A_4$ acts, and its minimal normal subgroups are the irreducible invariant subspaces: a trivial line and the $2$-dimensional space $V_4$, on which an element of order $3$ has no fixed non-zero vector.

**Techniques.** [[tech.do-linear-algebra-over-fp]] for $C_2 \times A_4$.

**Where else.** [[grp.solvable.eg-minimal-normal-subgroups-of-s4-and-a4]]; [[grp.solvable.pair-v4-in-s4-and-c7-in-affine-group]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.05 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 5.** Show that every group of order $72$ is solvable. Give two solutions, one of which does not use any theorem stated without proof.

<details>
<summary>Solution</summary>

$72 = 2^3 \cdot 3^2$.

*Solution A.* The order has only two prime divisors, so every group of order $72$ is solvable by Burnside's theorem ([[grp.solvable.burnside-paqb]]). This rests on a theorem the library states and does not prove.

*Solution B.* Let $|G| = 72$ and let $n_3$ be the number of Sylow $3$-subgroups. Then $n_3$ divides $8$ and $n_3 \equiv 1 \pmod 3$, so $n_3 \in \lbrace 1, 4 \rbrace$ ([[grp.sylow.counting]]).

If $n_3 = 1$, the Sylow $3$-subgroup $P$, of order $9$, is normal; $P$ is a $p$-group, so solvable, and $G/P$ has order $8$, so it is solvable too; hence $G$ is solvable (part 3 of [[grp.solvable.closure-properties]]).

If $n_3 = 4$, conjugation permutes the four Sylow $3$-subgroups and gives a homomorphism $\varphi: G \to S_4$ ([[grp.actions.n-factorial]]). Since $72$ does not divide $24$, $\varphi$ is not injective: $K = \ker \varphi \ne 1$. The action is transitive ([[grp.sylow.conjugacy]]), so $4$ divides $|\varphi(G)|$, which also divides $24$; so $|\varphi(G)| \in \lbrace 4, 8, 12, 24 \rbrace$, and $|K| = 72/|\varphi(G)| \in \lbrace 18, 9, 6, 3 \rbrace$. Every group of order less than $60$ is solvable ([[grp.solvable.order-below-60-solvable]]), so $K$ is solvable; $\varphi(G) \cong G/K$ is a subgroup of the solvable group $S_4$. So $G$ is solvable.

*Comparison.* Solution A needs only the order's prime divisors, and so settles every order $p^aq^b$ at once, but it rests on a deep theorem. Solution B uses Sylow's theorems and the theorem on orders below $60$, both proved in the library, and has to look at this order in particular.

**Techniques.** [[tech.narrow-the-sylow-count]] and [[tech.compare-the-order-with-n-factorial]] in Solution B; [[tech.assemble-from-normal-subgroup-and-quotient]] in both cases of Solution B.

**Where else.** [[grp.solvable.order-below-60-solvable]]; [[grp.sylow.no-simple-below-60]]; [[x.grp.solvable.mixed-sheet.10]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.06 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 6.** Find the wrong step in this proof, and give an example that shows the claim is false.

*Claim.* Let $x$ and $y$ be elements of a group. If $c = [x,y]$ commutes with $x$, then $c$ commutes with $y$.

*Proof.*

1. $[y, x] = c^{-1}$, by the inverse rule for commutators.
2. An element commutes with $c$ if and only if it commutes with $c^{-1}$.
3. The hypothesis says that $[x,y]$ commutes with $x$. Exchanging the names of $x$ and $y$, it says equally that $[y,x]$ commutes with $y$; by step 1, $c^{-1}$ commutes with $y$.
4. By step 2, $c$ commutes with $y$. $\blacksquare$

<details>
<summary>Solution</summary>

**Answer.** Step 3. The hypothesis is not symmetric in $x$ and $y$: exchanging the names turns "$[x,y]$ commutes with $x$" into "$[y,x]$ commutes with $y$", which is a different statement about the original pair, in fact the conclusion. Renaming variables proves nothing unless the hypothesis is unchanged by the renaming.

*Example.* In $S_3$ take $x = (1\,2\,3)$ and $y = (1\,2)$. Conjugating by $y$ inverts $x$, so $yx^{-1}y^{-1} = x$ and $c = x \cdot yx^{-1}y^{-1} = x^2 = (1\,3\,2)$. Then $c$ is a power of $x$, so it commutes with $x$; but $yc y^{-1} = c^{-1} \ne c$, so it does not commute with $y$. It is a smallest example: groups of order at most $5$ are abelian (cyclic, or the Klein four-group), and there every commutator is $e$.

*What is true.* If $c$ commutes with $x$, the product rule $[ab, y] = (a[b,y]a^{-1})[a,y]$ ([[grp.solvable.commutator-identities]]) gives $[x^2, y] = (xcx^{-1})c = c^2$, and by induction $[x^n, y] = c^n$ for $n \ge 1$: one variable is enough for the power rule in that variable. In the example, $[x^2, y] = x^2 \cdot y x^{-2} y^{-1} = x^2 x^2 = x^4 = x = c^2$.

**Techniques.** [[tech.search-the-small-groups-first]] for the example; [[tech.expand-a-commutator-of-products]] for what is true.

**Where else.** [[grp.solvable.false-commutator-power-rule-without-centrality]]; [[grp.solvable.pair-commutators-in-s3-and-d4]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** Count the homomorphisms to the cyclic group $C_6$ from each of $SL_2(\mathbb{F}_3)$, $S_4$, $GL_2(\mathbb{F}_3)$, $D_6$ (of order $12$) and $Q_8$. For $Q_8$, check the count by a second method.

<details>
<summary>Solution</summary>

**Answer.** $3$, $2$, $2$, $4$, $4$.

A homomorphism to an abelian group kills $G'$, and homomorphisms $G \to C_6$ correspond to homomorphisms $G/G' \to C_6$ ([[grp.solvable.abelianisation-universal-property]]). The number of homomorphisms from $C_m$ to $C_6$ is the number of elements of $C_6$ whose order divides $m$, which is $\gcd(m, 6)$; from $C_a \times C_b$ it is $\gcd(a, 6)\gcd(b, 6)$, since a homomorphism out of a direct product is a pair of homomorphisms out of the factors with commuting images, and $C_6$ is abelian.

- $SL_2(\mathbb{F}_3)' = Q$, of index $3$, so the abelianisation is $C_3$: $\gcd(3, 6) = 3$ homomorphisms.
- $S_4' = A_4$, so the abelianisation is $C_2$: $2$.
- $GL_2(\mathbb{F}_3)' = SL_2(\mathbb{F}_3)$ ([[grp.solvable.eg-derived-series-of-gl2-f3]]), so the abelianisation is $C_2$: $2$.
- $D_6' = \langle r^2 \rangle$, of order $3$ and index $4$ ([[grp.solvable.eg-derived-subgroup-of-dihedral-groups]]). The abelianisation is generated by the images of $r$ and $s$, both of order at most $2$ (as $r^2 \in D_6'$), so it is a Klein four-group $C_2 \times C_2$: $2 \cdot 2 = 4$.
- $Q_8' = \lbrace \pm 1 \rbrace$, and $Q_8/\lbrace \pm 1 \rbrace$ is a Klein four-group ([[grp.solvable.eg-derived-subgroup-of-q8]]): $4$.

*Second method for $Q_8$.* A homomorphism $f$ is fixed by $f(i)$ and $f(j)$, since $i$ and $j$ generate. Write $C_6$ additively as $\mathbb{Z}/6$. As $i$ has order $4$, $4f(i) = 0$, so $f(i) \in \lbrace 0, 3 \rbrace$, and likewise $f(j)$: at most four candidates. Each candidate occurs: composing $Q_8 \to Q_8/\lbrace \pm 1 \rbrace \cong C_2 \times C_2$, which sends $i$ and $j$ to the two generators, with each of the four homomorphisms $C_2 \times C_2 \to \lbrace 0, 3 \rbrace$ realises each of the four choices of $(f(i), f(j))$. So there are exactly $4$. The script also counts all five numbers by brute force, trying every image of a generating set.

**Techniques.** [[tech.abelianise]]; [[tech.pin-down-a-map-by-generator-images]] in the second method.

**Where else.** [[grp.solvable.eg-counting-homomorphisms-to-abelian-groups]]; [[x.grp.solvable.mixed-sheet.19]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.08 form=prove marking=judged level=1 check=attacked -->
**Exercise 8.** Let $G$ be a solvable group, finite or not. Show that every minimal normal subgroup of $G$ is abelian. Does it follow that it is an elementary abelian $p$-group?

<details>
<summary>Solution</summary>

Let $N$ be a minimal normal subgroup: $N \ne 1$, normal, and containing no normal subgroup of $G$ other than $1$ and $N$. By [[grp.solvable.abelian-normal-subgroup-inside-normal]], $N$ contains a non-trivial abelian subgroup $A$ normal in $G$. By minimality $A = N$, so $N$ is abelian.

For finite $G$, more is true: $N$ is an elementary abelian $p$-group ([[grp.solvable.minimal-normal-elementary-abelian]]). For infinite $G$ it need not be: an abelian minimal normal subgroup can be torsion-free ([[grp.solvable.false-infinite-abelian-minimal-normal-is-elementary]]). The argument here uses no finiteness, which is why it gives only "abelian".

**Techniques.** None from the registry. The solution applies a theorem of this sheet and the definition of minimality.

**Where else.** [[grp.solvable.abelian-minimal-normal-prime-exponent]]; [[grp.solvable.chief-factors-elementary-abelian]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.09 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 9.** Let $G = S_3 \times D_5$, a group of order $60$. For each set $\pi$ of primes, find the number of subgroups $H$ of $G$ with $|H|$ a $\pi$-number and $[G:H]$ a $\pi'$-number, and say whether those of each order are conjugate.

<details>
<summary>Solution</summary>

**Answer.** Only $\pi \cap \lbrace 2, 3, 5 \rbrace$ matters.

| $\pi \cap \lbrace 2,3,5 \rbrace$ | order | number |
|---|---|---|
| $\emptyset$ | 1 | 1 |
| $\lbrace 2 \rbrace$ | 4 | 15 |
| $\lbrace 3 \rbrace$ | 3 | 1 |
| $\lbrace 5 \rbrace$ | 5 | 1 |
| $\lbrace 2, 3 \rbrace$ | 12 | 5 |
| $\lbrace 2, 5 \rbrace$ | 20 | 3 |
| $\lbrace 3, 5 \rbrace$ | 15 | 1 |
| $\lbrace 2, 3, 5 \rbrace$ | 60 | 1 |

In each row the subgroups form one conjugacy class.

Write $D_5 = \langle r, s \rangle$ with $r$ of order $5$, $A_3 = \langle a \rangle$ in $S_3$, and $R = \langle r \rangle$. The order of $(x, y)$ is the least common multiple of $|x|$ and $|y|$. The subgroups asked for are the Hall $\pi$-subgroups ([[grp.solvable.hall-subgroup]]), of order $60_\pi$.

*Orders $3$, $5$, $15$.* The elements of order dividing $15$ are the $(x, y)$ with $x \in A_3$ and $y \in R$: exactly the $15$ elements of $A_3 \times R$. So $A_3 \times R$ is the only subgroup of order $15$, and $A_3 \times 1$, $1 \times R$ are the only subgroups of orders $3$ and $5$.

*Order $12$.* Let $|H| = 12$ and let $p_2 : G \to D_5$ be the projection. $|p_2(H)|$ divides $12$ and $10$, so it is $1$ or $2$, and $|H \cap (S_3 \times 1)| = |H|/|p_2(H)| \ge 6$, which forces $H \cap (S_3 \times 1) = S_3 \times 1$ and $p_2(H) = \langle r^ks \rangle$ for a reflection $r^ks$. Then $H \le S_3 \times \langle r^ks \rangle$, which has $12$ elements, so $H = S_3 \times \langle r^k s \rangle$: five subgroups, one for each reflection. The five reflections of $D_5$ are conjugate in $D_5$ (for odd $n$ all reflections of $D_n$ are conjugate), so conjugating by elements $(e, d)$ makes the five subgroups one class.

*Order $20$.* In the same way, $|p_1(H)|$ divides $20$ and $6$, so $H \cap (1 \times D_5) = 1 \times D_5$ and $H = \langle t \rangle \times D_5$ for a transposition $t$: three subgroups, one class, since the transpositions of $S_3$ are conjugate.

*Order $4$.* These are the Sylow $2$-subgroups, all conjugate by Sylow's theorem. A subgroup $H$ of order $4$ lies in $p_1(H) \times p_2(H)$, where $|p_1(H)|$ divides $\gcd(4, 6) = 2$ and $|p_2(H)|$ divides $\gcd(4, 10) = 2$; so both have order $2$ and $H = \langle t \rangle \times \langle r^ks \rangle$ for a transposition $t$ and a reflection $r^ks$. There are $3 \cdot 5 = 15$.

*Agreement with the theory.* $G$ is solvable, as a product of solvable groups, so Hall's theorem promises one class of Hall $\pi$-subgroups for every $\pi$ ([[grp.solvable.hall-existence]]); each number divides the index, as the size of a conjugacy class of subgroups must: $15 \mid 15$, $5 \mid 5$, $3 \mid 3$.

**Techniques.** [[tech.project-onto-a-factor]].

**Where else.** [[grp.solvable.pair-hall-subgroups-of-d15-and-a4xc5]]; [[grp.products.goursat]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.10 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 10.** The lines below, shuffled, prove that every group $G$ of order $108 = 2^2 \cdot 3^3$ is solvable. Two of them do not belong. Put the others in order.

(a) So $K$ is a $3$-group, hence solvable; $\varphi(G)$ is a subgroup of $S_4$, hence solvable; and $G$ is solvable, being an extension of $K$ by $G/K \cong \varphi(G)$.
(b) Otherwise $n_3 = 4$, and conjugation permutes the four Sylow $3$-subgroups, giving a homomorphism $\varphi : G \to S_4$.
(c) By Sylow's theorem $n_2 = 1$, since $27$ has no divisor other than $1$ that is congruent to $1$ modulo $2$.
(d) The number $n_3$ of Sylow $3$-subgroups divides $4$ and is congruent to $1$ modulo $3$, so $n_3 \in \lbrace 1, 4 \rbrace$.
(e) The Sylow $3$-subgroups are conjugate, so the action is transitive and $4$ divides $|\varphi(G)|$; and $|\varphi(G)|$ divides $\gcd(108, 24) = 12$. So $|\varphi(G)| \in \lbrace 4, 12 \rbrace$ and $|K| \in \lbrace 27, 9 \rbrace$.
(f) As $G$ is simple, $K = 1$, and $G$ embeds in $S_4$.
(g) If $n_3 = 1$, the Sylow $3$-subgroup $P$ is normal; $P$ is solvable, being a $3$-group, and $G/P$ has order $4$, so it is abelian. Hence $G$ is solvable.
(h) Since $108$ does not divide $24$, $\varphi$ is not injective: $K = \ker \varphi$ is not trivial.

<details>
<summary>Solution</summary>

**Answer.** d, g, b, h, e, a. Lines c and f do not belong.

Line d lists the cases; g settles the first, and b opens the second with "Otherwise", so it follows g. Line h defines $K$, which e and a use; e computes $|K|$, and a concludes. Line c is false: every divisor of $27$ is odd, so every one is congruent to $1$ modulo $2$, and the count says nothing. Line f assumes what is not known: nothing says $G$ is simple, and the point of h is that $K \ne 1$.

**Techniques.** [[tech.narrow-the-sylow-count]]; [[tech.compare-the-order-with-n-factorial]]; [[tech.assemble-from-normal-subgroup-and-quotient]].

**Where else.** [[x.grp.solvable.mixed-sheet.05]]; [[grp.sylow.no-simple-below-60]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.11 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 11.** Find the orders of the terms of the derived series of $B_3(\mathbb{F}_3)$, the group of invertible upper triangular $3 \times 3$ matrices over $\mathbb{F}_3$, and of $B_3(\mathbb{F}_2)$. Identify $B_3(\mathbb{F}_2)$ among the groups of order $8$.

<details>
<summary>Solution</summary>

**Answer.** $B_3(\mathbb{F}_3)$: $216, 27, 3, 1$, derived length $3$. $B_3(\mathbb{F}_2)$: $8, 2, 1$, derived length $2$; it is isomorphic to $D_4$.

Write $x_{ab}(z) = I + zE_{ab}$ for $a < b$, $U$ for the unitriangular matrices and $Z$ for those of the form $x_{13}(z)$.

*Orders.* An element of $B_3(\mathbb{F}_q)$ has three non-zero diagonal entries and three arbitrary entries above the diagonal: $(q-1)^3 q^3$ elements, so $216$ for $q = 3$ and $8$ for $q = 2$; $|U| = q^3$ and $|Z| = q$.

*Upper bounds.* Reading off the diagonal is a homomorphism onto an abelian group with kernel $U$, so $B' \le U$. The map $U \to \mathbb{F}_q^2$ reading off the entries $(1,2)$ and $(2,3)$ is a homomorphism (the product of $I + X$ and $I + Y$ is $I + X + Y + XY$, and $XY$ has only a $(1,3)$ entry), with kernel $Z$, so $U' \le Z$. And $Z$ is abelian. This is Proof A of [[grp.solvable.triangular-matrices-solvable]] for $n = 3$.

*Lower bounds, over $\mathbb{F}_3$.* With $h = \mathrm{diag}(-1, 1, 1)$, $hx_{12}(z)h^{-1} = x_{12}(-z)$, so $[h, x_{12}(z)] = x_{12}(-2z) = x_{12}(z)$; similar diagonal matrices give $x_{23}(z)$ and $x_{13}(z)$ as commutators. These generate $U$, so $B' = U$. And $[x_{12}(z), x_{23}(1)] = x_{13}(z)$, multiplying out, so $U' = Z$. Hence the orders $216, 27, 3, 1$.

*Over $\mathbb{F}_2$.* The diagonal entries are all $1$, so $B_3(\mathbb{F}_2) = U$ has order $8$; $U' = Z$ has order $2$ by the same commutator; and $Z' = 1$. $U$ is not abelian, and its elements of order $2$ are $I + X$ with $X^2 = 0$, that is, with $X_{12}X_{23} = 0$: five of them. Among the non-abelian groups of order $8$, $D_4$ has five elements of order $2$ and $Q_8$ has one ([[grp.classification.order-8]]), so $U \cong D_4$.

*A second route.* $U$ is the Heisenberg group of order $q^3$ ([[grp.zoo.heisenberg-p]]), whose commutators are $(0, 0, ab' - a'b)$ in the coordinates of [[grp.solvable.eg-commutators-in-heisenberg]]; they fill the centre $Z$, so $U' = Z$ for every prime $q$, and for $q = 2$ this agrees with $D_4' = \langle r^2 \rangle$ ([[grp.solvable.eg-derived-subgroup-of-dihedral-groups]]).

**Techniques.** [[tech.write-generators-as-commutators]] for the lower bounds; [[tech.abelianise]] for the upper bounds.

**Where else.** [[x.grp.solvable.derived-series.15]]; [[grp.solvable.eg-triangular-matrices-2x2]]; [[grp.solvable.pair-derived-series-of-s4-and-triangular-matrices]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.12 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 12.** Using only the definition (a series of subgroups, each normal in the whole group, with cyclic factors), decide which of these groups are supersolvable.

(a) $S_3 \times S_3$.
(b) The dicyclic group $\mathrm{Dic}_3 = \langle x, y \mid x^3 = y^4 = e,\ yxy^{-1} = x^{-1} \rangle$, of order $12$ ([[grp.zoo.dic3]]).
(c) $C_2 \times A_4$.
(d) $SL_2(\mathbb{F}_3)$.

<details>
<summary>Solution</summary>

**Answer.** (a) Yes. (b) Yes. (c) No. (d) No.

(a) $S_3 \times S_3 > S_3 \times A_3 > A_3 \times A_3 > A_3 \times 1 > 1$. Each term is normal in $S_3 \times S_3$, being a product of normal subgroups of the factors, and the factors have orders $2, 2, 3, 3$, so they are cyclic.

(b) $\mathrm{Dic}_3 > \langle x, y^2 \rangle > \langle x \rangle > 1$. Here $y^2$ commutes with $x$ (conjugating twice by $y$ inverts $x$ twice), so $\langle x, y^2 \rangle$ is abelian of order $6$ and index $2$, hence normal; $\langle x \rangle$ is normal because $yxy^{-1} = x^{-1}$ and $x$ commutes with itself. The factors have orders $2, 2, 3$.

(c) Suppose $G = C_2 \times A_4$ had such a series $G = G_0 \ge \dots \ge G_k = 1$. Let $p : G \to A_4$ be the projection. Each $p(G_i)$ is normal in $A_4$, because $p$ is onto, and $x G_{i+1} \mapsto p(x) p(G_{i+1})$ is a well-defined map from $G_i/G_{i+1}$ onto $p(G_i)/p(G_{i+1})$, so the latter is cyclic. So $A_4$ would have such a series too. Its normal subgroups are $1$, $V_4$, $A_4$, and the last non-trivial term would be a non-trivial cyclic normal subgroup of $A_4$; neither $V_4$ nor $A_4$ is cyclic.

(d) Its normal subgroups are $1$, $\lbrace \pm I \rbrace$, $Q$ and the whole group, and the only possible start, $\lbrace \pm I \rbrace$, leads to a factor $Q/\lbrace \pm I \rbrace$ or $SL_2(\mathbb{F}_3)/\lbrace \pm I \rbrace$, neither cyclic ([[grp.solvable.eg-solvable-not-supersolvable-of-order-24]]).

All four groups are solvable; (c) and (d) are solvable and not supersolvable, and (c) shows that a direct factor $C_2$ does not help.

**Techniques.** [[tech.restrict-and-project-a-series]] in (c).

**Where else.** [[grp.solvable.eg-a4-not-supersolvable]]; [[grp.solvable.eg-dihedral-groups-supersolvable]]; [[x.grp.solvable.mixed-sheet.22]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.13 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 13.** For each pair $(G, N)$, count the complements of $N$ in $G$ (subgroups $H$ with $NH = G$ and $N \cap H = 1$) and say whether they are all conjugate. Say in which cases the Schur–Zassenhaus theorem applies.

(a) $V_4$ in $S_4$. (b) $A_4$ in $S_4$. (c) $Q$ in $SL_2(\mathbb{F}_3)$. (d) $\lbrace \pm I \rbrace$ in $SL_2(\mathbb{F}_3)$. (e) $C_2 \times 1$ in $C_2 \times C_4$. (f) $1 \times \langle 2 \rangle$ in $C_2 \times C_4$ (writing $C_4 = \mathbb{Z}/4$).

<details>
<summary>Solution</summary>

**Answer.** (a) $4$, conjugate. (b) $6$, conjugate. (c) $4$, conjugate. (d) None. (e) $2$, not conjugate. (f) None. The Schur–Zassenhaus theorem applies only to (c).

A subgroup $H$ is a complement of the normal subgroup $N$ exactly when $|H| = [G:N]$ and $H \cap N = 1$, by the product formula $|NH| = |N||H|/|N \cap H|$.

(a) Complements have order $6$ and meet $V_4$ only in $e$. The subgroups of order $6$ of $S_4$ are the four point stabilisers, copies of $S_3$ ([[grp.zoo.s4-subgroups]]), and each meets $V_4$ only in $e$, since no double transposition fixes a point. They are conjugate, as the point stabilisers of a transitive action are ([[grp.actions.stabilisers-conjugate]]). Here $\gcd(4, 6) = 2$, so the Schur–Zassenhaus theorem does not apply; the complements are conjugate anyway.

(b) Complements have order $2$ and are generated by an odd permutation of order $2$, that is, a transposition: six of them, all conjugate. $\gcd(12, 2) = 2$.

(c) Complements have order $3$: the four Sylow $3$-subgroups, all conjugate ([[grp.solvable.eg-sl2-f3-complement-of-q8]]). Here $\gcd(8, 3) = 1$ and $Q$ is a normal Hall subgroup, so the theorem applies and predicts exactly this ([[grp.solvable.schur-zassenhaus-conjugacy]]).

(d) A complement would have order $12$, and $SL_2(\mathbb{F}_3)$ has no subgroup of order $12$ ([[grp.solvable.eg-solvable-not-supersolvable-of-order-24]]).

(e) Complements have order $4$ and do not contain $(1, 0)$. The subgroups of order $4$ of $C_2 \times C_4$ are $\langle (0,1) \rangle$, $\langle (1,1) \rangle$ and $\lbrace (0,0), (1,0), (0,2), (1,2) \rbrace$; the first two are complements. They are different, and in an abelian group conjugation does nothing, so they are not conjugate. $\gcd(2, 4) = 2$.

(f) All three subgroups of order $4$ contain $(0, 2)$, so there is no complement: $C_2 \times C_4$ is not $\langle (0,2) \rangle \times H$ for any $H$, although the quotient by $\langle (0,2) \rangle$ is a Klein four-group.

So without coprimality complements may be conjugate (a, b), not conjugate (e) or absent (d, f).

**Techniques.** None from the registry. Each part lists the subgroups of the required order and tests the two conditions.

**Where else.** [[grp.solvable.false-normal-subgroup-has-complement]]; [[grp.solvable.false-complements-conjugate-without-coprimality]]; [[grp.solvable.pair-complements-in-d5-and-a4]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.14 form=fill-step marking=rule level=2 check=attacked,script -->
**Exercise 14.** Supply the missing step.

*Claim.* Every group $G$ of order $90$ is solvable.

*Proof.*

1. Let $\lambda : G \to \mathrm{Sym}(G)$ send $g$ to the permutation $x \mapsto gx$; it is an injective homomorphism.
2. $G$ has an element $t$ of order $2$, since $2$ divides $90$.
3. (missing)
4. So $\lambda(t)$ is an odd permutation, and $\operatorname{sgn} \circ \lambda : G \to \lbrace \pm 1 \rbrace$ is onto. Its kernel $H$ has index $2$ and order $45$.
5. $45 = 3^2 \cdot 5$, so $H$ is solvable; $G/H$ has order $2$; so $G$ is solvable. $\blacksquare$

<details>
<summary>Solution</summary>

**Answer.** Step 3: *$\lambda(t)$ is a product of $45$ disjoint transpositions.* For if $tx = x$ then $t = e$, so $\lambda(t)$ fixes no element; and $\lambda(t)^2 = \lambda(t^2) = \mathrm{id}$, so every cycle of $\lambda(t)$ has length $1$ or $2$, hence length $2$. The $90$ elements fall into $45$ cycles of length $2$, and a product of $45$ transpositions has sign $(-1)^{45} = -1$ ([[grp.permutations.sign]]).

The other steps: step 1 is Cayley's theorem ([[grp.permutations.cayley]]); step 2 is Cauchy's theorem ([[grp.actions.cauchy]]); step 5 uses [[grp.solvable.orders-pq-p2q-pqr-solvable]] and part 3 of [[grp.solvable.closure-properties]]. The argument works for every order $2m$ with $m$ odd: such a group has a normal subgroup of index $2$. The script runs steps 1 to 4 on three groups of order $90$.

**Techniques.** [[tech.act-on-itself-by-translation]]; [[tech.track-a-parity-invariant]]; [[tech.assemble-from-normal-subgroup-and-quotient]].

**Where else.** [[x.grp.solvable.mixed-sheet.17]]; [[grp.solvable.odd-order-equivalent-forms]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.15 form=prove marking=judged level=2 check=attacked -->
**Exercise 15.** Let $M$ and $N$ be normal subgroups of a group $G$ such that $G/M$ and $G/N$ are solvable. Show that $G/(M \cap N)$ is solvable, and bound its derived length in terms of those of $G/M$ and $G/N$. Give two solutions.

<details>
<summary>Solution</summary>

*Solution A: embed in a product.* The map $\psi : G \to G/M \times G/N$, $g \mapsto (gM, gN)$, is a homomorphism, with kernel $M \cap N$. So $G/(M \cap N)$ is isomorphic to a subgroup of $G/M \times G/N$ ([[grp.homs.first-isomorphism]]). The product is solvable, of derived length $\max(\operatorname{dl}(G/M), \operatorname{dl}(G/N))$ ([[grp.solvable.products-of-solvable-groups]]), and a subgroup has derived length at most that of the group (part 1 of [[grp.solvable.closure-properties]]).

*Solution B: an extension.* In $\bar G = G/(M \cap N)$, the subgroup $\bar M = M/(M \cap N)$ is normal, and $\bar G/\bar M \cong G/M$ is solvable (third isomorphism theorem). Also $M/(M \cap N) \cong MN/N$ ([[grp.homs.second-isomorphism]]), a subgroup of the solvable group $G/N$, so it is solvable. By part 3 of [[grp.solvable.closure-properties]], $\bar G$ is solvable, with derived length at most $\operatorname{dl}(G/M) + \operatorname{dl}(G/N)$.

*Comparison.* Solution A gives the better bound and uses that solvability passes to finite products and subgroups; Solution B uses extensions and gives only the sum. For finite $G$ the statement says that there is a smallest normal subgroup with solvable quotient, the solvable residual ([[grp.solvable.solvable-residual]]).

**Techniques.** [[tech.map-into-a-product-by-components]] in Solution A; [[tech.slide-across-the-diamond]] and [[tech.assemble-from-normal-subgroup-and-quotient]] in Solution B.

**Where else.** [[grp.solvable.solvable-radical]]; [[grp.solvable.abelian-quotient-criterion.proof-intersect-all-abelian-kernels]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.16 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 16.** Find the maximal subgroups of $SL_2(\mathbb{F}_3)$ and their indices. For each, find its core $K$ (the largest normal subgroup of $SL_2(\mathbb{F}_3)$ inside it) and the order of a minimal normal subgroup of $SL_2(\mathbb{F}_3)/K$.

<details>
<summary>Solution</summary>

**Answer.** $Q$, of index $3$, with core $Q$; and four cyclic subgroups of order $6$, of index $4$, conjugate, each with core $\lbrace \pm I \rbrace$. The minimal normal subgroups of the quotients have orders $3$ and $4$, equal to the indices.

*Which subgroups.* The subgroups of $SL_2(\mathbb{F}_3)$ have orders $1, 2, 3, 4, 6, 8, 24$: none has order $12$ ([[grp.solvable.eg-solvable-not-supersolvable-of-order-24]]). A proper subgroup properly containing a subgroup of order $8$ would have order a multiple of $8$ dividing $24$ and lying strictly between $8$ and $24$, and there is none; so a subgroup of order $8$ is maximal. For a subgroup of order $6$ the only such multiple is $12$, which does not occur; so a subgroup of order $6$ is maximal. $Q$ is the only subgroup of order $8$. A subgroup of order $6$ has a normal subgroup of order $3$ and at least one element of order $2$, which must be $-I$, the only one; $-I$ is central, so the subgroup is $\langle -I \rangle \times C_3 \cong C_6$, generated by an element of order $6$. There are eight elements of order $6$, two in each cyclic subgroup of order $6$: four subgroups. They are $\langle -g \rangle$ for $g$ in the four Sylow $3$-subgroups, which are conjugate, so they are conjugate. Every other subgroup lies in one of these: subgroups of orders $2$ and $4$ are $2$-groups, inside $Q$; one of order $3$ is $\langle g \rangle \le \langle -g \rangle$.

*Cores.* $Q$ is normal, so its core is $Q$ and $SL_2(\mathbb{F}_3)/Q \cong C_3$, whose minimal normal subgroup is itself, of order $3$. The core of $\langle -g \rangle$ is normal of order dividing $6$, so it is $1$ or $\lbrace \pm I \rbrace$ (the normal subgroups are $1$, $\lbrace \pm I \rbrace$, $Q$ and the group), and it is $\lbrace \pm I \rbrace$. The quotient $SL_2(\mathbb{F}_3)/\lbrace \pm I \rbrace$ has order $12$, and its minimal normal subgroup is $Q/\lbrace \pm I \rbrace$, a Klein four-group, of order $4$ (it is isomorphic to $A_4$, [[grp.zoo.eg-a4-as-psl2-f3]]).

*Comparison.* The indices $3$ and $4$ are prime powers, as for every maximal subgroup of a finite solvable group, and each is the order of a chief factor, as the sharper form of that theorem says ([[grp.solvable.maximal-subgroup-prime-power-index]]). The index $4$ is not prime; in a supersolvable group every maximal subgroup has prime index ([[grp.solvable.supersolvable-maximal-subgroups-prime-index]]), which gives another proof that $SL_2(\mathbb{F}_3)$ is not supersolvable.

**Techniques.** [[tech.list-the-possible-kernels]] for the cores.

**Where else.** [[grp.solvable.eg-maximal-subgroups-of-s4]]; [[grp.solvable.false-maximal-subgroup-has-prime-index]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.17 form=true-false marking=rule level=3 check=attacked,script -->
**Exercise 17.** True or false? Give a proof or a witness for each.

(a) Every group of order $105 = 3 \cdot 5 \cdot 7$ is solvable. (Give two proofs.)
(b) Every finite group whose order has exactly three prime divisors is solvable.
(c) Every group of order $132 = 2^2 \cdot 3 \cdot 11$ is solvable.
(d) Every group of order $200 = 2^3 \cdot 5^2$ is solvable, by an argument that uses no theorem stated without proof.
(e) Every group of order $210 = 2 \cdot 3 \cdot 5 \cdot 7$ is solvable.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) True. (e) True.

(a) *First proof.* The order is a product of three primes, and groups of order $pqr$ are solvable ([[grp.solvable.orders-pq-p2q-pqr-solvable]]). *Second proof.* $n_5$ divides $21$ and is $1$ modulo $5$, so $n_5 \in \lbrace 1, 21 \rbrace$; $n_7$ divides $15$ and is $1$ modulo $7$, so $n_7 \in \lbrace 1, 15 \rbrace$. If both were greater than $1$, distinct subgroups of prime order meeting only in $e$ would give $21 \cdot 4 = 84$ elements of order $5$ and $15 \cdot 6 = 90$ of order $7$, more than $105$. So a Sylow $5$- or $7$-subgroup $P$ is normal ([[grp.sylow.normal-iff-unique]]); it is cyclic, and $G/P$ has order $21$ or $15$, less than $60$, so solvable. Hence $G$ is solvable.

(b) $A_5$ has order $60 = 2^2 \cdot 3 \cdot 5$ and is not solvable ([[grp.solvable.false-three-primes-always-solvable]]). With all three exponents equal to $1$ the statement is true, as in (a); $A_5$ has the factor $2^2$.

(c) $n_{11} \in \lbrace 1, 12 \rbrace$ and $n_3 \in \lbrace 1, 4, 22 \rbrace$. Suppose $n_{11} = 12$: the Sylow $11$-subgroups give $12 \cdot 10 = 120$ elements of order $11$, leaving $12$ elements. If also $n_3 \ge 4$, they give at least $8$ elements of order $3$, leaving at most $4$ elements, among them a whole Sylow $2$-subgroup of order $4$; so there is exactly one Sylow $2$-subgroup. In every case some Sylow subgroup $P$ is normal: $P_{11}$, $P_3$ or $P_2$. Then $P$ is solvable (of prime or prime-square order) and $G/P$ has order $12$, $44$ or $33$, less than $60$; so $G$ is solvable.

(d) $n_5$ divides $8$ and is $1$ modulo $5$; of $1, 2, 4, 8$ only $1$ qualifies. So the Sylow $5$-subgroup $P$, of order $25$, is normal and abelian ([[grp.pgroups.order-p-squared]]); $G/P$ has order $8$, so is solvable. Burnside's theorem gives the same conclusion with less work, but it is stated without proof.

(e) $210 = 2 \cdot 105$ with $105$ odd, so, as in Exercise 14, a group of order $210$ has a normal subgroup of order $105$, solvable by (a), with quotient of order $2$.

**Techniques.** [[tech.narrow-the-sylow-count]]; [[tech.count-elements-until-no-room]] in (a) and (c); [[tech.act-on-itself-by-translation]] in (e).

**Where else.** [[grp.solvable.eg-orders-below-60-by-shape]]; [[grp.sylow.order-pqr]]; [[x.grp.solvable.mixed-sheet.14]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.18 form=find-flaw marking=rule level=3 check=attacked,script -->
**Exercise 18.** Find the wrong step, and give a witness.

*Claim.* Let $N$ be a normal subgroup of a group $G$. If $N$ and $G/N$ are supersolvable, so is $G$.

*Proof.*

1. Take a series of $G/N$ with terms normal in $G/N$ and cyclic factors. Its terms are $L_i/N$ with $N \le L_i \le G$, and each $L_i$ is normal in $G$, by the correspondence theorem.
2. $L_i/L_{i+1} \cong (L_i/N)/(L_{i+1}/N)$, by the third isomorphism theorem, so it is cyclic.
3. Take a series $N = M_0 \ge M_1 \ge \dots \ge M_m = 1$ with each $M_j$ normal in $N$ and cyclic factors.
4. Each $M_j$ is normal in $N$, and $N$ is normal in $G$, so $M_j$ is normal in $G$.
5. Placing the $M_j$ below the $L_i$ gives a series of $G$ with terms normal in $G$ and cyclic factors. $\blacksquare$

<details>
<summary>Solution</summary>

**Answer.** Step 4: normality is not transitive. A subgroup normal in a normal subgroup need not be normal in the group.

*Witness.* $G = A_4$ and $N = V_4$. $V_4$ is supersolvable ($V_4 > \langle (1\,2)(3\,4) \rangle > 1$, with terms normal in the abelian group $V_4$ and factors of order $2$), and $A_4/V_4$ has order $3$, so it is cyclic. But $A_4$ is not supersolvable: its normal subgroups are $1$, $V_4$, $A_4$, none of the non-trivial ones cyclic ([[grp.solvable.eg-a4-not-supersolvable]]). At step 4, $M_1 = \langle (1\,2)(3\,4) \rangle$ is normal in $V_4$ but not in $A_4$: conjugation by $(1\,2\,3)$ sends $(1\,2)(3\,4)$ to $(2\,3)(1\,4)$.

*What is true.* The proof works when the terms $M_j$ can be chosen normal in $G$; for instance when $N$ is cyclic, since then $N \ge 1$ is already such a series. So $G$ is supersolvable when $N$ is cyclic and $G/N$ is supersolvable (Exercise 22).

**Techniques.** [[tech.search-the-small-groups-first]] for the witness.

**Where else.** [[grp.solvable.false-supersolvable-closed-under-extensions]]; [[grp.solvable.false-cyclic-subnormal-series-is-supersolvable]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.19 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 19.** Count the homomorphisms from $S_4$ to $S_3$, and from $SL_2(\mathbb{F}_3)$ to $S_3$. Sort them by kernel.

<details>
<summary>Solution</summary>

**Answer.** From $S_4$: $10$ (kernel $S_4$: $1$; kernel $A_4$: $3$; kernel $V_4$: $6$). From $SL_2(\mathbb{F}_3)$: $3$ (kernel the whole group: $1$; kernel $Q$: $2$).

A homomorphism $f$ with kernel $K$ induces an injective homomorphism $G/K \to S_3$ ([[grp.homs.first-isomorphism]]), and each injective homomorphism from $G/K$ gives one $f$. So count, for each normal subgroup $K$, the injective homomorphisms from $G/K$ to $S_3$; $|G/K|$ must divide $6$.

*$S_4$.* The normal subgroups are $1$, $V_4$, $A_4$, $S_4$, with quotients of orders $24$, $6$, $2$, $1$. Kernel $1$ is impossible. Kernel $S_4$: the trivial homomorphism. Kernel $A_4$: an injective homomorphism $C_2 \to S_3$ sends the generator to one of the three transpositions: $3$. Kernel $V_4$: $S_4/V_4 \cong S_3$ ([[grp.solvable.eg-s4-from-v4-and-s3]]), and the injective homomorphisms $S_3 \to S_3$ are the automorphisms, of which there are $6$ (each permutes the three transpositions, which generate, and every permutation of them comes from conjugation). Total $1 + 3 + 6 = 10$.

*$SL_2(\mathbb{F}_3)$.* The normal subgroups are $1$, $\lbrace \pm I \rbrace$, $Q$, $SL_2(\mathbb{F}_3)$, with quotients of orders $24$, $12$, $3$, $1$. Only $Q$ and the whole group qualify. $SL_2(\mathbb{F}_3)/Q \cong C_3$, and an injective homomorphism $C_3 \to S_3$ sends a generator to one of the two $3$-cycles: $2$. Total $1 + 2 = 3$.

Both groups are solvable of order $24$ and derived length $3$; here they differ, because $S_4$ has the non-abelian quotient $S_3$ and $SL_2(\mathbb{F}_3)$ has no quotient of order $6$ or $2$.

**Techniques.** [[tech.list-the-possible-kernels]].

**Where else.** [[x.grp.solvable.mixed-sheet.07]]; [[grp.homs.first-isomorphism]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.20 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 20.** Let $G$ be a finite solvable group and $N$ a non-trivial normal subgroup.

(a) Show that $N$ contains a non-trivial subgroup $E$ that is an elementary abelian $p$-group for some prime $p$ and is characteristic in $N$; deduce that $E$ is normal in $G$.
(b) Does a minimal normal subgroup of $G$ contained in $N$ always have these properties?

<details>
<summary>Solution</summary>

(a) By [[grp.solvable.abelian-normal-subgroup-inside-normal]], with the choice of Proof A, $N$ contains a non-trivial abelian subgroup $A$ that is characteristic in $N$ (the last non-trivial term of the derived series of $N$). Let $p$ be a prime dividing $|A|$, and let $E = \lbrace a \in A : a^p = e \rbrace$. Since $A$ is abelian, $(ab)^p = a^pb^p$, so $E$ is a subgroup; it is non-trivial, because $A$ has an element of order $p$ ([[grp.actions.cauchy]]); and every element other than $e$ has order $p$, so $E$ is elementary abelian. Every automorphism of $A$ preserves the orders of elements, so it maps $E$ onto $E$: $E$ is characteristic in $A$. Now let $\alpha$ be an automorphism of $N$. It maps $A$ onto $A$, so its restriction is an automorphism of $A$, which maps $E$ onto $E$. So $E$ is characteristic in $N$, and since $N$ is normal in $G$, conjugation by any $g \in G$ is an automorphism of $N$, so $E$ is normal in $G$ ([[grp.homs.characteristic-subgroup]]).

(b) No. A minimal normal subgroup $M \le N$ of $G$ is normal in $G$ and elementary abelian ([[grp.solvable.minimal-normal-elementary-abelian]]), but it need not be characteristic in $N$. Take $G = N = V_4 = \lbrace e, a, b, ab \rbrace$. Each of its three subgroups of order $2$ is normal, hence minimal normal; but the automorphism exchanging $a$ and $b$ moves $\langle a \rangle$ to $\langle b \rangle$, so none is characteristic. Here (a) gives $E = V_4$.

For $N = G$, part (a) is part 3 of [[grp.solvable.nontrivial-normal-p-subgroup]].

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]], twice: $A$ in $N$, then $E$ in $A$.

**Where else.** [[grp.solvable.minimal-normal-elementary-abelian.proof-characteristic-subgroups-of-the-minimal-normal]]; [[grp.solvable.abelian-minimal-normal-prime-exponent]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.21 form=example-hunt marking=judged level=3 check=attacked,script -->
**Exercise 21.** An abelian normal subgroup $A$ of $G$ is *maximal* if no abelian normal subgroup of $G$ properly contains it. Always $A \le C_G(A)$.

(a) Find a finite solvable group $G$ with a maximal abelian normal subgroup $A$ such that $C_G(A) \ne A$.
(b) Show that no supersolvable group has one.

<details>
<summary>Solution</summary>

(a) $G = SL_2(\mathbb{F}_3)$. Its normal subgroups are $1$, $\lbrace \pm I \rbrace$, $Q$, $G$, and $Q$ and $G$ are not abelian, so $A = \lbrace \pm I \rbrace$ is the only maximal abelian normal subgroup. It is central, so $C_G(A) = G \ne A$.

(b) Let $G$ be supersolvable, $A$ a maximal abelian normal subgroup, and $C = C_G(A)$. Then $C$ is normal in $G$ (for $g \in G$, $gCg^{-1}$ centralises $gAg^{-1} = A$), and $A \le C$. Suppose $C \ne A$.

*Step 1: $G/A$ is supersolvable.* Let $G = G_0 \ge \dots \ge G_k = 1$ be a series of subgroups normal in $G$ with cyclic factors. The images $G_iA/A$ are normal in $G/A$, and $x G_{i+1} \mapsto x G_{i+1}A$ maps $G_i/G_{i+1}$ onto $G_iA/G_{i+1}A$, which is isomorphic to $(G_iA/A)/(G_{i+1}A/A)$; so the factors are cyclic.

*Step 2: a cyclic normal subgroup of $G/A$ inside $C/A$.* Intersect that series with $\bar C = C/A \ne 1$: the subgroups $\bar G_i \cap \bar C$ are normal in $G/A$, and $(\bar G_i \cap \bar C)/(\bar G_{i+1} \cap \bar C)$ embeds in $\bar G_i / \bar G_{i+1}$, so it is cyclic. Its last non-trivial term $\bar D$ is a non-trivial cyclic normal subgroup of $G/A$ inside $\bar C$. Its preimage $D$ is normal in $G$, with $A < D \le C$, and $D/A$ is generated by one coset $xA$.

*Step 3: $D$ is abelian.* $D = \langle A, x \rangle$. Since $D \le C$, $x$ commutes with every element of $A$, and $A$ is abelian; so the generators commute with each other, and $D$ is abelian. This contradicts the maximality of $A$, since $D$ is an abelian normal subgroup properly containing $A$. So $C = A$.

In (a) the proof fails from its first line: $SL_2(\mathbb{F}_3)$ has no series of subgroups normal in it with cyclic factors (the example of order $24$), so Step 1 has nothing to start from, and its conclusion is false here, since $G/A = SL_2(\mathbb{F}_3)/\lbrace \pm I \rbrace \cong A_4$ ([[grp.zoo.eg-a4-as-psl2-f3]]) is not supersolvable. What Step 2 needs, a non-trivial cyclic normal subgroup of $G/A$ inside $C/A = G/A$, does not exist: the normal subgroups of $A_4$ are $1$, $V_4$ and $A_4$, and none of the non-trivial ones is cyclic.

**Techniques.** [[tech.restrict-and-project-a-series]] in Steps 1 and 2; [[tech.search-the-small-groups-first]] in (a); [[tech.drop-a-hypothesis]]: (a) is (b) with "supersolvable" weakened to "solvable".

**Where else.** [[grp.solvable.false-cyclic-normal-subgroup-inside-normal]]; [[grp.nilpotent.fitting-self-centralising]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.22 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 22.** Consider the three properties *abelian*, *supersolvable*, *solvable* and four ways of making groups: taking a subgroup; taking a quotient; taking a direct product of two groups; and taking an extension (from $N$ normal in $G$ with $N$ and $G/N$ both having the property, conclude that $G$ has it).

(a) Fill in the table of which properties survive which constructions, with a proof or a witness for each entry.
(b) For the entries that fail, find an extra hypothesis on the extension under which the property does survive.

<details>
<summary>Solution</summary>

**Answer to (a).**

| | subgroups | quotients | products of two | extensions |
|---|---|---|---|---|
| abelian | yes | yes | yes | no: $S_3$ |
| supersolvable | yes | yes | yes | no: $A_4$ |
| solvable | yes | yes | yes | yes |

*Abelian.* Subgroups, quotients and products of abelian groups are abelian, by computing with elements. $S_3$ has the abelian normal subgroup $A_3$ with abelian quotient, and is not abelian ([[grp.solvable.false-extension-of-abelian-is-abelian]]).

*Solvable.* All four survive ([[grp.solvable.closure-properties]], [[grp.solvable.products-of-solvable-groups]]).

*Supersolvable,* from the definition. Let $G = G_0 \ge \dots \ge G_k = 1$ be a series of subgroups normal in $G$ with cyclic factors.

- Subgroups: for $H \le G$, the subgroups $H \cap G_i$ are normal in $H$, and $(H \cap G_i)/(H \cap G_{i+1})$ embeds in $G_i/G_{i+1}$, by $x(H \cap G_{i+1}) \mapsto xG_{i+1}$, which is injective because $H \cap G_i \cap G_{i+1} = H \cap G_{i+1}$; a subgroup of a cyclic group is cyclic.
- Quotients: for $N$ normal in $G$, the images $G_iN/N$, as in Step 1 of Exercise 21.
- Products: if $H = H_0 \ge \dots \ge H_l = 1$ is such a series of $H$, then $G \times H \ge G_1 \times H \ge \dots \ge 1 \times H \ge 1 \times H_1 \ge \dots \ge 1$ consists of subgroups normal in $G \times H$, with factors isomorphic to the $G_i/G_{i+1}$ and the $H_j/H_{j+1}$.
- Extensions fail: $A_4$, with $N = V_4$ (Exercise 18).

**Answer to (b).** For abelian groups: if $N$ is central and $G/N$ is cyclic, then $G$ is abelian. Indeed $N \le Z(G)$, so $G/Z(G)$ is a quotient of $G/N$, hence cyclic, and $G$ is abelian ([[grp.cosets.quotient-by-centre-cyclic]]). "Central" alone is not enough ($Q_8$ over its centre, with quotient a Klein four-group), nor "cyclic quotient" alone ($S_3$ over $A_3$). For supersolvable groups: if $N$ is cyclic and $G/N$ is supersolvable, then $G$ is supersolvable, because the preimages of a series of $G/N$ end at $N$, and $N \ge 1$ has the cyclic factor $N$; this repairs step 4 of Exercise 18.

*What else a reader might find.* Infinite direct products separate abelian from the other two: a product of abelian groups is abelian, while a product of infinitely many copies of $C_2$ is abelian and not supersolvable, since a group with a finite series with cyclic factors is finitely generated (lift one generator from each factor), and a product of solvable groups of unbounded derived length is not solvable ([[grp.solvable.false-infinite-product-of-solvable-is-solvable]]). Infinite powers of a single group separate supersolvable from solvable: $C_2$ is supersolvable and its infinite power is not, while an infinite power $G^I$ of a solvable group $G$ is solvable, because each projection $G^I \to G$ maps $(G^I)^{(i)}$ into $G^{(i)}$ ([[grp.solvable.derived-series-functorial]]), so $(G^I)^{(\operatorname{dl}(G))}$ is trivial in every coordinate. Nilpotent groups, which sit between abelian and supersolvable among finite groups, are the subject of [[grp.nilpotent.nilpotent-group]].

**Techniques.** [[tech.restrict-and-project-a-series]] for subgroups and quotients; [[tech.induct-along-a-series]] for products and for (b); [[tech.drop-a-hypothesis]] in (b).

**Where else.** [[grp.solvable.supersolvable-closure]]; [[grp.solvable.closure-properties.proof-restrict-project-and-splice-a-series]].

</details>

<!-- unit: kind=exercise id=x.grp.solvable.mixed-sheet.23 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 23.** For which $n \ge 1$ and which finite fields $\mathbb{F}_q$ is the group $B_n(\mathbb{F}_q)$ of invertible upper triangular matrices supersolvable? Compute small cases, state a conjecture and prove it.

<details>
<summary>Solution</summary>

**Answer.** $B_1(\mathbb{F}_q) = \mathbb{F}_q^\times$ is cyclic, so supersolvable, for every $q$. For $n \ge 2$, $B_n(\mathbb{F}_q)$ is supersolvable exactly when $q$ is a prime.

*Small cases.* In $B_2(\mathbb{F}_3)$, $B_2(\mathbb{F}_5)$, $B_3(\mathbb{F}_2)$, $B_3(\mathbb{F}_3)$ and $B_4(\mathbb{F}_2)$ the series built below has terms normal in the group and cyclic factors (the script checks each). $B_2(\mathbb{F}_4)$, of order $36$, is not supersolvable (the script searches every chain of its normal subgroups): its normal subgroups have orders $1, 3, 4, 12, 12, 12, 12, 36$, and no normal subgroup has order $2$. The difference between $\mathbb{F}_4$ and the prime fields suggests the conjecture.

*Prime $q = p$: a series.* Write $B = B_n(\mathbb{F}_p)$. For a set $S$ of positions $(a, b)$ with $a < b$, let $U_S$ be the set of unitriangular matrices whose entries above the diagonal vanish outside $S$. Call $S$ *closed* if, whenever $(a,b) \in S$, every position $(a', b')$ with $a' \le a$, $b' \ge b$ and $a' < b'$ is in $S$ (positions further up and to the right).

- *$U_S$ is a subgroup normal in $B$ when $S$ is closed.* Let $X$ be zero outside $S$ and $Y$ upper triangular. A non-zero term $X_{ab}Y_{bc}$ of $(XY)_{ac}$ needs $(a,b) \in S$ and $c \ge b$, so $(a,c)$ is $(a,b)$ or lies up and to the right of it, and is in $S$. A non-zero term $Y_{ab}X_{bc}$ of $(YX)_{ac}$ needs $a \le b$ and $(b,c) \in S$, so $(a,c) \in S$ likewise. So $XY$ and $YX$ are zero outside $S$. Hence $(I + X)(I + X') = I + X + X' + XX'$ and $(I + X)^{-1} = I - X + X^2 - \dots$ (a finite sum, as $X^n = 0$) lie in $U_S$ when $X, X'$ are zero outside $S$, and so does $g(I + X)g^{-1} = I + (gX)g^{-1}$ for $g \in B$.
- *Adding one position.* Order the positions by decreasing $b - a$, and within one diagonal arbitrarily, and let $S_r$ be the first $r$ positions. Each $S_r$ is closed, since every position up and to the right of $(a, b)$ lies on a higher diagonal or is $(a,b)$ itself. If $(a, b)$ is the $(r+1)$-st position, the map $I + X \mapsto X_{ab}$ from $U_{S_{r+1}}$ to the additive group $\mathbb{F}_p$ is a homomorphism, since in $(XX')_{ab} = \sum_c X_{ac}X'_{cb}$ each $(a,c)$ with $a < c < b$ lies on a lower diagonal, outside $S_{r+1}$. It is onto with kernel $U_{S_r}$, so $U_{S_{r+1}}/U_{S_r} \cong \mathbb{F}_p$, cyclic of order $p$.
- *The diagonal.* $U = U_{\text{all}}$ is the kernel of the homomorphism onto $(\mathbb{F}_p^\times)^n$ that reads the diagonal, so every subgroup containing $U$ is normal in $B$ (its image in the abelian quotient is normal, [[grp.homs.correspondence]]). Let $T_r U$ be the set of matrices in $B$ whose diagonal entries in places $r+1, \dots, n$ are $1$. Then $T_{r}U/T_{r-1}U \cong \mathbb{F}_p^\times$, which is cyclic ([[grp.abelian.finite-subgroup-of-field-cyclic]]).

So $B = T_nU \ge T_{n-1}U \ge \dots \ge T_0 U = U \ge \dots \ge U_{S_1} \ge U_{\emptyset} = 1$ is a series of subgroups normal in $B$ with cyclic factors, and $B$ is supersolvable.

*$q = p^k$ with $k \ge 2$, $n \ge 2$: not supersolvable.* First $n = 2$. Let $U = \lbrace x(z) \rbrace$ with $x(z) = \begin{pmatrix} 1 & z \\ 0 & 1 \end{pmatrix}$, an elementary abelian $p$-group of order $q$, normal in $B = B_2(\mathbb{F}_q)$. Suppose $B$ had a series $B = G_0 \ge \dots \ge G_m = 1$ of subgroups normal in $B$ with cyclic factors. The subgroups $G_i \cap U$ are normal in $B$, and their factors embed in the $G_i/G_{i+1}$, so they are cyclic; since every non-identity element of $U$ has order $p$, each factor has order $1$ or $p$. So the last non-trivial term $V$ of the chain $G_i \cap U$ has order exactly $p$, and it is normal in $B$. Let $W = \lbrace z : x(z) \in V \rbrace$, an additive subgroup of $\mathbb{F}_q$ of order $p$. For $t \in \mathbb{F}_q^\times$, $\mathrm{diag}(t,1)\,x(z)\,\mathrm{diag}(t,1)^{-1} = x(tz)$, so $tW = W$. Take $w \in W$ with $w \ne 0$; then $tw \in W$ for every $t \ne 0$, so $W$ contains every non-zero element of $\mathbb{F}_q$, and $|W| = q > p$: a contradiction. For $n \ge 2$, the matrices $\begin{pmatrix} g & 0 \\ 0 & I_{n-2} \end{pmatrix}$ with $g \in B_2(\mathbb{F}_q)$ form a subgroup of $B_n(\mathbb{F}_q)$ isomorphic to $B_2(\mathbb{F}_q)$, and a subgroup of a supersolvable group is supersolvable (Exercise 22); so $B_n(\mathbb{F}_q)$ is not supersolvable.

*What else a reader might find.* Over an infinite field $F$ the group $B_n(F)$, $n \ge 2$, is solvable ([[grp.solvable.triangular-matrices-solvable]]) and never supersolvable: a supersolvable group has a finite series with cyclic factors, so it and its subgroup $\lbrace I + zE_{12} : z \in F \rbrace \cong (F, +)$ would be finitely generated (a subgroup of a supersolvable group is supersolvable, Exercise 22), and the additive group of an infinite field is not (in characteristic $p$ a finitely generated abelian group of exponent $p$ is finite; in characteristic $0$ the additive group contains $\mathbb{Q}$, which would then be a subgroup of a supersolvable group, so supersolvable by Exercise 22 and finitely generated; but finitely many fractions can be written over one common denominator $d$, the subgroup they generate lies in $\frac{1}{d}\mathbb{Z}$, and $\frac{1}{2d}$ is not in it). The step that fails for $\mathbb{F}_4$ is the irreducibility of the action of the diagonal matrices on $U$, the theme of [[grp.solvable.minimal-normal-irreducible-action]].

**Techniques.** [[tech.restrict-and-project-a-series]] for intersecting with $U$ and passing to the subgroup $B_2$; [[tech.do-linear-algebra-over-fp]] for the action of $\mathbb{F}_q^\times$ on $U$; [[tech.ask-for-the-converse]]: the theorem on triangular matrices gives solvability for every field, and the exercise asks when the stronger property holds.

**Where else.** [[x.grp.solvable.derived-series.15]]; [[grp.solvable.eg-affine-group-f20]]; [[grp.solvable.eg-dihedral-groups-supersolvable]].

</details>

## Techniques in this lesson

**[[tech.compute-with-central-commutators]].** When $[x,y]$ commutes with $x$ and $y$, the commutator is multiplicative in each variable. Exercise 2; Exercise 6 shows that one variable needs only one commuting condition. Where else: [[grp.solvable.central-commutator-powers]]; [[grp.solvable.power-of-product-with-central-commutator]].

**[[tech.expand-a-commutator-of-products]] and [[tech.translate-into-commutator-language]].** The product rule in the first variable gives the true statement in Exercise 6. Where else: [[grp.solvable.commutator-identities]]; [[grp.solvable.false-commutator-is-multiplicative]].

**[[tech.abelianise]] and [[tech.pin-down-a-map-by-generator-images]].** Homomorphisms to an abelian group are read off $G/G'$ (Exercise 7); a homomorphism out of $Q_8$ is fixed by the images of $i$ and $j$ (second method of Exercise 7); a diagonal homomorphism bounds a derived subgroup (Exercise 11, Proof A of the theorem on triangular matrices). Where else: [[grp.solvable.eg-counting-homomorphisms-to-abelian-groups]]; [[grp.solvable.abelianisation-universal-property]].

**[[tech.write-generators-as-commutators]].** Translations as commutators in the affine group (Exercise 3), and elementary matrices as commutators in $B_3(\mathbb{F}_3)$ (Exercise 11). Where else: [[grp.solvable.an-perfect]]; [[x.grp.solvable.derived-series.15]].

**[[tech.choose-an-extremal-object]] and [[tech.pass-through-a-characteristic-subgroup]].** Both proofs of the theorem on abelian normal subgroups choose the last non-trivial term of a series; Proof A and Exercise 20 then pass normality from $N$ to a characteristic subgroup of it. Where else: [[grp.solvable.nontrivial-normal-p-subgroup]]; [[grp.solvable.minimal-normal-elementary-abelian.proof-characteristic-subgroups-of-the-minimal-normal]].

**[[tech.restrict-and-project-a-series]] and [[tech.induct-along-a-series]].** Intersecting a series with a subgroup and projecting it to a quotient keeps the factors cyclic or abelian: Exercises 12 (c), 21, 22 and 23, and the false statement on cyclic normal subgroups; splicing two series in Exercise 22. Where else: [[grp.solvable.closure-properties.proof-restrict-project-and-splice-a-series]]; [[grp.solvable.supersolvable-closure]].

**[[tech.assemble-from-normal-subgroup-and-quotient]], [[tech.map-into-a-product-by-components]] and [[tech.slide-across-the-diamond]].** Proof B of the theorem on triangular matrices; Exercises 1, 5, 10, 14, 15 and 17. Exercise 15 does the same job twice, once by embedding in a product and once by an extension. Where else: [[grp.solvable.closure-properties]]; [[grp.solvable.eg-sl2-f3-from-q8-and-c3]].

**[[tech.narrow-the-sylow-count]], [[tech.count-elements-until-no-room]] and [[tech.compare-the-order-with-n-factorial]].** Exercises 5, 10 and 17 settle orders $72$, $105$, $108$, $132$ and $200$. Where else: [[grp.solvable.order-below-60-solvable]]; [[grp.sylow.no-simple-below-60]].

**[[tech.act-on-itself-by-translation]] and [[tech.track-a-parity-invariant]].** A group of order $2m$ with $m$ odd has a subgroup of index $2$: Exercises 14 and 17 (e). Where else: [[grp.permutations.cayley]]; [[grp.solvable.odd-order-equivalent-forms]].

**[[tech.do-linear-algebra-over-fp]] and [[tech.stabilise-a-flag]].** Minimal normal subgroups as invariant subspaces (Exercise 4); the diagonal matrices acting on $U$ by scalars (Exercise 23); triangular matrices as the stabiliser of a flag (comparison of the proofs on triangular matrices). Where else: [[grp.solvable.minimal-normal-irreducible-action]]; [[grp.linear.borel-subgroup]].

**[[tech.project-onto-a-factor]].** The Hall subgroups of $S_3 \times D_5$ (Exercise 9). Where else: [[grp.products.goursat]]; [[grp.solvable.pair-hall-subgroups-of-d15-and-a4xc5]].

**[[tech.list-the-possible-kernels]].** Homomorphisms to $S_3$ sorted by kernel (Exercise 19); the cores in Exercise 16. Where else: [[grp.homs.first-isomorphism]]; [[x.grp.solvable.mixed-sheet.07]].

**[[tech.search-the-small-groups-first]], [[tech.drop-a-hypothesis]] and [[tech.ask-for-the-converse]].** The three false statements drop solvability, strengthen "abelian" to "cyclic" and replace one triangular group by two; Exercises 6, 18 and 21 find their witnesses among the small groups; Exercise 23 asks which triangular groups have the stronger property. Where else: [[grp.solvable.false-supersolvable-closed-under-extensions]]; [[grp.solvable.false-solvable-proper-subgroups-imply-solvable]].

Exercises 8 and 13 use none of these techniques; each says so in its solution, with what it does in their place.

## Connections

- **What the sheet's results use.** The theorem on abelian normal subgroups uses only the derived series and its functoriality ([[grp.solvable.derived-series-functorial]]); it generalises part 2 of [[grp.solvable.nontrivial-normal-p-subgroup]] from $N = G$ to every normal subgroup and drops finiteness. The theorem on triangular matrices uses, in Proof A, the abelian quotient criterion ([[grp.solvable.abelian-quotient-criterion]]) and, in Proof B, the closure of solvability under extensions and products ([[grp.solvable.closure-properties]], [[grp.solvable.products-of-solvable-groups]]).
- **What uses them, and what they duplicate.** The theorem on triangular matrices is also planned in [[grp.linear.triangular-group-solvable]], with the exact derived length, which lesson 3 computes in [[x.grp.solvable.derived-series.15]]; the statement here is the weaker one that other clusters cite for solvability alone. Exercise 8 uses the theorem on abelian normal subgroups to show that minimal normal subgroups of all solvable groups are abelian, and Exercise 20 to find characteristic elementary abelian subgroups.
- **The example.** $S_4$ and $SL_2(\mathbb{F}_3)$ are the two solvable groups of order $24$ that the cluster uses most ([[grp.solvable.eg-derived-series-of-s4]], [[grp.solvable.eg-sl2-f3-from-q8-and-c3]]). Neither is supersolvable, so they mark the gap between lessons 4 and 9; $S_4$, which has subgroups of every order, is also the witness of [[grp.solvable.false-subgroups-of-every-order-implies-supersolvable]], while $SL_2(\mathbb{F}_3)$ has no subgroup of order $12$.
- **What they are easily confused with.** An abelian normal subgroup of $G$ inside $N$ against a cyclic one ([[grp.solvable.false-cyclic-normal-subgroup-inside-normal]]): the second is a property of supersolvable groups. A subgroup that is normal in a normal subgroup against one normal in $G$ (Exercise 18). The group generated by two triangular groups against one triangular group ([[grp.solvable.false-upper-and-lower-unitriangular-generate-solvable]]).
- **The exercises draw on** lesson 1 (Exercises 2, 6), lesson 2 (7, 19), lesson 3 (3, 11), lesson 4 (1, 15, 22), lesson 5 (5, 10, 14, 17), lesson 6 (4, 8, 16, 20), lesson 7 (13), lesson 8 (9), lesson 9's definition (12, 18, 21, 22, 23), and the clusters on Sylow subgroups, actions, permutations, products and linear groups.
- **Not looked at.** The Fitting subgroup, which plays in finite solvable groups the role that the maximal abelian normal subgroups of Exercise 21 play in supersolvable ones ([[grp.nilpotent.fitting-self-centralising]]), belongs to grp.nilpotent; no connection outside group theory was looked for.

## Check record

**Attack, round 1** (2026-12-05). A fresh agent, given only this lesson file, examined the whole lesson: the front matter, the preamble, both theorems and all four proofs, the example of order $24$, the three false statements, Exercises 1 to 23 (both solutions wherever two are given), and the Techniques and Connections sections. It re-derived every solution by hand and recomputed every concrete claim by brute force with its own code, sharing nothing with `checks/mixed_sheet.py`; all of them were confirmed. It raised seven objections: no error, no gap, two unclear, five nits. All seven were accepted and fixed; none was rejected, and none is disputed. Every unit is therefore marked `attacked`.

1. *Example of order 24, "No subgroup of order 12"* (unclear). The step "the other three have order prime to $3$" gave no reason: a priori one of them could have order $6$. Accepted. The text now takes a subgroup $P_H$ of order $4$ by Sylow's theorem, notes that its non-identity elements are not of order $3$, so they are exactly the three remaining elements, and concludes that $P_H$ is the only Sylow $2$-subgroup of $H$ and normal in $H$.
2. *Exercise 21, last paragraph* (unclear). "The proof breaks at Step 2" was inaccurate: $SL_2(\mathbb{F}_3)$ has no series of the required kind, so Step 1 has nothing to start from, and its conclusion fails, since $G/A \cong A_4$ is not supersolvable. Accepted and rewritten; the paragraph now also says why Step 2's object is missing (the non-trivial normal subgroups of $A_4$ are $V_4$ and $A_4$, neither cyclic). The script now asserts that $SL_2(\mathbb{F}_3)/\lbrace \pm I \rbrace$ has order $12$, normal subgroups of orders $1, 4, 12$, none of them non-trivial and cyclic, and is not supersolvable.
3. *Exercise 22, "What else a reader might find"* (nit). "Infinite direct products separate the three" overstated: under infinite products both supersolvable and solvable fail, so only abelian is separated. Accepted. The text now says that infinite products separate abelian from the other two, and that infinite powers of a single group separate supersolvable from solvable ($C_2$ against its infinite power; a power of a solvable group $G$ has derived length at most $\operatorname{dl}(G)$, by projecting to each coordinate).
4. *Exercise 23, "What else a reader might find"* (nit). For $n \ge 3$ the unitriangular group is not isomorphic to $(F,+)$. Accepted: the argument now uses the subgroup $\lbrace I + zE_{12} : z \in F \rbrace \cong (F,+)$ and says why a subgroup of a supersolvable group is finitely generated.
5. *Proof B of the theorem on triangular matrices, "Comparing the proofs"* (nit). "Sharp" dropped the condition $|F| > 2$ that the theorem states; over $\mathbb{F}_2$ the bounds are not attained. Accepted: both places now say "when $F$ has more than two elements", and the paragraph gives the derived lengths $0, 1, 2, 2$ of $B_1, \dots, B_4$ over $\mathbb{F}_2$, which the script now asserts, together with equality in the bound for the three groups over $\mathbb{F}_3$ and $\mathbb{F}_5$ that it builds.
6. *Exercise 16, "Which subgroups"* (nit). The reason "a larger proper subgroup would have order $12$" does not apply to order $8$, since $12$ is not a multiple of $8$. Accepted: the text now gives the reason for each order separately (no proper multiple of $8$ between $8$ and $24$ divides $24$; for $6$ the only one is $12$, which does not occur); the script asserts the two lists of multiples.
7. *Front matter `assumes` and Proof A of the theorem on triangular matrices* (nit). Step 4 cited [[grp.solvable.derived-subgroup-functorial]], which was not in `assumes`, while the `assumes` reason for [[grp.solvable.derived-series-functorial]] claimed that use; and four reasons left out uses in the text. Accepted: `derived-subgroup-functorial` is added to `assumes` for Step 4 (whose text now also gives the one-line reason), the reason for `derived-series-functorial` is corrected, and the reasons for `products-of-solvable-groups` (Exercises 9 and 22), `closure-properties` (Exercise 22), `grp.homs.first-isomorphism` (Solution A of Exercise 15) and `grp.cosets.index-two-normal` (Exercise 1 (a)) are extended.

*Units whose text changed in round 1:* [[grp.solvable.eg-solvable-not-supersolvable-of-order-24]], [[x.grp.solvable.mixed-sheet.21]], [[x.grp.solvable.mixed-sheet.22]], [[x.grp.solvable.mixed-sheet.23]], [[grp.solvable.triangular-matrices-solvable.proof-induct-on-the-size-through-the-last-column]], [[x.grp.solvable.mixed-sheet.16]], [[grp.solvable.triangular-matrices-solvable.proof-filtration-by-superdiagonals]], and the front matter (`assumes`). Round 2 examined them again.

**Attack, round 2** (2026-12-05). A second fresh agent, given only this lesson file, examined the units changed in round 1 (the example of order $24$, Exercises 16, 21, 22 and 23, and both proofs of the theorem on triangular matrices, with the comparison after Proof B), including the two units that had an `unclear` objection in round 1 (the example and Exercise 21), and every `assumes` reason against the citations and uses in the text; it read the preamble, the statement of the theorem on triangular matrices and this record for context. It recomputed with its own code the derived lengths of $B_n(\mathbb{F}_p)$ quoted after Proof B, the normal subgroups of $B_2(\mathbb{F}_4)$, and the subgroups, normal subgroups and maximal subgroups of $SL_2(\mathbb{F}_3)$, and found all of them as stated. It judged all seven round-1 fixes correct and complete, and found no new mathematical error. It raised four objections, numbered on from round 1: no error, no gap, no unclear, four nits. All four were accepted and fixed; none was rejected, and none is disputed.

8. *Example of order 24, "No subgroup of order 12", and front matter* (nit). The round-1 fix took a subgroup of order $4$ of $H$ "by Sylow's theorem" with no citation, and no `assumes` reason covered the existence of Sylow subgroups. Accepted, by a shorter route that needs neither Sylow's theorem nor the uniqueness of a Sylow subgroup. Since every square lies in $H$, so does $i^2 = -I$; then $-g \in H$ for each of the eight elements $g$ of order $3$, and these $-g$ are eight distinct elements of order $6$. With the nine elements already found that makes $17 > 12$. The attacker proposed taking $-I$ by Cauchy's theorem; the squares argument already in the paragraph gives it directly. The paragraph on $P_H$ and $u$ is gone, and the script now asserts the count.
9. *Front matter, reason for `grp.solvable.derived-series-functorial`* (nit). Exercise 22 cites it for the homomorphism form (a projection maps $(G^I)^{(i)}$ into $G^{(i)}$), which the reason left out. Accepted: the reason now names that use.
10. *Front matter, reasons for `grp.solvable.closure-properties` and `grp.sylow.normal-iff-unique`* (nit). (a) Proof B of the theorem on triangular matrices uses the bounds $\operatorname{dl}(G) \le \operatorname{dl}(N) + \operatorname{dl}(G/N)$ and $\operatorname{dl}(H) \le \operatorname{dl}(G)$ for $H \le G$, not only solvability; the reason now says so. (b) The example never used `normal-iff-unique` for "a unique Sylow subgroup contains every $2$-subgroup" (it argues from element orders), and after objection 8 it does not use the unit at all; the reason now names only Exercise 17. Both accepted.
11. *Exercise 23, "What else a reader might find"* (nit). "$\mathbb{Q}$, which is divisible" did not close the argument. Accepted: the text now says that $\mathbb{Q}$ would be a subgroup of a supersolvable group, so supersolvable (Exercise 22) and finitely generated, and that finitely many fractions over a common denominator $d$ generate a subgroup of $\frac{1}{d}\mathbb{Z}$, which misses $\frac{1}{2d}$.

*Units whose text changed in round 2:* [[grp.solvable.eg-solvable-not-supersolvable-of-order-24]], [[x.grp.solvable.mixed-sheet.23]], and the front matter (`assumes`). This was the last round: the changes of round 2 have not been examined by an attacker, so for these units the mark `attacked` refers to the text as it stood before them.

**Script.** `checks/mixed_sheet.py` asserts the concrete claims of the units marked `script`, by brute force over multiplication tables; permutations compose right to left and $[a,b] = aba^{-1}b^{-1}$. Supersolvability is tested from the definition, by searching for a chain of subgroups normal in the group with cyclic factors; homomorphisms are counted by trying every image of a generating set.

- For the example: the derived series of $S_4$ ($24, 12, 4, 1$) and of $SL_2(\mathbb{F}_3)$ ($24, 8, 2, 1$); their normal subgroups; that neither is supersolvable; the three Sylow $2$-subgroups of $S_4$, each with five elements of order $2$, and the one of $SL_2(\mathbb{F}_3)$, with element orders $1, 2, 4^6$; the element orders of $SL_2(\mathbb{F}_3)$; that $Q$ is the set of trace-$0$ matrices with $\pm I$; the relations of $i$ and $j$; that $u$ permutes $\langle i \rangle, \langle j \rangle, \langle k \rangle$ cyclically; the centres; the orders of all subgroups (no $12$ in $SL_2(\mathbb{F}_3)$); the count that rules out order $12$ (the elements of order $3$ and $-I$ are squares, and $g \mapsto -g$ sends the eight elements of order $3$ onto the eight of order $6$); and that every $2$-subgroup lies in $Q$.
- For the false statements: $A_5$ is perfect with normal subgroups $1$ and $A_5$; the normal subgroups of $A_4$ inside $V_4$; $\langle x, y \rangle = SL_2(\mathbb{F}_5)$, of order $120$ and perfect.
- For the exercises: Exercise 1 (the derived series of $S_5$ and $GL_2(\mathbb{F}_3)$, the solvable point stabiliser in $S_5$, the proper subgroups of $A_5$); Exercise 2 (all three answers and $(xy)^5 = e$ in the Heisenberg group over $\mathbb{F}_5$); Exercise 3 (the derived series of $\mathrm{Aff}(\mathbb{F}_p)$ and the embedding, for $p = 3, 5, 7$); Exercise 4 (the minimal normal subgroups and normal subgroups of the three groups); Exercises 5, 10 and 17 (the Sylow counts, the divisibilities and the element counts; and that $A_5$ is not solvable); Exercise 6 (the witness, and the true rule $[x^2, y] = c^2$ in it); Exercise 7 (all five counts by brute force, the orders of the abelianisations, and that those of $D_6$ and $Q_8$ have exponent $2$); Exercise 9 (the full table, the conjugacy classes and the explicit subgroups); Exercise 11 (the derived series, $B' = U$, $U' = Z(U)$, the commutators used, and that $B_3(\mathbb{F}_2)$ is non-abelian with five involutions); Exercise 12 (the two series and the three failures); Exercise 13 (all counts and classes); Exercise 14 (steps 1 to 4 in $D_{45}$, $C_{90}$ and $C_3 \times D_{15}$); Exercise 16 (the maximal subgroups, their cores and the minimal normal subgroups of the quotients); Exercise 18 (the witness); Exercise 19 (both counts and their sorting by kernel, and $|\mathrm{Aut}(S_3)| = 6$); Exercise 20 (the witness in $V_4$); Exercise 21 (the witness, and the statement of (b) in eight supersolvable groups); Exercise 22 (the witnesses, and that every subgroup and every quotient of $S_3 \times S_3$ is supersolvable); Exercise 23 (the series of the solution in five groups $B_n(\mathbb{F}_p)$, the facts about $B_2(\mathbb{F}_4)$, and the action on $\mathbb{F}_9$).

General statements, such as "every group of order $72$", "every supersolvable group" or "every field", rest on the arguments, which are not checked by the script; the script checks only their instances. As sanity checks with no unit of their own, the script runs both constructions of the theorem on abelian normal subgroups on every non-trivial normal subgroup of eight solvable groups, and checks the bounds and the maps of both proofs of the theorem on triangular matrices in six groups $B_n(\mathbb{F}_p)$, and the derived lengths over $\mathbb{F}_2$ quoted after Proof B; the theorems and proofs carry no `script` mark, since their claims are general, and neither do Exercises 8 and 15, which make no concrete claim.
