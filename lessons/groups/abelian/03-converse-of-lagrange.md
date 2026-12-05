---
id: lesson.grp.abelian.converse-of-lagrange
title: Cauchy's theorem for abelian groups, the converse of Lagrange, and CLT groups
cluster: grp.abelian
state: draft
assumes:
  - id: grp.cosets.lagrange
    reason: Both proofs of Cauchy's theorem and Proof A of the converse compute the order of a quotient or of a pulled-back subgroup as a product of an index and an order. The definition of a CLT group is phrased against it.
  - id: grp.cosets.quotient-group
    reason: Proof A of Cauchy's theorem passes to G/<a>, and Proof A of the converse passes to G/N for N of prime order; in an abelian group every subgroup is normal, so these quotients exist.
  - id: grp.homs.correspondence
    reason: Proof A of the converse and the proof of the theorem on subgroups between H and K pull a subgroup of a quotient back to a subgroup of the group containing the kernel, with the index preserved.
  - id: grp.homs.first-isomorphism
    reason: Proof B of Cauchy's theorem reads |G| as |P| / |ker f| for a surjection f from a product of cyclic groups; Proof B of the converse computes the order of the image of the p-th power map in the same way.
  - id: grp.cosets.index-multiplicative
    reason: The solution of Exercise 10 uses [K:H] = [K:L][L:H] to show that the subgroup it finds is strictly smaller than K.
  - id: grp.foundations.order-of-power
    reason: Both proofs of Cauchy's theorem finish by raising an element of order divisible by p to the power that leaves an element of order exactly p.
  - id: grp.foundations.subgroups-of-cyclic
    reason: Cyclic groups are the first CLT groups (with exactly one subgroup of each order), and the false statement on uniqueness compares abelian groups with them.
  - id: grp.cosets.index-two-normal
    reason: The proof that A_4 has no subgroup of order 6, and the solution of Exercise 13, use that a subgroup of index 2 is normal and so contains every square.
  - id: grp.cosets.product-is-subgroup
    reason: The answer to the opening pair explains why HK is a subgroup in C_2 x C_6 and not in A_4.
  - id: grp.permutations.a4-no-subgroup-of-order-6
    reason: The example on A_4 proves this again in the form used here; the false statement on non-abelian groups and Exercises 4, 6 and 10 rest on it.
  - id: grp.zoo.a4
    reason: A_4 is the witness for the false statements and, in the remark on CLT groups, for the sharpness of the cited bound on the index of the centre.
  - id: grp.zoo.s4
    reason: S_4 is the CLT group with a subgroup that is not CLT.
  - id: grp.pgroups.subgroups-of-every-order
    reason: Cited, not used in any default proof (grp.pgroups is not a dependency of this cluster). The solution of Exercise 6 uses it for the groups of prime power order, and the Connections section compares it with Proof A.
techniques: [tech.induct-on-the-order, tech.work-in-a-quotient, tech.lift-from-a-quotient, tech.argue-one-prime-at-a-time, tech.do-linear-algebra-over-fp, tech.cover-by-a-product-of-cyclics, tech.study-the-nth-power-map, tech.pair-off-with-an-involution, tech.fibres-are-cosets, tech.ask-for-the-converse, tech.search-the-small-groups-first, tech.choose-an-extremal-object, tech.count-elements-by-order, tech.compute-order-as-lcm, tech.multiply-by-a-normal-subgroup, tech.count-two-ways, tech.tabulate-and-guess]
connections:
  - from: grp.abelian.converse-of-lagrange
    rel: contrasts-with
    to: grp.cosets.lagrange
    reason: Lagrange's theorem says the order of a subgroup divides |G|; the converse says every divisor of |G| is the order of a subgroup. The converse holds for finite abelian groups and fails for A_4 at the divisor 6.
  - from: grp.abelian.cauchy-abelian
    rel: specialises
    to: grp.actions.cauchy
    reason: It is Cauchy's theorem for abelian groups. It is proved here without group actions, because grp.actions is not a dependency of this cluster.
  - from: grp.abelian.converse-of-lagrange
    rel: uses
    to: grp.abelian.cauchy-abelian
    reason: Proof A starts from a subgroup of prime order supplied by Cauchy's theorem; Proof B uses Cauchy's theorem to show that the p-primary part has order a power of p.
  - from: grp.abelian.converse-of-lagrange
    rel: same-idea-as
    to: grp.pgroups.subgroups-of-every-order
    reason: The usual proof for groups of order p^n is Proof A with a central subgroup of order p in place of an arbitrary subgroup of order p; centrality is what makes it normal, as commutativity does here.
  - from: grp.abelian.intermediate-subgroups
    rel: generalises
    to: grp.abelian.converse-of-lagrange
    reason: Taking H = {e} and K = G in the theorem on subgroups between H and K gives the converse of Lagrange's theorem; in the other direction its proof is the converse applied to K/H.
  - from: grp.abelian.converse-of-lagrange
    rel: contrasts-with
    to: grp.sylow.existence
    reason: Every finite group has a subgroup of every prime power order dividing its order (a Sylow subgroup, and then subgroups of a p-group). What fails without commuting is putting different primes together, as A_4 shows at the divisor 6 = 2 x 3.
  - from: grp.abelian.primary-decomposition
    rel: illuminates
    to: grp.abelian.converse-of-lagrange
    reason: Proof B reduces the converse to groups of prime power order through the primary decomposition, and Exercise 14 counts subgroups of a given order the same way.
checks:
  scripts: [checks/converse_of_lagrange.py]
  attack: {date: 2026-12-05, objections: 21, open: 0, note: "two rounds: round 1 read the whole lesson (1 error, 1 gap, 4 unclear, 6 nits); round 2 the units changed in round 1 and those with an error or gap (1 error, 2 unclear, 6 nits)"}
---

# Cauchy's theorem for abelian groups, the converse of Lagrange, and CLT groups

Throughout, groups are written multiplicatively with identity $e$. $C_n$ is the cyclic group of order $n$. Lagrange's theorem ([[grp.cosets.lagrange]]) says that the order of a subgroup of a finite group divides the order of the group. This lesson asks for the converse: given a divisor $d$ of $|G|$, is there a subgroup of order $d$? For finite abelian groups the answer is always yes; for finite groups in general it is sometimes no, and nobody knows a usable description of when.

## Two cases first

<!-- unit: kind=pair id=grp.abelian.pair-c2xc6-and-a4 check=attacked,script -->
**Two groups of order 12.**

*Case 1: $C_2 \times C_6$.* Write $G = \langle a \rangle \times \langle b \rangle$ with $|a| = 2$ and $|b| = 6$. Every element is $a^i b^j$ with $0 \le i < 2$ and $0 \le j < 6$, and $G$ is abelian of order $12$. Since $(a^i b^j)^k = a^{ik} b^{jk}$, the element orders are: $e$ has order $1$; $a$, $b^3$, $ab^3$ have order $2$; $b^2$, $b^4$ have order $3$; the remaining six elements, $b$, $b^5$, $ab$, $ab^2$, $ab^4$, $ab^5$, have order $6$. No element has order $4$ or $12$. Sorting the subgroups by order:

| Order | Subgroups of $C_2 \times C_6$ |
|---|---|
| $1$ | $\lbrace e \rbrace$ |
| $2$ | $\langle a \rangle,\ \langle b^3 \rangle,\ \langle ab^3 \rangle$ |
| $3$ | $\langle b^2 \rangle$ |
| $4$ | $\lbrace e, a, b^3, ab^3 \rbrace$ |
| $6$ | $\langle b \rangle,\ \langle ab \rangle,\ \langle ab^2 \rangle$ |
| $12$ | $G$ |

A subgroup of order $2$ or $3$ is generated by any of its non-identity elements, which gives the rows for $2$ and $3$. A subgroup of order $4$ has no element of order $3$ or $6$ (their orders do not divide $4$), so it lies in the set of four elements $e, a, b^3, ab^3$, and that set is closed under multiplication. A subgroup of order $6$ in this group is cyclic (it is abelian of order $6$, by Cauchy's theorem below it has an element of order $2$ and one of order $3$, and their product has order $6$), each cyclic group of order $6$ has two generators, and there are six elements of order $6$: so there are three, and the generators $b$, $ab$, $ab^2$ lie in different ones.

*Case 2: $A_4$.* The even permutations of $1, 2, 3, 4$ are $e$, the three double transpositions $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$, and the eight $3$-cycles. Its subgroups:

| Order | Subgroups of $A_4$ |
|---|---|
| $1$ | $\lbrace e \rbrace$ |
| $2$ | $\langle (1\,2)(3\,4) \rangle,\ \langle (1\,3)(2\,4) \rangle,\ \langle (1\,4)(2\,3) \rangle$ |
| $3$ | $\langle (1\,2\,3) \rangle,\ \langle (1\,2\,4) \rangle,\ \langle (1\,3\,4) \rangle,\ \langle (2\,3\,4) \rangle$ |
| $4$ | $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ |
| $6$ | none |
| $12$ | $A_4$ |

That there is none of order $6$ is proved in [[grp.abelian.eg-a4-not-clt]] below.

**Prompt.** Both groups have order $12$, and both have subgroups of order $2$ and of order $3$. In each, take a subgroup $H$ of order $2$ and a subgroup $K$ of order $3$: in Case 1, $H = \langle a \rangle$ and $K = \langle b^2 \rangle$; in Case 2, $H = \langle (1\,2)(3\,4) \rangle$ and $K = \langle (1\,2\,3) \rangle$. Form the set $HK = \lbrace hk : h \in H,\ k \in K \rbrace$. How many elements does it have? Is it a subgroup? What does the answer suggest about where a subgroup of order $6$ comes from?

<details>
<summary>What the two cases share, and where they part</summary>

In both cases $HK$ has $6$ elements. The six products $hk$ are distinct: if $hk = h'k'$ then $h'^{-1} h = k' k^{-1}$ lies in $H \cap K$, which is $\lbrace e \rbrace$ because its order divides both $2$ and $3$.

In Case 1, $HK = \lbrace e, b^2, b^4, a, ab^2, ab^4 \rbrace$, which is the subgroup $\langle ab^2 \rangle$ of order $6$. It had to be a subgroup: in an abelian group $(hk)(h'k') = (hh')(kk')$, so $HK$ is closed under multiplication.

In Case 2, multiplying right to left, $HK = \lbrace e, (1\,2\,3), (1\,3\,2), (1\,2)(3\,4), (2\,4\,3), (1\,4\,3) \rbrace$. It is not a subgroup. A product $HK$ of two subgroups is a subgroup exactly when $HK = KH$ ([[grp.cosets.product-is-subgroup]]), and the element $(1\,2\,3)(1\,2)(3\,4) = (1\,3\,4)$ of $KH$ is not in $HK$.

So the two groups agree on the pieces (subgroups of each prime order, and of order $4$) and differ on whether pieces can be multiplied together. In an abelian group they always can. The proofs below make this precise in two ways: by building a subgroup one prime factor at a time on top of a normal subgroup, and by building it one prime at a time out of the parts of the group belonging to each prime.

</details>

## Statements

<!-- unit: kind=definition id=grp.abelian.clt-groups check=attacked,script -->
**Definition (CLT group).** A finite group $G$ is a *CLT group* (for "converse of Lagrange's theorem") if for every positive divisor $d$ of $|G|$ it has at least one subgroup of order $d$.

Lagrange's theorem says the orders of subgroups are among the divisors of $|G|$; a CLT group is one in which every divisor occurs. Every finite cyclic group is CLT, with exactly one subgroup of each order ([[grp.foundations.subgroups-of-cyclic]]). $A_4$ is not CLT: it has no subgroup of order $6$ ([[grp.abelian.eg-a4-not-clt]]). The definition asks for existence only. It does not ask for uniqueness, and it does not ask for cyclic subgroups; see [[grp.abelian.false-subgroup-of-given-order-unique]] and [[grp.abelian.false-cyclic-subgroup-of-every-order]].

**Remark: CLT groups beyond abelian groups (cited from the literature, not proved here).** Which finite groups are CLT is an open question: no usable characterisation is known. This lesson quotes three facts from the literature on CLT groups. It does not prove them, does not give their source, and has not checked them in general.

- (i) Every finite supersolvable group ([[grp.solvable.supersolvable-group]]) is CLT.
- (ii) Every CLT group is solvable ([[grp.solvable.solvable-group]]).
- (iii) Every finite group $G$ whose centre has index $[G : Z(G)] < 12$ is CLT.

Neither inclusion in (i) and (ii) is an equality: $S_4$ is CLT ([[grp.abelian.eg-s4-is-clt]]) and not supersolvable, and $A_4$ is solvable and not CLT. Finite abelian groups and groups of prime power order are supersolvable, which fits the theorems of this lesson and [[grp.pgroups.subgroups-of-every-order]].

Fact (iii) reduces to fact (i); since (i) is not proved here, neither is (iii). Write $Z = Z(G)$. The group $G/Z$ has order at most $11$, so its order is $1$, a prime power, or $2p$ with $p$ an odd prime. A group of prime power order is supersolvable (a standard fact about groups of prime power order, also not proved here). A group of order $2p$ has a subgroup of order $p$ (Exercise 4(c)), which has index $2$ and so is normal, and its factors in the series $\lbrace e \rbrace < C_p < G/Z$ are cyclic. So $G/Z$ is supersolvable. Its normal series with cyclic factors pulls back to a series of normal subgroups of $G$ from $Z$ up to $G$ with the same factors up to isomorphism ([[grp.homs.correspondence]], [[grp.homs.third-isomorphism]]). Below $Z$, the finite abelian group $Z$ has a chain of subgroups from $\lbrace e \rbrace$ to $Z$ in which each has prime index in the next: by [[grp.abelian.converse-of-lagrange]] below, $Z$ has a subgroup of index $p$ for a prime $p$ dividing $|Z|$; that subgroup is again finite abelian, so the theorem applies to it in turn, and repeating this down to $\lbrace e \rbrace$ gives the chain (or build it upwards with [[grp.abelian.intermediate-subgroups]]); each of them is central, hence normal in $G$, and each factor, of prime order, is cyclic. So $G$ is supersolvable, and (i) makes it CLT. The reduction stops at $12$ because $A_4$, of order $12$, is not supersolvable.

The bound in (iii) cannot be raised. $Z(A_4) = \lbrace e \rbrace$, so $[A_4 : Z(A_4)] = 12$, and $A_4$ is not CLT ([[grp.abelian.eg-a4-not-clt]]). $\mathrm{SL}_2(\mathbb{F}_3)$, of order $24$ with centre of order $2$, is a second group with central index $12$ that is not CLT (Exercise 13). What the script checks of (i), (ii) and (iii) is a set of instances only, listed in the Check record.

<!-- unit: kind=theorem id=grp.abelian.cauchy-abelian check=attacked -->
**Theorem (Cauchy's theorem for abelian groups).** Let $G$ be a finite abelian group and $p$ a prime dividing $|G|$. Then $G$ has an element of order $p$, and so a subgroup of order $p$.

The theorem holds without the hypothesis that $G$ is abelian ([[grp.actions.cauchy]]), but that proof uses group actions, which this cluster does not assume. Both proofs below use commutativity.

<!-- unit: kind=theorem id=grp.abelian.converse-of-lagrange check=attacked -->
**Theorem (the converse of Lagrange's theorem for abelian groups).** Let $G$ be a finite abelian group and $d$ a positive divisor of $|G|$. Then $G$ has a subgroup of order $d$. In other words, every finite abelian group is a CLT group.

Both hypotheses are used. Finiteness: both proofs induct on an order. Commutativity: Proof A needs every subgroup to be normal and every quotient to be abelian again, so that the induction stays among abelian groups; Proof B needs it in each of its three steps: for the elements of prime power order for one prime to form a subgroup (Step 1, through the primary decomposition), for $x \mapsto x^p$ to be a homomorphism, since $(xy)^p = x^p y^p$, and for the sets $S_i$ built from $P[p]$ to be closed under multiplication (Step 2), and for the set of products of the chosen subgroups of the prime parts to be a subgroup (Step 3). Dropping either gives a false statement: [[grp.abelian.false-converse-of-lagrange-nonabelian]] and [[grp.abelian.false-converse-infinite]].

<!-- unit: kind=theorem id=grp.abelian.intermediate-subgroups check=attacked -->
**Theorem (subgroups between two subgroups).** Let $G$ be a finite abelian group, let $H \le K \le G$, and let $d$ be a positive divisor of the index $[K:H] = |K| / |H|$. Then there is a subgroup $L$ with $H \le L \le K$ and $[L:H] = d$.

With $H = \lbrace e \rbrace$ and $K = G$ this is the converse of Lagrange's theorem. Its consequence for maximal subgroups is Exercise 10.

## Proofs

<!-- unit: kind=proof id=grp.abelian.cauchy-abelian.proof-induct-through-a-quotient of=grp.abelian.cauchy-abelian check=attacked -->
**Proof A of Cauchy's theorem: induct through a quotient.**

*Idea.* Pick any element $a \ne e$. Either $p$ divides its order, and a power of $a$ has order $p$; or $p$ survives into the smaller group $G / \langle a \rangle$, where induction gives an element, and a power of any element above it has order $p$.

We prove the statement for all finite abelian groups by strong induction on the order. Let $G$ be finite abelian of order $n$, let $p$ be a prime dividing $n$, and assume the statement for abelian groups of order less than $n$. Since $n \ge p \ge 2$, there is an element $a \ne e$. Let $m = |a|$, so $m > 1$.

*Case 1: $p$ divides $m$.* By [[grp.foundations.order-of-power]], $a^{m/p}$ has order $m / \gcd(m, m/p) = m / (m/p) = p$.

*Case 2: $p$ does not divide $m$.* Let $N = \langle a \rangle$, a subgroup of order $m$. Every subgroup of an abelian group is normal, since $gN = Ng$ when $g$ commutes with every element of $N$; so the quotient $G/N$ is a group ([[grp.cosets.quotient-group]]), abelian because $(gN)(hN) = ghN = hgN = (hN)(gN)$, and of order $n/m$ by Lagrange's theorem. The prime $p$ divides $n = m \cdot (n/m)$ and not $m$, so $p$ divides $n/m$. Since $m > 1$, $n/m < n$. By the induction hypothesis $G/N$ has an element $bN$ of order $p$. Let $k = |b|$. Then $(bN)^k = b^k N = N$, so the order $p$ of $bN$ divides $k$ ([[grp.foundations.order-of-element]]). By [[grp.foundations.order-of-power]], $b^{k/p}$ has order $p$.

In either case $G$ has an element $x$ of order $p$, and $\langle x \rangle$ is a subgroup of order $p$. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.cosets.quotient-group]], [[grp.foundations.order-of-element]], [[grp.foundations.order-of-power]].
*Packaging.* Strong induction on $|G|$, with two cases.

<!-- unit: kind=proof id=grp.abelian.cauchy-abelian.proof-product-of-orders of=grp.abelian.cauchy-abelian check=attacked -->
**Proof B of Cauchy's theorem: $|G|$ divides the product of the orders of its elements.**

*Idea.* A finite abelian group is the image of a product of cyclic groups, one for each of its elements, so its order divides the product of their orders. A prime dividing that product divides one of the factors.

Let $g_1, \dots, g_n$ be the elements of $G$ and $m_i = |g_i|$. Let $P = C_{m_1} \times \cdots \times C_{m_n}$ ([[grp.products.direct-product]]), and let $c_i$ generate the $i$-th factor, so that every element of $P$ is $c_1^{k_1} c_2^{k_2} \cdots c_n^{k_n}$ for exactly one choice of $0 \le k_i < m_i$, and $|P| = m_1 m_2 \cdots m_n$. Define

$$f(c_1^{k_1} \cdots c_n^{k_n}) = g_1^{k_1} \cdots g_n^{k_n} .$$

*$f$ is a homomorphism.* The product of $c_1^{k_1} \cdots c_n^{k_n}$ and $c_1^{l_1} \cdots c_n^{l_n}$ is $c_1^{k_1 + l_1} \cdots c_n^{k_n + l_n}$, with each exponent reduced modulo $m_i$; since $g_i^{m_i} = e$, reducing the exponent of $g_i$ modulo $m_i$ does not change $g_i^{k_i + l_i}$. So $f$ of the product is $g_1^{k_1 + l_1} \cdots g_n^{k_n + l_n}$, and because $G$ is abelian the factors can be regrouped as $(g_1^{k_1} \cdots g_n^{k_n})(g_1^{l_1} \cdots g_n^{l_n})$.

*$f$ is surjective.* $f(c_i) = g_i$.

By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $G$ is isomorphic to $P / \ker f$, so $|G| \cdot |\ker f| = |P| = m_1 \cdots m_n$ by Lagrange's theorem. So $p$ divides $m_1 \cdots m_n$, and since $p$ is prime it divides some $m_i$. Then $g_i^{m_i/p}$ has order $p$ by [[grp.foundations.order-of-power]]. $\blacksquare$

*Uses.* [[grp.products.direct-product]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]], [[grp.foundations.order-of-power]].
*Packaging.* Direct: one homomorphism and a divisibility.

**Comparing the two proofs.** They have different ideas. Proof A shrinks the group by an induction and needs quotients; Proof B uses one map, no induction, and shows more: $|G|$ divides the product of the orders of the elements of $G$, so every prime dividing $|G|$ divides the order of some element. Proof A uses commutativity at two points: to know that $\langle a \rangle$ is normal, and to know that $G/\langle a \rangle$ is abelian, so that it lies in the class of groups the induction runs over. Proof B uses it at one point: to know that $f$ is a homomorphism. Neither survives in a non-abelian group as it stands. Proof A can be repaired there by choosing $a$ in the centre, so that $\langle a \rangle$ is normal, and by running the induction over all finite groups, since $G/\langle a \rangle$ need no longer be abelian; this needs the class equation to handle the case where $p$ does not divide $|Z(G)|$. Proof B cannot be repaired in this way: $f$ maps $P$ onto $G$, and a homomorphic image of the abelian group $P$ is abelian, so when $G$ is non-abelian $f$ is never a homomorphism. The proof for all finite groups is by an action ([[grp.actions.cauchy]]). The map $f$ of Proof B, a product of cyclic groups mapping onto $G$, is the move [[tech.cover-by-a-product-of-cyclics]], and it is the starting point of the lesson on generators in this cluster.

<!-- unit: kind=proof id=grp.abelian.converse-of-lagrange.proof-quotient-and-pull-back of=grp.abelian.converse-of-lagrange check=attacked -->
**Proof A of the converse: divide out a subgroup of prime order and pull back.**

*Idea.* Cauchy's theorem supplies a subgroup $N$ of prime order $p$, normal because $G$ is abelian. In the smaller group $G/N$ ask for a subgroup of order $d/p$, by induction, and take everything in $G$ that lies over it: that has order $p \cdot d/p = d$.

We prove the statement for all finite abelian groups by strong induction on the order. Let $G$ be finite abelian, let $d$ be a positive divisor of $|G|$, and assume the statement for abelian groups of order less than $|G|$.

If $d = 1$, the subgroup $\lbrace e \rbrace$ has order $d$. Otherwise choose a prime $p$ dividing $d$. Then $p$ divides $|G|$, so by Cauchy's theorem ([[grp.abelian.cauchy-abelian]]) $G$ has a subgroup $N$ of order $p$. Since $G$ is abelian, $N$ is normal, and $G/N$ is an abelian group of order $|G|/p$ by Lagrange's theorem ([[grp.cosets.quotient-group]], [[grp.cosets.lagrange]]). Write $|G| = dt$; then $|G|/p = (d/p) t$, so $d/p$ is a positive integer dividing $|G/N|$. Since $|G/N| < |G|$, the induction hypothesis gives a subgroup $Q$ of $G/N$ of order $d/p$.

By the correspondence theorem ([[grp.homs.correspondence]]), $L = \lbrace g \in G : gN \in Q \rbrace$ is a subgroup of $G$ that contains $N$, and $L/N = Q$. The index $[L:N]$ is the number of cosets of $N$ in $L$, which is $|L/N| = |Q|$. By Lagrange's theorem applied to $N \le L$,

$$|L| = [L:N] \cdot |N| = \frac{d}{p} \cdot p = d . \qquad \blacksquare$$

*Uses.* [[grp.abelian.cauchy-abelian]], [[grp.cosets.quotient-group]], [[grp.homs.correspondence]], [[grp.cosets.lagrange]].
*Packaging.* Strong induction on $|G|$.

<!-- unit: kind=proof id=grp.abelian.converse-of-lagrange.proof-one-prime-at-a-time of=grp.abelian.converse-of-lagrange check=attacked -->
**Proof B of the converse: one prime at a time.**

*Idea.* Split $G$ into its parts for each prime. Inside an abelian group of prime power order, small subgroups are spanned by elements of order $p$, which behave like vectors over the field with $p$ elements, and large subgroups are pulled back along the map $x \mapsto x^p$. Then multiply one subgroup from each prime part.

*Step 1: reduce to prime powers.* For a prime $p$ let $G_p$ be the set of elements of $G$ whose order is a power of $p$. By the primary decomposition ([[grp.abelian.primary-decomposition]], proved in the lesson on primary decomposition without the present theorem), each $G_p$ is a subgroup and $G$ is the internal direct product of the $G_p$ for the primes $p$ dividing $|G|$: every element of $G$ is a product of elements $g_p \in G_p$, one for each such $p$, in exactly one way. Hence $|G| = \prod_p |G_p|$. Each $|G_p|$ is a power of $p$: if a prime $q \ne p$ divided $|G_p|$, Cauchy's theorem ([[grp.abelian.cauchy-abelian]]) applied to the abelian group $G_p$ would give an element of $G_p$ of order $q$, which is not a power of $p$. By unique factorisation, $|G_p| = p^{n_p}$ where $p^{n_p}$ is the highest power of $p$ dividing $|G|$.

*Step 2: one prime.* Claim: an abelian group $P$ of order $p^n$ has a subgroup of order $p^k$ for every $0 \le k \le n$. We prove this by strong induction on $n$. For $n = 0$ take $\lbrace e \rbrace$. Let $n \ge 1$, and let

$$P[p] = \lbrace x \in P : x^p = e \rbrace , \qquad P^p = \lbrace x^p : x \in P \rbrace .$$

The map $\varphi(x) = x^p$ is a homomorphism from $P$ to itself, because $(xy)^p = x^p y^p$ in an abelian group. Its kernel is $P[p]$ and its image is $P^p$, so both are subgroups. $P[p] \ne \lbrace e \rbrace$: take $x \ne e$; its order divides $p^n$ (Lagrange), so it is $p^m$ with $m \ge 1$, and $x^{p^{m-1}}$ has order $p$ by [[grp.foundations.order-of-power]]. Since $P[p]$ is a subgroup of $P$, its order divides $p^n$ by Lagrange's theorem, so it is a power of $p$; write $|P[p]| = p^s$, with $s \ge 1$. By the first isomorphism theorem, $|P^p| = |P| / |P[p]| = p^{n-s}$.

*Large orders, $s \le k \le n$.* Since $n - s < n$, the induction hypothesis gives, for each $0 \le j \le n - s$, a subgroup $Q_j$ of $P^p$ of order $p^j$. Its preimage $L_j = \lbrace x \in P : x^p \in Q_j \rbrace$ is a subgroup of $P$ containing $P[p]$, and $\varphi$ maps $L_j$ onto $Q_j$ (every element of $Q_j$ lies in the image $P^p$) with kernel $P[p]$. By the first isomorphism theorem $|L_j| = |Q_j| \cdot |P[p]| = p^{j+s}$. As $j$ runs from $0$ to $n - s$ this gives every order $p^s, \dots, p^n$.

*Small orders, $0 \le k \le s$.* Every element of $P[p]$ other than $e$ has order $p$. Build subgroups $S_0 \le S_1 \le \cdots \le S_k$ of $P[p]$ with $|S_i| = p^i$. Put $S_0 = \lbrace e \rbrace$. Given $S_{i-1}$ of order $p^{i-1} < p^s$ (as $i \le k \le s$), choose $x_i \in P[p]$ outside $S_{i-1}$ and let

$$S_i = S_{i-1} \cup x_i S_{i-1} \cup x_i^2 S_{i-1} \cup \cdots \cup x_i^{p-1} S_{i-1} .$$

$S_i$ is a subgroup: $(x_i^t u)(x_i^{t'} u') = x_i^{t+t'} u u'$ because $P$ is abelian, and $x_i^{t+t'}$ is one of $e, x_i, \dots, x_i^{p-1}$ because $x_i^p = e$; the inverse of $x_i^t u$ is $x_i^{p-t} u^{-1}$. The $p$ cosets $x_i^t S_{i-1}$ ($0 \le t < p$) are distinct: if $x_i^t S_{i-1} = x_i^{t'} S_{i-1}$ with $0 \le t < t' < p$, then $x_i^{t'-t} \in S_{i-1}$; as $0 < t' - t < p$ there are integers $\alpha, \beta$ with $\alpha(t'-t) + \beta p = 1$, so $x_i = (x_i^{t'-t})^\alpha (x_i^p)^\beta \in S_{i-1}$, contrary to the choice of $x_i$. Cosets of $S_{i-1}$ have $|S_{i-1}|$ elements each, so $|S_i| = p \cdot p^{i-1} = p^i$. In the language of linear algebra, $P[p]$ is a vector space over the field with $p$ elements, of dimension $s$, and $S_k$ is the span of $k$ linearly independent vectors ([[grp.pgroups.elementary-abelian]]).

The two ranges together cover every $0 \le k \le n$, which proves the claim.

*Step 3: assemble.* Let $d$ divide $|G|$ and write $d = \prod_p p^{a_p}$ with $0 \le a_p \le n_p$. By Step 2 choose $A_p \le G_p$ of order $p^{a_p}$, and let $A$ be the set of products $\prod_p x_p$ with $x_p \in A_p$. Since $G$ is abelian, a product of two such products, and the inverse of one, is again such a product, so $A$ is a subgroup. By the uniqueness in Step 1, distinct choices of the $x_p$ give distinct products, so $|A| = \prod_p |A_p| = d$. $\blacksquare$

*Uses.* [[grp.abelian.primary-decomposition]], [[grp.abelian.cauchy-abelian]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]], [[grp.foundations.order-of-power]].
*Packaging.* A reduction to groups of prime power order, a strong induction on $n$ for those, and an assembly.

**Comparing the two proofs.** The ideas differ. Proof A builds a subgroup of order $d$ from the bottom up, one prime factor of $d$ at a time, each new factor sitting on a normal subgroup already found; unwound, it produces a chain $\lbrace e \rbrace = L_0 < L_1 < \cdots < L_r$ in which each $L_i$ has prime index in $L_{i+1}$ ([[grp.abelian.eg-chain-in-c4xc6]]). Proof B builds it side by side, one prime of $|G|$ at a time, and multiplies pieces from different primes that do not interact.

- *What each uses.* Proof A uses Cauchy's theorem, quotients and the correspondence theorem, and commutativity to make $N$ normal and to keep $G/N$ abelian, so that the induction hypothesis, which is about abelian groups, applies to it. Proof B uses the primary decomposition, which is proved later in the cluster, and the $p$-th power map; it forms no quotient group of its own (the first isomorphism theorem is used only to count).
- *What each shows that the other hides.* Proof A shows that the argument needs only a normal subgroup of prime order in each group met along the way. For groups of order $p^n$ a central subgroup of order $p$ will do, which is how [[grp.pgroups.subgroups-of-every-order]] is proved. Proof B shows that subgroups of order $d$ can be built from subgroups of the prime parts, and that the small subgroups of a $p$-part can be taken inside $P[p]$. That every subgroup of order $d$ arises in this way is Step 1 of the solution of Exercise 14(c), and it is how the subgroups of a given order are counted there.
- *Which generalises.* Proof A, to any finite group in which, at every stage of the induction, the group met has a normal subgroup of order $p$ for some prime $p$ dividing the order still wanted; groups of prime power order are the main example. Proof B, in part, to finite nilpotent groups, which are the direct products of their Sylow subgroups ([[grp.nilpotent.finite-characterisation]]): that characterisation takes the place of Step 1, and Step 3 carries over, since elements of different direct factors commute. Step 2 does not carry over as it stands. It uses commutativity to make $x \mapsto x^p$ a homomorphism (and so to make $P[p]$, $P^p$ and the preimages $L_j$ subgroups), and again to show that each $S_i$ is closed under multiplication. In a non-abelian group of prime power order the $p$-th power map need not be a homomorphism: in $Q_8$, $(ij)^2 = k^2 = -1$ while $i^2 j^2 = (-1)(-1) = 1$. It can be one by accident: the upper unitriangular $3 \times 3$ matrices over the field with three elements form a non-abelian group of order $27$ in which every element satisfies $x^3 = e$, so there $x \mapsto x^3$ is the trivial homomorphism. Either way Step 2 is replaced by [[grp.pgroups.subgroups-of-every-order]], which makes each Sylow subgroup CLT, and Step 3 then multiplies one subgroup from each Sylow subgroup. (For the generalisation of Proof A, the induction must likewise run over all groups of the class, not over abelian ones.)

A third proof uses the structure theorem ([[grp.abelian.finite-structure]]): write $G$ as $C_{n_1} \times \cdots \times C_{n_k}$, split $d$ as $d_1 \cdots d_k$ with each $d_i$ dividing $n_i$, and take the product of the subgroups of order $d_i$ of the factors. It is given in the lesson on invariant factors. A fourth, which forms no quotient group once Cauchy's theorem is known, is Exercise 12.

<!-- unit: kind=proof id=grp.abelian.intermediate-subgroups.proof-converse-in-the-quotient of=grp.abelian.intermediate-subgroups check=attacked -->
**Proof of the theorem on subgroups between $H$ and $K$.**

*Idea.* The subgroups between $H$ and $K$ are the subgroups of the abelian group $K/H$, whose order is $[K:H]$.

$K$ is abelian, being a subgroup of $G$, so $H$ is normal in $K$ and $K/H$ is an abelian group of order $|K|/|H| = [K:H]$ (Lagrange's theorem). Let $d$ divide $[K:H]$. By the converse of Lagrange's theorem ([[grp.abelian.converse-of-lagrange]]) applied to $K/H$, there is a subgroup $Q$ of $K/H$ of order $d$. By the correspondence theorem ([[grp.homs.correspondence]]) applied to $H \trianglelefteq K$, the set $L = \lbrace k \in K : kH \in Q \rbrace$ is a subgroup with $H \le L \le K$ and $L/H = Q$, so $[L:H] = |L/H| = d$. $\blacksquare$

*Uses.* [[grp.abelian.converse-of-lagrange]], [[grp.homs.correspondence]], [[grp.cosets.quotient-group]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

Only one proof is given. The theorem and the converse of Lagrange's theorem are equivalent (each is a case of, or follows at once from, the other), so each proof of the converse gives a proof of this theorem by the same pull-back through $K/H$.

## Examples and false neighbours

<!-- unit: kind=example id=grp.abelian.eg-chain-in-c4xc6 check=attacked,script -->
**Example (the two proofs run by hand in $C_4 \times C_6$).** Let $G = \langle a \rangle \times \langle b \rangle$ with $|a| = 4$ and $|b| = 6$, an abelian group of order $24$.

*Proof A, for $d = 8$.* Take $p = 2$ at each stage. Cauchy's theorem offers a subgroup of order $2$; the elements of order $2$ are $a^2$, $b^3$ and $a^2 b^3$, and we choose $N_1 = \langle a^2 \rangle$. Now a subgroup of order $4$ is wanted in $G/N_1$, of order $12$. Running the proof there, $b^3 N_1$ has order $2$ in $G/N_1$ (since $b^3 \notin N_1$ and $b^6 = e$); the subgroup it generates lies over $N_2 = \langle a^2, b^3 \rangle$, of order $4$. A subgroup of order $2$ is then wanted in $(G/N_1)/(N_2/N_1)$, which is isomorphic to $G/N_2$ ([[grp.homs.third-isomorphism]]), of order $6$; $aN_2$ has order $2$ there (since $a \notin N_2$ and $a^2 \in N_2$), and it lies over $N_3 = \langle a, b^3 \rangle$, of order $8$. So the proof, unwound, builds the chain

$$\lbrace e \rbrace < \langle a^2 \rangle < \langle a^2, b^3 \rangle < \langle a, b^3 \rangle ,$$

each step of index $2$. Other choices at each stage give other chains: for instance $N_1 = \langle b^3 \rangle$ or $N_1 = \langle a^2 b^3 \rangle$. But every chain ends at the same subgroup of order $8$. A subgroup of order $8$ contains only elements whose order divides $8$, that is, elements of $2$-power order, and these form the subgroup $\langle a, b^3 \rangle$ of order $8$ (next paragraph); so $\langle a, b^3 \rangle$ is the only subgroup of order $8$.

*Proof B, for $d = 12$.* The elements of $2$-power order form $G_2 = \langle a, b^3 \rangle$, of order $8$, and those of $3$-power order form $G_3 = \langle b^2 \rangle$, of order $3$. We need $A_2 \le G_2$ of order $4$ and $A_3 = G_3$. In $G_2$, $G_2[2] = \lbrace e, a^2, b^3, a^2 b^3 \rbrace$ has order $4 = 2^s$ with $s = 2$, and the squares form $G_2^2 = \langle a^2 \rangle$, of order $8/4 = 2$, as Step 2 predicts. Order $4$ is in the range $k \le s$, so $A_2$ may be $G_2[2]$ itself. Then $A = A_2 A_3 = \langle a^2, b \rangle$, of order $12$.

<!-- unit: kind=example id=grp.abelian.eg-a4-not-clt check=attacked,script -->
**Example ($A_4$ is not CLT).** $A_4$ has order $12$ and no subgroup of order $6$.

Suppose $H \le A_4$ with $|H| = 6$. Then $H$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]) and $A_4 / H$ has order $2$. Hence $(gH)^2 = H$, that is $g^2 \in H$, for every $g \in A_4$. Every $3$-cycle $x$ is a square: $x^3 = e$, so $x = x^4 = (x^2)^2$, and $x^2 \in A_4$. So $H$ contains all eight $3$-cycles and $e$, which is nine elements, more than $6$. This contradiction proves the claim, which is [[grp.permutations.a4-no-subgroup-of-order-6]].

The orders of subgroups of $A_4$ are $1, 2, 3, 4, 12$ (the table in the opening pair). The centre of $A_4$ is $\lbrace e \rbrace$: the elements commuting with $(1\,2\,3)$ are its three powers, so no double transposition is central, and the elements commuting with $(1\,2)(3\,4)$ are the four elements of $V$, so no $3$-cycle is central. So $[A_4 : Z(A_4)] = 12$.

<!-- unit: kind=example id=grp.abelian.eg-s4-is-clt check=attacked,script -->
**Example ($S_4$ is CLT).** $S_4$ has order $24$, with divisors $1, 2, 3, 4, 6, 8, 12, 24$. Subgroups of these orders: $\lbrace e \rbrace$; $\langle (1\,2) \rangle$; $\langle (1\,2\,3) \rangle$; $\langle (1\,2\,3\,4) \rangle$; the six permutations fixing $4$; $\langle (1\,2\,3\,4), (1\,3) \rangle$, the eight symmetries of a square with corners $1, 2, 3, 4$ in order; $A_4$; and $S_4$. So $S_4$ is CLT although it contains $A_4$, which is not. Its centre is $\lbrace e \rbrace$ ([[grp.zoo.s4]]), of index $24$, so the cited condition on the index of the centre (the remark in [[grp.abelian.clt-groups]]) says nothing about $S_4$: it is CLT for other reasons.

<!-- unit: kind=false-statement id=grp.abelian.false-converse-of-lagrange-nonabelian check=attacked,script -->
**False: "every finite group has a subgroup of every order dividing its order"** (the hypothesis that $G$ is abelian, dropped).

*Why it is tempting.* Lagrange's theorem sounds as though it should run both ways, and it does in every group most people meet first: cyclic groups, abelian groups, groups of prime power order, $S_3$, the dihedral groups, $S_4$, and every group of order less than $12$ (Exercise 6).

*Witness.* $A_4$ and $d = 6$ ([[grp.abelian.eg-a4-not-clt]]). By Exercise 6 no group of smaller order is a witness.

*Where the argument fails.* In Proof A, at the first step. Cauchy's theorem still gives $A_4$ subgroups of orders $2$ and $3$, but for $d = 6$ the prime $p$ must be $2$ or $3$, and no subgroup of order $2$ or $3$ is normal in $A_4$: conjugating by $(1\,2\,4)$ carries $(1\,2)(3\,4)$ to $(1\,3)(2\,4)$, and conjugating by $(1\,2)(3\,4)$ carries $(1\,2\,3)$ to $(1\,4\,2)$, which is not a power of $(1\,2\,3)$; the other subgroups of orders $2$ and $3$ are conjugate to these. So $G/N$ is not a group and there is nothing to induct on. In Proof B, at Step 1: the elements of $A_4$ whose order is a power of $3$ are $e$ and the eight $3$-cycles, nine elements, which do not form a subgroup ($9$ does not divide $12$). The opening pair shows the failure directly: a subgroup of order $2$ and one of order $3$ do not multiply to a subgroup.

<!-- unit: kind=false-statement id=grp.abelian.false-subgroup-of-given-order-unique check=attacked,script -->
**False: "a finite abelian group has exactly one subgroup of each order dividing its order."**

*Why it is tempting.* It is true for cyclic groups ([[grp.foundations.subgroups-of-cyclic]]), and Proof A reads as though it produces *the* subgroup of order $d$.

*Witness.* $V_4 = C_2 \times C_2$ has three subgroups of order $2$, one for each element other than $e$. In $C_2 \times C_6$ there are three subgroups of order $2$ and three of order $6$ (the opening pair).

*Where the argument fails.* Proof A makes choices: Cauchy's theorem gives *an* element of order $p$, and the induction gives *a* subgroup of $G/N$. Different choices can give different subgroups. Having exactly one subgroup of every order dividing $|G|$ characterises the cyclic groups (Exercise 11); which single orders $d$ have a unique subgroup is worked out in Exercise 14.

<!-- unit: kind=false-statement id=grp.abelian.false-cyclic-subgroup-of-every-order check=attacked,script -->
**False: "if $q$ divides the order of a finite abelian group $G$, then $G$ has an element of order $q$"** (Cauchy's theorem with "prime" dropped; equivalently, a cyclic subgroup of every order dividing $|G|$).

*Why it is tempting.* Cauchy's theorem gives elements of every prime order, the converse of Lagrange's theorem gives subgroups of every order, and commuting elements of coprime orders multiply to an element whose order is the product ([[grp.foundations.commuting-coprime-orders]]).

*Witness.* $V_4$, of order $4$, has no element of order $4$: each of its three elements other than $e$ has order $2$. Taking $q = |G|$ shows that the statement would make every finite abelian group cyclic. So a CLT abelian group need not be cyclic: $V_4$ is CLT (orders $1, 2, 4$ all occur) and not cyclic.

*Where the argument fails.* In Proof A of Cauchy's theorem, Case 2 uses that $p$ is prime: with $n = |G|$ and $m = |a|$ there, from "$p$ divides $n$ and not $m$" it concludes "$p$ divides $n/m$". Run the same step with a target order $q = 4$ in place of the prime $p$, in $V_4 = \langle u \rangle \times \langle v \rangle$ with $a = u$: $q$ does not divide $|u| = 2$, and $q$ does not divide $|V_4 / \langle u \rangle| = 2$ either, so the induction has nowhere to go. In Proof A of the converse, the subgroup $L$ is pulled back from a cyclic subgroup $Q$ of $G/N$ with $N$ cyclic, and $L$ need not be cyclic: in $V_4$ with $N = \langle u \rangle$ and $Q = G/N$, the subgroup $L$ is $V_4$ itself.

<!-- unit: kind=false-statement id=grp.abelian.false-clt-passes-to-subgroups-and-quotients check=attacked,script -->
**False: "subgroups and quotients of CLT groups are CLT."**

*Why it is tempting.* For abelian groups both hold, since subgroups and quotients of a finite abelian group are finite abelian, hence CLT. And CLT sounds like a property of sizes, which ought to be inherited.

*Witness.* Subgroups: $S_4$ is CLT ([[grp.abelian.eg-s4-is-clt]]) and its subgroup $A_4$ is not. Quotients: let $G = A_4 \times C_2$, of order $24$, with $C_2 = \langle c \rangle$. It has subgroups of every order dividing $24$: $\lbrace e \rbrace$; $\lbrace e \rbrace \times C_2$; $\langle (1\,2\,3) \rangle \times \lbrace e \rbrace$; $V \times \lbrace e \rbrace$; the cyclic subgroup generated by $((1\,2\,3), c)$, of order $6$; $V \times C_2$, of order $8$; $A_4 \times \lbrace e \rbrace$; and $G$. Its quotient by $\lbrace e \rbrace \times C_2$ is isomorphic to $A_4$, through the projection $(x, z) \mapsto x$, and is not CLT.

*Where the argument fails.* Being CLT is a statement about the subgroups of the group itself, and nothing carries it to a subgroup or a quotient. Under the projection to $A_4$, the subgroup of order $6$ above maps onto $\langle (1\,2\,3) \rangle$, of order $3$: the factor $c$ that made the order $6$ is exactly what the quotient kills. A direct product of two CLT groups, by contrast, is CLT (Exercise 4).

<!-- unit: kind=false-statement id=grp.abelian.false-converse-infinite check=attacked -->
**False: "an infinite abelian group has a subgroup of every finite order, or at least a subgroup of every finite index"** (the hypothesis that $G$ is finite, dropped). In this unit $\mathbb{Z}$ and $\mathbb{Q}$ are written additively, with identity $0$.

*Why it is tempting.* In $\mathbb{Z}$ the subgroups $n\mathbb{Z}$ have every finite index $n$, so one of the two readings looks safe.

*Witness.* $\mathbb{Q}$ fails both parts at once. It has no subgroup of order $2$: a non-zero rational number has infinite order, so any subgroup containing one is infinite, and the only finite subgroup is $\lbrace 0 \rbrace$. It has no subgroup of finite index other than $\mathbb{Q}$: if $H \le \mathbb{Q}$ has index $n$, then $\mathbb{Q}/H$ has order $n$, so $n(x + H) = H$, that is $nx \in H$, for every $x \in \mathbb{Q}$ (Lagrange's theorem in $\mathbb{Q}/H$); every $y \in \mathbb{Q}$ is $n \cdot (y/n)$, so $H = \mathbb{Q}$ and $n = 1$. $\mathbb{Z}$ is a witness to the first part alone: for the same reason it has no subgroup of order $2$, though it has a subgroup $n\mathbb{Z}$ of every finite index $n$.

*Where the argument fails.* Both proofs induct on the order of the group, and Cauchy's theorem needs "$p$ divides $|G|$"; for an infinite group neither makes sense. An infinite abelian group may have few finite subgroups ($\mathbb{Z}$) or few subgroups of finite index ($\mathbb{Q}$); the groups with no proper subgroup of finite index are studied in the lesson on divisible groups ([[grp.abelian.divisible-group]]).

## Exercises

<!-- unit: kind=exercise id=x.grp.abelian.converse-of-lagrange.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $G = \langle a \rangle \times \langle b \rangle$ with $|a| = 2$ and $|b| = 4$. List every subgroup of $G$ of order $2$ and every subgroup of order $4$, and say which of the subgroups of order $4$ are cyclic.

<details>
<summary>Solution</summary>

**Answer.** Order $2$: $\langle a \rangle$, $\langle b^2 \rangle$, $\langle ab^2 \rangle$. Order $4$: $\langle b \rangle = \lbrace e, b, b^2, b^3 \rbrace$ and $\langle ab \rangle = \lbrace e, ab, b^2, ab^3 \rbrace$, both cyclic, and $\lbrace e, a, b^2, ab^2 \rbrace$, not cyclic.

The elements are $a^i b^j$ with $0 \le i < 2$, $0 \le j < 4$, and $(a^i b^j)^2 = b^{2j}$, which is $e$ exactly when $j$ is $0$ or $2$. So the elements of order $2$ are $a$, $b^2$, $ab^2$, and each generates one subgroup of order $2$. The other four elements, those with $j$ odd, have order $4$: $b, b^3, ab, ab^3$.

A cyclic subgroup of order $4$ contains exactly two elements of order $4$ (a generator and its inverse), and $\langle b \rangle$ contains $b, b^3$ while $\langle ab \rangle$ contains $ab, (ab)^3 = ab^3$. These use up all four elements of order $4$, so there are exactly two cyclic subgroups of order $4$. A subgroup of order $4$ that is not cyclic has every element other than $e$ of order $2$, so it is contained in, hence equal to, the set $\lbrace e, a, b^2, ab^2 \rbrace$; this set is a subgroup, since $a \cdot b^2 = ab^2$ and each element is its own inverse.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** Exercise 15 makes the same count in $C_3 \times C_9$; [[grp.foundations.cyclic-by-counting]] turns the count into a test for being cyclic.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.converse-of-lagrange.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** How many subgroups of order $2$, and how many of order $4$, does $C_2 \times C_2 \times C_2$ have?

<details>
<summary>Solution</summary>

**Answer.** Seven of each.

Every element $x$ of $G = C_2 \times C_2 \times C_2$ satisfies $x^2 = e$, so each of the $7$ elements other than $e$ has order $2$ and generates its own subgroup of order $2$, and a subgroup of order $2$ has only one element other than $e$. So there are $7$ subgroups of order $2$.

A subgroup of order $4$ has no element of order $4$, so it is $\lbrace e, x, y, xy \rbrace$ for two distinct elements $x, y$ other than $e$; conversely each such set is a subgroup, because $x^2 = y^2 = e$ and $xy = yx$. Count the ordered pairs $(x, y)$ of distinct elements other than $e$ in two ways. Directly, there are $7 \times 6 = 42$. Sorted by the subgroup $\lbrace e, x, y, xy \rbrace$ they generate, each subgroup of order $4$ arises from $3 \times 2 = 6$ pairs (any two distinct elements of its three non-identity elements). So there are $42 / 6 = 7$ subgroups of order $4$.

Seen as a vector space of dimension $3$ over the field with two elements, the subgroups of order $2$ are the lines and those of order $4$ are the planes, and both number $7$.

**Techniques.** [[tech.count-two-ways]].

**Where else.** The number of subgroups of each order in an elementary abelian group is the number of subspaces of each dimension, [[grp.pgroups.elementary-abelian]]; the same count of pairs, sorted by what they generate, appears in [[grp.cosets.product-formula]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.converse-of-lagrange.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** True or false? Give a proof or a witness for each.

(a) Every abelian group of order $30$ has a subgroup of order $15$.
(b) Every abelian group of order $30$ has an element of order $15$.
(c) Every abelian group of order $16$ has an element of order $8$.
(d) Every abelian group of order $16$ has a subgroup of order $8$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False. (d) True.

(a) and (d): $15$ divides $30$ and $8$ divides $16$, so these follow from [[grp.abelian.converse-of-lagrange]].

(b) By [[grp.abelian.cauchy-abelian]] there are elements $x$ of order $3$ and $y$ of order $5$. They commute. If $(xy)^k = e$ then $x^k = y^{-k}$ lies in $\langle x \rangle \cap \langle y \rangle$, whose order divides both $3$ and $5$, so $x^k = y^k = e$, and $3$ and $5$ both divide $k$. Conversely $(xy)^{15} = x^{15} y^{15} = e$. So $xy$ has order $15$.

(c) In $C_2 \times C_2 \times C_2 \times C_2$ every element satisfies $x^2 = e$, so no element has order $8$. ($C_4 \times C_4$ is another witness: every element satisfies $x^4 = e$.)

**Techniques.** [[tech.compute-order-as-lcm]] in (b).

**Where else.** [[grp.foundations.commuting-coprime-orders]] is the general form of (b); [[grp.abelian.exponent]] finds an element whose order is the least common multiple of all element orders, which in (c) is $2$ or $4$, short of $8$.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.converse-of-lagrange.04 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 4.** True or false? Give a proof or a witness for each.

(a) If $A$ and $B$ are CLT groups, then $A \times B$ is a CLT group.
(b) A finite group all of whose proper subgroups are CLT groups is itself a CLT group.
(c) For every odd prime $p$, every group of order $2p$ is a CLT group.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) Let $d$ divide $|A| \cdot |B|$. Put $d_1 = \gcd(d, |A|)$ and $d_2 = d / d_1$, and write $|A| = d_1 a'$. Then $d_2$ and $a'$ are coprime: a prime $q$ dividing both would make $q d_1$ divide both $d$ and $|A|$, against the choice of $d_1$. From $d_1 d_2 \mid d_1 a' |B|$ we get $d_2 \mid a' |B|$, so $d_2 \mid |B|$. Since $A$ and $B$ are CLT, choose $U \le A$ of order $d_1$ and $W \le B$ of order $d_2$. Then $U \times W$ is a subgroup of $A \times B$ of order $d_1 d_2 = d$.

(b) $A_4$. Its proper subgroups have orders $1, 2, 3, 4$ (the opening pair); each is cyclic or is $V$, so each is abelian and therefore CLT by [[grp.abelian.converse-of-lagrange]]. But $A_4$ is not CLT ([[grp.abelian.eg-a4-not-clt]]).

(c) Let $|G| = 2p$. The divisors of $2p$ are $1$, $2$, $p$, $2p$; with $\lbrace e \rbrace$ and $G$ it suffices to find elements of order $2$ and of order $p$, which generate subgroups of those orders. $G$ need not be abelian, so Cauchy's theorem of this lesson does not apply directly.

*An element of order $2$.* Pair each $x \in G$ with $x^{-1}$. The elements with $x \ne x^{-1}$ fall into pairs $\lbrace x, x^{-1} \rbrace$, so their number is even. Since $|G|$ is even, the number of solutions of $x = x^{-1}$, that is of $x^2 = e$, is even too. One solution is $e$, so there is another, and it has order $2$.

*An element of order $p$.* Suppose there is none. By Lagrange's theorem every element has order $1$, $2$, $p$ or $2p$. No element has order $2p$, since the square of such an element would have order $p$ ([[grp.foundations.order-of-power]]). So every element satisfies $x^2 = e$. Then $G$ is abelian: for $x, y \in G$, $xy = (xy)^{-1} = y^{-1} x^{-1} = yx$. But then $p$ divides the order of the abelian group $G$, and [[grp.abelian.cauchy-abelian]] gives an element of order $p$, a contradiction.

Cauchy's theorem for all finite groups ([[grp.actions.cauchy]]) gives both elements at once, but it is proved with group actions, which this cluster does not assume.

**Techniques.** [[tech.search-the-small-groups-first]] in (b); [[tech.pair-off-with-an-involution]] in (c), for the element of order $2$.

**Where else.** The pairing in (c) is also the start of the proof by an action of [[grp.actions.cauchy]]. Part (b) shows that CLT is not decided by proper subgroups; [[grp.abelian.false-clt-passes-to-subgroups-and-quotients]] shows it is not inherited by them either. The gcd splitting in (a) is the arithmetic behind [[grp.products.crt]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.converse-of-lagrange.05 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 5.** Find a finite abelian group $G$ that is not cyclic, and a divisor $d$ of $|G|$ with $1 < d < |G|$, such that $G$ has exactly one subgroup of order $d$. What is the smallest $|G|$ for which this happens?

<details>
<summary>Solution</summary>

**Answer.** $G = C_2 \times C_6$ with $d = 3$ (or $d = 4$). The smallest possible $|G|$ is $12$.

*The example.* Write $G = \langle a \rangle \times \langle b \rangle$ with $|a| = 2$, $|b| = 6$. Since $(a^i b^j)^3 = a^i b^{3j}$, the elements of order $3$ are those with $i = 0$ and $j \in \lbrace 2, 4 \rbrace$, namely $b^2$ and $b^4$. A subgroup of order $3$ is generated by an element of order $3$, and both lie in $\langle b^2 \rangle$; so $\langle b^2 \rangle$ is the only subgroup of order $3$. For $d = 4$: no element has order $4$ (every order divides $6$), so a subgroup of order $4$ consists of $e$ and three elements of order $2$, and $G$ has exactly three elements of order $2$, namely $a, b^3, ab^3$. So there is exactly one subgroup of order $4$.

*Nothing smaller.* A finite abelian group is a direct product of cyclic groups of prime power order ([[grp.abelian.finite-structure]]), and a product of cyclic groups of coprime orders is cyclic. So a non-cyclic abelian group of order less than $12$ has order $4$, $8$ or $9$, and is one of $C_2 \times C_2$, $C_2 \times C_4$, $C_2 \times C_2 \times C_2$, $C_3 \times C_3$. In each, every $d$ with $1 < d < |G|$ has more than one subgroup: $C_2 \times C_2$ has three of order $2$; $C_2 \times C_4$ has three of order $2$ and three of order $4$ (Exercise 1); $C_2 \times C_2 \times C_2$ has seven of each order (Exercise 2); $C_3 \times C_3$ has eight elements of order $3$, two in each subgroup of order $3$, so four such subgroups.

**Techniques.** [[tech.count-elements-by-order]], [[tech.search-the-small-groups-first]].

**Where else.** Exercise 14 says exactly when a subgroup of a given order is unique; [[grp.foundations.subgroups-of-cyclic]] is the case of cyclic groups.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.converse-of-lagrange.06 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 6.** Find a finite group of the smallest possible order that is not a CLT group, and prove that every group of smaller order is a CLT group.

<details>
<summary>Solution</summary>

**Answer.** $A_4$, of order $12$.

$A_4$ is not CLT by [[grp.abelian.eg-a4-not-clt]]. Let $|G| = n < 12$. Each of $1, 2, 3, 4, 5, 7, 8, 9, 11$ is $1$ or a prime power, and the remaining values $6$ and $10$ are $2p$ with $p$ an odd prime.

- If $n = p^k$, every group of order $p^k$ has a subgroup of order $p^j$ for each $j \le k$ ([[grp.pgroups.subgroups-of-every-order]]), and these are all the divisors.
- If $n = 2p$, the divisors are $1, 2, p, 2p$, and Exercise 4(c) gives subgroups of orders $2$ and $p$ without assuming that the group is abelian.

So every group of order less than $12$ is CLT. Among the five groups of order $12$ ([[grp.classification.order-12]]), $A_4$ is the only one that is not: $C_{12}$ and $C_2 \times C_6$ are abelian, and the dihedral group $D_6$ and the dicyclic group of order $12$ each contain a cyclic subgroup of order $6$, together with subgroups of orders $2$, $3$ and $4$.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The same search, one order at a time, finds the smallest witnesses in [[grp.zoo.counterexamples]]; a group of order $24$ that is not CLT is the subject of Exercise 13 ([[x.grp.abelian.converse-of-lagrange.13]]).

</details>

<!-- unit: kind=exercise id=x.grp.abelian.converse-of-lagrange.07 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 7.** The following argument claims to prove Cauchy's theorem for abelian groups. Exactly one step is wrong. Which, and why?

> Let $G$ be a finite abelian group and $p$ a prime dividing $|G|$, and suppose the statement holds for abelian groups of smaller order.
> (1) Choose $a \in G$ with $a \ne e$, and put $m = |a|$ and $N = \langle a \rangle$.
> (2) If $p$ divides $m$, then $a^{m/p}$ has order $p$, and we are done.
> (3) Otherwise $N$ is normal in $G$, and $G/N$ is an abelian group of order $|G|/m$, which is divisible by $p$ and smaller than $|G|$.
> (4) By the induction hypothesis, $G/N$ has an element $bN$ of order $p$.
> (5) Since $(bN)^p = N$, we have $b^p = e$; and $b \ne e$ because $bN \ne N$. So $b$ has order $p$.

<details>
<summary>Solution</summary>

**Answer.** Step (5).

$(bN)^p = N$ says $b^p N = N$, that is $b^p \in N$, not $b^p = e$. Witness: $G = C_6 = \langle g \rangle$, $p = 2$, $a = g^2$. Then $m = 3$, which $2$ does not divide, and $N = \lbrace e, g^2, g^4 \rbrace$. The coset $gN$ has order $2$ in $G/N$ (since $g \notin N$ and $g^2 \in N$), but $b = g$ has order $6$, not $2$.

Every other step is sound: (2) by [[grp.foundations.order-of-power]], (3) by Lagrange's theorem and because $p$ is prime, (4) by the induction hypothesis. The repair is to show only that $p$ divides $|b|$ and then take $b^{|b|/p}$; in the witness that is $g^3$. This is Proof A, [[grp.abelian.cauchy-abelian.proof-induct-through-a-quotient]].

**Techniques.** None from the registry. Each step is tested against what it claims to follow from.

**Where else.** Lifting an element from a quotient preserves its order only up to a multiple; the same care is needed in [[grp.abelian.converse-of-lagrange.proof-quotient-and-pull-back]], which lifts a whole subgroup instead, and in [[grp.pgroups.subgroups-of-every-order]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.converse-of-lagrange.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** The lines below, put in the right order, prove that a finite abelian group $G$ has a subgroup of order $d$ for every positive divisor $d$ of $|G|$, assuming this for abelian groups of order less than $|G|$. Two lines do not belong. Give the order and name the two lines.

- **A.** The set $L$ of $g \in G$ with $gN \in Q$ is a subgroup of $G$ containing $N$, and $L/N = Q$.
- **B.** Since $N$ is the only subgroup of $G$ of order $p$, the subgroup $L$ does not depend on the choices made.
- **C.** If $d = 1$, the subgroup $\lbrace e \rbrace$ will do; otherwise choose a prime $p$ dividing $d$.
- **D.** So $|L| = |N| \cdot |L/N| = p \cdot (d/p) = d$.
- **E.** The integer $d/p$ divides $|G|/p$, and $|G|/p < |G|$, so $G/N$ has a subgroup $Q$ of order $d/p$.
- **F.** Since $p$ divides $d$ and $d$ divides $|G|$, the group $G$ has a subgroup $N$ of order $p$.
- **G.** Every element of $G/N$ has order dividing $d/p$.
- **H.** Since $G$ is abelian, $N$ is normal in $G$, and $G/N$ is an abelian group of order $|G|/p$.

<details>
<summary>Solution</summary>

**Answer.** C, F, H, E, A, D. Lines B and G do not belong.

Each line uses something introduced by the one before: F needs the prime $p$ of C; H needs the subgroup $N$ of F; E needs the group $G/N$ and its order from H, and applies the induction hypothesis to it; A needs $Q$ from E; D needs $L$ from A. So the order is forced. F is Cauchy's theorem, H uses that subgroups of abelian groups are normal, A is the correspondence theorem ([[grp.homs.correspondence]]), and D is Lagrange's theorem for $N \le L$.

Line B is false: $V_4$ has three subgroups of order $2$ ([[grp.abelian.false-subgroup-of-given-order-unique]]), and the proof needs no uniqueness. Line G is false in general (in $C_4$ with $N$ of order $2$ and $d = 2$, the group $G/N$ has order $2$ while $d/p = 1$) and is not needed.

**Techniques.** [[tech.induct-on-the-order]], [[tech.work-in-a-quotient]], [[tech.lift-from-a-quotient]].

**Where else.** The same lines, with "central" in place of "abelian" in H, prove [[grp.pgroups.subgroups-of-every-order]]; the lift in A and D is also the proof of [[grp.abelian.intermediate-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.converse-of-lagrange.09 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 9.** Supply the missing step in this part of a proof of Cauchy's theorem for abelian groups.

> Here $N \le G$ and $p$ is a prime. By the induction hypothesis $G/N$ has an element $bN$ of order $p$. Let $k = |b|$. $\underline{\qquad\qquad}$ So $p$ divides $k$, and $b^{k/p}$ has order $p$.

<details>
<summary>Solution</summary>

**Answer.** Since $b^k = e$, we have $(bN)^k = b^k N = eN = N$, so the order $p$ of $bN$ divides $k$.

The last step uses that $x^k = e$ exactly when $|x|$ divides $k$ ([[grp.foundations.order-of-element]]), applied to the element $x = bN$ of the group $G/N$, whose identity is $N$. The sentence after the gap then follows from [[grp.foundations.order-of-power]]: $b^{k/p}$ has order $k / \gcd(k, k/p) = p$.

**Techniques.** None from the registry. The step applies the criterion for $x^k = e$ in the quotient group.

**Where else.** The same step appears in [[grp.abelian.cauchy-abelian.proof-induct-through-a-quotient]], and the false version of it is the flaw of Exercise 7.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.converse-of-lagrange.10 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 10.** Let $G$ be a finite abelian group and let $H \le K \le G$.

(a) Suppose $[K:H] > 1$ and $[K:H]$ is not prime. Prove that there is a subgroup $L$ with $H < L < K$, both inclusions strict.
(b) Show that there is no such $L$ when $[K:H]$ is prime, and none when $[K:H] = 1$.
(c) Show that (a) fails without the hypothesis that $G$ is abelian: find a finite group $G$ and a subgroup $H$ with $[G:H] = 4$ such that no subgroup lies strictly between $H$ and $G$.

<details>
<summary>Solution</summary>

(a) Let $n = [K:H]$. Since $n > 1$, it has a prime divisor $p$, and since $n$ is not prime, $p < n$. By [[grp.abelian.intermediate-subgroups]] there is $L$ with $H \le L \le K$ and $[L:H] = p$. Then $L \ne H$, because $[L:H] = p > 1$. By [[grp.cosets.index-multiplicative]], $[K:H] = [K:L][L:H]$, so $[K:L] = n/p > 1$ and $L \ne K$.

The same can be done without quoting the theorem: $K/H$ is abelian of order $n$, Cauchy's theorem gives a subgroup of order $p$ in it, and its preimage in $K$ is $L$.

(b) If $H \le L \le K$ then $[K:H] = [K:L][L:H]$, so $[L:H]$ divides $[K:H]$. If $[K:H] = q$ is prime, then $[L:H]$ is $1$, giving $L = H$, or $q$, giving $[K:L] = 1$ and $L = K$. If $[K:H] = 1$ then $H = K$, and no $L$ satisfies $H < L < K$.

(c) $G = A_4$ and $H = \langle (1\,2\,3) \rangle$, so $[G:H] = 12/3 = 4$. A subgroup $L$ with $H < L < A_4$ has order divisible by $3$ (since $H \le L$) and dividing $12$, strictly between $3$ and $12$: so $|L| = 6$. There is no such subgroup ([[grp.abelian.eg-a4-not-clt]]).

**Techniques.** [[tech.lift-from-a-quotient]], in the second argument for (a).

**Where else.** In the language of maximal subgroups, (a) and (b) say that a subgroup of a finite abelian group is maximal exactly when its index is prime; for groups of prime power order the same holds by [[grp.pgroups.maximal-subgroups]], and (c) shows it fails in general.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.converse-of-lagrange.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $G$ be a finite group of order $n$, not assumed abelian. Prove that $G$ is cyclic if and only if, for every positive divisor $d$ of $n$, $G$ has at most one subgroup of order $d$.

<details>
<summary>Solution</summary>

*If $G$ is cyclic*, it has exactly one subgroup of each order dividing $n$ ([[grp.foundations.subgroups-of-cyclic]]).

*Conversely*, suppose $G$ has at most one subgroup of each order. For a divisor $d$ of $n$ let $\psi(d)$ be the number of elements of $G$ of order $d$, and let $\phi$ be Euler's function. If $\psi(d) > 0$, choose $x$ of order $d$. Then $\langle x \rangle$ is a subgroup of order $d$, hence the only one; every element $y$ of order $d$ generates a subgroup $\langle y \rangle$ of order $d$, so $\langle y \rangle = \langle x \rangle$ and $y \in \langle x \rangle$. In the cyclic group $\langle x \rangle$ of order $d$, the element $x^k$ has order $d / \gcd(d, k)$ ([[grp.foundations.order-of-power]]), so exactly $\phi(d)$ of its elements have order $d$. Hence $\psi(d)$ is $0$ or $\phi(d)$, and in either case $\psi(d) \le \phi(d)$.

Every element of $G$ has order dividing $n$ (Lagrange's theorem), so

$$n = \sum_{d \mid n} \psi(d) \le \sum_{d \mid n} \phi(d) = n ,$$

the last equality by [[grp.foundations.totient-sum]]. So equality holds term by term: $\psi(d) = \phi(d)$ for every $d \mid n$. In particular $\psi(n) = \phi(n) \ge 1$, so $G$ has an element of order $n$ and is cyclic. $\blacksquare$

For a finite abelian group, the converse of Lagrange's theorem turns "at most one" into "exactly one", so a finite abelian group is cyclic exactly when it has a unique subgroup of every order dividing its order.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** [[grp.foundations.cyclic-by-counting]] is the same count with solutions of $x^d = e$ in place of subgroups, and it gives [[grp.abelian.finite-subgroup-of-field-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.converse-of-lagrange.12 form=prove marking=judged level=3 check=attacked -->
**Exercise 12.** Let $G$ be a finite abelian group. This exercise proves the converse of Lagrange's theorem again, working downwards from $G$.

(a) Let $p$ be a prime dividing $|G|$, and let $G^p = \lbrace g^p : g \in G \rbrace$. Prove that $G^p$ is a subgroup of $G$ and that $G^p \ne G$.
(b) Prove that $G$ has a subgroup $M$ of index $p$ with $G^p \le M$.
(c) Deduce that $G$ has a subgroup of every order dividing $|G|$.

<details>
<summary>Solution</summary>

(a) The map $\varphi(g) = g^p$ is a homomorphism from $G$ to $G$, since $(gh)^p = g^p h^p$ in an abelian group, and $G^p$ is its image, so it is a subgroup. By Cauchy's theorem there is $x \ne e$ with $x^p = e$; then $\varphi(x) = e = \varphi(e)$, so $\varphi$ is not injective. A map from a finite set to itself that is not injective is not surjective, so $G^p \ne G$.

(b) Consider the subgroups $M$ of $G$ with $G^p \le M$ and $M \ne G$. They exist, since $G^p$ is one by (a), and there are finitely many, so choose one, $M$, of largest order. We show $[G:M] = p$. Take $x \in G$ outside $M$, and let

$$M' = M \cup xM \cup x^2 M \cup \cdots \cup x^{p-1} M .$$

*$M'$ is a subgroup.* For $u, u' \in M$ and $0 \le t, t' < p$, $(x^t u)(x^{t'} u') = x^{t+t'} u u'$. If $t + t' \ge p$, write $x^{t+t'} = x^{t+t'-p} x^p$, with $x^p \in G^p \le M$. So the product lies in $M'$. The inverse of $x^t u$ is $x^{-t} u^{-1}$, which is $u^{-1} \in M$ if $t = 0$ and $x^{p-t} (x^p)^{-1} u^{-1} \in x^{p-t} M$ if $t > 0$. And $e \in M \subseteq M'$.

*$M' = G$.* $M'$ contains $M$ and also $x \notin M$, so $|M'| > |M|$, and $M'$ contains $G^p$. By the choice of $M$, a subgroup containing $G^p$ and larger than $M$ cannot be different from $G$. So $M' = G$.

*The $p$ cosets $x^t M$ are distinct.* If $x^t M = x^{t'} M$ with $0 \le t < t' < p$, then $x^{t'-t} \in M$. Since $0 < t' - t < p$ and $p$ is prime, there are integers $\alpha, \beta$ with $\alpha (t' - t) + \beta p = 1$, and then $x = (x^{t'-t})^\alpha (x^p)^\beta \in M$, which is false.

So $G$ is the union of $p$ distinct cosets of $M$, each with $|M|$ elements, and $[G:M] = p$.

(c) Strong induction on $|G|$. Let $d$ divide $|G|$. If $d = |G|$, take $G$. Otherwise $|G|/d > 1$; choose a prime $p$ dividing $|G|/d$. By (a) and (b) there is a subgroup $M$ of index $p$, so $|M| = |G|/p$. Writing $|G| = dpt$ gives $|M| = dt$, so $d$ divides $|M|$. As $M$ is abelian and $|M| < |G|$, the induction hypothesis gives a subgroup of $M$ of order $d$, which is a subgroup of $G$ of order $d$. $\blacksquare$

The proof chooses the prime from $|G|/d$ and works downwards from $G$ through subgroups of prime index, where Proof A chooses it from $d$ and works upwards from a subgroup of prime order. Apart from Cauchy's theorem, used in (a), it forms no quotient group. Cauchy's theorem can also be had without one: in Proof B of it, replace the first isomorphism theorem by counting fibres. For the surjection $f \colon P \to G$ there, $f(x) = f(y)$ exactly when $x^{-1} y \in \ker f$, so each fibre is a coset of $\ker f$, with $|\ker f|$ elements ([[tech.fibres-are-cosets]]); the $|G|$ fibres partition $P$, so $|P| = |G| \cdot |\ker f|$.

**Techniques.** [[tech.study-the-nth-power-map]] in (a), [[tech.choose-an-extremal-object]] in (b), [[tech.induct-on-the-order]] in (c); [[tech.fibres-are-cosets]] in the closing remark.

**Where else.** Choosing a subgroup of largest order with a property, and showing that anything larger is everything, is the method of [[grp.abelian.exponent]] (with an element of largest order) and, for infinite groups, of the arguments that use [[grp.order.zorn]]; the descent through subgroups of prime index is the shape of [[grp.series.composition-series]] for finite abelian groups.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.converse-of-lagrange.13 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 13.** Let $G = \mathrm{SL}_2(\mathbb{F}_3)$, the group of $2 \times 2$ matrices of determinant $1$ with entries in the field with three elements. Take as known: $|G| = 24$; $-I$ is the only element of order $2$; $G$ has exactly $8$ elements of order $3$ and $6$ elements of order $4$; and $Z(G) = \lbrace I, -I \rbrace$.

(a) Prove that $G$ has no subgroup of order $12$.
(b) What does this say about the bound $12$ in the cited condition $[G : Z(G)] < 12$ of the remark in [[grp.abelian.clt-groups]]?

<details>
<summary>Solution</summary>

(a) Suppose $H \le G$ with $|H| = 12$. Then $H$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]) and $G/H$ has order $2$; hence $g^2 \in H$ for every $g \in G$.

- Every element $x$ of order $3$ is a square, since $x = x^4 = (x^2)^2$. So all $8$ elements of order $3$ lie in $H$.
- If $y$ has order $4$, then $y^2$ has order $2$ ([[grp.foundations.order-of-power]]), so $y^2 = -I$. So $-I \in H$.
- For each $x$ of order $3$, the product $(-I)x$ lies in $H$. Since $-I$ is central, of order $2$, and $\langle -I \rangle \cap \langle x \rangle = \lbrace I \rbrace$ (their orders are coprime), $(-I)x$ has order $6$. Distinct $x$ give distinct products.

So $H$ contains $I$, $-I$, eight elements of order $3$ and eight of order $6$: at least $18$ elements, more than $12$. This contradiction shows there is no such $H$.

(b) $[G : Z(G)] = 24/2 = 12$, and $G$ is not CLT. So $G$ is a second group, besides $A_4$, at which "$[G:Z(G)] < 12$" cannot be relaxed to "$[G:Z(G)] \le 12$". The two groups are not isomorphic: their orders differ.

**Techniques.** [[tech.compute-order-as-lcm]], for the order of $(-I)x$.

**Where else.** The argument "a subgroup of index $2$ contains every square, and the squares are too many" also proves [[grp.abelian.eg-a4-not-clt]]; the order of $\mathrm{SL}_2(\mathbb{F}_3)$ and its centre are computed in [[grp.linear.order-of-gl]] and [[grp.linear.centre-of-gl]], and the group is described in [[grp.zoo.sl2-f3]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.converse-of-lagrange.14 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 14.** Let $G$ be a finite abelian group and $d$ a positive divisor of $|G|$. When does $G$ have exactly one subgroup of order $d$?

(a) For each of $C_2 \times C_6$, $C_2 \times C_4$ and $C_2 \times C_4 \times C_3$, list the divisors $d$ of the order for which there is exactly one subgroup of order $d$.
(b) State a conjecture in terms of $d$, $|G|$ and the structure of $G$.
(c) Prove it.

<details>
<summary>Solution</summary>

**(a)** For $C_2 \times C_6$: $d = 1, 3, 4, 12$. For $C_2 \times C_4$: $d = 1, 8$. For $C_2 \times C_4 \times C_3$: $d = 1, 3, 8, 24$. (The first two come from the opening pair and Exercise 1, with the subgroups of order $8$ in $C_2 \times C_4$ being only the whole group; the third is computed the same way.)

**(b)** For a prime $p$ let $G_p$ be the subgroup of elements of $G$ whose order is a power of $p$ ([[grp.abelian.primary-decomposition]]). In each case, $d$ fails exactly when, for some prime $p$, the power of $p$ in $d$ is neither $p^0 = 1$ nor the full power of $p$ in $|G|$, and $G_p$ is not cyclic. Conjecture: *$G$ has exactly one subgroup of order $d$ if and only if, for every prime $p$ such that the power of $p$ in $d$ is neither $p^0 = 1$ nor the full power of $p$ in $|G|$, the group $G_p$ is cyclic.* In the third example, $G_2 = C_2 \times C_4$ is not cyclic and $G_3 = C_3$ is, so the unique orders are those whose $2$-part is $1$ or $8$.

**(c)** For each prime $p$ write $p^{n_p}$ and $p^{a_p}$ for the powers of $p$ in $|G|$ and in $d$.

*Step 1: subgroups of order $d$ correspond to choices, one per prime.* Let $A$ be a subgroup of order $d$. $A$ is finite abelian, and its elements of $p$-power order are $A \cap G_p$. By the primary decomposition ([[grp.abelian.primary-decomposition]]) applied to $A$, and Step 1 of Proof B, $A$ is the internal direct product of the subgroups $A \cap G_p$ and $|A \cap G_p| = p^{a_p}$. Conversely, given subgroups $A_p \le G_p$ of order $p^{a_p}$, Step 3 of Proof B gives the subgroup $A = \prod_p A_p$ of order $d$, and $A \cap G_p = A_p$, by the uniqueness of the decomposition of an element of $G$. These two passages are inverse to each other, so the number of subgroups of $G$ of order $d$ is the product over $p$ of the numbers $s_p$ of subgroups of $G_p$ of order $p^{a_p}$. It is $1$ exactly when every $s_p$ is $1$.

*Step 2: one prime.* Let $P$ be an abelian group of order $p^n$ and $0 \le k \le n$. If $k = 0$ or $k = n$ there is exactly one subgroup of order $p^k$, and if $P$ is cyclic there is exactly one for every $k$ ([[grp.foundations.subgroups-of-cyclic]]). It remains to show: if $0 < k < n$ and $P$ has exactly one subgroup $U$ of order $p^k$, then $P$ is cyclic.

- Every $x \in P$ with $|x| \le p^k$ lies in $U$: the index $[P : \langle x \rangle] = p^n / |x|$ is divisible by $p^k / |x|$, so by [[grp.abelian.intermediate-subgroups]] some subgroup of order $p^k$ contains $\langle x \rangle$, and it can only be $U$.
- Since $k < n$, there is $y \notin U$; by the previous point $|y| > p^k$. The cyclic group $\langle y \rangle$ has a subgroup of order $p^k$, which can only be $U$. So $U \le \langle y \rangle$.
- Since $k \ge 1$, every $x$ with $x^p = e$ has $|x| \le p \le p^k$ and lies in $U \le \langle y \rangle$. A cyclic group has at most $p$ solutions of $x^p = e$, so $|P[p]| \le p$, where $P[p] = \lbrace x \in P : x^p = e \rbrace$.

Finally, an abelian group $P$ of order $p^n$ with $|P[p]| \le p$ is cyclic. By induction on $n$: for $n \le 1$, $P$ is trivial or of prime order. For $n \ge 2$, the map $x \mapsto x^p$ is a homomorphism with kernel $P[p]$ (which has order exactly $p$, by Cauchy's theorem) and image $P^p$, so $|P^p| = p^{n-1}$ by the first isomorphism theorem. The elements of $P^p$ solving $x^p = e$ lie in $P[p]$, so by induction $P^p$ is cyclic, generated by some $z^p$ with $z \in P$. Then $|z^p| = p^{n-1} > 1$, so $p$ divides $|z|$, and $|z^p| = |z| / p$ by [[grp.foundations.order-of-power]]. So $|z| = p^n$ and $P = \langle z \rangle$.

*Step 3: combine.* By Step 2, $s_p = 1$ exactly when $a_p = 0$, or $a_p = n_p$, or $G_p$ is cyclic. By Step 1 the subgroup of order $d$ is unique exactly when this holds for every $p$, which is the conjecture. $\blacksquare$

A reader might also find the dual pattern, that the number of subgroups of order $d$ equals the number of subgroups of index $d$; that is true for finite abelian groups and is proved with characters in the lesson on characters of this cluster.

**Techniques.** [[tech.tabulate-and-guess]] in (a) and (b), [[tech.argue-one-prime-at-a-time]] in (c), [[tech.study-the-nth-power-map]] in Step 2 of (c).

**Where else.** Exercise 11 is the case in which uniqueness is asked for every $d$ at once; the last part of Step 2, an abelian $p$-group with one subgroup of order $p$ is cyclic, is the abelian case of [[grp.pgroups.unique-subgroup-of-order-p]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.converse-of-lagrange.15 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 15.** Let $G = \langle a \rangle \times \langle b \rangle$ with $|a| = 3$ and $|b| = 9$. Find all subgroups of $G$ of order $9$, and say which are cyclic.

<details>
<summary>Solution</summary>

**Answer.** Four: the cyclic subgroups $\langle b \rangle$, $\langle ab \rangle$, $\langle a^2 b \rangle$, and the non-cyclic subgroup $\langle a, b^3 \rangle = \lbrace x \in G : x^3 = e \rbrace$.

The elements are $a^i b^j$ with $0 \le i < 3$, $0 \le j < 9$, and $(a^i b^j)^3 = b^{3j}$, which is $e$ exactly when $3$ divides $j$. So the $9$ elements $a^i b^{3t}$ satisfy $x^3 = e$; they form the subgroup $\langle a, b^3 \rangle$ of order $9$, which is not cyclic since no element of it has order $9$. The other $18$ elements have order $9$: their cube is not $e$ and their ninth power is.

A subgroup of order $9$ either contains an element of order $9$, and is then the cyclic subgroup it generates, or has all its elements solving $x^3 = e$, and is then $\langle a, b^3 \rangle$, which has the same order. A cyclic group of order $9$ has $\phi(9) = 6$ generators, and distinct cyclic subgroups of order $9$ share no generator, so there are $18 / 6 = 3$ cyclic subgroups of order $9$. They are $\langle b \rangle$, $\langle ab \rangle$, $\langle a^2 b \rangle$: these are distinct, since $(ab)^k = a^k b^k$ equals $b$ only if $3 \mid k$ and $k \equiv 1 \pmod 9$, which is impossible, and likewise for the other pairs.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** Exercise 1 is the same count in $C_2 \times C_4$; counting subgroups of each order in an abelian $p$-group through element counts like these is the method of [[grp.pgroups.counting-subgroups]].

</details>

## Techniques in this lesson

**[[tech.induct-on-the-order]]: prove a statement about all finite groups by strong induction on the order, through a smaller subgroup or quotient.** Used in Proof A of Cauchy's theorem (through $G/\langle a \rangle$), Proof A of the converse (through $G/N$), Step 2 of Proof B of the converse (on the exponent $n$, through $P^p$), Exercise 8 (the lines of Proof A) and Exercise 12(c) (through a subgroup of prime index). Where else: [[grp.pgroups.subgroups-of-every-order]]; [[grp.sylow.existence]]; [[grp.abelian.finite-structure]].

**[[tech.work-in-a-quotient]]: replace $G$ by $G/N$ so that $N$ becomes invisible and the group is smaller.** Used in Proof A of Cauchy's theorem and Proof A of the converse, and in Exercise 8. Where else: [[grp.cosets.quotient-by-centre-cyclic]]; [[grp.pgroups.subgroups-of-every-order]].

**[[tech.lift-from-a-quotient]]: solve the problem in $G/N$ and take the full preimage.** Used in Proof A of the converse, in the proof of [[grp.abelian.intermediate-subgroups]], in the example in $C_4 \times C_6$, in Exercise 8 (lines A and D) and in the second argument of Exercise 10(a). Where else: [[grp.homs.correspondence]]; [[grp.pgroups.subgroups-of-every-order]]; [[grp.sylow.existence]].

**[[tech.argue-one-prime-at-a-time]]: split a finite abelian group into its $p$-primary parts, work in each, reassemble.** Used in Proof B of the converse and in Exercise 14(c). Where else: [[grp.abelian.finite-structure]]; [[grp.nilpotent.finite-characterisation]].

**[[tech.do-linear-algebra-over-fp]]: see an elementary abelian $p$-group as a vector space over the field with $p$ elements.** Used in Step 2 of Proof B of the converse, for the subgroups of $P[p]$ of small order. (Exercise 2 mentions the same view but solves the count otherwise, and is not tagged.) Where else: [[grp.pgroups.elementary-abelian]]; [[grp.pgroups.burnside-basis]].

**[[tech.ask-for-the-converse]]: state the converse of a theorem, test it, and find the smallest counterexample or the extra hypothesis.** It is the question of the whole lesson: the converse of [[grp.cosets.lagrange]] fails in general ([[grp.abelian.false-converse-of-lagrange-nonabelian]], smallest witness in Exercise 6) and holds under the extra hypothesis that the group is abelian. No exercise is tagged with it, because each exercise starts from a converse already stated. Where else: [[grp.sylow.existence]], a partial converse of Lagrange's theorem that holds for every finite group; [[grp.foundations.subgroups-of-cyclic]].

**[[tech.search-the-small-groups-first]]: test a statement on $C_n$, $V_4$, $S_3$, $D_4$, $Q_8$, $A_4$, $S_4$ in turn.** Used for the witnesses to the false statements ($A_4$, $V_4$, $S_4$) and in Exercises 4(b), 5 and 6. Where else: [[grp.zoo.counterexamples]].

**[[tech.choose-an-extremal-object]]: choose an object largest in some measure and show it has the property, since otherwise a larger one could be built.** Used in Exercise 12(b), a largest proper subgroup containing $G^p$. Where else: [[grp.abelian.exponent]]; [[grp.pgroups.maximal-subgroups]].

**[[tech.count-elements-by-order]]: sort elements by order, using that a cyclic subgroup of order $d$ has $\phi(d)$ generators.** Used in the opening pair and in Exercises 1, 5, 11 and 15. Where else: [[grp.foundations.cyclic-by-counting]]; [[grp.abelian.finite-subgroup-of-field-cyclic]].

**[[tech.compute-order-as-lcm]]: for commuting $x$, $y$ whose cyclic subgroups meet only in $e$, the order of $xy$ is the least common multiple of their orders.** Used in Exercise 3(b) and Exercise 13(a). Where else: [[grp.foundations.commuting-coprime-orders]]; [[grp.abelian.exponent]].

**[[tech.multiply-by-a-normal-subgroup]]: the product of a subgroup with a normal subgroup is a subgroup, of order $|H||N| / |H \cap N|$, and supplies subgroups of new orders.** Used in the answer to the opening pair ($HK$ in $C_2 \times C_6$ against $A_4$) and in Step 3 of Proof B of the converse. Where else: [[grp.cosets.product-formula]]; [[grp.products.internal-direct-product]].

**[[tech.count-two-ways]]: count one finite set in two ways.** Used in Exercise 2 (ordered pairs of elements, counted directly and by the subgroup they generate). Where else: [[grp.actions.orbit-counting]]; [[grp.cosets.product-formula]].

**[[tech.tabulate-and-guess]]: compute a run of small cases, tabulate, and conjecture.** Used in Exercise 14(a) and (b). Where else: [[grp.abelian.invariant-factors]], where the number of abelian groups of a given order is tabulated before it is explained.

**[[tech.cover-by-a-product-of-cyclics]] (proposed by this cluster): map a product of cyclic groups onto an abelian group, so that its order divides the product of their orders.** Used in Proof B of Cauchy's theorem, with one cyclic factor for each element of $G$. Where else: [[grp.abelian.torsion-generators-finite.proof-normal-forms]]; [[grp.abelian.order-divides-power-of-exponent.proof-orders-divide-m]].

**[[tech.study-the-nth-power-map]] (proposed by this cluster): in an abelian group $x \mapsto x^n$ is a homomorphism; study its kernel and its image, whose orders multiply to the order of the group.** Used in Step 2 of Proof B of the converse (the kernel $P[p]$ and image $P^p$), in Exercise 12(a) and in Step 2 of Exercise 14(c). Where else: [[grp.abelian.power-and-torsion-subgroups.proof-power-map]]; [[grp.abelian.coprime-splitting.proof-count-kernel-and-image]].

**[[tech.pair-off-with-an-involution]]: pair each element with its image under a map that is its own inverse; the fixed elements have the parity of the whole set.** Used in Exercise 4(c), pairing $x$ with $x^{-1}$ to find an element of order $2$ in a group of even order. Where else: [[grp.actions.cauchy]]; [[grp.foundations.order-of-element]].

**[[tech.fibres-are-cosets]]: each fibre of a homomorphism is a coset of its kernel, so all fibres have the same size.** Used in the remark closing Exercise 12, to count $|P| = |G| \cdot |\ker f|$ without the first isomorphism theorem. Where else: [[grp.homs.first-isomorphism]]; [[grp.actions.orbit-stabiliser]].

Exercises 7 and 9 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the results use.** Cauchy's theorem for abelian groups uses only Lagrange's theorem, quotient groups (Proof A) or the first isomorphism theorem (Proof B), and the order of a power. The converse uses Cauchy's theorem and the correspondence theorem ([[grp.homs.correspondence]]) in Proof A, and the primary decomposition ([[grp.abelian.primary-decomposition]]) in Proof B. The theorem on subgroups between two subgroups is the converse applied to $K/H$.
- **What they specialise and generalise.** [[grp.abelian.cauchy-abelian]] is the abelian case of [[grp.actions.cauchy]]. [[grp.abelian.intermediate-subgroups]] contains the converse as the case $H = \lbrace e \rbrace$, $K = G$. The converse for groups of prime power order, [[grp.pgroups.subgroups-of-every-order]], has the same proof as Proof A, with a central subgroup of order $p$ in place of an arbitrary one.
- **What they contrast with.** The converse is the converse of [[grp.cosets.lagrange]], and it fails for finite groups in general, first at $A_4$. What survives in every finite group is the prime power part: Sylow subgroups exist ([[grp.sylow.existence]]), and a group of prime power order has subgroups of every possible order. The failure in $A_4$ is in combining the primes $2$ and $3$.
- **What uses them.** Cauchy's theorem gives the order of each primary component in the primary decomposition ([[grp.abelian.primary-decomposition]]; the lesson on primary decomposition also proves this without it). The criterion for maximal subgroups (Exercise 10) shows that a composition series of a finite abelian group ([[grp.series.composition-series]]) has all its factors of prime order, and Exercise 14 counts subgroups of a given order through the primary decomposition.
- **What they are easily confused with.** "A subgroup of every order" is not "exactly one subgroup of every order" (that characterises cyclic groups, Exercise 11) and not "an element of every order" (also only cyclic groups). Abelian CLT groups need not be cyclic, and CLT is not inherited by subgroups or quotients. Each is a false statement above with a witness.
- **Beyond abelian groups.** The CLT groups lie between the supersolvable groups and the solvable groups, and no usable characterisation is known. The condition $[G : Z(G)] < 12$ is sufficient (cited in the remark in [[grp.abelian.clt-groups]], not proved here, and reduced there to the cited theorem that supersolvable groups are CLT), and $A_4$ and $\mathrm{SL}_2(\mathbb{F}_3)$ show that it cannot be weakened to $\le 12$.

No connection outside group theory was looked for.

## Check record

**Attack, round 1 (4 December 2026).** A second agent, given only the text, re-derived the proofs and solutions and recomputed every enumerable claim by brute force (the subgroup counts by order of $C_2 \times C_6$, $C_2 \times C_4$, $C_2^3$, $C_2 \times C_4 \times C_3$, $C_3 \times C_9$, $C_4 \times C_6$, $A_4$, $S_4$, $A_4 \times C_2$, and the element and subgroup orders of $\mathrm{SL}_2(\mathbb{F}_3)$); all agreed with the text. The attacker ran on the same model as the writer, because a stronger model was unavailable, so its independence is limited. It examined every unit, and every unit is now marked `attacked`. It raised twelve objections (1 error, 1 gap, 4 unclear, 6 nit). All twelve were re-derived by the writer and fixed; none is open and no unit is disputed.

1. `grp.abelian.eg-chain-in-c4xc6`, error. "Other choices at each stage give other subgroups of order 8" is false: $C_4 \times C_6$ has exactly one subgroup of order $8$. Answer: fixed: the sentence now says other choices give other chains (with $N_1 = \langle b^3 \rangle$ or $\langle a^2 b^3 \rangle$), all ending at the only subgroup of order $8$, with the reason; the script asserts the uniqueness and the two other chains.
2. `grp.abelian.cauchy-abelian.proof-product-of-orders` (the comparison after it), unclear. Proof A uses commutativity twice, not once: also to keep $G/\langle a \rangle$ abelian for the induction. Answer: fixed: the comparison now names both uses, and says that the repair with a central $a$ must run the induction over all finite groups.
3. `grp.abelian.converse-of-lagrange.proof-one-prime-at-a-time` ("What each uses"), unclear. Proof A of the converse also needs $G/N$ abelian. Answer: fixed there, and in the remark under [[grp.abelian.converse-of-lagrange]] on where the hypotheses are used.
4. `grp.abelian.converse-of-lagrange.proof-one-prime-at-a-time` ("Which generalises"), nit. Step 2 of Proof B does not carry over to non-abelian Sylow subgroups. Answer: fixed: only Steps 1 and 3 carry over to nilpotent groups, and Step 2 is replaced by [[grp.pgroups.subgroups-of-every-order]].
5. `grp.abelian.false-cyclic-subgroup-of-every-order`, unclear. The letter $m$ stood both for $|a|$ and for the target order. Answer: fixed: the target order is now $q$.
6. `grp.abelian.false-converse-infinite`, unclear. The statement is a disjunction, and $\mathbb{Z}$ fails only its first part. Answer: fixed: $\mathbb{Q}$ is now the witness, shown to fail both parts ($\mathbb{Q}$ is torsion-free); $\mathbb{Z}$ is kept as a witness to the first part alone.
7. `x.grp.abelian.converse-of-lagrange.04` (c), and through it the $2p$ case of Exercise 6, gap. The solution used Cauchy's theorem for all finite groups, which this cluster does not assume. Answer: fixed: (c) now finds an element of order $2$ by pairing $x$ with $x^{-1}$, and one of order $p$ by showing that otherwise $G$ would be abelian of exponent $2$, against [[grp.abelian.cauchy-abelian]]; Exercise 6 now cites Exercise 4(c).
8. `x.grp.abelian.converse-of-lagrange.12`, nit. "Without forming any quotient group" ignores Cauchy's theorem, used in (a), whose proofs form quotients. Answer: fixed: the claim is dropped from the statement; the solution and the comparison of proofs now say "once Cauchy's theorem is known", and the solution notes that Proof B of Cauchy's theorem avoids quotients if the first isomorphism theorem is replaced by counting fibres.
9. `x.grp.abelian.converse-of-lagrange.12` (b), nit. The statement prescribed choosing a subgroup of largest order, which is the technique the part needs. Answer: fixed: (b) now asks only for a subgroup of index $p$ containing $G^p$; the choice is in the solution.
10. `x.grp.abelian.converse-of-lagrange.14`, nit. Introducing the $p$-primary parts in the statement handed over the method of (c). Answer: fixed: the statement no longer mentions them, and (b) asks for a conjecture in terms of the structure of $G$; the solution introduces $G_p$.
11. `x.grp.abelian.converse-of-lagrange.14` (solution of (b)), nit. "Divides $d$ to a power that is neither $1$ nor ..." could be read as the exponent $1$. Answer: fixed: both places now say "the power of $p$ in $d$ is neither $p^0 = 1$ nor the full power".
12. `grp.abelian.clt-small-central-index`, nit. The cited statement follows in a few lines from the cited theorem that supersolvable groups are CLT. Answer: fixed: the reduction is given, and it is marked as resting on that cited theorem, which is not proved here. At the orchestrating session's request the unit itself was removed, because a theorem unit with no proof drew a warning from the gate: its content is now a remark inside [[grp.abelian.clt-groups]], labelled as cited and not proved, and every reference to the old id in the lesson and its script was replaced (the cluster's `plan.yaml` still lists the old id among the units the lesson owns; it was not edited here).

**Attack, round 2 (5 December 2026).** A second attacker, given only the text, examined every unit changed in round 1 and every unit that had an error or a gap in round 1: it re-derived their proofs and solutions and recomputed their concrete claims by script, and all the computations agreed with the text. The other units were spot-checked. It raised nine objections (1 error, 2 unclear, 6 nit). Each was re-derived by the writer, the mathematical claims of each fix were checked by a throwaway script, and all nine were fixed; none is open and no unit is disputed.

13. `grp.abelian.converse-of-lagrange.proof-one-prime-at-a-time` ("Which generalises"), error. It said Step 2 fails for nilpotent groups "because $x \mapsto x^p$ is not a homomorphism on a non-abelian group of prime power order", which is false as a general claim: in the non-abelian group of upper unitriangular $3 \times 3$ matrices over the field with three elements, of order $27$, every element satisfies $x^3 = e$, so $x \mapsto x^3$ is the trivial homomorphism. Answer: fixed: the paragraph now says that Step 2 uses commutativity to make the $p$-th power map a homomorphism (and so to get the subgroups $P[p]$, $P^p$ and $L_j$) and again to close each $S_i$ under multiplication; that the map *need not* be a homomorphism, with $Q_8$ as witness ($(ij)^2 = -1$, $i^2 j^2 = 1$); and that it can be one by accident, with the group of order $27$ as example. It also now says that the characterisation of nilpotent groups takes the place of Step 1, rather than that Step 1 carries over. The script asserts both examples under the unit's id; the unit, a proof, stays marked `attacked` only.
14. `grp.abelian.false-cyclic-subgroup-of-every-order`, unclear. Round 1's objection 5 was only partly resolved: the statement and the witness still used $m$ for the target order, while "Where the argument fails" uses $m = |a|$. Answer: fixed: the target order is $q$ throughout the unit, and $m$ is only $|a|$.
15. `grp.abelian.converse-of-lagrange` (the remark on where the hypotheses are used), unclear. It said Proof B needs commutativity only for the elements of $p$-power order to form a subgroup, but Proof B also uses it in Step 2 and in Step 3. Answer: fixed: the remark now lists the uses in all three steps: Step 1 through the primary decomposition, Step 2 for $(xy)^p = x^p y^p$ and the closure of the $S_i$, Step 3 for the set of products to be a subgroup.
16. `grp.abelian.converse-of-lagrange.proof-one-prime-at-a-time` ("What each shows"), nit. "Proof B shows that every subgroup of order $d$ can be built from subgroups of the prime parts" overclaimed: Proof B constructs one. Answer: fixed: it now says that subgroups of order $d$ can be built so, and that every one arises so is Step 1 of the solution of Exercise 14(c).
17. `grp.abelian.converse-of-lagrange.proof-one-prime-at-a-time` (Step 2), nit. "Write $|P[p]| = p^s$" gave no reason why the order is a power of $p$. Answer: fixed: $P[p]$ is a subgroup of $P$, so its order divides $p^n$ by Lagrange's theorem.
18. `x.grp.abelian.converse-of-lagrange.12` (c), nit. "Deduce, by induction on $|G|$" named the technique the solution tags; round 1's objection 9 had removed the prescribed method from (b) only. Answer: fixed: (c) now reads "Deduce that $G$ has a subgroup of every order dividing $|G|$."
19. `x.grp.abelian.converse-of-lagrange.06` ("Where else"), nit. "The smallest group of order $24$ that is not CLT" makes no sense, since all groups of order $24$ have the same order. Answer: fixed: it now reads "a group of order $24$ that is not CLT is the subject of Exercise 13", with the exercise's id.
20. `grp.abelian.clt-groups` (the remark, reduction of (iii)), nit. The chain from $\lbrace e \rbrace$ up to $Z$ with steps of prime index was attributed to [[grp.abelian.converse-of-lagrange]], which gives a subgroup of each order, not a nested chain. Answer: fixed: the remark now builds the chain downwards by applying the theorem repeatedly (a subgroup of prime index in $Z$, then one of prime index in that, which is again finite abelian, and so on), and names [[grp.abelian.intermediate-subgroups]] as a way to build it upwards.
21. `grp.abelian.cauchy-abelian.proof-product-of-orders` (the comparison after it), nit. "Proof B cannot be repaired, since ... $f$ is not a homomorphism" gave no reason. Answer: fixed: $f$ maps $P$ onto $G$, and a homomorphic image of the abelian group $P$ is abelian, so when $G$ is non-abelian $f$ is never a homomorphism.

**Script.** `checks/converse_of_lagrange.py` builds every group it uses from scratch (products of cyclic groups as tuples, permutation groups as tuples composed right to left, semidirect products, dicyclic groups, $\mathrm{SL}_2(\mathbb{F}_3)$ as matrices modulo $3$, $Q_8$ as the quaternion units, the unitriangular group of order $27$ by its three entries above the diagonal), checks the group axioms for the non-abelian ones, and finds subgroups by brute force. It asserts:

- the pair: the element orders and the full lists of subgroups of $C_2 \times C_6$ and of $A_4$ (ten subgroups each), the sets $HK$ in both groups, and the product $(1\,2\,3)(1\,2)(3\,4) = (1\,3\,4)$;
- the definition: $C_n$ is CLT for $n \le 30$ and $A_4$ is not; the instances for its remark are listed below;
- the converse of Lagrange's theorem and Cauchy's theorem for every abelian group of order at most $32$ (one for each list of cyclic factors of prime power order), the theorem on subgroups between two subgroups for every abelian group of order at most $16$ and every pair $H \le K$, and that $|G|$ divides the product of its element orders in the same groups. These are instances, which do not earn the mark `script`: the three theorems are proved in the text, not by the script, and their units are marked `attacked` only;
- the two examples in the comparison after Proof B of the converse: in $Q_8$, built as the quaternion units, $(ij)^2 = k^2 = -1$ and $i^2 j^2 = 1$; and the upper unitriangular $3 \times 3$ matrices over the field with three elements form a non-abelian group of order $27$ in which $x^3 = e$ for every $x$. The unit is a proof and stays marked `attacked` only;
- the examples: the chain, the two other chains named, the uniqueness of the subgroup of order $8$, and the subgroups of Proof B in $C_4 \times C_6$; the facts about $A_4$ (no subgroup of order $6$, every $3$-cycle a square, trivial centre, the two centralisers); the subgroups of $S_4$ named in the text and its trivial centre;
- the witnesses of the false statements about $A_4$, $V_4$, $S_4$ and $A_4 \times C_2$, including the two conjugations, the nine elements of $3$-power order in $A_4$, and the image of the subgroup of order $6$ of $A_4 \times C_2$;
- the answers to Exercises 1, 2, 3, 4, 5, 6, 7, 10, 13, 14 and 15. For Exercise 4(a) it checks the splitting $d = d_1 d_2$ for all $|A|, |B| \le 60$; for Exercise 6 it checks every group in the standard list of groups of order below $12$, and that the only non-CLT group among the five of order $12$ is $A_4$; for Exercise 14 it checks the criterion against a brute-force count for every abelian group of order at most $32$ and every divisor; for Exercise 13 it checks the facts the statement takes as known and the absence of a subgroup of order $12$.

The remark in [[grp.abelian.clt-groups]] quotes three facts (supersolvable groups are CLT, CLT groups are solvable, a central index below $12$ makes a group CLT), none of them proved here; the unit's mark `script` covers its concrete claims only, and of the three facts the script checks instances only. These are the $28$ groups of the standard list of groups of order at most $15$ (the list is taken from the classification and is not itself checked), and $16$ more: $D_n$ for $8 \le n \le 12$, the dicyclic groups of orders $16$, $20$ and $24$, $S_4$, $A_4 \times C_2$, $\mathrm{SL}_2(\mathbb{F}_3)$, the non-abelian groups of orders $21$ and $20$ built as $C_7 \rtimes C_3$ and $C_5 \rtimes C_4$, $D_4 \times C_2$, $Q_8 \times C_3$ and $S_3 \times C_4$. For each of them the script decides by brute force whether it is CLT, supersolvable (a chain of normal subgroups from $\lbrace e \rbrace$ to $G$ with steps of prime index) and solvable (the derived series reaches $\lbrace e \rbrace$), and asserts: each supersolvable one is CLT; each CLT one is solvable; each whose centre has index below $12$ is supersolvable and CLT; each of order below $12$ is supersolvable; $S_4$ is CLT and not supersolvable; $A_4$ is solvable and neither supersolvable nor CLT; and the only two that are not CLT are $A_4$ and $\mathrm{SL}_2(\mathbb{F}_3)$, both with central index $12$.

The theorems, the proofs (apart from the two examples in the comparison after Proof B of the converse), the solutions of Exercises 8, 9, 11 and 12, and the false statement about infinite groups have no script check and are marked `attacked` only. A script cannot check a proof.
