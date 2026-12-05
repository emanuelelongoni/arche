---
id: lesson.grp.pgroups.subgroups-of-every-order
title: Subgroups, and normal subgroups, of every order
cluster: grp.pgroups
state: draft
assumes:
  - id: grp.pgroups.p-group
    reason: Every statement is about a group of order p^n for a prime p.
  - id: grp.pgroups.centre-nontrivial
    reason: Proof A, Proof B and the proof of the central chain each begin from a non-trivial centre, of G or of a quotient of G.
  - id: grp.pgroups.normal-meets-centre
    reason: The proof of the theorem on normal subgroups around a normal subgroup N finds a central element of order p inside N. The solution of Exercise 10 uses it to show that a subgroup of order p^2 contains the centre.
  - id: grp.pgroups.normal-of-order-p-central
    reason: The proof that the chain through N can be taken central uses that a normal subgroup of order p of a p-group is central; so do the example on Proof B in C_2 x D_4, the witness with j < k for the false statement on normal subgroups inside any subgroup, and the solutions of Exercises 2, 6, 10, 13 and 14.
  - id: grp.cosets.centre
    reason: The centre is a subgroup, and every subgroup of it is normal in G; Proof B and the central chain use both.
  - id: grp.cosets.quotient-group
    reason: Every proof passes to a quotient G/Z by a normal subgroup Z and uses that its order is |G|/|Z|.
  - id: grp.cosets.lagrange
    reason: Orders of elements and subgroups of a p-group are powers of p; the second proof of the theorem on generators uses only this.
  - id: grp.foundations.order-of-power
    reason: A suitable power of a non-identity element of p-power order has order exactly p; every proof uses this to find a subgroup of order p.
  - id: grp.homs.correspondence
    reason: Every proof pulls a subgroup of a quotient G/Z back to G, and uses that the preimage is a subgroup containing Z, normal when the subgroup of the quotient is normal, of order multiplied by |Z|, and that inclusions are kept.
  - id: grp.homs.third-isomorphism
    reason: The solution of Exercise 14 maps G/N onto G/Z(G) when N lies in the centre.
  - id: grp.actions.cauchy
    reason: The solutions of Exercises 7 and 12 find an element of prime order in a group that need not be a p-group.
  - id: grp.pgroups.order-p-squared
    reason: The solutions of Exercises 11 and 15 use that groups of order p^2 are abelian.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: The solutions of Exercises 10 and 14 conclude that a group is abelian from a cyclic quotient by its centre.
  - id: grp.actions.smallest-prime-index
    reason: The solution of Exercise 10 uses that a subgroup of index p in a group of order p^3 is normal.
  - id: grp.actions.fixed-point-congruence
    reason: The solution of Exercise 9 counts fixed points of a p-group modulo p.
  - id: grp.cosets.index-two-normal
    reason: The witness for the false converse of Lagrange's theorem in A_4, and the solution of Exercise 16, use that a subgroup of index 2 is normal.
  - id: grp.cosets.coset
    reason: The solution of Exercise 3 uses that distinct cosets of a subgroup are disjoint and each has as many elements as the subgroup.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The false statement on uniqueness, and the solutions of Exercises 13 and 14, use that a cyclic group of order p^n has exactly one subgroup of each order p^k.
  - id: grp.foundations.exponent-two-abelian
    reason: The answer to the prompt of the pair, the example on Proof B in C_2 x D_4, and the solutions of Exercises 15(a), 16(b) and 16(c) use that a group in which every element squares to the identity is abelian.
  - id: grp.homs.characteristic-subgroup
    reason: The false statement on characteristic subgroups, and the note after the solution of Exercise 17, use the definition of a characteristic subgroup and that a characteristic subgroup of a normal subgroup is normal.
  - id: grp.actions.n-factorial
    reason: The solution of Exercise 5 lets A_5 act on the cosets of a subgroup of small index and uses that the kernel of the resulting map to S_m lies in that subgroup.
  - id: grp.permutations.a5-simple
    reason: The solution of Exercise 5 uses that A_5 is simple, so that the kernel of its action on cosets is trivial.
  - id: grp.abelian.primary-decomposition
    reason: The second route in the solution of Exercise 12 splits a finite abelian group into the direct product of its Sylow subgroups.
techniques: [tech.induct-through-the-centre, tech.lift-from-a-quotient, tech.induct-on-the-order, tech.adjoin-elements-and-count-the-growth, tech.count-elements-by-order, tech.compare-the-order-with-n-factorial, tech.count-fixed-points-mod-p, tech.rule-out-cyclic-central-quotient, tech.use-the-smallest-prime-divisor, tech.build-normal-subgroups-from-classes, tech.tabulate-and-guess, tech.do-linear-algebra-over-fp, tech.argue-one-prime-at-a-time]
connections:
  - from: grp.pgroups.subgroups-of-every-order
    rel: contrasts-with
    to: grp.permutations.a4-no-subgroup-of-order-6
    reason: The converse of Lagrange's theorem holds for groups of prime power order and fails for A_4 at the divisor 6; the first step of Proof A, a central element of prime order, is not available in A_4, whose centre is trivial.
  - from: grp.pgroups.subgroups-of-every-order
    rel: generalises
    to: grp.pgroups.abelian-subgroups-of-every-order
    reason: The lemma is the theorem for abelian groups of order p^n, where every subgroup is normal.
  - from: grp.pgroups.abelian-subgroups-of-every-order
    rel: specialises
    to: grp.abelian.converse-of-lagrange
    reason: A finite abelian group has a subgroup of every order dividing its order; the lemma is the case of order p^n. Exercise 12 proves the general case by the same induction.
  - from: grp.pgroups.normal-subgroups-around-a-normal-subgroup
    rel: generalises
    to: grp.pgroups.subgroups-of-every-order
    reason: Taking N to be the trivial subgroup, part 2 is the theorem.
  - from: grp.pgroups.counting-normal-subgroups
    rel: generalises
    to: grp.pgroups.subgroups-of-every-order
    reason: A number congruent to 1 modulo p is at least 1, so the congruence for the number of normal subgroups of order p^k gives at least one of each order.
  - from: grp.pgroups.central-chain
    rel: illuminates
    to: grp.nilpotent.p-groups-nilpotent
    reason: The chain is a central series of G, with every factor of order p, so its existence shows at once that a finite p-group is nilpotent.
checks:
  scripts: [checks/subgroups_of_every_order.py]
  attack: {date: 2026-12-05, objections: 15, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 8 units round 1 changed or found an error in, the front matter, the Techniques entry, the Connections and the Check record"}
---

# Subgroups, and normal subgroups, of every order

Throughout, $p$ is a prime and $G$ is a group of order $p^n$ with $n \ge 0$ ([[grp.pgroups.p-group]]). By Lagrange's theorem ([[grp.cosets.lagrange]]) every subgroup of $G$, every quotient of $G$ and every element of $G$ has order a power of $p$. The dihedral group $D_4$ of order $8$ is written $D_4 = \langle r, s \rangle$ with $|r| = 4$, $|s| = 2$ and $s r s^{-1} = r^{-1}$; its elements are $r^i$ and $r^i s$ for $0 \le i \le 3$. The quaternion group is $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ with $i^2 = j^2 = k^2 = ijk = -1$.

One small fact is used in every proof, so it is stated once here. **If $x$ is a non-identity element of a $p$-group, of order $p^t$ with $t \ge 1$, then $x^{p^{t-1}}$ has order exactly $p$**, by the formula for the order of a power ([[grp.foundations.order-of-power]]): its order is $p^t / \gcd(p^t, p^{t-1}) = p$. So every non-trivial subgroup of a $p$-group contains an element of order $p$, and Cauchy's theorem is not needed for that.

## Two cases first

<!-- unit: kind=pair id=grp.pgroups.pair-d4-q8-and-a4 check=attacked,script -->
**Two groups of order 8, and one of order 12.**

*Case 1: $D_4$.* The centre of $D_4$ is $\lbrace e, r^2 \rbrace$. The subgroups

$$\lbrace e \rbrace \ <\ \langle r^2 \rangle \ <\ \langle r \rangle \ <\ D_4$$

have orders $1, 2, 4, 8$, and each is normal in $D_4$: $\langle r^2 \rangle$ is central; $\langle r \rangle$ has index $2$. The subgroup $\langle r^2 \rangle$ is the only normal subgroup of order $2$: the other four subgroups of order $2$ are $\langle r^i s \rangle$, and $r (r^i s) r^{-1} = r^{i+2} s$, so none of them is normal. The other two normal subgroups of order $4$, $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$, also contain $r^2$.

*Case 2: $Q_8$.* The centre is $\lbrace 1, -1 \rbrace$, and

$$\lbrace 1 \rbrace \ <\ \langle -1 \rangle \ <\ \langle i \rangle \ <\ Q_8$$

are normal subgroups of orders $1, 2, 4, 8$: the first two are central and $\langle i \rangle$ has index $2$. Here every subgroup happens to be normal.

*And a group that is not a $p$-group.* The alternating group $A_4$ has order $12$, with divisors $1, 2, 3, 4, 6, 12$. Its centre is trivial. It has subgroups of orders $2$, $3$ and $4$, but its only normal subgroups are $\lbrace e \rbrace$, the subgroup $V$ of order $4$ consisting of $e$ and the three products of two disjoint transpositions, and $A_4$ itself. It has no subgroup of order $6$ at all.

**Prompt.** In $D_4$ and in $Q_8$, where does each chain start, and what is the index of each term in the next? Divide $D_4$ by the first non-trivial term of its chain: what group of order $4$ do you get, and where are the remaining terms of the chain inside it? Why can the same construction not even begin in $A_4$?

<details>
<summary>What the two cases share</summary>

In both groups the chain starts at the trivial subgroup, its first non-trivial term is the centre, of order $2$, and each term has index $2$ in the next. In $D_4$ the only normal subgroup of order $2$ is the centre; the same holds in $Q_8$, whose only element of order $2$ is $-1$.

Dividing $D_4$ by $\langle r^2 \rangle$ gives a group of order $4$ in which every element squares to the identity, since $x^2 \in \lbrace e, r^2 \rbrace$ for every $x \in D_4$. It is the Klein four-group. A group in which every element squares to the identity is abelian ([[grp.foundations.exponent-two-abelian]]); so if $a$ and $b$ are distinct non-identity elements of the quotient, then $ab$ is neither $e$ (else $b = a^{-1} = a$), nor $a$, nor $b$, and the quotient is $\lbrace e, a, b, ab \rbrace$ with $a^2 = b^2 = (ab)^2 = e$, which is $V_4$. The rest of the chain, $\langle r \rangle$ and $D_4$, is the preimage of a chain $\lbrace \bar e \rbrace < \langle \bar r \rangle < D_4 / \langle r^2 \rangle$ in that smaller group. So the chain is built by taking one central subgroup of order $p$, solving the same problem in a group of order $p^{n-1}$, and pulling the answer back. That is Proof A below.

In $A_4$ the construction has nowhere to start: the centre is trivial, and no subgroup of order $2$ or $3$ is normal, so there is no smaller quotient to pass to. The missing subgroup of order $6$ shows that something real is lost.

</details>

## Statements

<!-- unit: kind=theorem id=grp.pgroups.abelian-subgroups-of-every-order check=attacked -->
**Lemma (abelian groups of prime power order).** Let $A$ be an abelian group of order $p^a$. For every $m$ with $0 \le m \le a$, the group $A$ has a subgroup of order $p^m$.

<!-- unit: kind=theorem id=grp.pgroups.subgroups-of-every-order check=attacked -->
**Theorem (normal subgroups of every order).** Let $G$ be a group of order $p^n$. For every $k$ with $0 \le k \le n$, the group $G$ has a normal subgroup of order $p^k$.

In particular $G$ has a subgroup of every order dividing $|G|$: for $p$-groups the converse of Lagrange's theorem holds. The hypothesis that $|G|$ is a power of one prime is used at the first step of each proof, to find a non-trivial centre; see [[grp.pgroups.false-converse-of-lagrange]] for what happens without it.

<!-- unit: kind=theorem id=grp.pgroups.central-chain check=attacked -->
**Theorem (a central chain).** Let $G$ be a group of order $p^n$. There are subgroups

$$\lbrace e \rbrace = G_0 < G_1 < \cdots < G_n = G$$

such that for each $i$: $G_i$ is normal in $G$, $|G_i| = p^i$, and $G_{i+1}/G_i$ lies in the centre of $G/G_i$ (for $i < n$).

The last condition says: for every $x \in G_{i+1}$ and $g \in G$, the commutator $x^{-1} g^{-1} x g$ lies in $G_i$.

<!-- unit: kind=theorem id=grp.pgroups.normal-subgroups-around-a-normal-subgroup check=attacked -->
**Theorem (normal subgroups around a normal subgroup).** Let $G$ be a group of order $p^n$ and $N$ a normal subgroup of $G$ of order $p^k$.

1. For every $j$ with $0 \le j \le k$, there is a normal subgroup of $G$ of order $p^j$ contained in $N$.
2. For every $j$ with $k \le j \le n$, there is a normal subgroup of $G$ of order $p^j$ containing $N$.
3. There is a chain as in [[grp.pgroups.central-chain]] with $G_k = N$.

Part 1 needs $N$ to be normal in $G$, not merely a subgroup: see [[grp.pgroups.false-normal-subgroup-inside-any-subgroup]].

<!-- unit: kind=theorem id=grp.pgroups.quotients-of-every-order check=attacked -->
**Corollary (quotients, and generators).** Let $G$ be a group of order $p^n$.

1. For every $k$ with $0 \le k \le n$, the group $G$ has a quotient of order $p^k$: there is a normal subgroup $N$ with $|G/N| = p^k$.
2. $G$ can be generated by $n$ elements (by the empty set when $n = 0$).

## Proofs

<!-- unit: kind=proof id=grp.pgroups.abelian-subgroups-of-every-order.proof-quotient-by-an-element-of-order-p of=grp.pgroups.abelian-subgroups-of-every-order check=attacked -->
**Proof of the lemma.**

*Idea.* Divide by a subgroup of order $p$, find a subgroup one step smaller in the quotient, and pull it back.

We use induction on $a$. If $a = 0$ then $m = 0$ and the trivial subgroup will do. Let $a \ge 1$ and $0 \le m \le a$. If $m = 0$, take the trivial subgroup. Let $m \ge 1$. Choose $x \in A$ with $x \ne e$; its order is $p^t$ for some $t \ge 1$ by Lagrange's theorem, so $y = x^{p^{t-1}}$ has order $p$ ([[grp.foundations.order-of-power]]). The subgroup $Y = \langle y \rangle$ has order $p$, and it is normal because $A$ is abelian. The quotient $A/Y$ is abelian of order $p^{a-1}$ ([[grp.cosets.quotient-group]]), and $0 \le m - 1 \le a - 1$, so by the induction hypothesis it has a subgroup $\overline{M}$ of order $p^{m-1}$. Let $M = \lbrace g \in A : gY \in \overline{M} \rbrace$. By the correspondence theorem ([[grp.homs.correspondence]]), $M$ is a subgroup of $A$ containing $Y$, and $|M| = |\overline{M}| \cdot |Y| = p^{m}$. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.foundations.order-of-power]], [[grp.cosets.quotient-group]], [[grp.homs.correspondence]].
*Packaging.* Induction on $a$.

<!-- unit: kind=proof id=grp.pgroups.subgroups-of-every-order.proof-quotient-by-central-element of=grp.pgroups.subgroups-of-every-order check=attacked -->
**Proof A: divide by a central subgroup of order $p$.**

*Idea.* A central element $z$ of order $p$ generates a normal subgroup $Z$. The quotient $G/Z$ is one step smaller; a normal subgroup of order $p^{k-1}$ there pulls back to a normal subgroup of order $p^k$ in $G$.

We prove by induction on $n$ that every group of order $p^n$ has a normal subgroup of order $p^k$ for each $0 \le k \le n$.

If $n = 0$, then $G$ is trivial, $k = 0$, and $G$ itself will do. Let $n \ge 1$, let $G$ have order $p^n$ and let $0 \le k \le n$. If $k = 0$, the trivial subgroup is normal of order $1$. Let $k \ge 1$.

Since $G$ is a non-trivial $p$-group, its centre $Z(G)$ is not trivial ([[grp.pgroups.centre-nontrivial]]). A power of a non-identity element of $Z(G)$ has order $p$ ([[grp.foundations.order-of-power]]) and is still central; call it $z$. The subgroup $Z = \langle z \rangle$ has order $p$. It is normal in $G$: for $g \in G$ and $0 \le i < p$ we have $g z^i g^{-1} = z^i$, since $z$ commutes with $g$.

The quotient $G/Z$ is a group of order $p^n / p = p^{n-1}$ ([[grp.cosets.quotient-group]]). Since $0 \le k - 1 \le n - 1$, the induction hypothesis gives a normal subgroup $\overline{N}$ of $G/Z$ of order $p^{k-1}$. Let

$$N = \lbrace g \in G : gZ \in \overline{N} \rbrace .$$

By the correspondence theorem ([[grp.homs.correspondence]]), $N$ is a subgroup of $G$ containing $Z$, it is normal in $G$ because $\overline{N}$ is normal in $G/Z$, and $|N| = |\overline{N}| \cdot |Z| = p^{k-1} \cdot p = p^k$. (The count: $N$ is the union of the $p^{k-1}$ cosets of $Z$ that are elements of $\overline{N}$; these cosets are disjoint and each has $p$ elements.) $\blacksquare$

*Uses.* [[grp.pgroups.centre-nontrivial]], [[grp.foundations.order-of-power]], [[grp.cosets.quotient-group]], [[grp.homs.correspondence]].
*Packaging.* Induction on $n$, the exponent of the order.

<!-- unit: kind=proof id=grp.pgroups.subgroups-of-every-order.proof-through-the-whole-centre of=grp.pgroups.subgroups-of-every-order check=attacked -->
**Proof B: divide by the whole centre.**

*Idea.* Small orders are found inside the centre, where every subgroup is normal; large orders are found by pulling back from $G/Z(G)$. The centre is abelian, so the lemma supplies its subgroups.

We use strong induction on $n$: assume the theorem for every group of order $p^{n'}$ with $n' < n$. If $n = 0$ there is nothing to prove beyond $k = 0$. Let $n \ge 1$ and $0 \le k \le n$. The centre $Z(G)$ is a subgroup of $G$ ([[grp.cosets.centre]]), non-trivial by [[grp.pgroups.centre-nontrivial]], so $|Z(G)| = p^c$ with $1 \le c \le n$ by Lagrange's theorem.

*Case $k \le c$.* The centre is an abelian group of order $p^c$, so by the lemma [[grp.pgroups.abelian-subgroups-of-every-order]] it has a subgroup $K$ of order $p^k$. Every subgroup of the centre is normal in $G$: for $g \in G$ and $x \in K$ we have $g x g^{-1} = x \in K$. So $K$ is a normal subgroup of $G$ of order $p^k$.

*Case $k > c$.* Then $c < n$. The centre is normal in $G$, and $G/Z(G)$ has order $p^{n-c}$ with $n - c < n$ because $c \ge 1$. Since $0 < k - c \le n - c$, the induction hypothesis gives a normal subgroup $\overline{N}$ of $G/Z(G)$ of order $p^{k-c}$. Its preimage $N = \lbrace g \in G : g Z(G) \in \overline{N} \rbrace$ is a normal subgroup of $G$ containing $Z(G)$, of order $p^{k-c} \cdot p^c = p^k$, by the correspondence theorem ([[grp.homs.correspondence]]). $\blacksquare$

The proof shows a little more than the theorem: for $p^k \le |Z(G)|$ the normal subgroup can be taken inside the centre, and for $p^k \ge |Z(G)|$ it can be taken to contain the centre.

*Uses.* [[grp.cosets.centre]], [[grp.pgroups.centre-nontrivial]], [[grp.pgroups.abelian-subgroups-of-every-order]], [[grp.cosets.quotient-group]], [[grp.homs.correspondence]].
*Packaging.* Strong induction on $n$, with two cases.

**Comparing the two proofs.** Both pull back from a quotient by a central subgroup, so by the standard of this library they share their main idea; they differ in which central subgroup they divide by, and that changes what they need and what they show.

- Proof A divides by the smallest possible central subgroup, of order $p$. It needs nothing about abelian groups, uses plain induction (the exponent drops by one), and is the template for many later proofs in this cluster ([[tech.induct-through-the-centre]]).
- Proof B divides by the largest central subgroup. It needs strong induction, because the exponent drops by $c$, and it needs the abelian lemma; that lemma is proved by Proof A's step with $A$ in place of $G$, so Proof B does not avoid Proof A's idea, it moves it into the abelian case. In exchange it says where the normal subgroups can be found: inside $Z(G)$ for small orders, above $Z(G)$ for large ones. The example [[grp.pgroups.eg-proof-b-in-c2-x-d4]] shows that this does not find all of them.
- The proof of [[grp.pgroups.central-chain]] below is Proof A unrolled: instead of dividing by a central subgroup at the bottom and inducting, it climbs from the bottom, at each stage taking a central subgroup of order $p$ in the current quotient. It gives a nested chain, which neither Proof A nor Proof B promises.

A proof with a genuinely different idea is [[grp.pgroups.subgroups-of-every-order.proof-conjugation-fixes-a-subgroup]], in [[lesson.grp.pgroups.counting-subgroups]]: the subgroups of order $p^k$ are $1$ modulo $p$ in number, conjugation permutes them in orbits whose sizes are powers of $p$, and so some orbit has one element, a normal subgroup. It does not use the centre at all, but it rests on a counting theorem much harder than this one.

<!-- unit: kind=proof id=grp.pgroups.central-chain.proof-iterate-the-centre-of-the-quotient of=grp.pgroups.central-chain check=attacked -->
**Proof of the central chain: climb one central step at a time.**

*Idea.* Having built $G_i$, the quotient $G/G_i$ is a non-trivial $p$-group while $i < n$, so it has a non-trivial centre; a central subgroup of order $p$ there pulls back to $G_{i+1}$.

Put $G_0 = \lbrace e \rbrace$. Suppose $0 \le i < n$ and that $G_0 < \cdots < G_i$ have been built, each normal in $G$ with $|G_j| = p^j$. The quotient $\overline{G} = G/G_i$ has order $p^{n-i} \ge p$, so its centre $Z(\overline{G})$ is not trivial ([[grp.pgroups.centre-nontrivial]]). As in Proof A, a power of a non-identity element of $Z(\overline{G})$ is a central element $\bar y$ of order $p$, and $\overline{C} = \langle \bar y \rangle$ is a subgroup of order $p$ of $Z(\overline{G})$, normal in $\overline{G}$ because it is central. Let $G_{i+1} = \lbrace g \in G : g G_i \in \overline{C} \rbrace$. By the correspondence theorem ([[grp.homs.correspondence]]), $G_{i+1}$ is normal in $G$, contains $G_i$, and has order $p \cdot p^i = p^{i+1}$; and $G_{i+1}/G_i = \overline{C}$, which lies in the centre of $G/G_i$.

After $n$ steps, $G_n$ is a subgroup of order $p^n$, so $G_n = G$. $\blacksquare$

*Uses.* [[grp.pgroups.centre-nontrivial]], [[grp.foundations.order-of-power]], [[grp.homs.correspondence]].
*Packaging.* Iteration (an induction on $i$ that builds the chain from the bottom).

The two forms of the centrality condition agree: $G_{i+1}/G_i$ is central in $G/G_i$ exactly when $(x G_i)(g G_i) = (g G_i)(x G_i)$ for all $x \in G_{i+1}$ and $g \in G$, that is $x^{-1} g^{-1} x g \in G_i$.

<!-- unit: kind=proof id=grp.pgroups.normal-subgroups-around-a-normal-subgroup.proof-central-element-inside-n of=grp.pgroups.normal-subgroups-around-a-normal-subgroup check=attacked -->
**Proof of the theorem on normal subgroups around $N$.**

*Idea.* For part 1, do Proof A, but take the central element of order $p$ inside $N$; normal subgroups always meet the centre, so there is one. For part 2, work in $G/N$. For part 3, apply parts 1 and 2 repeatedly, and get centrality for free.

*Part 1.* We prove, by induction on $n$, that for every group $G$ of order $p^n$, every normal subgroup $N$ of order $p^k$ and every $0 \le j \le k$, there is a normal subgroup $M$ of $G$ with $M \subseteq N$ and $|M| = p^j$. If $j = 0$, take $M = \lbrace e \rbrace$; this covers $n = 0$. Let $j \ge 1$; then $k \ge 1$, so $N$ is a non-trivial normal subgroup and $n \ge 1$. By [[grp.pgroups.normal-meets-centre]], $N \cap Z(G)$ is not trivial. It is a subgroup, so a power of one of its non-identity elements is an element $z \in N \cap Z(G)$ of order $p$ ([[grp.foundations.order-of-power]]). The subgroup $Z = \langle z \rangle$ has order $p$, is normal in $G$ because $z$ is central, and lies in $N$.

In $G/Z$, of order $p^{n-1}$, the subgroup $N/Z$ is normal of order $p^{k-1}$, by the correspondence theorem ([[grp.homs.correspondence]]). Since $0 \le j - 1 \le k - 1$, the induction hypothesis gives a normal subgroup $\overline{M}$ of $G/Z$ with $\overline{M} \subseteq N/Z$ and $|\overline{M}| = p^{j-1}$. Its preimage $M$ in $G$ is normal, has order $p^j$, and lies in the preimage of $N/Z$, which is $N$, because the correspondence keeps inclusions.

*Part 2.* The quotient $G/N$ has order $p^{n-k}$, and $0 \le j - k \le n - k$. By [[grp.pgroups.subgroups-of-every-order]] it has a normal subgroup of order $p^{j-k}$. Its preimage in $G$ is normal, contains $N$, and has order $p^{j-k} \cdot p^k = p^j$.

*Part 3.* Put $G_k = N$. For $i = k, k-1, \dots, 1$ in turn, apply part 1 to the normal subgroup $G_i$, of order $p^i$, with $j = i - 1$: it gives a normal subgroup $G_{i-1}$ of $G$ of order $p^{i-1}$ inside $G_i$. For $i = k, k+1, \dots, n-1$ in turn, apply part 2 to the normal subgroup $G_i$ with $j = i + 1$: it gives a normal subgroup $G_{i+1}$ of $G$ of order $p^{i+1}$ containing $G_i$. This gives a chain of normal subgroups $\lbrace e \rbrace = G_0 < G_1 < \cdots < G_n = G$ with $|G_i| = p^i$ and $G_k = N$.

It remains to see that each step is central. Fix $i < n$. The subgroup $G_{i+1}/G_i$ of $G/G_i$ is normal, since $G_{i+1}$ is normal in $G$ (correspondence theorem), and it has order $p$. The group $G/G_i$ is a $p$-group, and a normal subgroup of order $p$ of a $p$-group lies in its centre ([[grp.pgroups.normal-of-order-p-central]]). $\blacksquare$

*Uses.* [[grp.pgroups.normal-meets-centre]], [[grp.foundations.order-of-power]], [[grp.homs.correspondence]], [[grp.pgroups.subgroups-of-every-order]], [[grp.pgroups.normal-of-order-p-central]].
*Packaging.* Part 1 by induction on $n$; part 2 directly; part 3 by iterating parts 1 and 2.

The last paragraph proves something worth keeping: **every chain of normal subgroups of $G$ whose steps have index $p$ is automatically a central chain.** Exercise 9 asks for a proof of this that does not quote [[grp.pgroups.normal-of-order-p-central]].

<!-- unit: kind=proof id=grp.pgroups.quotients-of-every-order.proof-along-the-central-chain of=grp.pgroups.quotients-of-every-order check=attacked -->
**Proof A of the corollary: read it off the theorems.**

*Idea.* A normal subgroup of order $p^{n-k}$ gives a quotient of order $p^k$. For generators, take one new element from each step of the central chain.

*Part 1.* By [[grp.pgroups.subgroups-of-every-order]] there is a normal subgroup $N$ of order $p^{n-k}$, and $|G/N| = p^n / p^{n-k} = p^k$.

*Part 2.* Take a chain $G_0 < G_1 < \cdots < G_n = G$ as in [[grp.pgroups.central-chain]], and for each $i$ with $1 \le i \le n$ choose $x_i \in G_i$ with $x_i \notin G_{i-1}$. We show by induction on $i$ that $\langle x_1, \dots, x_i \rangle = G_i$. For $i = 0$ the empty set generates $\lbrace e \rbrace = G_0$. Let $i \ge 1$ and put $H = \langle x_1, \dots, x_i \rangle$. By the induction hypothesis $H$ contains $G_{i-1}$, and $H \subseteq G_i$ because every $x_j$ with $j \le i$ lies in $G_i$. So $|H|$ is a multiple of $p^{i-1}$ and a divisor of $p^i$, by Lagrange's theorem; and $H \ne G_{i-1}$ because $x_i \in H$. Hence $|H| = p^i$ and $H = G_i$. With $i = n$, the $n$ elements $x_1, \dots, x_n$ generate $G$. $\blacksquare$

*Uses.* [[grp.pgroups.subgroups-of-every-order]], [[grp.pgroups.central-chain]], [[grp.cosets.lagrange]].
*Packaging.* Part 1 direct; part 2 by induction along the chain.

<!-- unit: kind=proof id=grp.pgroups.quotients-of-every-order.proof-adjoin-outside-elements of=grp.pgroups.quotients-of-every-order check=attacked -->
**Proof B of part 2: add elements until nothing is left.**

*Idea.* Each new generator chosen outside the subgroup generated so far multiplies its order by at least $p$, and the order cannot pass $p^n$.

Put $H_0 = \lbrace e \rbrace$. While $H_i \ne G$, choose $x_{i+1} \in G$ with $x_{i+1} \notin H_i$, and put $H_{i+1} = \langle H_i, x_{i+1} \rangle$, which is $\langle x_1, \dots, x_{i+1} \rangle$. Then $H_i$ is a subgroup of $H_{i+1}$ and not equal to it, so by Lagrange's theorem $|H_{i+1}|$ is a multiple of $|H_i|$ other than $|H_i|$ itself; both are powers of $p$, so $|H_{i+1}| \ge p \, |H_i|$. Hence $|H_i| \ge p^i$ for as long as the process runs. Since $|H_i| \le p^n$, it stops after at most $n$ steps, and it stops only when $H_i = G$. So $G$ is generated by at most $n$ elements, and by exactly $n$ if we allow repeats. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]] and nothing else.
*Packaging.* Direct; a process that must stop.

**Comparing the two proofs of part 2.** Proof A uses the structure of $G$: a chain of subgroups, each of index $p$ in the next (normality is not needed for this part). Proof B uses only Lagrange's theorem, and so it proves more: a finite group whose order is a product of $n$ primes, counted with repetition, can be generated by $n$ elements, because each new generator multiplies the order by at least one prime. Proof B also leaves room to start well: begun from an element of large order, it uses fewer generators, which is how Exercise 15 shows that only the elementary abelian groups need all $n$.

## Examples and false neighbours

<!-- unit: kind=example id=grp.pgroups.eg-chains-in-three-groups check=attacked,script -->
**Example (central chains in three more groups).** By the remark after the proof of [[grp.pgroups.normal-subgroups-around-a-normal-subgroup]], a chain of normal subgroups with every step of index $p$ is a central chain, so for each chain below it is enough to show that the terms are normal and have the right orders.

*The dihedral group $D_8$ of order $16$*, generated by $r$ of order $8$ and $s$ of order $2$ with $s r s^{-1} = r^{-1}$:

$$\lbrace e \rbrace < \langle r^4 \rangle < \langle r^2 \rangle < \langle r \rangle < D_8 ,$$

of orders $1, 2, 4, 8, 16$. Each $\langle r^d \rangle$ is normal: $r$ commutes with $r^d$, and $s r^d s^{-1} = r^{-d}$, so conjugation by either generator, and hence by every element, keeps $\langle r^d \rangle$. The centre of $D_8$ is $\langle r^4 \rangle$.

*The Heisenberg group of order $27$* ([[grp.zoo.heisenberg-p]]): the upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_3$. Write $(a, b, c)$ for the matrix with first row $1, a, c$, second row $0, 1, b$ and third row $0, 0, 1$. Multiplying matrices gives

$$(a, b, c)(a', b', c') = (a + a',\ b + b',\ c + c' + a b') .$$

So $(a, b, c)$ commutes with $(a', b', c')$ exactly when $a b' = a' b$, and the centre is $Z = \lbrace (0, 0, c) \rbrace$, of order $3$ (take $(a', b') = (1, 0)$ and $(0, 1)$). The map $(a, b, c) \mapsto b$ is a homomorphism onto the additive group of $\mathbb{F}_3$; its kernel $B = \lbrace (a, 0, c) \rbrace$ is normal of order $9$. The chain is $\lbrace e \rbrace < Z < B < G$.

*The upper unitriangular $4 \times 4$ matrices over $\mathbb{F}_2$*, a group $U$ of order $2^6 = 64$; write $x_{ij}$ for the entry in row $i$ and column $j$, for $i < j$. In a product of two such matrices the entries $x_{12}, x_{23}, x_{34}$ just above the diagonal add. So the map to $\mathbb{F}_2^3$ reading off these three entries is a homomorphism, and its kernel $K$ (those three entries zero) is normal of order $8$. Since $U/K$ is abelian, every subgroup of $U/K$ is normal, and so is every subgroup of $U$ containing $K$ (correspondence theorem). Below $K$, let $L$ be the matrices that differ from the identity only in the entries $x_{13}, x_{14}$, and $C$ those that differ only in $x_{14}$. A matrix $X$ of $L$ is $I + e_1 v^{\mathsf T}$, where $e_1$ is the first standard column vector and $v$ has entries only in places $3$ and $4$. For $A \in U$, $A X A^{-1} = I + (A e_1)(v^{\mathsf T} A^{-1})$; here $A e_1 = e_1$ because the first column of $A$ is $e_1$, and $v^{\mathsf T} A^{-1}$ still has entries only in places $3$ and $4$ because $A^{-1}$ is upper unitriangular. So $L$ is normal, and the same computation with $v$ supported in place $4$ alone shows $C$ is normal; in fact $C$ is the centre. The chain

$$\lbrace I \rbrace < C < L < K < \lbrace x_{23} = x_{34} = 0 \rbrace < \lbrace x_{34} = 0 \rbrace < U$$

has orders $1, 2, 4, 8, 16, 32, 64$.

<!-- unit: kind=example id=grp.pgroups.eg-proof-b-in-c2-x-d4 check=attacked,script -->
**Example (what Proof B finds in $C_2 \times D_4$).** Let $G = C_2 \times D_4$ with $C_2 = \lbrace e, t \rbrace$, a group of order $16$. Its centre is the product of the centres, $Z(G) = C_2 \times \langle r^2 \rangle$, of order $4$, with three elements of order $2$.

Proof B finds the normal subgroups of orders $2$ and $4$ inside $Z(G)$: the three subgroups of order $2$ of $Z(G)$, and $Z(G)$ itself. It finds those of orders $8$ and $16$ above $Z(G)$: every square $(a, x)^2 = (e, x^2)$ lies in $Z(G)$, so $G/Z(G)$ is a group of order $4$ in which every element squares to the identity, hence abelian ([[grp.foundations.exponent-two-abelian]]) and a copy of $V_4$; its three subgroups of order $2$ pull back to three normal subgroups of order $8$ containing $Z(G)$.

But $G$ has more normal subgroups than that. By computer, it has $7$ normal subgroups of order $4$ and $7$ of order $8$. For instance $\lbrace e \rbrace \times D_4$ is normal of order $8$ (it is the kernel of the projection onto $C_2$) and does not contain the central element $(t, e)$; and $\lbrace e \rbrace \times \langle r \rangle$ is normal of order $4$ and not inside $Z(G)$. Its normal subgroups of order $2$, on the other hand, are exactly the three that Proof B finds, because a normal subgroup of order $p$ of a $p$-group is central ([[grp.pgroups.normal-of-order-p-central]]).

<!-- unit: kind=example id=grp.pgroups.eg-s4-has-every-order check=attacked,script -->
**Example ($S_4$ has a subgroup of every order, but few normal ones).** The divisors of $24$ are $1, 2, 3, 4, 6, 8, 12, 24$, and $S_4$ has a subgroup of each order: $\lbrace e \rbrace$, $\langle (1\,2) \rangle$, $\langle (1\,2\,3) \rangle$, the subgroup of $e$ and the three products of two disjoint transpositions, the permutations fixing $4$ (a copy of $S_3$), the symmetries of a square with corners $1, 2, 3, 4$ in that order (a copy of $D_4$, generated by $(1\,2\,3\,4)$ and $(1\,3)$), $A_4$, and $S_4$. Yet its only normal subgroups have orders $1, 4, 12, 24$. So the conclusion "a subgroup of every order" can hold in a group that is not a $p$-group, and the stronger "a normal subgroup of every order" fails there. Compare $A_4$, of order $12$, which has no subgroup of order $6$ ([[grp.pgroups.false-converse-of-lagrange]]).

<!-- unit: kind=example id=grp.pgroups.eg-chain-not-normal-in-d4 check=attacked,script -->
**Non-example (a chain of subgroups of every order that is not a chain of normal subgroups).** In $D_4$,

$$\lbrace e \rbrace < \langle s \rangle < \lbrace e, r^2, s, r^2 s \rbrace < D_4$$

has orders $1, 2, 4, 8$, and each term is normal in the next, since each has index $2$ in the next. But $\langle s \rangle$ is not normal in $D_4$: $r s r^{-1} = r^2 s \notin \langle s \rangle$. The theorem promises normal subgroups of $G$ of every order; a chain in which each term is only normal in the next one is weaker, and is the subject of [[grp.pgroups.subgroups-subnormal]].

<!-- unit: kind=false-statement id=grp.pgroups.false-every-subgroup-normal check=attacked,script -->
**False: "every subgroup of a $p$-group is normal."**

*Why it is tempting.* The theorem produces normal subgroups of every order; in $Q_8$, and in every abelian $p$-group, every subgroup is normal; and a subgroup of index $p$ in a $p$-group is always normal.

*Witness.* $\langle s \rangle$ in $D_4$: $r s r^{-1} = r^2 s \notin \langle s \rangle$.

*Where the argument fails.* The theorem is an existence statement. Proof A reaches only subgroups that contain the chosen central subgroup $Z$ or are trivial, and $\langle s \rangle$ contains no non-trivial central element: $\langle s \rangle \cap Z(D_4) = \lbrace e \rbrace$.

<!-- unit: kind=false-statement id=grp.pgroups.false-converse-of-lagrange check=attacked,script -->
**False: "a finite group has a subgroup of every order dividing its order" (the hypothesis of prime power order, dropped).**

*Why it is tempting.* It holds for $p$-groups, for cyclic groups, for abelian groups (Exercise 12), and for $S_3$ and $S_4$.

*Witness.* $A_4$ has no subgroup of order $6$. Suppose $H$ were one. It has index $2$, so it is normal ([[grp.cosets.index-two-normal]]) and $A_4 / H$ has order $2$; hence $(gH)^2 = H$, that is $g^2 \in H$, for every $g \in A_4$. Every $3$-cycle $c$ is a square, namely $c = (c^2)^2$, because $c^4 = c$. So $H$ contains all eight $3$-cycles of $A_4$, which is impossible in a set of $6$ elements. This is [[grp.permutations.a4-no-subgroup-of-order-6]].

*Where the argument fails.* At the first step of Proof A: the centre of $A_4$ is trivial, so there is no central element of prime order to divide by. Nor is there any other normal subgroup of order $2$ or $3$ to use in its place: the only normal subgroups of $A_4$ have orders $1$, $4$ and $12$. The proof that a $p$-group has a non-trivial centre uses that every class size is a power of the one prime $p$, and $12$ has two prime factors.

<!-- unit: kind=false-statement id=grp.pgroups.false-unique-subgroup-of-each-order check=attacked,script -->
**False: "a $p$-group has exactly one subgroup, or exactly one normal subgroup, of each order."**

*Why it is tempting.* A cyclic group of order $p^n$ has exactly one subgroup of each order ([[grp.foundations.subgroups-of-cyclic]]), and each proof above seems to produce *the* subgroup of order $p^k$.

*Witness.* $V_4$ has three subgroups of order $2$, all normal since $V_4$ is abelian. $D_4$ has three normal subgroups of order $4$ (Case 1 of the pair).

*Where the argument fails.* Proof A makes a choice at every level of its induction: a central subgroup of order $p$ of $G$, then, through the induction hypothesis, one of $G/Z$, and so on. Different choices at any level can lead to different answers, and nothing in the proof compares two normal subgroups of the same order. In $V_4$ the choice that varies is made in $G$ itself, whose centre is all of $V_4$, with three subgroups of order $2$. In $D_4$ the first choice is forced, since $Z(D_4) = \langle r^2 \rangle$ has only one subgroup of order $2$; the choice that varies is made one level up, in $D_4 / \langle r^2 \rangle$, a copy of $V_4$ with three subgroups of order $2$, whose preimages are the three normal subgroups of order $4$.

<!-- unit: kind=false-statement id=grp.pgroups.false-normal-subgroup-inside-any-subgroup check=attacked,script -->
**False: "if $H$ is a subgroup of order $p^k$ of a $p$-group $G$, then for every $j \le k$ the subgroup $H$ contains a normal subgroup of $G$ of order $p^j$."**

*Why it is tempting.* It is true when $H$ is normal in $G$: that is part 1 of [[grp.pgroups.normal-subgroups-around-a-normal-subgroup]].

*Witness.* In $D_4$ take $H = \langle s \rangle$ and $j = k = 1$: the only subgroup of order $2$ inside $H$ is $H$, which is not normal. For a witness with $j < k$, take $G = D_4 \times D_4$, of order $64$, and $H = \langle s \rangle \times \langle s \rangle$, of order $4$, with $j = 1$. A normal subgroup of order $2$ of a $2$-group is central ([[grp.pgroups.normal-of-order-p-central]]). The centre of $D_4 \times D_4$ is $\langle r^2 \rangle \times \langle r^2 \rangle$, and the elements of $H$ are $(s^a, s^b)$, so $H$ meets the centre only in the identity and contains no normal subgroup of order $2$.

*Where the argument fails.* The proof of part 1 begins by finding a central element of order $p$ inside $N$, using [[grp.pgroups.normal-meets-centre]], and that theorem needs $N$ to be normal. In both witnesses $H \cap Z(G)$ is trivial.

<!-- unit: kind=false-statement id=grp.pgroups.false-characteristic-subgroup-of-every-order check=attacked,script -->
**False: "a $p$-group has a characteristic subgroup of every order."**

A subgroup is *characteristic* if every automorphism of the group carries it to itself ([[grp.homs.characteristic-subgroup]]). Every characteristic subgroup is normal, since conjugations are automorphisms.

*Why it is tempting.* The centre is characteristic, and each proof builds its subgroups out of centres, so the result looks canonical.

*Witness.* $V_4$ has no characteristic subgroup of order $2$. In $V_4$ the product of two distinct non-identity elements is the third, so every permutation of the three non-identity elements that fixes $e$ is an automorphism, and these permutations move each subgroup of order $2$ to each other one. Likewise $Q_8$ has no characteristic subgroup of order $4$: the rule $\pm i \mapsto \pm j$, $\pm j \mapsto \pm k$, $\pm k \mapsto \pm i$, $\pm 1 \mapsto \pm 1$ (signs kept) is an automorphism, because the relations $ij = k$, $jk = i$, $ki = j$ and $i^2 = j^2 = k^2 = -1$ are carried to relations of the same list; it carries $\langle i \rangle$ to $\langle j \rangle$ to $\langle k \rangle$ to $\langle i \rangle$.

*Where the argument fails.* The centre is characteristic, but Proof A then *chooses* a subgroup of order $p$ inside it, and at each later level a subgroup in a quotient, and an automorphism may move a choice to a different one. In $V_4$ the choice that moves is the first, made in the centre, which is all of $V_4$. In $Q_8$ the first choice is forced, since the centre $\lbrace 1, -1 \rbrace$ has one subgroup of order $2$, and it is characteristic; the choice that moves is made in $Q_8 / \lbrace 1, -1 \rbrace$, a copy of $V_4$, whose three subgroups of order $2$ the automorphism above permutes, as it permutes their preimages $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$. Normality survives at every level for this reason: if $Z$ is central and $\overline{N}$ is normal in $G/Z$, then conjugation by $g \in G$ acts on $G/Z$ as conjugation by $gZ$, which keeps $\overline{N}$, so it keeps the preimage of $\overline{N}$. An automorphism of $G$ that is not a conjugation induces on $G/Z$ (when it keeps $Z$) an automorphism that need not be a conjugation, and that need not keep $\overline{N}$.

## Exercises

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each of the groups $C_4 \times C_2$, $D_4$ and $Q_8$, list the normal subgroups and say how many there are of each order.

<details>
<summary>Solution</summary>

**Answer.** $C_4 \times C_2$: one of order $1$, three of order $2$, three of order $4$, one of order $8$. $D_4$: one, one, three, one. $Q_8$: one, one, three, one.

*$C_4 \times C_2$*, written additively with elements $(a, b)$, $a$ modulo $4$ and $b$ modulo $2$. It is abelian, so every subgroup is normal. A subgroup of order $2$ is $\lbrace 0, x \rbrace$ with $x$ of order $2$, and the elements of order $2$ are $(2, 0)$, $(0, 1)$ and $(2, 1)$: three subgroups. A subgroup of order $4$ is cyclic or not. The elements of order $4$ are $(1, 0), (3, 0), (1, 1), (3, 1)$, and each cyclic subgroup of order $4$ contains exactly two of them, so there are two cyclic ones, $\langle (1, 0) \rangle$ and $\langle (1, 1) \rangle$. A non-cyclic subgroup of order $4$ consists of $0$ and three elements of order $2$, so it is $\lbrace (0,0), (2,0), (0,1), (2,1) \rbrace$, which is a subgroup. Three in all.

*$D_4$.* The subgroups of order $2$ are $\langle r^2 \rangle$ and the four $\langle r^i s \rangle$. Only $\langle r^2 \rangle$ is normal: it is the centre, while $r (r^i s) r^{-1} = r^{i+2} s$. The subgroups of order $4$ have index $2$, so all are normal. A cyclic one is generated by an element of order $4$, and only $r$ and $r^3$ have order $4$: one subgroup, $\langle r \rangle$. A non-cyclic one consists of $e$ and three elements of order $2$; at most one of them is $r^2$, so it contains two reflections $r^i s, r^j s$, whose product $r^i s \, r^j s = r^{i-j}$ must have order $2$, so $j = i + 2$ (indices modulo $4$). That gives $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$. Three in all.

*$Q_8$.* The only element of order $2$ is $-1$, so $\langle -1 \rangle$ is the only subgroup of order $2$. A subgroup of order $4$ cannot consist of $1$ and three elements of order $2$, so it is cyclic: $\langle i \rangle$, $\langle j \rangle$ or $\langle k \rangle$. All have index $2$ and are normal.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** Every count here is odd, which is [[grp.pgroups.counting-normal-subgroups]] for these groups; Exercise 13 asks why. The data sheets are [[grp.zoo.d4]] and [[grp.zoo.q8]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $G$ be the Heisenberg group of order $27$, written as triples $(a, b, c)$ over $\mathbb{F}_3$ with $(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a b')$.

(a) Find the centre of $G$.
(b) Write down a chain of normal subgroups of orders $1, 3, 9, 27$.
(c) How many normal subgroups of order $3$ does $G$ have?

<details>
<summary>Solution</summary>

**Answer.** (a) $Z = \lbrace (0, 0, c) : c \in \mathbb{F}_3 \rbrace$. (b) $\lbrace e \rbrace < Z < \lbrace (a, 0, c) \rbrace < G$. (c) One, namely $Z$.

(a) $(a, b, c)(a', b', c')$ and $(a', b', c')(a, b, c)$ differ only in the last entry, by $a b' - a' b$. So $(a, b, c)$ is central exactly when $a b' = a' b$ for all $a', b'$; taking $(a', b') = (0, 1)$ gives $a = 0$ and taking $(1, 0)$ gives $b = 0$.

(b) $Z$ is normal because it is central. The map $(a, b, c) \mapsto b$ is a homomorphism onto $\mathbb{F}_3$ under addition, by the formula for the product; its kernel $\lbrace (a, 0, c) \rbrace$ has $9$ elements and is normal, and it contains $Z$.

(c) A normal subgroup of order $3$ of a $3$-group is central ([[grp.pgroups.normal-of-order-p-central]]), so it lies in $Z$; it has the same order as $Z$, so it is $Z$.

**Techniques.** None from the registry. The centre is read off the product formula, normality comes from a homomorphism and from centrality, and (c) applies a theorem of [[lesson.grp.pgroups.normal-meets-centre]].

**Where else.** The same computation for every prime $p$ is in [[grp.zoo.heisenberg-p]]. Exercise 10 counts the normal subgroups of order $p^2$, which here number $4$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Supply the missing step. The step must justify the count from the cosets of $Z$; it may not quote the clause of the correspondence theorem that gives the order of $N$.

> Let $Z$ be a normal subgroup of order $p$ of a group $G$, and let $\overline{N}$ be a subgroup of $G/Z$ of order $p^{k-1}$. Put $N = \lbrace g \in G : gZ \in \overline{N} \rbrace$.
> (1) By the correspondence theorem, $N$ is a subgroup of $G$ that contains $Z$.
> (2) $\underline{\qquad\qquad}$
> (3) So $|N| = p^{k-1} \cdot p = p^k$.

<details>
<summary>Solution</summary>

**Answer.** $N$ is the union of the cosets of $Z$ that are elements of $\overline{N}$; there are $p^{k-1}$ of them, they are pairwise disjoint, and each has $p$ elements.

Why $N$ is that union: if $g \in N$ then $g \in gZ$ and $gZ \in \overline{N}$. Conversely, if $gZ \in \overline{N}$ and $h \in gZ$, then $hZ = gZ$, so $h \in N$. Distinct cosets of $Z$ are disjoint, and $x \mapsto gx$ is a bijection from $Z$ onto $gZ$, so each coset has $|Z| = p$ elements ([[grp.cosets.coset]]).

**Techniques.** None from the registry. The step counts a union of disjoint cosets, the same count as in Lagrange's theorem.

**Where else.** The count is the clause of [[grp.homs.correspondence]] saying that a preimage has the order of the subgroup of the quotient multiplied by the order of the subgroup divided by (here $|Z|$), and it is used in every proof of this lesson; [[grp.cosets.lagrange]] makes the same count for all the cosets of a subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.04 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 4.** True or false? Give a proof or a witness for each.

(a) If a group of order $p^n$ has a normal subgroup of order $p^k$, it has only one.
(b) Every group of order $32$ has a normal subgroup of order $16$.
(c) Every group of order $48$ that has a subgroup of order $16$ has a subgroup of order $8$.
(d) Every group of order $12$ has a subgroup of order $6$.
(e) A finite group with a normal subgroup of every order dividing its order is a $p$-group.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True. (d) False. (e) False.

(a) $V_4$ has three normal subgroups of order $2$ ([[grp.pgroups.false-unique-subgroup-of-each-order]]).

(b) $32 = 2^5$, and [[grp.pgroups.subgroups-of-every-order]] with $k = 4$ gives one.

(c) Let $P$ be a subgroup of order $16$. It is a group of order $2^4$, so it has a subgroup of order $2^3 = 8$ by [[grp.pgroups.subgroups-of-every-order]], and a subgroup of a subgroup is a subgroup of the whole group. (The group of order $48$ need not be a $2$-group; only $P$ is.)

(d) $A_4$ has none ([[grp.pgroups.false-converse-of-lagrange]]).

(e) $C_6$ is cyclic, so it has exactly one subgroup of each order $1, 2, 3, 6$, all normal since $C_6$ is abelian; but $6$ is not a prime power.

**Techniques.** None from the registry. Each part is settled by a witness or by applying a theorem directly; (c) combines two theorems.

**Where else.** Part (c) in general: once the existence of Sylow subgroups ([[grp.sylow.existence]]) gives every group of order $48$ a subgroup of order $16$, the hypothesis can be dropped, and every finite group has a subgroup of every order $p^k$ dividing its order. Part (e): every finite abelian group has a subgroup of every order dividing its order ([[grp.abelian.converse-of-lagrange]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** For each of $S_3$, $A_4$, $S_4$, $D_6$ (order $12$) and $A_5$, decide whether it has a subgroup of every order dividing its order. Where it does not, list the orders that are missing.

<details>
<summary>Solution</summary>

**Answer.** $S_3$, $S_4$ and $D_6$: yes. $A_4$: no; $6$ is missing. $A_5$: no; $15$, $20$ and $30$ are missing.

*$S_3$.* $\lbrace e \rbrace$, $\langle (1\,2) \rangle$, $A_3$, $S_3$.

*$A_4$.* See [[grp.pgroups.false-converse-of-lagrange]]; it has subgroups of orders $1, 2, 3, 4, 12$.

*$S_4$.* See [[grp.pgroups.eg-s4-has-every-order]].

*$D_6$*, generated by $r$ of order $6$ and $s$ of order $2$ with $s r s^{-1} = r^{-1}$. Orders $1, 2, 3, 4, 6, 12$: $\lbrace e \rbrace$, $\langle s \rangle$, $\langle r^2 \rangle$, $\lbrace e, r^3, s, r^3 s \rbrace$ (a subgroup because $r^3 = r^{-3}$ commutes with $s$), $\langle r \rangle$, $D_6$. So $D_6$ and $A_4$ have the same order and differ here.

*$A_5$*, of order $60$, with divisors $1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60$. Subgroups of orders up to $12$: $\langle (1\,2)(3\,4) \rangle$; $\langle (1\,2\,3) \rangle$; $e$ with the three products of two disjoint transpositions of $1, 2, 3, 4$; $\langle (1\,2\,3\,4\,5) \rangle$; the group generated by $(1\,2\,3)$ and $(1\,2)(4\,5)$, of order $6$ (the permutations of $1, 2, 3$, each made even by $(4\,5)$ when needed); the group generated by $(1\,2\,3\,4\,5)$ and $(2\,5)(3\,4)$, of order $10$ (the symmetries of a pentagon with corners $1, \dots, 5$ in order); and the even permutations of $1, 2, 3, 4$, of order $12$.

None of order $15$, $20$ or $30$. Such a subgroup $H$ would have index $m = 4$, $3$ or $2$. Letting $A_5$ act on the $m$ left cosets of $H$ by left multiplication gives a homomorphism $A_5 \to S_m$ whose kernel lies in $H$ ([[grp.actions.n-factorial]]). The kernel is a normal subgroup of $A_5$ other than $A_5$, so it is trivial because $A_5$ is simple ([[grp.permutations.a5-simple]]). Then $A_5$ embeds in $S_m$, but $60 > 24 \ge m!$.

**Techniques.** [[tech.compare-the-order-with-n-factorial]].

**Where else.** The same argument shows that a simple group of order $n$ has no subgroup of index $m$ with $m > 1$ and $n > m!$ (for $m = 1$ the subgroup is the whole group, and the kernel of the action is the whole group too), which is used in [[grp.sylow.no-simple-below-60]]. Finding the missing order $6$ in $A_4$ is [[grp.permutations.a4-no-subgroup-of-order-6]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.06 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 6.** Find a group of order $16$ with exactly one normal subgroup of order $2$, and one with exactly three. Is there one with exactly two?

<details>
<summary>Solution</summary>

**Answer.** Exactly one: $D_8$ (or $C_{16}$). Exactly three: $C_4 \times C_4$ (or $C_2 \times D_4$). Exactly two: none.

*The count.* Let $G$ have order $16$. A normal subgroup of order $2$ of a $2$-group is central ([[grp.pgroups.normal-of-order-p-central]]); conversely every subgroup of the centre is normal. So the normal subgroups of order $2$ are the subgroups $\lbrace e, x \rbrace$ with $x \in Z(G)$ of order $2$, one for each such $x$. The elements $x$ of $Z(G)$ with $x^2 = e$ form a subgroup $E$: it contains $e$, and if $x^2 = y^2 = e$ then $(xy)^2 = x^2 y^2 = e$ because $x$ and $y$ commute, and $x^{-1} = x$. By Lagrange's theorem $|E| = 2^d$ for some $d$, and $d \ge 1$ because $Z(G)$ is not trivial and so contains an element of order $2$. The number of normal subgroups of order $2$ is therefore $2^d - 1$, which is $1$, $3$, $7$ or $15$, and never $2$.

*Witnesses.* In $D_8$ (order $16$) the centre is $\langle r^4 \rangle$, so $|E| = 2$ and $d = 1$. In $C_4 \times C_4$, abelian, the elements of order $2$ are $(2, 0)$, $(0, 2)$, $(2, 2)$, so $|E| = 4$ and $d = 2$. In $C_2 \times D_4$ the centre is $C_2 \times \langle r^2 \rangle$, again with three elements of order $2$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** The minimal normal subgroups of a $p$-group are exactly the subgroups of order $p$ of its centre ([[grp.pgroups.minimal-normal-order-p]]). The count $2^d - 1$, and $(p^d - 1)/(p - 1)$ for odd $p$, is the number of lines in a vector space of dimension $d$ over $\mathbb{F}_p$ ([[grp.pgroups.elementary-abelian-subgroup-count]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.07 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 7.** The following argument claims to show that every group of order $12$ has a subgroup of order $6$. Exactly one step is wrong. Which, and why?

> Let $G$ be a group of order $12$.
> (1) Since $2$ divides $12$, Cauchy's theorem gives an element $z \in G$ of order $2$.
> (2) The subgroup $Z = \lbrace e, z \rbrace$ is normal in $G$.
> (3) So $G/Z$ is a group of order $6$.
> (4) Since $3$ divides $6$, Cauchy's theorem gives a subgroup $\overline{K}$ of $G/Z$ of order $3$.
> (5) By the correspondence theorem, $K = \lbrace g \in G : gZ \in \overline{K} \rbrace$ is a subgroup of $G$ containing $Z$, of order $3 \cdot 2 = 6$.

<details>
<summary>Solution</summary>

**Answer.** Step (2).

Nothing makes $Z$ normal. In a $p$-group the corresponding step takes $z$ in the centre, which is not trivial; a group of order $12$ may have trivial centre. In $A_4$ take $z = (1\,2)(3\,4)$: conjugating by $(1\,2\,3)$ relabels $1 \to 2 \to 3 \to 1$ and gives $(2\,3)(1\,4) \notin Z$. In fact no subgroup of order $2$ of $A_4$ is normal, and $A_4$ has no subgroup of order $6$, so the claim is false. Steps (3) to (5) are correct once $Z$ is normal; step (1) is Cauchy's theorem ([[grp.actions.cauchy]]).

**Techniques.** None from the registry. Each step is tested against its stated reason.

**Where else.** The same step done correctly is the start of Proof A, [[grp.pgroups.subgroups-of-every-order.proof-quotient-by-central-element]]. A group of order $12$ that does have a normal subgroup of order $2$, such as $D_6$, does have a subgroup of order $6$ by this argument; the groups of order $12$ are sorted out in [[grp.classification.order-12]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** The lines below, put in the right order, give the inductive step of a proof that a group $G$ of order $p^n$ has a normal subgroup of order $p^k$, for $0 \le k \le n$, assuming this for groups of order $p^{n-1}$. Two lines do not belong. Give the order and name the two lines.

- **A.** Let $Z = \langle z \rangle$; it has order $p$, and it is normal in $G$ because $z$ commutes with every element of $G$.
- **B.** The quotient $G/Z$ has order $p^{n-1}$, so by the induction hypothesis it has a normal subgroup $\overline{N}$ of order $p^{k-1}$.
- **C.** Since $n \ge 1$, the centre of $G$ is not trivial, and a power of one of its non-identity elements is a central element $z$ of order $p$.
- **D.** The set $N = \lbrace g \in G : gZ \in \overline{N} \rbrace$ is a subgroup of $G$ containing $Z$; it is normal because $\overline{N}$ is normal in $G/Z$, and it has order $p^{k-1} \cdot p = p^k$.
- **E.** If $k = 0$ the trivial subgroup will do; so let $k \ge 1$, which forces $n \ge 1$.
- **F.** Since $Z$ is normal, $G$ is the direct product of $Z$ and $G/Z$.
- **G.** Every subgroup of $G$ that contains $Z$ is normal in $G$, because $Z$ is central.

<details>
<summary>Solution</summary>

**Answer.** E, C, A, B, D. Lines F and G do not belong.

E settles $k = 0$ and gives $n \ge 1$, which C needs to know that the centre is not trivial. C produces $z$, which A names. A produces $Z$, which B divides by. B produces $\overline{N}$, which D pulls back.

Line F is false: $D_4$ has the normal subgroup $Z = \langle r^2 \rangle$ with $D_4 / Z$ of order $4$, but $D_4$ is not a direct product of two groups of orders $2$ and $4$, since it is not abelian and both factors would be. Line G is false: $\langle s, r^2 \rangle$ contains $\langle r^2 \rangle$ and is normal in $D_4$, but in $D_8$ the subgroup $\langle s, r^4 \rangle$ contains the central subgroup $\langle r^4 \rangle$ and is not normal, since $r s r^{-1} = r^2 s$ is not in it. Neither line is used: normality of $N$ comes from the correspondence theorem.

**Techniques.** [[tech.induct-through-the-centre]].

**Where else.** The same five steps, with "normal subgroup of order $p^{k-1}$" replaced by another property, prove [[grp.pgroups.normalisers-grow]] and that $p$-groups are nilpotent ([[grp.nilpotent.p-groups-nilpotent]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $G$ have order $p^n$ and let $\lbrace e \rbrace = N_0 < N_1 < \cdots < N_n = G$ be normal subgroups of $G$ with $|N_i| = p^i$. Prove that $N_{i+1}/N_i$ lies in the centre of $G/N_i$ for every $i < n$, without quoting any theorem about normal subgroups of order $p$.

<details>
<summary>Solution</summary>

Fix $i < n$ and write $\overline{G} = G/N_i$, a group of order $p^{n-i}$, and $\overline{M} = N_{i+1}/N_i$, a subgroup of $\overline{G}$ of order $p$. It is normal in $\overline{G}$: for $g \in G$ and $x \in N_{i+1}$, $(g N_i)(x N_i)(g N_i)^{-1} = g x g^{-1} N_i$, and $g x g^{-1} \in N_{i+1}$ because $N_{i+1}$ is normal in $G$.

So $\overline{G}$ acts on the set $\overline{M}$ by conjugation, $\bar g \cdot \bar x = \bar g \bar x \bar g^{-1}$. The group $\overline{G}$ has order a power of $p$, so the number of points of $\overline{M}$ fixed by every element is congruent to $|\overline{M}| = p$, hence to $0$, modulo $p$ ([[grp.actions.fixed-point-congruence]]). The identity of $\overline{M}$ is fixed, so there is at least one fixed point, hence at least $p$, hence all $p$ points are fixed. A point $\bar x$ fixed by every $\bar g$ commutes with every $\bar g$. So $\overline{M}$ lies in the centre of $\overline{G}$. $\blacksquare$

The hypothesis that each step has index $p$ is needed: in $D_4$ the chain $\lbrace e \rbrace < \langle r \rangle < D_4$ consists of normal subgroups, but $\langle r \rangle$ is not central.

**Techniques.** [[tech.count-fixed-points-mod-p]].

**Where else.** This is the proof of [[grp.pgroups.normal-of-order-p-central]] applied in $G/N_i$, and the argument that a normal subgroup meets the centre, [[grp.pgroups.normal-meets-centre.proof-union-of-classes]], counts in the same way. The conclusion is that every such chain is a central series ([[grp.nilpotent.central-series]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.10 form=prove marking=judged level=3 check=attacked -->
**Exercise 10.** Let $G$ be a non-abelian group of order $p^3$. Prove that $G$ has exactly one normal subgroup of order $p$ and exactly $p + 1$ normal subgroups of order $p^2$, and that every subgroup of order $p^2$ is normal.

<details>
<summary>Solution</summary>

*The centre has order $p$.* It is not trivial ([[grp.pgroups.centre-nontrivial]]) and not all of $G$, so it has order $p$ or $p^2$. If it had order $p^2$, then $G/Z(G)$ would have order $p$, hence be cyclic, and a group whose quotient by its centre is cyclic is abelian ([[grp.cosets.quotient-by-centre-cyclic]]). So $|Z(G)| = p$.

*Order $p$.* A normal subgroup of order $p$ of a $p$-group is central ([[grp.pgroups.normal-of-order-p-central]]), so it lies in $Z(G)$, which has order $p$; hence it equals $Z(G)$. And $Z(G)$ is normal. So there is exactly one.

*Every subgroup of order $p^2$ is normal and contains $Z(G)$.* A subgroup $M$ of order $p^2$ has index $p$, the smallest prime dividing $|G|$, so it is normal ([[grp.actions.smallest-prime-index]]). Being a non-trivial normal subgroup, its intersection with $Z(G)$ is not $\lbrace e \rbrace$ ([[grp.pgroups.normal-meets-centre]]); that intersection is a subgroup of $Z(G)$, which has prime order $p$, so it is $Z(G)$, and $Z(G) \subseteq M$.

*Counting them.* By the correspondence theorem, the subgroups of $G$ of order $p^2$ containing $Z(G)$ correspond to the subgroups of order $p$ of $G/Z(G)$, which has order $p^2$. That quotient is not cyclic, for the reason given above. So each of its $p^2 - 1$ non-identity elements has order $p$. Each subgroup of order $p$ contains exactly $p - 1$ of them, and each of them lies in exactly one subgroup of order $p$, the one it generates. So there are $(p^2 - 1)/(p - 1) = p + 1$ subgroups of order $p$ in $G/Z(G)$, and $p + 1$ subgroups of order $p^2$ in $G$, all normal. $\blacksquare$

For $p = 2$ this says $D_4$ and $Q_8$ each have three normal subgroups of order $4$, as found in Exercise 1. The script checks the counts for $D_4$, $Q_8$, and both non-abelian groups of order $27$ and of order $125$.

**Techniques.** [[tech.rule-out-cyclic-central-quotient]], [[tech.use-the-smallest-prime-divisor]], [[tech.count-elements-by-order]].

**Where else.** The shape of a non-abelian group of order $p^3$ (centre of order $p$, central quotient $C_p \times C_p$) is [[grp.pgroups.non-abelian-order-p-cubed-shape]]. That the subgroups of index $p$ of any $p$-group are normal is part of [[grp.pgroups.maximal-subgroups]], and the count $p + 1$ is [[grp.pgroups.subgroups-of-order-p-squared-group]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.11 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 11.** True or false? If $G$ is a $p$-group and $H$ is a subgroup of $G$ of order $p^k < |G|$, then $H$ lies in some normal subgroup of $G$ of order $p^{k+1}$. If false, find a witness of the least possible order.

<details>
<summary>Solution</summary>

**Answer.** False. A witness of least order is $H = \langle s \rangle$ in $D_8$, of order $16$.

*The witness.* In $D_8 = \langle r, s \rangle$, with $|r| = 8$, $|s| = 2$ and $s r s^{-1} = r^{-1}$, the conjugacy class of $s$ is $\lbrace s, r^2 s, r^4 s, r^6 s \rbrace$: conjugating by $r^j$ gives $r^j s r^{-j} = r^{2j} s$, and conjugating by $r^j s$ gives the same element as conjugating by $r^j$, since $s$ commutes with itself. A normal subgroup is a union of conjugacy classes, so a normal subgroup containing $s$ contains these four elements and $e$, at least $5$ elements; its order divides $16$, so it is at least $8$. So no normal subgroup of order $4$ contains $\langle s \rangle$. (The subgroup $\lbrace e, r^4, s, r^4 s \rbrace$ of order $4$ contains $s$, but it is not normal.)

*Nothing smaller works.* The prime powers below $16$ are $2, 3, 4, 5, 7, 8, 9, 11, 13$. A group of order $p$ or $p^2$ is abelian ([[grp.pgroups.order-p-squared]]). In an abelian $G$ every subgroup is normal: $G/H$ is abelian of order at least $p$, so it has a subgroup of order $p$ by [[grp.pgroups.abelian-subgroups-of-every-order]], and its preimage is a normal subgroup of order $p^{k+1}$ containing $H$. That leaves the non-abelian groups of order $8$, where $|Z(G)| = 2$ by Exercise 10. If $k = 2$, $G$ itself will do. If $k = 0$, take $Z(G)$. If $k = 1$ and $H \subseteq Z(G)$, then $H = Z(G)$ is normal and $G/H$ has order $4$, abelian ([[grp.pgroups.order-p-squared]]); the preimage of any of its subgroups of order $2$ is normal of order $4$ and contains $H$. If $k = 1$ and $H \not\subseteq Z(G)$, then $H \cap Z(G) = \lbrace e \rbrace$, and $H Z(G)$ is a subgroup (because $Z(G)$ is central) of order $2 \cdot 2 = 4$, which has index $2$ and is therefore normal. So no group of order less than $16$ is a witness.

**Techniques.** [[tech.build-normal-subgroups-from-classes]].

**Where else.** The true statement nearby: $H$ is normal of index $p$ in some subgroup of order $p^{k+1}$, namely inside its normaliser ([[grp.pgroups.subgroups-subnormal]]). The normal subgroups of the dihedral $2$-groups are listed in [[grp.zoo.dn]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Prove that a finite abelian group $A$ has a subgroup of every order dividing $|A|$.

<details>
<summary>Solution</summary>

We use strong induction on $|A|$. Let $d$ divide $|A|$. If $d = 1$, take the trivial subgroup. Otherwise let $q$ be a prime dividing $d$. Then $q$ divides $|A|$, so $A$ has an element $a$ of order $q$ by Cauchy's theorem ([[grp.actions.cauchy]]). The subgroup $Q = \langle a \rangle$ has order $q$ and is normal because $A$ is abelian. The quotient $A/Q$ is abelian of order $|A|/q < |A|$, and $d/q$ divides $|A|/q$. By the induction hypothesis $A/Q$ has a subgroup of order $d/q$, and its preimage in $A$ is a subgroup of order $(d/q) \cdot q = d$ by the correspondence theorem. $\blacksquare$

*Another route.* Write $A$ as the direct product of its Sylow subgroups $A_q$, one for each prime $q$ dividing $|A|$ ([[grp.abelian.primary-decomposition]]). If $d = \prod q^{d_q}$, choose a subgroup $H_q$ of $A_q$ of order $q^{d_q}$ by [[grp.pgroups.abelian-subgroups-of-every-order]]. The product of the $H_q$ is a subgroup, since $A$ is abelian, and the map sending a tuple $(h_q)_q$ to the product of its entries is injective on the product of the $H_q$, because it is the restriction of the isomorphism from the product of the $A_q$ onto $A$. So the subgroup has order $\prod q^{d_q} = d$.

**Techniques.** [[tech.induct-on-the-order]], [[tech.lift-from-a-quotient]]; the second route is [[tech.argue-one-prime-at-a-time]].

**Where else.** This is [[grp.abelian.converse-of-lagrange]]. The first argument is the proof of the lemma of this lesson with a prime $q$ that varies, and it fails for non-abelian groups exactly at the claim that $Q$ is normal (Exercise 7).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.13 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 13.** (a) For each of the five groups of order $8$ ($C_8$, $C_4 \times C_2$, $C_2^3$, $D_4$, $Q_8$), count the normal subgroups of each order. Look for a pattern and state a conjecture for groups of order $p^n$.
(b) Test it on the five groups of order $27$: $C_{27}$, $C_9 \times C_3$, $C_3^3$, the Heisenberg group of Exercise 2, and the semidirect product $C_9 \rtimes C_3$ in which a generator of $C_3$ acts on $C_9$ by $x \mapsto x^4$.
(c) Prove it for normal subgroups of order $p$.

<details>
<summary>Solution</summary>

(a) Counting normal subgroups of orders $1, 2, 4, 8$:

- $C_8$: $1, 1, 1, 1$ (one subgroup of each order, [[grp.foundations.subgroups-of-cyclic]]).
- $C_4 \times C_2$: $1, 3, 3, 1$ (Exercise 1).
- $C_2^3$: $1, 7, 7, 1$. Every subgroup is normal. There are $7$ elements of order $2$, giving $7$ subgroups of order $2$; a subgroup of order $4$ is $\lbrace e, x, y, xy \rbrace$ for distinct non-identity $x, y$, and each such subgroup arises from $3 \cdot 2 = 6$ ordered pairs $(x, y)$, so there are $7 \cdot 6 / 6 = 7$.
- $D_4$ and $Q_8$: $1, 1, 3, 1$ (Exercise 1).

Every count is odd. *Conjecture:* in a group of order $p^n$ the number of normal subgroups of order $p^k$ is congruent to $1$ modulo $p$, for each $k$.

(b) For $p = 3$: $C_{27}$ gives $1, 1, 1, 1$; $C_9 \times C_3$ gives $1, 4, 4, 1$; $C_3^3$ gives $1, 13, 13, 1$; the Heisenberg group and $C_9 \rtimes C_3$, the two non-abelian ones, give $1, 1, 4, 1$ (Exercise 10). All are $1$ modulo $3$. (The counts were made by computer and agree with the arguments of Exercises 1, 6 and 10.)

(c) A normal subgroup of order $p$ of a $p$-group is central ([[grp.pgroups.normal-of-order-p-central]]), and every subgroup of $Z(G)$ is normal, so the normal subgroups of order $p$ are the subgroups of order $p$ of $Z(G)$. The elements $x \in Z(G)$ with $x^p = e$ form a subgroup $E$ (it is closed under products since $Z(G)$ is abelian), of order $p^r$ with $r \ge 1$, because $Z(G)$ is not trivial. Each of the $p^r - 1$ non-identity elements of $E$ has order $p$ and lies in exactly one subgroup of order $p$, which contains $p - 1$ of them. So the number is

$$\frac{p^r - 1}{p - 1} = 1 + p + \cdots + p^{r-1} \equiv 1 \pmod p .$$

*What else a reader might find.* In the abelian groups each row reads the same backwards; in $D_4$ and $Q_8$ it does not. The symmetry for abelian groups comes from duality ([[grp.abelian.dual-group]]). Counting all subgroups, not only normal ones, also gives numbers $1$ modulo $p$ ($D_4$ has $1, 5, 3, 1$). A reader may also notice that the non-normal subgroups of $D_4$ (four of order $2$) come in a number divisible by $2$; conjugation permutes them in orbits whose sizes are powers of $p$ greater than $1$.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.count-elements-by-order]].

**Where else.** The conjecture is true for every $k$: [[grp.pgroups.counting-normal-subgroups]], with all subgroups in [[grp.pgroups.counting-subgroups]]. Part (c) for elementary abelian groups is the count of lines in [[grp.pgroups.elementary-abelian-subgroup-count]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.14 form=prove marking=judged level=4 check=attacked -->
**Exercise 14.** A group of order $p^n$ has at least $n + 1$ normal subgroups. Find all groups of order $p^n$ that have exactly $n + 1$.

<details>
<summary>Solution</summary>

**Answer.** Exactly the cyclic groups.

A cyclic group of order $p^n$ has exactly one subgroup of each order $p^k$, $0 \le k \le n$, and no others ([[grp.foundations.subgroups-of-cyclic]]), all normal: $n + 1$ in all. Conversely, we show by induction on $n$ that a group $G$ of order $p^n$ with exactly $n + 1$ normal subgroups is cyclic. Since $G$ has at least one normal subgroup of each of the $n + 1$ orders ([[grp.pgroups.subgroups-of-every-order]]), "exactly $n + 1$" means exactly one of each order. If $n \le 1$, $G$ has order $1$ or $p$ and is cyclic. Let $n \ge 2$ and let $N$ be the normal subgroup of order $p$.

*Step 1: every non-trivial normal subgroup $K$ of $G$ contains $N$.* By part 1 of [[grp.pgroups.normal-subgroups-around-a-normal-subgroup]], $K$ contains a normal subgroup of $G$ of order $p$, and the only one is $N$.

*Step 2: $G/N$ is cyclic.* By the correspondence theorem the normal subgroups of $G/N$ are the $K/N$ with $K$ normal in $G$ and $N \subseteq K$, and $|K/N| = |K|/p$. By step 1 these $K$ are all the normal subgroups of $G$ except $\lbrace e \rbrace$, one of each order $p^1, \dots, p^n$. So $G/N$, of order $p^{n-1}$, has exactly one normal subgroup of each order, $n$ in all, and is cyclic by the induction hypothesis.

*Step 3: $G$ is abelian.* $N$ is normal of order $p$, so it is central ([[grp.pgroups.normal-of-order-p-central]]). Since $N \subseteq Z(G)$, the rule $gN \mapsto g Z(G)$ is a well-defined homomorphism from $G/N$ onto $G/Z(G)$ ([[grp.homs.third-isomorphism]]). The image of a cyclic group is cyclic, so $G/Z(G)$ is cyclic, and so $G$ is abelian ([[grp.cosets.quotient-by-centre-cyclic]]).

*Step 4: $G$ is cyclic.* Since $G$ is abelian, all its subgroups are normal, so $N$ is its only subgroup of order $p$. Choose $g$ with $gN$ generating $G/N$. As $n \ge 2$, $G/N$ is not trivial, so $g \notin N$ and $g \ne e$. A power of $g$ has order $p$, so $\langle g \rangle$ contains a subgroup of order $p$, which must be $N$. So $N \subseteq \langle g \rangle$. Every $x \in G$ has $xN = g^m N$ for some $m$, so $x \in g^m N \subseteq \langle g \rangle$. Hence $G = \langle g \rangle$. $\blacksquare$

**Techniques.** [[tech.induct-through-the-centre]], [[tech.rule-out-cyclic-central-quotient]].

**Where else.** A $p$-group with exactly one subgroup of order $p$ (normal or not) need not be cyclic: $Q_8$ is the smallest witness, and the full answer is [[grp.pgroups.unique-subgroup-of-order-p]]. A $p$-group with exactly one maximal subgroup is cyclic ([[grp.pgroups.cyclic-iff-one-maximal]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** A group is *elementary abelian* if it is abelian and $x^p = e$ for every element $x$.

(a) Let $G$ have order $p^n$ with $n \ge 1$, and suppose $G$ is not elementary abelian. Prove that $G$ can be generated by $n - 1$ elements.
(b) Prove that the elementary abelian group $C_p^n$ cannot be generated by fewer than $n$ elements.

<details>
<summary>Solution</summary>

*A count used twice.* Let $S$ be a finite subset of $G$ with $|\langle S \rangle| = p^a$. Add elements of $G$ one at a time, each outside the subgroup generated so far. Each addition gives a subgroup that strictly contains the last one, so by Lagrange's theorem its order is at least $p$ times as large. Hence after at most $n - a$ additions the subgroup is $G$, and $G$ is generated by $|S| + (n - a)$ elements.

(a) Since $G$ is not elementary abelian, either some element has order at least $p^2$, or every non-identity element has order $p$ and $G$ is not abelian.

In the first case take $S = \lbrace x \rbrace$ with $|x| = p^a$, $a \ge 2$. Then $G$ is generated by $1 + n - a \le n - 1$ elements.

In the second case choose $x, y \in G$ that do not commute, and take $S = \lbrace x, y \rbrace$. The subgroup $\langle x, y \rangle$ is not abelian. Groups of order $1$, $p$ and $p^2$ are abelian (a group of order $p$ is cyclic; for $p^2$ see [[grp.pgroups.order-p-squared]]), so $|\langle x, y \rangle| = p^a$ with $a \ge 3$, and $G$ is generated by $2 + n - a \le n - 1$ elements. (For $p = 2$ this case cannot occur, since a group in which every element squares to the identity is abelian ([[grp.foundations.exponent-two-abelian]]).)

(b) Write $C_p^n$ additively as $\mathbb{F}_p^n$. The subgroup generated by $v_1, \dots, v_m$ is the set of sums $a_1 v_1 + \cdots + a_m v_m$ with integers $0 \le a_i < p$, because the group is abelian and $p v = 0$ for every $v$. So it has at most $p^m$ elements, which is less than $p^n$ when $m < n$. $\blacksquare$

So a group of order $p^n$ needs $n$ generators exactly when it is elementary abelian.

**Techniques.** [[tech.adjoin-elements-and-count-the-growth]] for (a), [[tech.do-linear-algebra-over-fp]] for (b).

**Where else.** The least number of generators of a $p$-group is the dimension of its Frattini quotient ([[grp.pgroups.rank-of-p-group]], [[grp.pgroups.burnside-basis]]); this exercise finds the extreme case without it. The count is Proof B of the corollary, [[grp.pgroups.quotients-of-every-order.proof-adjoin-outside-elements]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.16 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 16.** Let $G = C_2 \times D_4$, with $C_2 = \lbrace e, t \rbrace$.

(a) Find $Z(G)$.
(b) How many normal subgroups of order $8$ contain $Z(G)$?
(c) How many normal subgroups of order $8$ does $G$ have in all?
(d) Give a normal subgroup of order $8$ that does not contain $Z(G)$.

<details>
<summary>Solution</summary>

**Answer.** (a) $Z(G) = \lbrace (e, e), (t, e), (e, r^2), (t, r^2) \rbrace$. (b) $3$. (c) $7$. (d) $\lbrace e \rbrace \times D_4$.

(a) An element $(a, x)$ commutes with every $(b, y)$ exactly when $x$ commutes with every $y \in D_4$, so $Z(G) = C_2 \times Z(D_4) = C_2 \times \langle r^2 \rangle$.

(b) By the correspondence theorem, the normal subgroups of order $8$ containing $Z(G)$ correspond to the normal subgroups of order $2$ of $G/Z(G)$, of order $4$. For every $(a, x) \in G$, $(a, x)^2 = (e, x^2)$ with $x^2 \in \lbrace e, r^2 \rbrace$, so every element of $G/Z(G)$ squares to the identity. A group of order $4$ in which every element squares to the identity is abelian ([[grp.foundations.exponent-two-abelian]]), with three elements of order $2$, so it has three subgroups of order $2$, all normal.

(c) A subgroup of order $8$ has index $2$, so it is normal, and every square of $G$ lies in it: if $|G/H| = 2$ then $(gH)^2 = H$. The squares of $G$ are $(e, e)$ and $(e, r^2)$, which form a central subgroup $\Phi$. So the subgroups of order $8$ are the preimages of the subgroups of order $4$ of $G/\Phi$, which has order $8$. In $G/\Phi$ every element squares to the identity, so it is abelian ([[grp.foundations.exponent-two-abelian]]) and elementary abelian, a vector space of dimension $3$ over $\mathbb{F}_2$, and its subgroups of order $4$ are its planes. A plane is $\lbrace 0, u, v, u + v \rbrace$ for two distinct non-zero vectors $u, v$; there are $7 \cdot 6$ ordered choices of $(u, v)$ and each plane arises from $3 \cdot 2 = 6$ of them. So there are $7$.

(d) $\lbrace e \rbrace \times D_4$ is the kernel of the projection $G \to C_2$, so it is normal of order $8$, and it does not contain $(t, e)$. Four of the seven are like this.

**Techniques.** [[tech.lift-from-a-quotient]], [[tech.do-linear-algebra-over-fp]].

**Where else.** Proof B finds only the three of (b): see [[grp.pgroups.eg-proof-b-in-c2-x-d4]]. The subgroup $\Phi$ is the Frattini subgroup of $G$, and the count in (c) is the case $p = 2$, $d = 3$ of [[grp.pgroups.maximal-subgroup-count]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.subgroups-of-every-order.17 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 17.** The following argument claims to prove part 1 of the theorem on normal subgroups around a normal subgroup, in the case $j = k - 1$. Exactly one step is wrong. Which, and why?

> Let $N$ be a normal subgroup of order $p^k$, $k \ge 1$, of a group $G$ of order $p^n$.
> (1) $N$ is a group of order $p^k$.
> (2) By the theorem of this lesson, applied to the group $N$, there is a normal subgroup $M$ of $N$ of order $p^{k-1}$.
> (3) $M$ is normal in $N$ and $N$ is normal in $G$, so $M$ is normal in $G$.
> (4) So $M$ is a normal subgroup of $G$ of order $p^{k-1}$ contained in $N$.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

Normality is not transitive. In $D_4$ let $N = \lbrace e, r^2, s, r^2 s \rbrace$, which has index $2$ and so is normal, and let $M = \langle s \rangle$. Then $M$ has index $2$ in $N$, so it is normal in $N$, but it is not normal in $D_4$ because $r s r^{-1} = r^2 s$. Step (2) may well produce this $M$.

The statement is true, and the proof of [[grp.pgroups.normal-subgroups-around-a-normal-subgroup]] avoids the flaw by choosing the subgroup of order $p$ inside $N \cap Z(G)$, which is normal in $G$, and working in $G/Z$.

**Techniques.** None from the registry. Each step is tested against its stated reason.

**Where else.** The witness is [[grp.pgroups.false-normality-transitive]]. What does pass down is being characteristic: a characteristic subgroup of a normal subgroup is normal ([[grp.homs.characteristic-subgroup]]), but by [[grp.pgroups.false-characteristic-subgroup-of-every-order]] step (2) cannot in general be made to produce one.

</details>

## Techniques in this lesson

**[[tech.induct-through-the-centre]]: divide by a central subgroup of order $p$ and induct.** Used in Proof A of the theorem, in the proof of part 1 of the theorem on normal subgroups around $N$ (with the central subgroup chosen inside $N$), in Exercise 8 (Proof A's steps, put in order) and in Exercise 14 (where the central subgroup is the unique normal subgroup of order $p$). The proof of the central chain is the same move made from the bottom upwards. Where else: [[grp.pgroups.normalisers-grow.proof-centre-induction]], [[grp.pgroups.maximal-subgroups.proof-centre-inside-or-outside]], [[grp.nilpotent.p-groups-nilpotent]].

**[[tech.lift-from-a-quotient]]: solve the problem in $G/N$ and take the preimage.** Used in every proof of this lesson: in the lemma and Proof A (quotient by a subgroup of order $p$), in Proof B (quotient by the centre), in the central chain (quotient by the last term built), in part 2 of the theorem on $N$ (quotient by $N$), and in Exercises 12 and 16. Where else: [[grp.homs.correspondence]], [[grp.sylow.existence]], [[grp.pgroups.maximal-subgroups]].

**[[tech.induct-on-the-order]]: strong induction on the order, through a subgroup or a quotient.** Used in Proof B, where the exponent drops by $c$ (with $|Z(G)| = p^c$) and not by one, and in Exercise 12, where the prime changes from step to step. (The proof of the lemma, like Proof A, is plain induction on the exponent and is not counted here; its move is [[tech.lift-from-a-quotient]].) Where else: [[grp.actions.cauchy]], [[grp.abelian.finite-structure]], [[grp.sylow.existence]].

**[[tech.adjoin-elements-and-count-the-growth]] (proposed): add generators one at a time, each outside the subgroup so far.** Each addition multiplies the order by at least a prime, which bounds the number of generators. Used in Proof B of the corollary and in Exercise 15(a), where starting from an element of large order, or from two elements that do not commute, saves a generator. Where else: no other place in the library is known to the writer yet; the move would also bound the number of generators of any finite group by the number of prime factors of its order.

**[[tech.count-elements-by-order]]: count subgroups through the elements they contain.** Used in Exercises 1, 6, 10 and 13: a subgroup of order $p$ holds $p - 1$ elements of order $p$, and distinct ones share none. Where else: [[grp.pgroups.order-p-squared-classification.proof-distinct-by-elements-of-order-p]], [[grp.pgroups.counting-elements-of-order-p]].

**[[tech.compare-the-order-with-n-factorial]].** Used in Exercise 5, to rule out subgroups of index $2$, $3$ and $4$ in $A_5$. Where else: [[grp.actions.n-factorial]], [[grp.sylow.simple-of-order-60]].

**[[tech.count-fixed-points-mod-p]].** Used in Exercise 9: a $p$-group acting by conjugation on a set of $p$ elements with one fixed point fixes all of them. Where else: [[grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation]], [[grp.pgroups.normalisers-grow.proof-fixed-cosets]].

**[[tech.rule-out-cyclic-central-quotient]].** Used in Exercise 10, to show the centre of a non-abelian group of order $p^3$ has order $p$, and in Exercise 14, to show that $G$ is abelian once $G/N$ is cyclic with $N$ central. Where else: [[grp.pgroups.order-p-squared.proof-quotient-by-centre-cyclic]], [[grp.pgroups.order-p-cubed]].

**[[tech.use-the-smallest-prime-divisor]].** Used in Exercise 10: a subgroup of index $p$ in a group of order $p^3$ is normal. Where else: [[grp.actions.smallest-prime-index]], [[grp.cosets.index-two-normal]].

**[[tech.build-normal-subgroups-from-classes]].** Used in Exercise 11: a normal subgroup of $D_8$ containing $s$ contains the whole class of $s$, of size $4$, and so has order at least $8$. Where else: [[grp.permutations.a4-no-subgroup-of-order-6]], [[grp.permutations.normal-subgroups-of-sn]].

**[[tech.argue-one-prime-at-a-time]].** Used in the second route of Exercise 12, which splits a finite abelian group into its Sylow subgroups and applies the lemma to each. Where else: [[grp.abelian.primary-decomposition]], [[grp.nilpotent.finite-characterisation]].

**[[tech.tabulate-and-guess]].** Used in Exercise 13. Where else: [[grp.pgroups.counting-subgroups]], [[grp.classification.order-up-to-15]].

**[[tech.do-linear-algebra-over-fp]].** Used in Exercise 15(b), where a subgroup generated by $m$ vectors has at most $p^m$ elements, and in Exercise 16(c), where the subgroups of index $2$ are the planes of a $3$-dimensional space over $\mathbb{F}_2$. Where else: [[grp.pgroups.elementary-abelian]], [[grp.pgroups.burnside-basis]].

Exercises 2, 3, 4, 7 and 17 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the results use.** Above all, that a non-trivial $p$-group has a non-trivial centre ([[grp.pgroups.centre-nontrivial]]): it is the first step of Proof A, of Proof B and of the central chain. The theorem on normal subgroups around $N$ also uses that a non-trivial normal subgroup meets the centre ([[grp.pgroups.normal-meets-centre]]), and its chain is central because a normal subgroup of order $p$ is central ([[grp.pgroups.normal-of-order-p-central]]). Every proof pulls back along a quotient by the correspondence theorem ([[grp.homs.correspondence]]).
- **What uses them.** The fact that a subgroup of a $p$-group can be enlarged inside its normaliser ([[grp.pgroups.subgroups-subnormal]]) and the counting theorems ([[grp.pgroups.counting-subgroups]]) take subgroups of every order as known. With the existence of Sylow subgroups ([[grp.sylow.existence]]) the theorem gives every finite group a subgroup of every prime power order dividing its order (see the solution of Exercise 4(c)).
- **What they generalise and specialise.** The theorem generalises the lemma on abelian $p$-groups, which is the prime power case of the converse of Lagrange's theorem for abelian groups ([[grp.abelian.converse-of-lagrange]], Exercise 12). The theorem on normal subgroups around $N$ generalises the main theorem (take $N$ trivial). The central chain is a central series with every factor of order $p$, so it shows directly that finite $p$-groups are nilpotent ([[grp.nilpotent.p-groups-nilpotent]]). The congruence for the number of normal subgroups of each order ([[grp.pgroups.counting-normal-subgroups]]) is a stronger statement than the main theorem.
- **What they contrast with.** For groups whose order has two prime factors, a subgroup of every order may fail to exist ($A_4$, [[grp.permutations.a4-no-subgroup-of-order-6]]) or exist without the normal ones ($S_4$, [[grp.pgroups.eg-s4-has-every-order]]).
- **What they are easily confused with.** "Some normal subgroup of each order" is not "every subgroup is normal", not "exactly one of each order", not "a characteristic subgroup of each order", and not "a normal subgroup inside any given subgroup". Each is a false statement above with a witness. A chain in which each term is normal in the next is not a chain of normal subgroups of $G$ ([[grp.pgroups.eg-chain-not-normal-in-d4]]).
- No connection was looked for outside group theory.

## Check record

**Attack, round 1 (2026-12-04).** A second agent, given only the text, re-derived every proof and solution and examined all 39 units, which are now marked `attacked`. Its own brute-force script confirmed every concrete count (Exercises 1, 2, 5, 6, 10, 11, 13, 16, the examples, the pair and the witnesses of the false statements), and it found no false step in any proof. It raised ten objections, about side remarks, explanations, notation and well-posedness; none is open and no unit is disputed.

1. `x.grp.pgroups.subgroups-of-every-order.05` (error, small): the "Where else" claim that a simple group of order $n > 2$ has no subgroup of index $m$ with $n > m!$ is false for $m = 1$. Fixed: the claim now requires $m > 1$, and says why $m = 1$ is excluded.
2. `grp.pgroups.false-unique-subgroup-of-each-order` (unclear): "where the argument fails" placed the varying choice in the centre, but $Z(D_4)$ has one subgroup of order $2$. Fixed: Proof A chooses at every level; in $D_4$ the choice that varies is made in $D_4 / Z(D_4) \cong V_4$. The script now asserts that the three normal subgroups of order $4$ are the preimages of the three subgroups of order $2$ of that quotient.
3. `grp.pgroups.false-characteristic-subgroup-of-every-order` (unclear): the same defect for $Q_8$, whose central choice is forced, and the reason given for normality covered only the first level. Fixed: the level of the moving choice is named for $V_4$ and for $Q_8$, and the reason normality survives at every level (conjugation by $g$ acts on $G/Z$ as conjugation by $gZ$) is given. The script asserts the forced choice in $Q_8$ and the cycle on $\langle i \rangle, \langle j \rangle, \langle k \rangle$.
4. `x.grp.pgroups.subgroups-of-every-order.06` (nit): $r$ was both the rotation and the exponent. Fixed: the exponent is now $d$.
5. `x.grp.pgroups.subgroups-of-every-order.03` (unclear): a rule-marked fill-step whose gap could also be filled by quoting the order clause of the correspondence theorem. Fixed: the statement now asks for the count from the cosets of $Z$ and forbids quoting that clause.
6. `grp.pgroups.pair-d4-q8-and-a4` (nit): the answer said the chains start at the centre, and did not name the quotient of order $4$. Fixed: the chains start at the trivial subgroup with the centre as first non-trivial term, and the quotient is named $V_4$, with the reason; the script asserts both.
7. `x.grp.pgroups.subgroups-of-every-order.13` (nit): part (b) presumed the list of groups of order $27$. Fixed: the five groups are named in the statement.
8. Front matter `assumes` (nit): several exercise and false-statement citations were missing, and Exercise 4(c), at level 1, rested on Sylow's theorem, which belongs to a later cluster. Fixed: the missing entries are added, and 4(c) now asks about a group of order $48$ that has a subgroup of order $16$, so that no Sylow theorem is needed; the general statement through [[grp.sylow.existence]] moved to its "Where else". The script checks an instance in $S_4 \times C_2$.
9. Check record (nit): the front matter and this section disagreed. Fixed: both record this round.
10. Techniques section, [[tech.induct-on-the-order]] (nit): the lemma's proof is plain induction on the exponent, not strong induction on the order. Fixed: the lemma is no longer listed under that technique; a note says its move is [[tech.lift-from-a-quotient]].

**Attack, round 2 (2026-12-05).** A second agent, given only the text, re-examined the 8 units that round 1 changed or found an error in (`grp.pgroups.pair-d4-q8-and-a4`, `grp.pgroups.false-unique-subgroup-of-each-order`, `grp.pgroups.false-characteristic-subgroup-of-every-order` and Exercises 3, 4, 5, 6 and 13), together with the entry for [[tech.induct-on-the-order]] in the Techniques section, the front matter (`assumes` and `checks.attack`), the Connections bullet "What uses them" and this Check record. Its own script (76 assertions) confirmed the pair, the preimages in $D_4$, the automorphism groups of $V_4$ and $Q_8$ and the absence of the characteristic subgroups, and the answers to Exercises 4, 5, 6 and 13; by hand it re-derived Exercises 3, 4(c) and 5, the "where the argument fails" paragraphs, the Techniques note and the unit count. It found no error and no gap, and judged that each round-1 fix answers its objection. It raised five objections; none is open and no unit is disputed.

11. `grp.pgroups.pair-d4-q8-and-a4` (nit): the answer called $D_4 / \langle r^2 \rangle$ the Klein four-group "since a group of order $4$ with no element of order $4$ is not cyclic", which shows only that it is not cyclic. Fixed: the answer now argues from exponent $2$: the quotient is abelian by [[grp.foundations.exponent-two-abelian]], so two distinct non-identity elements $a, b$ give the four distinct elements $e, a, b, ab$, each squaring to the identity, which is $V_4$. The script now also asserts that every commutator of $D_4$ lies in $\langle r^2 \rangle$ and that there are four cosets. The same citation was added where the same step recurs, in [[grp.pgroups.eg-proof-b-in-c2-x-d4]] and in Exercise 16(b).
12. `x.grp.pgroups.subgroups-of-every-order.03` (nit): "Where else" named the clause "orders multiplied by $|N|$", but in this exercise $N$ is the preimage being counted, and the multiplier is the order of the subgroup divided by, $|Z|$. Fixed: the clause is now described as multiplying by the order of the subgroup divided by (here $|Z|$).
13. Check record, Script paragraph (nit): Exercise 6 still gave the formula as $2^r - 1$ after round 1 renamed the exponent $d$. Fixed: $2^d - 1$, here and in a comment of the script.
14. `x.grp.pgroups.subgroups-of-every-order.04` and this Check record (unclear): the Script paragraph counted the instance of (c) in $S_4 \times C_2$ among the assertions that earn `script`, while instance checks do not; and (b) is not checked at all. Answered and fixed: the concrete claims of Exercise 4 are its three witnesses, for (a), (d) and (e); (b) and (c) are general statements proved from the theorem, which no finite check could establish. The script now asserts the three witnesses in the block for Exercise 4 (three normal subgroups of order $2$ in $V_4$; no subgroup of order $6$ in $A_4$; one normal subgroup of each order in $C_6$), and prints the $S_4 \times C_2$ check as an instance; the Script paragraph says the mark rests on the witnesses, and the instance moved to the paragraph on instances.
15. Front matter `assumes` (nit): the reason for [[grp.foundations.exponent-two-abelian]] omitted Exercise 16(b), and the reason for [[grp.pgroups.normal-of-order-p-central]] omitted [[grp.pgroups.eg-proof-b-in-c2-x-d4]] and [[grp.pgroups.false-normal-subgroup-inside-any-subgroup]], both of which cite it. Fixed: both reasons are completed, the first also naming the pair and the example on $C_2 \times D_4$ after objection 11.

**Script.** `checks/subgroups_of_every_order.py` builds every group it uses from an explicit multiplication (permutations, matrices over $\mathbb{F}_p$, quaternion units, semidirect products), checks closure and the identity and inverses for each, checks associativity for each group of order at most $64$ (the groups of order $125$ are checked only for closure, identity and inverses), and finds subgroups by adjoining one element at a time. It asserts:

- the pair: the chains in $D_4$ and $Q_8$ are central chains of normal subgroups whose first non-trivial term is the centre; that $D_4 / \langle r^2 \rangle$ has four cosets, that every square of $D_4$ and every commutator of two elements of $D_4$ lies in $\langle r^2 \rangle$, so that the quotient is abelian with every element squaring to the identity; the normal subgroups of $D_4$ of orders $2$ and $4$; that every subgroup of $Q_8$ is normal; the centre, the normal subgroups and the subgroup orders of $A_4$;
- the examples: the chains in $D_8$, the Heisenberg group of order $27$ and the unitriangular group $U$ of order $64$ (each term normal, the orders, the commutator condition, the centres, and that the entries used define homomorphisms); in $C_2 \times D_4$ the centre, the normal subgroups by order ($1, 3, 7, 7, 1$), the ones inside and above the centre, and the two named subgroups; the subgroup orders and normal subgroups of $S_4$ and the listed subgroups; the chain in $D_4$ through $\langle s \rangle$;
- the witnesses of all five false statements, including the subgroup $\langle s \rangle \times \langle s \rangle$ of $D_4 \times D_4$ and, by finding all automorphisms, that no subgroup of order $2$ of $V_4$ and no subgroup of order $4$ of $Q_8$ is characteristic; and the levels at which the choices are made: that the normal subgroups of order $4$ of $D_4$ are the preimages of the subgroups of order $2$ of $D_4 / Z(D_4)$, that $Q_8$ has one element of order $2$, and that the automorphism $i \mapsto j \mapsto k$ permutes $\langle i \rangle, \langle j \rangle, \langle k \rangle$ in one cycle;
- the answers to Exercises 1, 2 (also for $p = 5$), 4 (the witnesses $V_4$, $A_4$ and $C_6$ for the false parts (a), (d) and (e), which are its only concrete claims: (b) and (c) are general statements, proved from the theorem in the solution), 5 (by listing all subgroups of the five groups), 6 (for nine groups of order $16$, together with the formula $2^d - 1$), 7, 11 (the witness in $D_8$, and the claim for all five groups of order $8$), 13 (the table, the groups of order $27$, and nine groups of order $16$), 16 and 17.

It also checks instances only, which do not earn the mark `script`: the lemma on abelian groups for five groups; Exercise 4(c) for a subgroup of order $16$ of $S_4 \times C_2$ and a subgroup of order $8$ inside it; Exercise 8 (the witnesses against lines F and G, not the order of the lines); Exercise 10 for $D_4$, $Q_8$ and the two non-abelian groups of order $27$ and of order $125$; Exercise 14 for all groups of order $8$, two of order $9$, three of order $27$ and nine of order $16$; and Exercise 15 by computing the least number of generators of seven groups. The general statements and proofs are not checked by the script; the units marked `attacked` without `script` have been checked by the attacker's re-derivation only.
