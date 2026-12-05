---
id: lesson.grp.sylow.sylow-in-concrete-groups
title: Sylow subgroups of symmetric, linear, dihedral and alternating groups
cluster: grp.sylow
state: draft
assumes:
  - id: grp.sylow.sylow-theorems
    reason: The lesson computes in concrete groups with the Sylow theorems in their collected form; each use cites the part it needs (existence and order, conjugacy, the count n_p = [G:N_G(S)], n_p = 1 mod p, normal exactly when alone).
  - id: grp.sylow.first-facts
    reason: Part (c), that a subgroup of the full p-power order is a Sylow p-subgroup, recognises W_k, the products of copies of W_j, U_n(F_q) and the subgroups H_j of D_n as Sylow subgroups. Part (a) puts a p-element inside some Sylow subgroup in Exercise 10.
  - id: grp.sylow.conjugacy
    reason: Proof A of the theorem on symmetric groups shows that every Sylow p-subgroup of S_n has the block form; Proof A of the theorem on GL_n shows that every Sylow p-subgroup is some gUg^-1; Proof A of the theorem on dihedral groups and the pair list all Sylow subgroups as conjugates of one; the solutions of Exercises 11(b), 17(b) and 17(c) pass from one Sylow subgroup to all of them.
  - id: grp.sylow.counting
    reason: n_p = [G:N_G(S)] gives the normalisers in S_p, GL_n(F_q) and A_5 (Proof A of the theorems on S_p and GL_n, the example of A_5); n_p = 1 mod p gives Wilson's theorem.
  - id: grp.sylow.sylow-subgroup
    reason: Step 5 of Proof B of the theorem on GL_n is written for both formulations of the definition, so that it uses no Sylow theorem (not even that a maximal p-subgroup has the full order); a remark in Step 4 shows directly that U is a maximal p-subgroup.
  - id: grp.sylow.maximal-has-full-order
    reason: Proof B of the theorem on dihedral groups starts from a Sylow 2-subgroup and needs its order.
  - id: grp.sylow.normal-iff-unique
    reason: Proof A of the theorem on GL_n uses that the normal Sylow p-subgroup of a conjugate of B contains every p-subgroup of it; the theorem on dihedral groups and Exercise 14 turn n_p = 1 into normality.
  - id: grp.sylow.p-core
    reason: The example of GL_2(F_3) uses that the normal 2-subgroup of scalar matrices lies in every Sylow 2-subgroup.
  - id: grp.products.wreath-product
    reason: Naming only. Part 3 of the theorem on symmetric groups and the Connections section call the block form of W_k a wreath product; no proof uses the general notion.
  - id: grp.sylow.binomial-congruence
    reason: Proof B of the theorem on symmetric groups shows that the stabiliser of a set of blocks has index prime to p, binomial coefficient by binomial coefficient.
  - id: grp.sylow.sylow-of-normal-subgroup
    reason: Exercise only. The solutions of Exercises 13 and 14 intersect a Sylow 2-subgroup of S_6 with A_6 and one of GL_2(F_3) with SL_2(F_3).
  - id: grp.sylow.self-normalising-sylow
    reason: Exercise only. The solution of Exercise 17 reads self-normalising Sylow subgroups off the equality n_p = [G:S].
  - id: grp.sylow.containment
    reason: Exercise only. The solution of Exercise 12 puts a p-subgroup of GL_n(F_q) inside a conjugate of U_n(F_q).
  - id: grp.cosets.lagrange
    reason: Used throughout for orders of subgroups and of intersections.
  - id: grp.actions.orbit-stabiliser
    reason: The pair, both proofs of the theorem on GL_n and Proof B of the theorem on symmetric groups compute the number of lines, flags or ordered blocks as an index (Proof B for GL_n gets the order of the group this way); Proof B of the theorem on S_p gets the order of the centraliser of a p-cycle from the size of its conjugacy class; Exercises 15 and 18 use it too.
  - id: grp.actions.fixed-point-congruence
    reason: Proof B of the theorem on GL_n finds a vector fixed by a p-subgroup; the solution of Exercise 2 finds a point fixed by a Sylow 2-subgroup of S_5.
  - id: grp.permutations.order-from-cycle-type
    reason: The theorem on S_p identifies the elements of order p as p-cycles; the false statement on dihedral Sylow subgroups and Exercises 6 and 10 read element orders from cycle lengths.
  - id: grp.permutations.count-by-cycle-type
    reason: Proof A of the theorem on S_p counts the (p - 1)! p-cycles; the example of A_5 counts its elements by cycle type.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: The pair, the example of A_5, Step 5 of Proof A of the theorem on symmetric groups and Proof B of the theorem on S_p conjugate permutations by relabelling their cycles.
  - id: grp.homs.n-over-c
    reason: Proof B of the theorem on S_p embeds N(P)/C(P) in Aut(P).
  - id: grp.homs.aut-of-cyclic
    reason: Proof B of the theorem on S_p uses that the automorphism group of a cyclic group of order p has order p - 1.
  - id: grp.homs.correspondence
    reason: The example of GL_2(F_3) matches the subgroups containing the scalars with the subgroups of S_4.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The theorem on dihedral groups uses that a cyclic group of order n has exactly one subgroup of each order dividing n.
  - id: grp.linear.order-of-gl
    reason: Proof A of the theorem on GL_n repeats its count of ordered bases; the count uses no Sylow theorem.
  - id: grp.linear.triangular-and-diagonal-groups
    reason: The theorem on GL_n is stated with B_n, U_n and the standard flag, and both proofs use the flag description of B_n.
  - id: grp.linear.unitriangular-normal-in-triangular
    reason: Both proofs of the theorem on GL_n use that U_n is the kernel of the map from B_n to the diagonal entries.
  - id: grp.linear.kernel-on-lines
    reason: The example of GL_2(F_3) uses that only the scalar matrices fix every line.
  - id: grp.zoo.dn
    reason: The theorem on dihedral groups works in D_n, of order 2n, with a rotation r of order n and a reflection s.
  - id: grp.zoo.dn-subgroups
    reason: The theorem on dihedral groups takes from it that the subgroup generated by r^k and a reflection is dihedral of order 2n/k.
  - id: grp.permutations.alternating-group
    reason: The example of A_5 and Exercises 10 and 13 work in A_5 and A_6.
techniques: [tech.realise-inside-a-concrete-group, tech.stabilise-a-flag, tech.act-on-lines, tech.count-by-successive-choices, tech.compute-order-by-orbit-and-stabiliser, tech.conjugate-by-relabelling, tech.count-elements-by-order, tech.count-two-ways, tech.count-fixed-points-mod-p, tech.act-by-conjugation-on-subgroups, tech.narrow-the-sylow-count, tech.act-on-normal-subgroup-by-automorphisms, tech.compare-sizes-to-force-equality, tech.partition-and-compare-sizes, tech.follow-a-sylow-into-subgroup-or-quotient, tech.lift-from-a-quotient, tech.tabulate-and-guess]
connections:
  - from: grp.sylow.sylow-of-gl
    rel: uses
    to: grp.linear.order-of-gl
    reason: Part 1 is the count of ordered bases, which uses no Sylow theorem; Step 3 of grp.sylow.existence.proof-embed-in-gl makes the same count directly, so the embedding proof of existence does not depend on this lesson and there is no circle.
  - from: grp.products.iterated-wreath-of-cp
    rel: same-idea-as
    to: grp.sylow.sylow-of-sn
    reason: Both count W_k as p |W_(k-1)|^p and compare it with the power of p in (p^k)!, which satisfies the same recursion; Proof B here writes that comparison out.
  - from: grp.sylow.sylow-of-sp
    rel: same-idea-as
    to: grp.actions.fermat-and-wilson
    reason: The planned proof there lets a cyclic group of order p act by conjugation on the (p-1)! p-cycles of S_p; Proof A here sorts the same p-cycles into the (p-2)! Sylow subgroups and uses n_p = 1 mod p, whose proof is that fixed-point count.
  - from: grp.sylow.sylow-of-gl
    rel: same-idea-as
    to: grp.linear.borel-self-normalising
    reason: Both identify the normaliser of U with the stabiliser B of the standard flag; the linear statement holds over any field and adds N(B) = B, and this lesson adds the count of Sylow subgroups as flags over F_q.
  - from: grp.sylow.sylow-of-gl.proof-flag-stabiliser
    rel: specialises
    to: grp.linear.p-subgroups-fix-a-vector
    reason: Step 1 of the proof shows that every p-subgroup of GL_n(F_q) fixes a non-zero vector and a complete flag, and with Steps 3 and 4 (the flag is gF_0, and a p-subgroup of gBg^-1 lies in gUg^-1) that it is conjugate into U; that statement says the same for a finite p-subgroup of GL_n(F) over any field F of characteristic p, so these steps are its case F = F_q, with the fixed vector found by the same fixed-point congruence.
  - from: grp.sylow.eg-a5
    rel: contrasts-with
    to: x.grp.sylow.conjugacy-and-counting.02
    reason: Both find n_2(A_5) = 5. That exercise lists the five Klein four-groups and uses conjugacy to exclude others; the example here bounds the count by a normaliser that contains A_4 and excludes n_2 = 1 because the Klein four-group is not normal.
  - from: grp.sylow.sylow-of-dihedral
    rel: uses
    to: grp.zoo.dn-subgroups
    reason: The Sylow 2-subgroups of D_n are the subgroups generated by r^k and one reflection, where k is the odd part of n; the theorem takes their isomorphism type, dihedral of order 2n/k, from the list of all subgroups of D_n.
checks:
  scripts: [checks/sylow_in_concrete_groups.py]
  attack: {date: 2026-12-05, objections: 19, open: 0, note: "two rounds: round 1 read the whole lesson (error 0, gap 4, unclear 2, nit 7; all 13 accepted and fixed); round 2 the ten changed units including the four gap units, the front matter, Techniques, Connections and the Check record (error 0, gap 0, unclear 0, nit 6; all 6 accepted and fixed); the small edits after round 2 have not been re-examined"}
---

# Sylow subgroups of symmetric, linear, dihedral and alternating groups

Throughout, $p$ is a prime and all groups are finite. The Sylow theorems are assumed in their collected form ([[grp.sylow.sylow-theorems]]): for $|G| = p^e m$ with $p \nmid m$, the Sylow $p$-subgroups are exactly the subgroups of order $p^e$; they are all conjugate; their number $n_p$ equals $[G : N_G(S)]$ for any one of them, $S$, is $1$ modulo $p$ and divides $m$; and $S$ is normal exactly when $n_p = 1$.

*Notation.* For a whole number $m \ge 1$, $v_p(m)$ is the exponent of the largest power of $p$ dividing $m$, and $p^{v_p(m)}$ is the *$p$-part* of $m$. If $n = a_0 + a_1 p + \dots + a_r p^r$ with $0 \le a_j \le p - 1$ (the base-$p$ digits of $n$), then $s_p(n) = a_0 + a_1 + \dots + a_r$. $\mathbb{F}_q$ is the field with $q$ elements; for $q = p$ it is $\mathbb{Z}/p$. Matrices act on column vectors and $e_1, \dots, e_n$ is the standard basis. Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. $D_n$ is the dihedral group of order $2n$.

## Two cases first

<!-- unit: kind=pair id=grp.sylow.pair-squares-and-lines check=attacked,script -->
**Two groups whose Sylow subgroups belong to pictures.**

*Case 1: $S_4$ and the ways to label a square.* Write $1, 2, 3, 4$ at the corners of a square, one at each corner. Moving the square around does not change which corners face each other across a diagonal, so a labelled square determines a *splitting* of the labels into two pairs of opposite corners. There are three splittings: $12 \mid 34$, $13 \mid 24$ and $14 \mid 23$. For a splitting $\Pi$, let $P_\Pi$ be the set of permutations of the labels that carry each pair of $\Pi$ to a pair of $\Pi$. For the square with corners $1, 2, 3, 4$ in order round it the splitting is $13 \mid 24$, and $P_{13 \mid 24}$ is the set of its eight symmetries, written as permutations of the corners:

$$e,\quad (1\,2\,3\,4),\quad (1\,3)(2\,4),\quad (1\,4\,3\,2),\quad (1\,3),\quad (2\,4),\quad (1\,2)(3\,4),\quad (1\,4)(2\,3).$$

Each of the three sets $P_\Pi$ is a subgroup of order $8$, by relabelling this list. They are different: the transposition $(1\,3)$ lies in $P_{13 \mid 24}$, but it carries the pair $\lbrace 1, 2 \rbrace$ to $\lbrace 3, 2 \rbrace$ and the pair $\lbrace 1, 4 \rbrace$ to $\lbrace 3, 4 \rbrace$, so it keeps neither of the other two splittings; relabelling, each $P_\Pi$ contains a transposition that keeps $\Pi$ and no other splitting. Since $|S_4| = 24 = 8 \cdot 3$, each is a Sylow $2$-subgroup of $S_4$ ([[grp.sylow.first-facts]], part (c)). If $\sigma \in S_4$ and $g$ keeps the splitting $\Pi$, then $\sigma g \sigma^{-1}$ keeps the splitting $\sigma(\Pi)$ obtained by applying $\sigma$ to every label, so $\sigma P_\Pi \sigma^{-1} = P_{\sigma(\Pi)}$. Every Sylow $2$-subgroup is a conjugate of $P_{13 \mid 24}$ ([[grp.sylow.conjugacy]]), hence one of the three. So $n_2(S_4) = 3$, and the normaliser of each has order $24 / 3 = 8$: each Sylow $2$-subgroup is its own normaliser.

*Case 2: $GL_2(\mathbb{F}_3)$ and the lines of the plane.* An invertible $2 \times 2$ matrix over $\mathbb{F}_3$ has as first column any of the $8$ non-zero vectors and as second column any of the $9 - 3 = 6$ vectors off the line through the first, so $|GL_2(\mathbb{F}_3)| = 48 = 16 \cdot 3$. The plane $\mathbb{F}_3^2$ has four lines through $0$, each holding two of the eight non-zero vectors: $\langle e_1 \rangle$, $\langle e_2 \rangle$, $\langle e_1 + e_2 \rangle$ and $\langle e_1 - e_2 \rangle$. For a line $L = \langle v \rangle$, let $P_L$ be the set of matrices $g$ with $gv = v$ and $gw - w \in L$ for every vector $w$. Choose $w$ off $L$; then $v, w$ is a basis, and $g \in P_L$ is determined by $gv = v$ and $gw = w + cv$ with $c \in \mathbb{F}_3$. So $P_L$ has three elements, and in the basis $v, w$ they are the matrices with rows $(1, c)$ and $(0, 1)$. For $L = \langle e_1 \rangle$ this is the group $U$ of upper unitriangular matrices, and in general $P_L = hUh^{-1}$ where $h$ has columns $v, w$. Each $P_L$ is a subgroup of order $3$, a Sylow $3$-subgroup. The two elements of $P_L$ other than the identity fix exactly the vectors of $L$ (the vector $w + tv$ goes to $w + (t + c)v$), so the four subgroups $P_L$ are different. For $h \in GL_2(\mathbb{F}_3)$, $hP_Lh^{-1} = P_{hL}$; every Sylow $3$-subgroup is a conjugate of $U = P_{\langle e_1 \rangle}$, so these are all: $n_3 = 4$. A matrix normalises $P_L$ exactly when it carries $L$ to itself, so the normaliser of $P_L$ is the stabiliser of the line $L$, and it has $48 / 4 = 12$ elements.

**Prompt.** In each case, list the Sylow subgroups, say what object each one belongs to, and compare the normaliser of a Sylow subgroup with the stabiliser of its object. What do the two cases share, and where do they part?

<details>
<summary>What the two cases share, and where they part</summary>

In both cases the group acts transitively on a small set of configurations (three splittings of four labels, four lines of the plane), each Sylow subgroup belongs to exactly one configuration, and conjugating a Sylow subgroup by $g$ gives the subgroup that belongs to the configuration moved by $g$. So the Sylow subgroups are counted by counting configurations, and the normaliser of a Sylow subgroup is the stabiliser of its configuration.

They part at the size of that stabiliser. In $S_4$ the stabiliser of a splitting is the Sylow subgroup itself. In $GL_2(\mathbb{F}_3)$ the stabiliser of a line has $12$ elements, four times as many as $P_L$: in the basis $v, w$ it consists of the invertible upper triangular matrices, and the diagonal ones among them other than $I$ normalise $P_L$ without lying in it.

This lesson finds such configurations in four families: blocks of points for the symmetric groups, chains of subspaces (complete flags) for the general linear groups (in dimension $2$ a complete flag is a line), sets of reflections for the dihedral groups, and sets of four points for $A_5$.

</details>

## Statements

<!-- unit: kind=theorem id=grp.sylow.sylow-of-sn check=attacked -->
**Theorem (Sylow subgroups of the symmetric groups).** Let $n \ge 1$ have base-$p$ digits $a_0, a_1, \dots, a_r$, so that $n = \sum_j a_j p^j$ with $0 \le a_j \le p - 1$.

1. *(The power of $p$ in $n!$.)* The largest power of $p$ dividing $n!$ is $p^e$, where

$$e = \sum_{i \ge 1} \left\lfloor \frac{n}{p^i} \right\rfloor = \sum_{j} a_j \left( 1 + p + \dots + p^{j-1} \right) = \frac{n - s_p(n)}{p - 1} .$$

2. *(The group $W_k$.)* Let $k \ge 1$. Number the $p^k$ points $0, 1, \dots, p^k - 1$ and write each point $x$ by its $k$ base-$p$ digits, leading digit first: $x = (x_1, \dots, x_k)$ with $x = x_1 p^{k-1} + \dots + x_k$. Given $f_1 \in \mathbb{Z}/p$ and, for $2 \le j \le k$, any function $f_j$ from $(\mathbb{Z}/p)^{j-1}$ to $\mathbb{Z}/p$, let

$$g(x_1, \dots, x_k) = \bigl( x_1 + f_1,\ x_2 + f_2(x_1),\ x_3 + f_3(x_1, x_2),\ \dots,\ x_k + f_k(x_1, \dots, x_{k-1}) \bigr),$$

with digits added modulo $p$. Call such a map *triangular*. The triangular maps form a subgroup $W_k$ of $S_{p^k}$ of order $p^{1 + p + \dots + p^{k-1}}$, which is the largest power of $p$ dividing $(p^k)!$. So $W_k$ is a Sylow $p$-subgroup of $S_{p^k}$. For $k = 1$ it is the cyclic group generated by the $p$-cycle $x \mapsto x + 1$.

3. *(Block form.)* Split the $p^k$ points into $p$ blocks of $p^{k-1}$ consecutive points: block $t$ is the set of points with leading digit $t$. A permutation lies in $W_k$ exactly when it carries each block onto a block, moving the blocks by a cyclic shift $t \mapsto t + u$, and, reading the last $k - 1$ digits as a point of a block, the map from block $t$ to block $t + u$ is an element $h_t$ of $W_{k-1}$, for each $t$. So $|W_k| = p \cdot |W_{k-1}|^p$ for $k \ge 2$, and $W_k$ is generated by the shift $x \mapsto x + p^{k-1}$ (modulo $p^k$), which moves the blocks round, together with a copy of $W_{k-1}$ acting on block $0$ and fixing the other blocks. In the language of [[grp.products.wreath-product]], $W_k$ is the wreath product of $W_{k-1}$ by a cyclic group of order $p$ in its action on the blocks, and $W_k$ is the $k$-fold iterated wreath product of cyclic groups of order $p$ ([[grp.products.iterated-wreath-of-cp]]).

4. *(General $n$.)* Split the points $1, \dots, n$ into $a_j$ blocks of $p^j$ points for each $j$, in any way. On each block of size $p^j$ with $j \ge 1$, number its points $0, \dots, p^j - 1$ and let a copy of $W_j$ act on it, fixing every point outside the block. The subgroup generated by all these copies is their direct product, of order $p^e$, so it is a Sylow $p$-subgroup of $S_n$. Every Sylow $p$-subgroup of $S_n$ arises in this way from some choice of blocks and numberings.

<!-- unit: kind=theorem id=grp.sylow.sylow-of-sp check=attacked -->
**Theorem (Sylow $p$-subgroups of $S_p$, and Wilson's theorem).** Let $S_p$ act on the points of $\mathbb{Z}/p$.

1. The Sylow $p$-subgroups of $S_p$ are the subgroups generated by a single $p$-cycle. Each has order $p$ and contains exactly $p - 1$ of the $p$-cycles, and two different ones meet only in $e$.
2. $S_p$ has $(p-1)!$ elements that are $p$-cycles, and $n_p(S_p) = (p-2)!$.
3. Let $c$ be the $p$-cycle $x \mapsto x + 1$ and $P = \langle c \rangle$. The centraliser of $c$ is $P$, and the normaliser $N_{S_p}(P)$ is the group of the $p(p-1)$ affine maps $x \mapsto ax + b$ with $a, b \in \mathbb{Z}/p$ and $a \ne 0$.
4. *(Wilson's theorem.)* $(p-1)! \equiv -1 \pmod p$.

<!-- unit: kind=theorem id=grp.sylow.sylow-of-gl check=attacked -->
**Theorem (Sylow $p$-subgroups of $GL_n(\mathbb{F}_q)$ for $q$ a power of $p$).** Let $q$ be a power of $p$, $n \ge 1$ and $G = GL_n(\mathbb{F}_q)$. Let $B = B_n(\mathbb{F}_q)$ be the group of invertible upper triangular matrices and $U = U_n(\mathbb{F}_q)$ the group of upper unitriangular ones ([[grp.linear.triangular-and-diagonal-groups]]). A *complete flag* is a chain $W_1 \subset W_2 \subset \dots \subset W_{n-1}$ of subspaces of $\mathbb{F}_q^n$ with $\dim W_j = j$; a matrix $g$ *fixes* it if $gW_j = W_j$ for every $j$. The *standard flag* is $V_1 \subset \dots \subset V_{n-1}$ with $V_j = \langle e_1, \dots, e_j \rangle$.

1. $|G| = q^{n(n-1)/2} \prod_{i=1}^{n} (q^i - 1)$, the product is not divisible by $p$, and $|U| = q^{n(n-1)/2}$. So $U$ is a Sylow $p$-subgroup of $G$. This part rests on counting alone and uses no Sylow theorem.
2. $N_G(U) = B$.
3. Every Sylow $p$-subgroup of $G$ fixes exactly one complete flag; $U$ fixes the standard flag. Sending a Sylow $p$-subgroup to the flag it fixes is a bijection from $\operatorname{Syl}_p(G)$ onto the set of complete flags, and it carries $gPg^{-1}$ to $g$ applied to the flag of $P$. Hence

$$n_p(G) = \prod_{i=1}^{n} \frac{q^i - 1}{q - 1} = 1 \cdot (1 + q)(1 + q + q^2) \cdots (1 + q + \dots + q^{n-1}) ,$$

the number of complete flags in $\mathbb{F}_q^n$.

<!-- unit: kind=theorem id=grp.sylow.sylow-of-dihedral check=attacked -->
**Theorem (Sylow subgroups of the dihedral groups).** Let $n \ge 3$ and let $D_n$, of order $2n$, be generated by a rotation $r$ of order $n$ and a reflection $s$, with $srs^{-1} = r^{-1}$ ([[grp.zoo.dn]]). Its elements are the $n$ rotations $r^i$, forming the subgroup $R = \langle r \rangle$, and the $n$ reflections $sr^i$, for $0 \le i < n$. Write $n = 2^a k$ with $k$ odd.

1. *(Odd primes.)* Let $p$ be an odd prime dividing $n$, and $p^b$ the largest power of $p$ dividing $n$. Then $D_n$ has exactly one Sylow $p$-subgroup, $\langle r^{n/p^b} \rangle$. It is cyclic of order $p^b$, normal, and it contains every element of $D_n$ whose order is a power of $p$.
2. *(The prime $2$.)* For $0 \le j < k$ let $H_j = \langle r^k, sr^j \rangle$. Then $H_j$ consists of the $2^a$ rotations $r^{kt}$ and the $2^a$ reflections $sr^m$ with $m \equiv j \pmod k$, so $|H_j| = 2^{a+1}$. These $k$ subgroups are all the Sylow $2$-subgroups of $D_n$, so $n_2(D_n) = k$, the largest odd divisor of $n$, and each reflection lies in exactly one of them. $H_j$ is cyclic of order $2$ if $a = 0$, a Klein four-group if $a = 1$, and dihedral of order $2^{a+1}$, isomorphic to $D_{2^a}$, if $a \ge 2$.
3. *(When all are cyclic.)* If $n$ is odd, every Sylow subgroup of $D_n$ is cyclic: the Sylow $2$-subgroups have order $2$, and for an odd prime $p$ the Sylow $p$-subgroup lies in the rotations. If $n$ is even, the Sylow $2$-subgroups are not cyclic.

## Proofs

<!-- unit: kind=proof id=grp.sylow.sylow-of-sn.proof-legendre-and-wreath of=grp.sylow.sylow-of-sn check=attacked -->
**Proof A of the theorem on symmetric groups: count the factors $p$ by divisibility, then nest cyclic shifts in blocks.**

*Idea.* Count the factors $p$ in $n!$ by sorting the numbers $1, \dots, n$ according to the powers of $p$ that divide them. Then build a subgroup with exactly that many factors $p$ in its order by shifting blocks of points inside blocks.

*Step 1: part 1.* For $1 \le m \le n$, $v_p(m)$ is the number of $i \ge 1$ with $p^i \mid m$. So $e = v_p(n!) = \sum_{m=1}^{n} v_p(m)$ counts the pairs $(m, i)$ with $1 \le m \le n$, $i \ge 1$ and $p^i \mid m$. Counting the same pairs by $i$ instead: for each $i$ there are $\lfloor n/p^i \rfloor$ multiples of $p^i$ among $1, \dots, n$. So $e = \sum_{i \ge 1} \lfloor n/p^i \rfloor$. Now write $n = \sum_j a_j p^j$. For $i \ge 1$,

$$\frac{n}{p^i} = \sum_{j \ge i} a_j p^{j-i} + \frac{1}{p^i} \sum_{j < i} a_j p^j , \qquad 0 \le \sum_{j < i} a_j p^j \le \sum_{j<i} (p-1) p^j = p^i - 1 ,$$

so $\lfloor n/p^i \rfloor = \sum_{j \ge i} a_j p^{j-i}$. Summing over $i$ and collecting the terms with the same $j$,

$$e = \sum_{i \ge 1} \sum_{j \ge i} a_j p^{j-i} = \sum_j a_j \left( p^{j-1} + p^{j-2} + \dots + 1 \right) = \sum_j a_j \frac{p^j - 1}{p - 1} = \frac{n - s_p(n)}{p - 1} .$$

*Step 2: $W_k$ is a group.* (i) *Composites.* Let $g$ have data $f_1, \dots, f_k$ and $h$ data $h_1, \dots, h_k$. Put $y = h(x)$, so $y_j = x_j + h_j(x_1, \dots, x_{j-1})$; then $y_1, \dots, y_{j-1}$ depend only on $x_1, \dots, x_{j-1}$. The $j$-th digit of $g(y)$ is $y_j + f_j(y_1, \dots, y_{j-1}) = x_j + h_j(x_1, \dots, x_{j-1}) + f_j(y_1, \dots, y_{j-1})$, which is $x_j$ plus a function of $x_1, \dots, x_{j-1}$. So $gh$ is triangular. (ii) *Inverses.* Given $z = g(x)$, the digits of $x$ are recovered in turn: $x_1 = z_1 - f_1$, then $x_2 = z_2 - f_2(x_1)$, and so on, each $x_j$ being $z_j$ minus a function of $x_1, \dots, x_{j-1}$, which are themselves functions of $z_1, \dots, z_{j-1}$. So $g$ is a bijection of the $p^k$ points, and $g^{-1}$ is triangular. (iii) The identity is triangular, with every $f_j = 0$. So $W_k$ is a subgroup of $S_{p^k}$.

*Step 3: the order of $W_k$.* A triangular map determines its data, since $f_j(x_1, \dots, x_{j-1})$ is the $j$-th digit of $g(x)$ minus $x_j$. The function $f_j$ is any map from a set of $p^{j-1}$ elements to $\mathbb{Z}/p$, so there are $p^{p^{j-1}}$ choices for it. Hence $|W_k| = \prod_{j=1}^{k} p^{p^{j-1}} = p^{1 + p + \dots + p^{k-1}}$. By Step 1 for $n = p^k$, whose only non-zero digit is $a_k = 1$, the largest power of $p$ dividing $(p^k)!$ is $p^{1 + p + \dots + p^{k-1}}$. So $W_k$ is a Sylow $p$-subgroup of $S_{p^k}$ by part (c) of [[grp.sylow.first-facts]].

*Step 4: part 3.* Write a point as $(t, y)$, where $t = x_1$ is its block and $y = (x_2, \dots, x_k)$. A triangular map $g$ sends $(t, y)$ to $(t + f_1, h_t(y))$, where $h_t(y_1, \dots, y_{k-1}) = (y_1 + f_2(t),\ y_2 + f_3(t, y_1),\ \dots)$ is a triangular map on $k - 1$ digits, an element of $W_{k-1}$. Conversely, given $u \in \mathbb{Z}/p$ and elements $h_0, \dots, h_{p-1}$ of $W_{k-1}$, the map $(t, y) \mapsto (t + u, h_t(y))$ is triangular: take $f_1 = u$ and let $f_{j+1}(t, y_1, \dots, y_{j-1})$ be the shift that $h_t$ adds to its $j$-th digit. So $W_k$ is exactly the set of such maps, and there are $p \cdot |W_{k-1}|^p$ of them. For the generators: let $c$ be the shift $(t, y) \mapsto (t + 1, y)$, and for $h \in W_{k-1}$ let $h^{(0)}$ act as $h$ on block $0$ and fix the other blocks. Then $c^t h^{(0)} c^{-t}$ acts as $h$ on block $t$ and fixes the others, so products of these give every map $(t, y) \mapsto (t, h_t(y))$, and composing with a power of $c$ gives every element of $W_k$.

*Step 5: part 4.* Copies of the groups $W_j$ acting on disjoint blocks commute with one another, and an element of the group $P$ they generate is the product of its restrictions to the blocks, each of which lies in the copy on that block. So $P$ is the direct product of the copies and, by Step 3 and Step 1,

$$|P| = \prod_j |W_j|^{a_j} = p^{\sum_j a_j (1 + p + \dots + p^{j-1})} = p^e .$$

So $P$ is a Sylow $p$-subgroup of $S_n$. Every Sylow $p$-subgroup is $\sigma P \sigma^{-1}$ for some $\sigma \in S_n$ ([[grp.sylow.conjugacy]]). Conjugating by $\sigma$ relabels points ([[grp.permutations.conjugacy-is-cycle-type]]): $\sigma P \sigma^{-1}$ is the subgroup built in the same way from the blocks $\sigma(\text{block})$, each numbered by carrying the numbering of the old block across by $\sigma$. $\blacksquare$

*Uses.* [[grp.sylow.first-facts]], [[grp.sylow.conjugacy]], [[grp.permutations.conjugacy-is-cycle-type]], [[grp.cosets.lagrange]].
*Packaging.* Direct: a double count for part 1, then a construction checked against it.

<!-- unit: kind=proof id=grp.sylow.sylow-of-sn.proof-recursion-and-index of=grp.sylow.sylow-of-sn check=attacked -->
**Proof B of the theorem on symmetric groups: the factorial splits into runs as the points split into blocks.**

*Idea.* Cut $(p^k)!$ into $p$ runs of $p^{k-1}$ consecutive factors, just as the points are cut into blocks: each run carries as many factors $p$ as $(p^{k-1})!$, and one extra factor $p$ appears at the very end, matching the one shift of the blocks. For general $n$, the subgroup that keeps every block in place has index prime to $p$, by the binomial congruence.

This proof shares with Proof A the check that $W_k$ is a group and its block form (Steps 2 and 4 there, which use nothing else from Proof A). It replaces the two counts.

*Step 1: the case $n = p^k$.* Let $e_k = v_p((p^k)!)$, with $e_0 = 0$. Write

$$(p^k)! = \prod_{t=0}^{p-1} \ \prod_{m=1}^{p^{k-1}} \left( t p^{k-1} + m \right) .$$

If $m < p^{k-1}$ then $v_p(m) \le k - 2$, so $p^{v_p(m) + 1}$ divides $t p^{k-1}$ but not $m$, and $v_p(tp^{k-1} + m) = v_p(m)$. If $m = p^{k-1}$, the factor is $(t+1) p^{k-1}$, whose exponent is $k - 1$ when $t + 1 < p$ and $k$ when $t = p - 1$. The factors with $t = 0$ are exactly $1, 2, \dots, p^{k-1}$. So each run $t$ contributes $e_{k-1}$, except that the last run contributes one more:

$$e_k = p \, e_{k-1} + 1 .$$

By the block form, $|W_k| = p \cdot |W_{k-1}|^p$ for $k \ge 2$, so $w_k = v_p(|W_k|)$ satisfies $w_k = p\, w_{k-1} + 1$ for $k \ge 2$. For $k = 1$ the definition gives $W_1$ directly: its elements are the maps $x \mapsto x + f_1$ of $\mathbb{Z}/p$, one for each $f_1 \in \mathbb{Z}/p$, and different $f_1$ give different maps (they send $0$ to different points), so $|W_1| = p$ and $w_1 = 1$. The recursion for $k = 1$ gives $e_1 = p e_0 + 1 = 1$, so $w_1 = e_1$. The two sequences obey the same rule from the same start, so $w_k = e_k$ for every $k \ge 1$, by induction on $k$. Hence $W_k$ has the full $p$-power order and is a Sylow $p$-subgroup of $S_{p^k}$ ([[grp.sylow.first-facts]], part (c)).

*Step 2: general $n$.* Choose the blocks as in part 4: $a_j$ blocks of size $p^j$, listed in increasing order of size, $B_1, B_2, \dots$. Let $Y$ be the subgroup of permutations that carry every block onto itself; it is the direct product of the symmetric groups of the blocks, of order $\prod_j ((p^j)!)^{a_j}$. The group $S_n$ acts transitively on the ordered lists of disjoint sets with the sizes of $B_1, B_2, \dots$, and $Y$ is the stabiliser of the list $(B_1, B_2, \dots)$. By [[grp.actions.orbit-stabiliser]], $[S_n : Y]$ is the number of such lists, which, choosing the sets one at a time, is a product of binomial coefficients $\binom{N}{p^j}$: one for each block, with $N$ the number of points not yet used.

Consider the blocks of size $p^j$. When the first of them is chosen, all smaller blocks have been placed, so $N = \sum_{i \ge j} a_i p^i = p^j M$ with $M = a_j + a_{j+1} p + \dots$, and $M \equiv a_j \pmod p$. Choosing one block of size $p^j$ leaves $p^j (M - 1)$ points. By [[grp.sylow.binomial-congruence]], $\binom{p^j M'}{p^j} \equiv M' \pmod p$ for every $M' \ge 1$, so the $a_j$ factors for the blocks of size $p^j$ are congruent to $M, M - 1, \dots, M - a_j + 1$, that is, to $a_j, a_j - 1, \dots, 1$ modulo $p$. None of these is $0$ modulo $p$, because $1 \le a_j \le p - 1$. So $p \nmid [S_n : Y]$, and $n!$ and $|Y|$ have the same $p$-part.

The subgroup $P$ of part 4 lies in $Y$, and it is the direct product of its copies of $W_j$, one on each block of size $p^j$: copies on disjoint blocks commute, and an element of $P$, being a product of elements of the copies, restricts on each block to an element of the copy there and is the product of these restrictions. So $|P| = \prod_j |W_j|^{a_j}$, and by Step 1 each $|W_j|$ is the $p$-part of $(p^j)!$. So $|P|$ is the $p$-part of $\prod_j ((p^j)!)^{a_j} = |Y|$, which is the $p$-part of $n!$, and $P$ is a Sylow $p$-subgroup of $S_n$. Comparing exponents gives the middle expression of part 1, $e = \sum_j a_j (1 + p + \dots + p^{j-1})$, without Legendre's count; the other two expressions follow from it by the arithmetic of Proof A, Step 1. That every Sylow $p$-subgroup has the block form follows from conjugacy as in Proof A. $\blacksquare$

*Uses.* [[grp.sylow.binomial-congruence]], [[grp.actions.orbit-stabiliser]], [[grp.sylow.first-facts]], [[grp.sylow.conjugacy]].
*Packaging.* Induction on $k$ for $S_{p^k}$; then an index computed modulo $p$.

**Comparing the two proofs.** Both build the same subgroup; they differ in how they show that it is large enough. Proof A counts multiples of $p^i$ among $1, \dots, n$ (Legendre's count) and compares with $|W_k|$ by a closed formula. Proof B never counts multiples of $p^i$: it matches the recursion $|W_k| = p |W_{k-1}|^p$ with a recursion for the factorial, run by run, and handles general $n$ by showing that the block stabiliser $Y$ has index prime to $p$. Proof B shows more: any subgroup containing $Y$, such as the stabiliser of the set of blocks, has index prime to $p$ too. Proof A gives the formula $e = \sum_i \lfloor n/p^i \rfloor$ directly, and that is the form to use when $n$ is given in base ten. The two ideas are different: one is a count of divisors, the other a recursion through blocks.

<!-- unit: kind=proof id=grp.sylow.sylow-of-sp.proof-count-p-cycles of=grp.sylow.sylow-of-sp check=attacked -->
**Proof A of the theorem on $S_p$: count the $p$-cycles.**

*Idea.* The elements of order $p$ in $S_p$ are exactly the $p$-cycles, and the Sylow $p$-subgroups share them out in groups of $p - 1$. Divide to get $n_p$, and divide again to get the normaliser.

*Parts 1 and 2.* Since $p! = p \cdot (p-1)!$ and $p$ divides none of $1, \dots, p - 1$, the full power of $p$ in $|S_p|$ is $p$, so the Sylow $p$-subgroups are the subgroups of order $p$. Such a subgroup is cyclic, generated by any of its $p - 1$ elements other than $e$, each of order $p$. The order of a permutation is the least common multiple of its cycle lengths ([[grp.permutations.order-from-cycle-type]]), so a permutation of order $p$ has cycles of length $1$ or $p$ and at least one of length $p$; with only $p$ points, it is a single $p$-cycle. Conversely a $p$-cycle has order $p$. A $p$-cycle can be written uniquely as $(0\ x_1\ x_2\ \dots\ x_{p-1})$, where $x_1, \dots, x_{p-1}$ is an arrangement of the other $p - 1$ points; so there are $(p-1)!$ of them ([[grp.permutations.count-by-cycle-type]]). Two different subgroups of order $p$ meet in a subgroup whose order divides $p$ and is not $p$, so only in $e$. Hence the $(p-1)!$ $p$-cycles fall into disjoint sets of $p - 1$, one for each Sylow $p$-subgroup, and

$$n_p(S_p) = \frac{(p-1)!}{p - 1} = (p - 2)! .$$

*Part 3.* By part 1 of [[grp.sylow.counting]], $|N_{S_p}(P)| = p! / (p-2)! = p(p-1)$. Let $\alpha(x) = ax + b$ with $a \ne 0$. It is a permutation of $\mathbb{Z}/p$, with inverse $y \mapsto a^{-1}(y - b)$, the composite of two such maps is again one, and there are $p(p-1)$ of them. For every $y$,

$$\alpha c \alpha^{-1}(y) = a\bigl(a^{-1}(y - b) + 1\bigr) + b = y + a ,$$

so $\alpha c \alpha^{-1} = c^a \in P$ and $\alpha$ normalises $P$. The $p(p-1)$ affine maps lie in a normaliser with exactly $p(p-1)$ elements, so they are all of it. An element commuting with $c$ normalises $P$, so it is affine with $c^a = c$, that is, $a = 1$: it is a translation $x \mapsto x + b = c^b(x)$. So the centraliser of $c$ is $P$.

*Part 4.* By part 2 of [[grp.sylow.counting]], $(p-2)! = n_p \equiv 1 \pmod p$. Multiplying by $p - 1 \equiv -1$ gives $(p-1)! \equiv -1 \pmod p$. $\blacksquare$

*Uses.* [[grp.permutations.order-from-cycle-type]], [[grp.permutations.count-by-cycle-type]], [[grp.sylow.counting]], [[grp.cosets.lagrange]].
*Packaging.* Direct: count, then compare sizes.

<!-- unit: kind=proof id=grp.sylow.sylow-of-sp.proof-normaliser-from-automorphisms of=grp.sylow.sylow-of-sp check=attacked -->
**Proof B of the theorem on $S_p$: find the normaliser first.**

*Idea.* The normaliser of $P$ acts on $P$ by conjugation; the kernel is the centraliser, which is small, and the image sits in the automorphism group of $P$, of order $p - 1$. That bounds the normaliser, the affine maps fill it, and $n_p$ is its index.

As in Proof A, the Sylow $p$-subgroups have order $p$ and $P = \langle c \rangle$ is one of them. The $p$-cycles form one conjugacy class of $S_p$ ([[grp.permutations.conjugacy-is-cycle-type]]) with $(p-1)!$ elements, so by [[grp.actions.orbit-stabiliser]] for the action by conjugation, the centraliser of $c$ has order $p!/(p-1)! = p$; it contains $P$, so it is $P$. The centraliser of the subgroup $P$ is the centraliser of its generator $c$. By [[grp.homs.n-over-c]], $N_{S_p}(P) / C_{S_p}(P)$ embeds in $\mathrm{Aut}(P)$, which has order $p - 1$ ([[grp.homs.aut-of-cyclic]]). So $|N_{S_p}(P)| \le p(p-1)$. The $p(p-1)$ affine maps normalise $P$ (the computation in Proof A), so they are the whole normaliser. By part 1 of [[grp.sylow.counting]], $n_p = p! / (p(p-1)) = (p-2)!$, and Wilson's theorem follows as in Proof A. Part 1 of the theorem, that the Sylow subgroups are generated by $p$-cycles and meet only in $e$, is as in Proof A. $\blacksquare$

*Uses.* [[grp.permutations.conjugacy-is-cycle-type]], [[grp.actions.orbit-stabiliser]], [[grp.homs.n-over-c]], [[grp.homs.aut-of-cyclic]], [[grp.sylow.counting]].
*Packaging.* Direct: an upper bound met by an explicit subgroup.

**Comparing the two proofs.** Proof A goes from elements to subgroups to the normaliser: it counts $p$-cycles, divides by $p - 1$ to get $n_p$, and only then finds the normaliser as an index. Proof B goes the other way: it bounds the normaliser through automorphisms and gets $n_p$ as its index. Proof A needs the fact that two different subgroups of prime order meet only in $e$; Proof B needs the class of $c$ and the automorphism group of a cyclic group. Proof B generalises to any group in which a Sylow subgroup is cyclic and its own centraliser: the normaliser then has order at most $|P|$ times the order of $\mathrm{Aut}(P)$. Both get Wilson's theorem from the same congruence $n_p \equiv 1$.

<!-- unit: kind=proof id=grp.sylow.sylow-of-gl.proof-order-count of=grp.sylow.sylow-of-gl check=attacked -->
**Proof A of the theorem on $GL_n$: count bases, then read the flag off $U$.**

*Idea.* Count invertible matrices column by column; the power of $p$ comes only from the sizes of the subspaces a new column must avoid, and the unitriangular matrices have exactly that power. For the normaliser, $U$ determines the standard flag through the subspaces that products of the matrices $u - I$ reach, so anything normalising $U$ fixes that flag.

*Part 1.* A matrix is invertible exactly when its columns form a basis. Choose the columns in turn: the $(i+1)$-th may be any vector outside the span of the first $i$, a subspace with $q^i$ vectors, so there are $q^n - q^i$ choices ([[grp.linear.order-of-gl]]). Hence

$$|G| = \prod_{i=0}^{n-1} (q^n - q^i) = \prod_{i=0}^{n-1} q^i \left(q^{n-i} - 1\right) = q^{n(n-1)/2} \prod_{j=1}^{n} (q^j - 1) .$$

Since $p$ divides $q$, each $q^j - 1$ with $j \ge 1$ is $-1$ modulo $p$, so $p$ does not divide the product, and the full power of $p$ in $|G|$ is $q^{n(n-1)/2}$. A unitriangular matrix is determined by its $n(n-1)/2$ entries above the diagonal, which may be any elements of $\mathbb{F}_q$, so $|U| = q^{n(n-1)/2}$. By part (c) of [[grp.sylow.first-facts]], $U$ is a Sylow $p$-subgroup. Nothing here uses a Sylow theorem: part (c) of the first facts rests on Lagrange's theorem alone.

*Part 2.* By [[grp.linear.unitriangular-normal-in-triangular]], $U$ is the kernel of the homomorphism from $B$ sending a matrix to its diagonal entries, so $U$ is normal in $B$ and $B \le N_G(U)$. Conversely, let $g \in N_G(U)$. Let $\mathcal{N}$ be the set of matrices $u - I$ with $u \in U$, the strictly upper triangular matrices. For $1 \le j \le n$ let $X_j$ be the set of all vectors $N_1 N_2 \cdots N_j v$ with $N_1, \dots, N_j \in \mathcal{N}$ and $v \in \mathbb{F}_q^n$, and put $V_0 = 0$, $V_n = \mathbb{F}_q^n$.

*Claim: $X_j = V_{n-j}$.* A strictly upper triangular matrix carries $V_i$ into $V_{i-1}$ for each $i \ge 1$, so $X_j \subseteq V_{n-j}$. For the other inclusion, let $w \in V_{n-j}$ with $j \le n - 1$. Let $E_{a,b}$ be the matrix with $1$ in row $a$ and column $b$ and $0$ elsewhere, so $E_{a,a+1} e_{a+1} = e_a$. Take $N_1$ to be the matrix whose column $n - j + 1$ is $w$ and whose other entries are $0$; it is strictly upper triangular because $w$ has non-zero entries only in rows $1, \dots, n - j$. Take $N_2 \cdots N_j = E_{n-j+1, n-j+2} \cdots E_{n-1, n}$, a product of $j - 1$ such matrices, and $v = e_n$. Then $N_2 \cdots N_j e_n = e_{n-j+1}$ and $N_1 e_{n-j+1} = w$. For $j = n$ both sides are $\lbrace 0 \rbrace$.

Since $g u g^{-1} \in U$ for every $u \in U$, we have $g N g^{-1} \in \mathcal{N}$ for every $N \in \mathcal{N}$, and

$$g \, N_1 N_2 \cdots N_j v = (g N_1 g^{-1}) (g N_2 g^{-1}) \cdots (g N_j g^{-1}) (g v) \in X_j .$$

So $g X_j \subseteq X_j$, and since $g$ is injective and $X_j$ is finite, $g V_{n-j} = V_{n-j}$ for every $j$. A matrix that maps every $V_i$ into itself is upper triangular ([[grp.linear.triangular-and-diagonal-groups]], the flag description). So $g \in B$, and $N_G(U) = B$.

*Part 3.* By part 1 of [[grp.sylow.counting]], $n_p(G) = [G : B]$. An invertible upper triangular matrix has $q - 1$ choices for each diagonal entry and $q$ for each entry above it, so $|B| = (q-1)^n q^{n(n-1)/2}$ and

$$[G : B] = \frac{\prod_{j=1}^{n} (q^j - 1)}{(q - 1)^n} = \prod_{j=1}^{n} \frac{q^j - 1}{q - 1} .$$

$G$ acts on complete flags. The action is transitive: given a flag $W_1 \subset \dots \subset W_{n-1}$, choose $w_j \in W_j$ outside $W_{j-1}$ (with $W_0 = 0$, $W_n = \mathbb{F}_q^n$); the matrix with columns $w_1, \dots, w_n$ carries the standard flag to the given one. The stabiliser of the standard flag is $B$, by the flag description. So the number of complete flags is $[G : B] = n_p(G)$ ([[grp.actions.orbit-stabiliser]]). For the bijection, send $gUg^{-1}$ to $g$ applied to the standard flag. This is well defined and injective because $gUg^{-1} = hUh^{-1}$ if and only if $h^{-1}g \in N_G(U) = B$, if and only if $g$ and $h$ carry the standard flag to the same flag. It is onto because the action on flags is transitive, every Sylow $p$-subgroup is some $gUg^{-1}$ ([[grp.sylow.conjugacy]]), and it carries $hPh^{-1}$ to $h$ applied to the flag of $P$. Finally $U$ fixes no other flag: if $U$ fixes $hF_0$, where $F_0$ is the standard flag, then $U \le hBh^{-1}$, a group in which $hUh^{-1}$ is a normal Sylow $p$-subgroup; by [[grp.sylow.normal-iff-unique]] it contains every $p$-subgroup of $hBh^{-1}$, so $U = hUh^{-1}$, $h \in B$ and $hF_0 = F_0$. Conjugating, each $gUg^{-1}$ fixes exactly one flag. $\blacksquare$

*Uses.* [[grp.linear.order-of-gl]], [[grp.sylow.first-facts]], [[grp.linear.unitriangular-normal-in-triangular]], [[grp.linear.triangular-and-diagonal-groups]], [[grp.sylow.counting]], [[grp.sylow.conjugacy]], [[grp.sylow.normal-iff-unique]], [[grp.actions.orbit-stabiliser]].
*Packaging.* Direct: a count, then two inclusions, then an index.

<!-- unit: kind=proof id=grp.sylow.sylow-of-gl.proof-flag-stabiliser of=grp.sylow.sylow-of-gl check=attacked -->
**Proof B of the theorem on $GL_n$: a $p$-group fixes a flag.**

*Idea.* A group of $p$-power order acting on $\mathbb{F}_q^n$, a set of $q^n$ vectors, fixes a non-zero vector, because the number of fixed vectors is $0$ modulo $p$ and $0$ is one of them; passing to quotient spaces, it fixes a whole complete flag. The stabiliser of a flag is a conjugate of $B$, whose $p$-subgroups all lie in the conjugate of $U$. The order of $G$ comes out as the number of flags times $|B|$, so no basis is counted; and no Sylow theorem is used, under either formulation of the definition of a Sylow $p$-subgroup ([[grp.sylow.sylow-subgroup]]).

*Step 1: every $p$-subgroup $Q$ of $G$ fixes a complete flag.* By induction on $n$. For $n = 1$ a complete flag is the empty chain, and there is nothing to prove. Let $n \ge 2$. $Q$ acts on the $q^n$ vectors of $V = \mathbb{F}_q^n$. By [[grp.actions.fixed-point-congruence]], the number of vectors fixed by every element of $Q$ is congruent to $q^n \equiv 0$ modulo $p$. The zero vector is fixed, so at least $p \ge 2$ vectors are fixed; let $v \ne 0$ be one, and $W_1 = \langle v \rangle$. Each $g \in Q$ carries $W_1$ to itself, so it acts on the quotient space $V/W_1$, of dimension $n - 1$, by $w + W_1 \mapsto gw + W_1$. The image of $Q$ in the group of invertible linear maps of $V/W_1$ has order dividing $|Q|$, so it is a $p$-group, and by induction it fixes a complete flag of $V/W_1$. The preimages in $V$ of its subspaces, together with $W_1$, form a complete flag of $V$ fixed by $Q$.

*Step 2: $U$ fixes only the standard flag.* By induction on $n$; for $n = 1$ there is only the empty flag. Let $n \ge 2$ and let $W_1 \subset \dots$ be a complete flag fixed by $U$, with $W_1 = \langle v \rangle$. For $u \in U$, $uv = \lambda v$ for some $\lambda \in \mathbb{F}_q$. Let $m$ be the largest index with $v_m \ne 0$. The $m$-th entry of $uv$ is $v_m + \sum_{t > m} u_{mt} v_t = v_m$, so $\lambda = 1$: every $u \in U$ fixes $v$. For $1 \le i \le n - 1$, let $E_{i,i+1}$ be the matrix with $1$ in row $i$ and column $i + 1$ and $0$ elsewhere; the matrix $u = I + E_{i,i+1}$ lies in $U$ and $uv - v = v_{i+1} e_i$, so $v_{i+1} = 0$. Hence $v \in \langle e_1 \rangle$ and $W_1 = V_1$. On $V / V_1$, with the basis given by the images of $e_2, \dots, e_n$, the matrices of $U$ act as all the upper unitriangular $(n-1) \times (n-1)$ matrices (delete the first row and column). By induction, the images of $W_2, \dots, W_{n-1}$ form the standard flag of $V/V_1$, so $W_j = V_j$ for every $j$.

*Step 3: counting flags, and part 1.* $G$ acts on the complete flags by $g \cdot (W_1 \subset \dots \subset W_{n-1}) = (gW_1 \subset \dots \subset gW_{n-1})$. The action is transitive. Given a complete flag $W_1 \subset \dots \subset W_{n-1}$, put $W_0 = 0$ and $W_n = \mathbb{F}_q^n$, and choose $w_j \in W_j$ outside $W_{j-1}$ for $1 \le j \le n$. By induction on $j$, the vectors $w_1, \dots, w_j$ are linearly independent and span $W_j$: $w_j$ is not in $W_{j-1}$, the span of the earlier ones, and $W_j$ has dimension $j$. So the matrix $h$ with columns $w_1, \dots, w_n$ is invertible, and since $h e_i = w_i$ it carries $V_j$ onto $W_j$ for every $j$: it carries the standard flag $F_0$ to the given one. The stabiliser of $F_0$ is $B$, by the flag description ([[grp.linear.triangular-and-diagonal-groups]]). So, by [[grp.actions.orbit-stabiliser]], $|G|$ is the number of complete flags times $|B|$.

The number of complete flags of an $n$-dimensional space over $\mathbb{F}_q$ is $\prod_{i=1}^{n} (q^i - 1)/(q - 1)$, by induction on $n$. For $n = 1$ there is one flag, the empty chain, and the product is $1$. For $n \ge 2$: the line $W_1$ may be any of the $(q^n - 1)/(q - 1)$ lines, since each line holds $q - 1$ of the $q^n - 1$ non-zero vectors. A subspace containing $W_1$ is the preimage of its image in $V/W_1$, so the complete flags of $V$ that begin with a given $W_1$ correspond to the complete flags of $V/W_1$, a space of dimension $n - 1$; by induction there are $\prod_{i=1}^{n-1} (q^i - 1)/(q - 1)$ of them.

An upper triangular matrix is invertible exactly when its diagonal entries are non-zero, since its determinant is their product; so $|B| = (q - 1)^n q^{n(n-1)/2}$, with $q - 1$ choices for each diagonal entry and $q$ for each entry above the diagonal. Hence

$$|G| = \prod_{i=1}^{n} \frac{q^i - 1}{q - 1} \cdot (q - 1)^n q^{n(n-1)/2} = q^{n(n-1)/2} \prod_{i=1}^{n} (q^i - 1) .$$

Each $q^i - 1$ with $i \ge 1$ is $-1$ modulo $p$, so the full power of $p$ in $|G|$ is $q^{n(n-1)/2}$. That is $|U|$, since the $n(n-1)/2$ entries of a unitriangular matrix above the diagonal are free. So $U$ is a Sylow $p$-subgroup ([[grp.sylow.first-facts]], part (c)), and part 1 is proved.

*Step 4: every $p$-subgroup of $B$ lies in $U$.* Let $Q \le B$ have $p$-power order. The homomorphism $\delta$ from $B$ to its diagonal entries has kernel $U$ ([[grp.linear.unitriangular-normal-in-triangular]]) and takes values in a group of order $(q - 1)^n$, which is prime to $p$. The order of $\delta(Q)$ divides $|Q|$, a power of $p$, and $(q-1)^n$, so $\delta(Q)$ is trivial and $Q \le U$. (This also shows directly that $U$ is contained in no larger $p$-subgroup, a Sylow $p$-subgroup in the sense of formulation A: a $p$-subgroup containing $U$ fixes a complete flag by Step 1, which $U$ then fixes too, so by Step 2 it is $F_0$; the $p$-subgroup lies in $B$, hence in $U$. The rest of the proof does not need this remark.)

*Step 5: all the Sylow $p$-subgroups, their number and the normaliser.* Let $P$ be any Sylow $p$-subgroup. By Step 1, $P$ fixes some complete flag, which is $gF_0$ for some $g \in G$ by the transitivity in Step 3. Then $g^{-1} P g$ fixes $F_0$, so it lies in $B$, and by Step 4 in $U$. So $g^{-1} P g = U$, whichever formulation of the definition is used: in formulation B, $g^{-1}Pg$ has the full $p$-power order, which by Step 3 is $|U|$; in formulation A, $g^{-1}Pg$ is a maximal $p$-subgroup (if a $p$-subgroup $Q$ contains it, then $gQg^{-1}$ is a $p$-subgroup containing $P$, so it is $P$, and $Q = g^{-1}Pg$), and it lies in the $p$-subgroup $U$. So $P = gUg^{-1}$. A flag $F$ is fixed by $gUg^{-1}$ exactly when $g^{-1}F$ is fixed by $U$, so by Step 2 $P$ fixes exactly one flag, $gF_0$. So sending $P$ to the flag it fixes is well defined; it carries $hPh^{-1}$ to $h$ applied to that flag; it is onto, since $gF_0$ is the flag of $gUg^{-1}$; and it is injective, since the argument just given shows that a Sylow subgroup fixing $gF_0$ equals $gUg^{-1}$. So $n_p(G)$ is the number of complete flags, the product found in Step 3. Taking $P = U$: $hUh^{-1}$ is the Sylow subgroup whose flag is $hF_0$, so $hUh^{-1} = U$ exactly when $hF_0 = F_0$, that is, when $h \in B$. So $N_G(U) = B$. $\blacksquare$

*Uses.* [[grp.actions.fixed-point-congruence]], [[grp.actions.orbit-stabiliser]], [[grp.linear.triangular-and-diagonal-groups]], [[grp.linear.unitriangular-normal-in-triangular]], [[grp.sylow.first-facts]], [[grp.cosets.lagrange]] (in Steps 1 and 4), [[grp.sylow.sylow-subgroup]] (both formulations, in Step 5).
*Packaging.* Induction on $n$ in Steps 1 and 2 and in the count of flags; then direct.

**Comparing the two proofs.** Proof A counts ordered bases to get $|G|$, uses the counting theorem and conjugacy, and reaches the flags last, as the cosets of $B$. Proof B starts from the flags: it gets $|G|$ as the number of flags times $|B|$, and from the fixed-point congruence it shows that every $p$-subgroup lies in a conjugate of $U$, so that every Sylow $p$-subgroup is conjugate to $U$ (conjugacy, proved here directly for this group) and $n_p$ is the number of flags. It uses no Sylow theorem, under either formulation of the definition. Proof B shows more: Steps 1, 3 and 4 say that every $p$-subgroup of $GL_n(\mathbb{F}_q)$ is conjugate to a subgroup of $U$ (it fixes a complete flag $gF_0$, so it lies in $gBg^{-1}$ and hence in $gUg^{-1}$), which with Cayley's theorem and permutation matrices embeds every finite $p$-group in some $U_N(\mathbb{F}_p)$. The embedding proof of existence, [[grp.sylow.existence.proof-embed-in-gl]], needs only part 1, a subgroup of $GL_N(\mathbb{F}_p)$ of the full $p$-power order, and it makes the count of bases itself. Both proofs here get part 1 without any Sylow theorem (Proof A by counting bases, Proof B by counting flags), so neither depends on that existence proof, and there is no circle. The two ideas are different: a count of bases against a fixed-point congruence and a count of flags.

<!-- unit: kind=proof id=grp.sylow.sylow-of-dihedral.proof-conjugate-by-rotations of=grp.sylow.sylow-of-dihedral check=attacked -->
**Proof A of the theorem on dihedral groups: write one Sylow $2$-subgroup down and conjugate it.**

*Idea.* Odd primes live in the cyclic group of rotations. For $p = 2$, write down one subgroup of the full order; conjugating by a rotation shifts the indices of its reflections by an even number, and since $k$ is odd that reaches every residue modulo $k$.

From $srs^{-1} = r^{-1}$ we get $r^i s = s r^{-i}$, so $(sr^i)^2 = s r^i s r^i = r^{-i} r^i = e$: every reflection has order $2$. Also $|D_n| = 2n = 2^{a+1} k$.

*Part 1.* Let $p$ be odd. The largest power of $p$ dividing $2n$ is $p^b$. An element of order a power of $p$ other than $e$ has odd order, so it is not a reflection; it lies in $R$. The cyclic group $R$ of order $n$ has exactly one subgroup of each order dividing $n$ ([[grp.foundations.subgroups-of-cyclic]]); so an element of $R$ of order $p^c$ generates the subgroup of order $p^c$, which lies in the subgroup $\langle r^{n/p^b} \rangle$ of order $p^b$ (that one has a subgroup of order $p^c$, and there is only one in $R$). So $\langle r^{n/p^b} \rangle$ contains every element of $p$-power order, hence every $p$-subgroup, and has the full order. It is the only Sylow $p$-subgroup, and it is normal ([[grp.sylow.normal-iff-unique]]). It is cyclic.

*Part 2.* $H_j$ as a set: let $X_j$ be the set of the rotations $r^{kt}$ with $0 \le t < 2^a$ and the reflections $sr^m$ with $m \equiv j \pmod k$. The class of an exponent modulo $k$ makes sense because $k$ divides $n$. $X_j$ is closed under multiplication: $r^{kt} r^{kt'} = r^{k(t+t')}$; $r^{kt} \cdot sr^m = s r^{m - kt}$ and $sr^m \cdot r^{kt} = sr^{m + kt}$, with $m \pm kt \equiv j$; and $sr^m \cdot sr^{m'} = r^{m' - m}$ with $m' - m \equiv 0 \pmod k$, a power of $r^k$. A non-empty finite subset closed under multiplication is a subgroup. It has $n/k = 2^a$ rotations and $2^a$ reflections, so $|X_j| = 2^{a+1}$, the full power of $2$ in $2n$, and $X_j$ is a Sylow $2$-subgroup. It contains $r^k$ and $sr^j$, and these generate it, since $sr^j \cdot r^{kt} = sr^{j + kt}$ gives every reflection in $X_j$; so $X_j = H_j$.

Conjugation: $r^i \cdot sr^m \cdot r^{-i} = s r^{m - 2i}$ and $r^i$ commutes with $r^{kt}$, so $r^i H_j r^{-i} = H_{j - 2i}$, the index read modulo $k$. Also $s \cdot sr^m \cdot s^{-1} = r^m s = s r^{-m}$, so $s H_j s^{-1} = H_{-j}$. Since $k$ is odd, $2$ is invertible modulo $k$, so for every $j$ some $i$ has $-2i \equiv j \pmod k$, and $H_j$ is a conjugate of $H_0$. The $H_j$ are different from one another, since $sr^j$ lies in $H_{j'}$ only when $j' \equiv j$. Every conjugate of $H_0$ is one of them, by the two formulas. By [[grp.sylow.conjugacy]] every Sylow $2$-subgroup is a conjugate of $H_0$, so they are exactly $H_0, \dots, H_{k-1}$, and $n_2 = k$. The reflection $sr^m$ lies in $H_j$ exactly when $j \equiv m \pmod k$: in exactly one.

The isomorphism type: if $a = 0$, $H_j = \lbrace e, sr^j \rbrace$ is cyclic of order $2$. If $a = 1$, $H_j = \lbrace e, r^{n/2}, sr^j, sr^{j + n/2} \rbrace$; each element other than $e$ has order $2$, so the product of two different ones of them is the third (it is not $e$ and not either factor), and $H_j$ is a Klein four-group. If $a \ge 2$, $H_j$ is the subgroup of [[grp.zoo.dn-subgroups]] generated by $r^k$ and $sr^j$, which is dihedral of order $2n/k = 2^{a+1}$, isomorphic to $D_{2^a}$.

*Part 3.* If $n$ is odd then $a = 0$, the Sylow $2$-subgroups have order $2$ and are cyclic, and by part 1 every Sylow $p$-subgroup for odd $p$ is cyclic. If $n$ is even then $a \ge 1$ and $H_j$ contains the two different elements $r^{n/2}$ and $sr^j$ of order $2$; a cyclic group has at most one element of order $2$, so $H_j$ is not cyclic. $\blacksquare$

*Uses.* [[grp.foundations.subgroups-of-cyclic]], [[grp.sylow.normal-iff-unique]], [[grp.sylow.first-facts]], [[grp.sylow.conjugacy]], [[grp.zoo.dn-subgroups]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.sylow.sylow-of-dihedral.proof-partition-the-reflections of=grp.sylow.sylow-of-dihedral check=attacked -->
**Proof B of part 2: the Sylow $2$-subgroups share out the reflections.**

*Idea.* A Sylow $2$-subgroup is too large to consist of rotations, and it meets the rotations in their only subgroup of order $2^a$. So it is determined by any one of its reflections, and the Sylow $2$-subgroups cut the $n$ reflections into sets of $2^a$. No conjugation is needed.

Let $P$ be a Sylow $2$-subgroup; it has order $2^{a+1}$ ([[grp.sylow.maximal-has-full-order]]). The intersection $P \cap R$ is a subgroup of $R$ of $2$-power order, so its order divides $n$ and is at most $2^a$. On the other hand $P \cap R$ is the kernel of the homomorphism from $P$ to $D_n / R$, a group of order $2$ ($R$ has index $2$, so it is normal), so $[P : P \cap R] \le 2$ and $|P \cap R| \ge 2^a$. Hence $|P \cap R| = 2^a$: $P \cap R$ is the unique subgroup of $R$ of order $2^a$ ([[grp.foundations.subgroups-of-cyclic]]), namely $\langle r^k \rangle$, and $P$ has elements outside $R$, that is, reflections. If $t = sr^j$ is one of them, then $P = (P \cap R) \cup t (P \cap R)$, the two cosets of a subgroup of index $2$, and $t \cdot r^{kc} = sr^{j + kc}$. So $P$ is the set $H_j$ of the theorem, and the reflections of $P$ are exactly the $sr^m$ with $m \equiv j \pmod k$. In particular $P$ is determined by any one of its reflections, two different Sylow $2$-subgroups have no reflection in common, and each has $2^a$ reflections.

Each $H_j$ is a subgroup of order $2^{a+1}$ (the closure check of Proof A), hence a Sylow $2$-subgroup, so every reflection $sr^m$ lies in one, namely $H_{m \bmod k}$. So the $n$ reflections are split into the disjoint reflection sets of the Sylow $2$-subgroups, each of size $2^a$, and $n_2 = n / 2^a = k$. $\blacksquare$

*Uses.* [[grp.sylow.maximal-has-full-order]], [[grp.foundations.subgroups-of-cyclic]], [[grp.sylow.first-facts]].
*Packaging.* Direct: a partition into equal pieces.

**Comparing the two proofs of part 2.** Proof A uses the conjugacy theorem and computes how $D_n$ moves its Sylow $2$-subgroups: the rotation $r$ sends $H_j$ to $H_{j-2}$, a single cycle of length $k$ on the $k$ subgroups. Proof B uses neither conjugacy nor the counting theorem, only the order of a Sylow subgroup and the subgroup of rotations of index $2$; it shows directly that each reflection lies in exactly one Sylow $2$-subgroup. Proof B carries over to any group with a cyclic normal subgroup of index $2$ whose elements outside it all have order $2$; Proof A carries over wherever the conjugation action can be computed.

## Examples and false neighbours

<!-- unit: kind=example id=grp.sylow.eg-a5 check=attacked,script -->
**Example (the Sylow subgroups of $A_5$).** $|A_5| = 60 = 2^2 \cdot 3 \cdot 5$. By cycle type ([[grp.permutations.count-by-cycle-type]]), $A_5$ has, besides $e$, $15$ elements $(a\,b)(c\,d)$ of order $2$, $20$ three-cycles and $24$ five-cycles.

*$p = 2$, through a normaliser.* Let $V$ consist of $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$; it is a subgroup of order $4$ (each non-identity element has order $2$ and the product of two of them is the third), so it is a Sylow $2$-subgroup. By the counting theorem the possible values are the odd divisors of $15$: $n_2 \in \lbrace 1, 3, 5, 15 \rbrace$. Let $A$ be the set of even permutations fixing the point $5$, a subgroup of order $12$. Conjugating $(a\,b)(c\,d)$ by $\sigma \in A$ gives $(\sigma(a)\,\sigma(b))(\sigma(c)\,\sigma(d))$ ([[grp.permutations.conjugacy-is-cycle-type]]), again a product of two disjoint transpositions on the points $1, 2, 3, 4$; so $\sigma V \sigma^{-1} = V$ and $A \le N_{A_5}(V)$. So $|N_{A_5}(V)|$ is a multiple of $12$ that divides $60$: it is $12$ or $60$. It is not $60$, since $V$ is not normal: with $c = (1\,2\,3\,4\,5)$,

$$c \, (1\,2)(3\,4) \, c^{-1} = (2\,3)(4\,5) \notin V .$$

So $N_{A_5}(V) = A$, of order $12$, and $n_2 = 60/12 = 5$ by part 1 of [[grp.sylow.counting]]. The five Sylow $2$-subgroups are the conjugates of $V$, one for each choice of the point left out, and the normaliser of each is the even permutations of the other four points, a copy of $A_4$.

*$p = 3$.* A subgroup of order $3$ is generated by a $3$-cycle and holds two of them, and two different subgroups of order $3$ meet only in $e$. So $n_3 = 20 / 2 = 10$, and the normaliser of $\langle (1\,2\,3) \rangle$ has order $6$; it is $\langle (1\,2\,3), (1\,2)(4\,5) \rangle$, since $(1\,2)(4\,5)$ conjugates $(1\,2\,3)$ to $(2\,1\,3) = (1\,3\,2)$.

*$p = 5$.* In the same way $n_5 = 24/4 = 6$, and the normaliser of $\langle c \rangle$ has order $10$; it is $\langle c, (2\,5)(3\,4) \rangle$, since $(2\,5)(3\,4)$ conjugates $c$ to $(1\,5\,4\,3\,2) = c^{-1}$.

*The element count.* An element $(a\,b)(c\,d)$ moves exactly the four points $a, b, c, d$, so it lies in the Sylow $2$-subgroup belonging to those four points and in no other; the five Sylow $2$-subgroups meet only in $e$. So

$$1 + \underbrace{5 \cdot 3}_{\text{order } 2} + \underbrace{10 \cdot 2}_{\text{order } 3} + \underbrace{6 \cdot 4}_{\text{order } 5} = 1 + 15 + 20 + 24 = 60 :$$

every element of $A_5$ lies in a Sylow subgroup, and every element other than $e$ in exactly one.

<!-- unit: kind=example id=grp.sylow.eg-gl2-f3 check=attacked,script -->
**Example (the Sylow subgroups of $GL_2(\mathbb{F}_3)$).** $|G| = 48 = 2^4 \cdot 3$ for $G = GL_2(\mathbb{F}_3)$.

*$p = 3$.* The pair found the four Sylow $3$-subgroups $P_L$, one for each line $L$, with the stabiliser of $L$ (of order $12$) as normaliser. This is the theorem on $GL_n$ for $n = 2$, $q = 3$: a complete flag in the plane is a line, and $n_3 = (3^2 - 1)/(3 - 1) = 4$.

*$p = 2$, through the action on lines.* The four lines are $L_1 = \langle e_1 \rangle$, $L_2 = \langle e_2 \rangle$, $L_3 = \langle e_1 + e_2 \rangle$ and $L_4 = \langle e_1 - e_2 \rangle$. Each matrix permutes them, giving a homomorphism $\lambda$ from $G$ to the symmetric group of the four lines. Its kernel is the set of matrices carrying every line to itself, the scalars $\pm I$ ([[grp.linear.kernel-on-lines]]). So $|\lambda(G)| = 48 / 2 = 24$, and $\lambda$ is onto a copy of $S_4$. The subgroup $Z = \lbrace I, -I \rbrace$ is a normal $2$-subgroup, so it lies in every Sylow $2$-subgroup ([[grp.sylow.p-core]]). By [[grp.homs.correspondence]], taking preimages under $\lambda$ matches the subgroups of $S_4$ with the subgroups of $G$ that contain $Z$, doubling orders. So the Sylow $2$-subgroups of $G$, of order $16$, are the preimages of the subgroups of order $8$ of the symmetric group of the lines, and by Case 1 of the pair these are the stabilisers of the three splittings of the four lines into two pairs. Hence $n_2(G) = 3$, and $N_G(S) = S$ for each Sylow $2$-subgroup $S$, since $48 / 3 = 16$.

For the splitting $L_1 L_2 \mid L_3 L_4$ the Sylow $2$-subgroup $S$ consists of the $16$ matrices that keep it. Eight are the matrices with one entry $\pm 1$ in each row and each column and $0$ elsewhere: they carry the pair $L_1, L_2$ to itself, and since they send $e_1 + e_2$ to $\pm e_1 \pm e_2$ they carry the pair $L_3, L_4$ to itself. The other eight are their products with

$$w = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}, \qquad w e_1 = e_1 + e_2, \quad w e_2 = e_1 - e_2 ,$$

which exchanges the two pairs. The group $S$ is not abelian and is not dihedral. The matrix

$$x = \begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}$$

lies in $S$ (it sends $e_1$ to $e_1 - e_2$ and $e_2$ to $e_1 + e_2$) and has order $8$; with $h = \mathrm{diag}(1, -1)$ we have $h x h^{-1} = x^3$, and $S = \langle x, h \rangle$. The centre of $S$ is $Z$, and $S$ has five elements of order $2$, where a dihedral group of order $16$ has nine. A group of order $16$ generated by $x$ of order $8$ and $h$ of order $2$ with $hxh^{-1} = x^3$ is called *semidihedral*.

<!-- unit: kind=false-statement id=grp.sylow.false-unitriangular-for-other-primes check=attacked,script -->
**False: "for every prime $r$ dividing $|GL_n(\mathbb{F}_q)|$, a Sylow $r$-subgroup of $GL_n(\mathbb{F}_q)$ can be found inside the unitriangular group."**

*Why it is tempting.* The unitriangular group is the first subgroup of $GL_n(\mathbb{F}_q)$ that one writes down, it is a Sylow subgroup, and the embedding proof of existence ([[grp.sylow.existence.proof-embed-in-gl]]) gets Sylow subgroups of every finite group out of it.

*Witness.* $GL_2(\mathbb{F}_3)$ and $r = 2$. The unitriangular group has order $3$, while the Sylow $2$-subgroups have order $16$ (previous example). None of them lies even in the upper triangular group $B$, which has order $12$. A smaller witness: $GL_2(\mathbb{F}_2)$ has order $6$ and $r = 3$, while its unitriangular group has order $2$; and in $GL_1(\mathbb{F}_3)$, of order $2$, the unitriangular group is trivial.

*Where the argument fails.* Part 1 of the theorem on $GL_n$ rests on the factors $q^j - 1$ being prime to the characteristic $p$. For another prime $r$ they carry the whole $r$-part of the order: in $GL_2(\mathbb{F}_3)$, $(3 - 1)(3^2 - 1) = 16$. And the embedding proof uses $GL_N(\mathbb{F}_p)$ with $p$ the prime of the Sylow subgroup sought; a different prime needs a different field.

<!-- unit: kind=false-statement id=grp.sylow.false-sylow-2-of-sn-is-dihedral check=attacked,script -->
**False: "for every $n \ge 4$, the Sylow $2$-subgroups of $S_n$ are dihedral."**

*Why it is tempting.* In $S_4$ the Sylow $2$-subgroups are the symmetry groups of squares (the pair), and in $S_5$, since $5 = 4 + 1$, they are the same groups acting on four of the five points.

*Witness.* $S_6$. Here $v_2(720) = 4$ and, since $6 = 4 + 2$, a Sylow $2$-subgroup is $W_2 \times W_1$: the symmetries of a square on the points $1, 2, 3, 4$, times $\langle (5\,6) \rangle$, a group of order $16$ isomorphic to $D_4 \times C_2$. A dihedral group of order $16$ contains a rotation of order $8$. An element of $S_6$ of order $8$ would need a cycle of length $8$ ([[grp.permutations.order-from-cycle-type]]), so $S_6$ has none, and its Sylow $2$-subgroups are not dihedral. (Their centre has order $4$, that of the dihedral group of order $16$ has order $2$.) $S_6$ is the least witness, since $S_4$ and $S_5$ satisfy the statement. The same holds for $S_7$, and for $S_8$, where the Sylow $2$-subgroup $W_3$ has order $2^7 = 128$ and a dihedral group of that order has an element of order $64$, while the elements of $S_8$ have order at most $15$.

*No $n \ge 6$ satisfies the statement.* A dihedral group of order $2^e$ with $e \ge 3$ contains a rotation of order $2^{e-1}$. An element of $S_n$ of order $2^{e-1}$ has cycle lengths that are powers of $2$ with least common multiple $2^{e-1}$, so it has a cycle of length $2^{e-1}$, and $2^{e-1} \le n$. Now let $n \ge 6$, let $2^e$ be the order of a Sylow $2$-subgroup of $S_n$, and write $n = 2^r + s$ with $0 \le s < 2^r$; then $r \ge 2$. Since $(2^r)!$ divides $n!$, part 1 of [[grp.sylow.sylow-of-sn]] gives $e \ge v_2((2^r)!) = 2^r - 1 \ge 3$. If $r \ge 3$, then $2^r \ge r + 3$ (true for $r = 3$, and when $r$ grows by $1$ the left side grows by $2^r \ge 1$ and the right side by $1$), so $e - 1 \ge 2^r - 2 \ge r + 1$ and $2^{e-1} \ge 2^{r+1} > n$. If $r = 2$, then $n$ is $6$ or $7$, $e = 4$ and $2^{e-1} = 8 > n$. Either way $S_n$ has no element of order $2^{e-1}$, so its Sylow $2$-subgroups are not dihedral.

*Where the argument fails.* $W_2$ is dihedral because the permutations of four points that respect one splitting into two pairs are exactly the symmetries of a square. From six points on, there are two blocks with at least two points each (of sizes $4$ and $2$ for $n = 6, 7$) or there are more than two levels of blocks (a block of size $2^r$ with $r \ge 3$, for $n \ge 8$), and the Sylow subgroup is a product or a deeper iterated wreath product. Its order then grows much faster than $n$, while the orders of its elements stay at most $n$ when they are powers of $2$; a dihedral group of that order would need a rotation of order half the group's order.

<!-- unit: kind=false-statement id=grp.sylow.false-disjoint-cycles-give-sylow-of-sn check=attacked -->
**False: "the subgroup generated by $\lfloor n/p \rfloor$ disjoint $p$-cycles is a Sylow $p$-subgroup of $S_n$."**

*Why it is tempting.* It holds for $n < p^2$: then no number up to $n$ is divisible by $p^2$, so $v_p(n!) = \lfloor n/p \rfloor$, and the disjoint $p$-cycles generate a subgroup of order $p^{\lfloor n/p \rfloor}$. In $S_p$, $S_{2p}$ and $S_{3p}$ for $p \ge 5$ it describes the Sylow subgroups correctly.

*Witness.* $n = 4$, $p = 2$: $\langle (1\,2), (3\,4) \rangle$ has order $4$, but $8$ divides $24$. In general, for $n = p^2$ the disjoint $p$-cycles generate a group of order $p^p$, while $v_p((p^2)!) = p + 1$.

*Where the argument fails.* At the term $\lfloor n/p^2 \rfloor$ of part 1: each multiple of $p^2$ up to $n$ contributes a second factor $p$. In the group, that factor is the shift that moves the $p$ blocks of a block of size $p^2$ round, as in the block form of $W_2$.

<!-- unit: kind=false-statement id=grp.sylow.false-n-cycle-count-for-composite-n check=attacked -->
**False: "for every $n \ge 2$, the number of cyclic subgroups of $S_n$ generated by an $n$-cycle is congruent to $1$ modulo $n$" (the hypothesis that $n$ is prime, dropped).**

*Why it is tempting.* For $n = p$ prime these subgroups are the Sylow $p$-subgroups and their number $(p-2)!$ is $1$ modulo $p$, which is how Wilson's theorem was proved.

*Witness.* $n = 4$. The six $4$-cycles generate three subgroups of order $4$, each containing two $4$-cycles (a $4$-cycle and its inverse), and $3 \not\equiv 1 \pmod 4$. In general a cyclic group of order $n$ generated by an $n$-cycle contains $\varphi(n)$ of the $(n-1)!$ $n$-cycles, so there are $(n-1)!/\varphi(n)$ such subgroups; for $n = 6$ that is $120/2 = 60 \equiv 0 \pmod 6$. $n = 4$ is the least witness, since $2$ and $3$ are prime.

*Where the argument fails.* The congruence $n_p \equiv 1 \pmod p$ is about Sylow $p$-subgroups for a prime $p$. For $n = 4$ the subgroups generated by $4$-cycles have order $4$, not the full power $8$ of $2$ in $24$; they are not Sylow subgroups, and the modulus $4$ is not prime.

## Exercises

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** (a) Find the orders of the Sylow $2$-, $3$-, $5$- and $7$-subgroups of $S_{10}$, and describe a Sylow $2$-subgroup and a Sylow $3$-subgroup by blocks.
(b) Find the largest powers of $2$ and of $3$ that divide $100!$.

<details>
<summary>Solution</summary>

**Answer.** (a) Orders $2^8 = 256$, $3^4 = 81$, $5^2 = 25$ and $7$. A Sylow $2$-subgroup is $W_3$ on eight points times $\langle (9\ 10) \rangle$; a Sylow $3$-subgroup is $W_2$ on nine points, with the tenth fixed. (b) $2^{97}$ and $3^{48}$.

(a) Use $e = (n - s_p(n))/(p-1)$ from part 1 of [[grp.sylow.sylow-of-sn]]. In base $2$, $10 = 1010$, so $s_2(10) = 2$ and $e = 8$; the digits say one block of $8$ and one of $2$, giving $W_3 \times W_1$, of order $2^7 \cdot 2$. In base $3$, $10 = 101$ (that is, $9 + 1$), so $e = (10 - 2)/2 = 4$; one block of $9$ and one fixed point, giving $W_2$ of order $3^{1 + 3}$. In base $5$, $10 = 20$, so $e = (10 - 2)/4 = 2$: two disjoint $5$-cycles. In base $7$, $10 = 13$, so $e = (10 - 4)/6 = 1$: one $7$-cycle. As a check, $10! = 3628800 = 2^8 \cdot 3^4 \cdot 5^2 \cdot 7$.

(b) $100 = 64 + 32 + 4$ has three digits $1$ in base $2$, so $v_2(100!) = 100 - 3 = 97$. In base $3$, $100 = 81 + 2 \cdot 9 + 1$, with digit sum $4$, so $v_3(100!) = (100 - 4)/2 = 48$. The floor sums agree: $50 + 25 + 12 + 6 + 3 + 1 = 97$ and $33 + 11 + 3 + 1 = 48$.

**Techniques.** None from the registry. The solution applies the formula of part 1 and reads the blocks of part 4 off the digits.

**Where else.** The same digit reading gives the order of a Sylow subgroup of any symmetric group, and it is used in [[grp.sylow.prime-power-factorial-test]] to test whether $|G|$ can divide $n!$.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** Find $n_2$, $n_3$ and $n_5$ for $S_5$, and the order of the normaliser of a Sylow subgroup for each of the three primes.

<details>
<summary>Solution</summary>

**Answer.** $n_2 = 15$, $n_3 = 10$, $n_5 = 6$; normalisers of orders $8$, $12$ and $20$.

$|S_5| = 120 = 8 \cdot 3 \cdot 5$.

*$p = 5$.* Subgroups of order $5$ are generated by $5$-cycles, of which there are $4! = 24$, four in each subgroup, and two different subgroups of order $5$ meet only in $e$. So $n_5 = 6$ and the normaliser has order $120/6 = 20$ (it is the group of affine maps of $\mathbb{Z}/5$, by [[grp.sylow.sylow-of-sp]]).

*$p = 3$.* There are $\binom{5}{3} \cdot 2 = 20$ three-cycles, two in each subgroup of order $3$; so $n_3 = 10$ and the normaliser has order $12$.

*$p = 2$.* Let $P$ be a Sylow $2$-subgroup, of order $8$. It acts on the five points; the number of points it fixes is congruent to $5$ modulo $2$ ([[grp.actions.fixed-point-congruence]]), so it fixes at least one point $x$. Then $P$ lies in the stabiliser of $x$, a copy of $S_4$, of which it is a Sylow $2$-subgroup; by the pair there are three of these. Conversely each Sylow $2$-subgroup of a point stabiliser has order $8$ and so is one of $S_5$. Such a subgroup contains a $4$-cycle on the other four points, so it fixes only $x$; hence it lies in exactly one point stabiliser. So $n_2 = 5 \cdot 3 = 15$, and the normaliser has order $120/15 = 8$: each Sylow $2$-subgroup of $S_5$ is its own normaliser.

The numbers fit the counting theorem: $15$ is odd and divides $15$; $10 \equiv 1 \pmod 3$ and divides $40$; $6 \equiv 1 \pmod 5$ and divides $24$.

**Techniques.** [[tech.count-elements-by-order]] for $p = 5$ and $p = 3$; [[tech.count-fixed-points-mod-p]] for $p = 2$.

**Where else.** This argument proves the description of the Sylow $2$-subgroups of $S_5$ that [[grp.sylow.false-sylow-2-of-sn-is-dihedral]] takes for granted, as the subgroups of order $8$ of $S_4$ acting on four of the five points; counting elements of prime order is the method of [[grp.sylow.elements-of-order-p]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** Find the number of Sylow $7$-subgroups of $S_7$ and the order of their normalisers, and check that $6!$ is $-1$ modulo $7$.

<details>
<summary>Solution</summary>

**Answer.** $n_7(S_7) = 120$; normalisers of order $42$; $6! = 720 = 7 \cdot 103 - 1$.

$|S_7| = 5040 = 7 \cdot 720$, so the Sylow $7$-subgroups have order $7$. An element of order $7$ in $S_7$ is a $7$-cycle; there are $6! = 720$ of them, six in each subgroup of order $7$, and different subgroups of order $7$ meet only in $e$. So $n_7 = 720/6 = 120 = 5!$, and $120 = 7 \cdot 17 + 1 \equiv 1 \pmod 7$. The normaliser has order $5040 / 120 = 42 = 7 \cdot 6$; numbering the points by $\mathbb{Z}/7$ so that the $7$-cycle is $x \mapsto x + 1$, it is the group of maps $x \mapsto ax + b$ with $a \ne 0$. Finally $6! = 6 \cdot 5! \equiv (-1) \cdot 1 = -1 \pmod 7$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** This is [[grp.sylow.sylow-of-sp]] with $p = 7$. The same count of elements of order $7$ starts the study of a simple group of order $168$ in [[grp.sylow.simple-168-first-facts]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Find the order of $GL_3(\mathbb{F}_2)$, the order of its Sylow $2$-subgroups, their number, and the order of their normalisers.

<details>
<summary>Solution</summary>

**Answer.** $168$; $8$; $21$; $8$.

The columns of an invertible matrix form a basis: $7$ choices for the first, $8 - 2 = 6$ for the second, $8 - 4 = 4$ for the third, so $|GL_3(\mathbb{F}_2)| = 168 = 8 \cdot 21$. The unitriangular group $U$ has $2^3 = 8$ elements, so it is a Sylow $2$-subgroup. By [[grp.sylow.sylow-of-gl]], $N(U) = B$; over $\mathbb{F}_2$ every non-zero diagonal entry is $1$, so $B = U$ and $U$ is its own normaliser. Then $n_2 = 168 / 8 = 21$. As flags: there are $7$ lines in $\mathbb{F}_2^3$, and the planes containing a given line correspond to the $3$ lines of the quotient plane, so there are $7 \cdot 3 = 21$ complete flags, matching $1 \cdot (1 + 2)(1 + 2 + 4) = 21$.

**Techniques.** [[tech.stabilise-a-flag]], [[tech.count-by-successive-choices]].

**Where else.** The group $GL_3(\mathbb{F}_2)$ is studied as a simple group of order $168$ in [[grp.sylow.eg-gl3-f2]]; over $\mathbb{F}_2$ the Sylow $2$-subgroups of every $GL_n$ are self-normalising, which is Exercise 19.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.05 form=true-false marking=rule level=2 check=attacked -->
**Exercise 5.** True or false? Give a proof or a witness for each. Here $n \ge 3$.

(a) If $n$ is odd, $D_n$ has exactly $n$ Sylow $2$-subgroups.
(b) $D_{12}$ has a normal Sylow $2$-subgroup.
(c) Every Sylow subgroup of $D_n$ is cyclic if and only if $n$ is odd.
(d) For every odd prime $p$ dividing $n$, the Sylow $p$-subgroup of $D_n$ is normal.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) True.

(a) By part 2 of [[grp.sylow.sylow-of-dihedral]], $n_2 = k$, the odd part of $n$; for odd $n$ that is $n$. Each Sylow $2$-subgroup is $\lbrace e, t \rbrace$ for one of the $n$ reflections $t$.

(b) $12 = 4 \cdot 3$, so $a = 2$ and $k = 3$: there are three Sylow $2$-subgroups, each of order $8$, and none is normal ([[grp.sylow.normal-iff-unique]]).

(c) For odd $n$: the Sylow $2$-subgroups have order $2$, and for odd $p$ the Sylow $p$-subgroup is a subgroup of the cyclic group of rotations, hence cyclic. For even $n$ a Sylow $2$-subgroup contains the half turn $r^{n/2}$ and a reflection, two different elements of order $2$, which a cyclic group cannot have.

(d) For odd $p$ the Sylow $p$-subgroup is unique, by part 1 of the theorem, hence normal.

**Techniques.** None from the registry. Each part is read off [[grp.sylow.sylow-of-dihedral]].

**Where else.** Whether a group has all its Sylow subgroups cyclic matters in [[grp.extensions.all-sylow-cyclic]]; the self-normalising question for $D_n$ is [[x.grp.sylow.normalisers-and-inheritance.04]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.06 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 6.** Find a prime $p$ and a number $n$ such that the Sylow $p$-subgroups of $S_n$ are cyclic of order at least $p^2$, or show that there are none.

<details>
<summary>Solution</summary>

**Answer.** There are none: a cyclic Sylow $p$-subgroup of $S_n$ has order $1$ or $p$.

Let $p^e$ be the largest power of $p$ dividing $n!$, and suppose a Sylow $p$-subgroup is cyclic of order $p^e$ with $e \ge 2$. Its generator has order $p^e$. The order of a permutation is the least common multiple of its cycle lengths ([[grp.permutations.order-from-cycle-type]]); for this to be $p^e$, some cycle must have length $p^e$, so $n \ge p^e \ge p^2$.

Now use part 1 of [[grp.sylow.sylow-of-sn]]. Let $m = \lfloor n/p \rfloor$; since $n \ge p^2$, $m \ge p$ and $\lfloor n/p^2 \rfloor \ge 1$, so $e \ge m + 1$. Also $n < (m+1)p$. Since $p^m \ge 2^m \ge m + 1$ for every $m \ge 1$,

$$p^e \ge p^{m+1} = p \cdot p^m \ge p(m+1) > n ,$$

which contradicts $n \ge p^e$. So $e \le 1$.

**Techniques.** None from the registry. The solution plays the order of an element, bounded by $n$, against Legendre's lower bound for $e$.

**Where else.** Bounding element orders by cycle lengths is also how [[grp.sylow.false-sylow-2-of-sn-is-dihedral]] is refuted; the Sylow subgroups of $S_n$ for $n < p^2$ are described in Exercise 11.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.07 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 7.** The lines below, put in the right order, prove Wilson's theorem $(p-1)! \equiv -1 \pmod p$ for a prime $p$. Two lines do not belong. Give the order.

- A. So $S_p$ has $(p-1)!/(p-1) = (p-2)!$ Sylow $p$-subgroups.
- B. Such a subgroup is generated by an element of order $p$, and an element of order $p$ in $S_p$ is a single $p$-cycle; $S_p$ has $(p-1)!$ of these.
- C. A Sylow $p$-subgroup of $S_p$ has order $p$, since $p! = p \cdot (p-1)!$ and $p$ does not divide $(p-1)!$.
- D. Each of these subgroups contains exactly $p - 1$ of the $p$-cycles, and two different ones share only $e$.
- E. The number of Sylow $p$-subgroups is $1$ modulo $p$, so $(p-2)! \equiv 1 \pmod p$.
- F. Multiplying by $p - 1 \equiv -1 \pmod p$ gives $(p-1)! \equiv -1 \pmod p$.
- G. The normaliser of a Sylow $p$-subgroup of $S_p$ has order $p$, so there are $(p-1)!$ Sylow $p$-subgroups.
- H. By Fermat's little theorem, $a^{p-1} \equiv 1 \pmod p$ for every $a$ prime to $p$.

<details>
<summary>Solution</summary>

**Answer.** C, B, D, A, E, F. Lines G and H do not belong.

C fixes the order of the subgroups, which B refers to as "such a subgroup". B produces the $p$-cycles, and D shares them out among the subgroups. A divides. E applies $n_p \equiv 1 \pmod p$ ([[grp.sylow.counting]]) to the number found in A, and F finishes.

G is false for every $p \ge 3$: the normaliser has order $p(p-1)$, by [[grp.sylow.sylow-of-sp]], which is more than $p$, and $(p-1)!$ counts $p$-cycles, not subgroups. For $p = 2$ both halves of G happen to hold, since $p(p-1) = 2 = p$ and $(p-1)! = 1 = (p-2)!$; but a line that holds only for $p = 2$ cannot be a step of a proof for every prime, and the proof does not need it. H is true but plays no part.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** This is Proof A of [[grp.sylow.sylow-of-sp]]. Another proof of Wilson's theorem pairs each unit modulo $p$ with its inverse ([[grp.foundations.wilson-theorem]]).

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.08 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 8.** Find the wrong step in this argument, and say what is wrong with it.

*Claim.* $GL_2(\mathbb{F}_3)$ has a normal Sylow $3$-subgroup.

1. $|GL_2(\mathbb{F}_3)| = 48 = 16 \cdot 3$, so the Sylow $3$-subgroups have order $3$.
2. The group $U$ of matrices with rows $(1, b)$ and $(0, 1)$, $b \in \mathbb{F}_3$, has order $3$, so it is a Sylow $3$-subgroup.
3. Let $g$ have order $3$ and put $N = g - I$. Since $g$ and $I$ commute, $N^3 = g^3 - 3g^2 + 3g - I = g^3 - I = 0$, because $3 = 0$ in $\mathbb{F}_3$.
4. So $N$ is nilpotent, and a nilpotent $2 \times 2$ matrix is strictly upper triangular; hence $g = I + N$ lies in $U$.
5. So $U$ contains every element of order $3$, every subgroup of order $3$ equals $U$, and $U$ is the only Sylow $3$-subgroup, hence normal.

<details>
<summary>Solution</summary>

**Answer.** Step 4. A nilpotent matrix is *conjugate* to a strictly upper triangular one, not necessarily equal to one.

Witness: $g$ with rows $(1, 0)$ and $(1, 1)$ has order $3$ (its powers have rows $(1, 0)$, $(c, 1)$ for $c = 1, 2, 0$), and $N = g - I$ has a single entry $1$ below the diagonal, with $N^2 = 0$. So $g \notin U$. In fact $n_3 = 4$, by the pair or by [[grp.sylow.sylow-of-gl]], and no Sylow $3$-subgroup is normal. Steps 1, 2, 3 and 5 are correct as reasoning; step 5 is correct given step 4.

**Techniques.** None from the registry. The flaw is found by testing the step on a lower triangular matrix.

**Where else.** The correct form of step 4 is that every $p$-element lies in a conjugate of $U$, which is part 3 of [[grp.sylow.sylow-of-gl]] and Exercise 12.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.09 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 9.** Supply the missing step, with its reason.

*Claim.* If $n$ has base-$p$ digits $a_0, \dots, a_r$, then $\sum_{i \ge 1} \lfloor n/p^i \rfloor = (n - s_p(n))/(p - 1)$.

1. Write $n = \sum_{j=0}^{r} a_j p^j$ with $0 \le a_j \le p - 1$.
2. *(missing)*
3. So $\sum_{i \ge 1} \lfloor n/p^i \rfloor = \sum_{i \ge 1} \sum_{j \ge i} a_j p^{j-i} = \sum_{j} a_j (1 + p + \dots + p^{j-1})$, collecting the terms with the same $j$.
4. Since $(p - 1)(1 + p + \dots + p^{j-1}) = p^j - 1$, the sum times $p - 1$ is $\sum_j a_j (p^j - 1) = n - s_p(n)$.

<details>
<summary>Solution</summary>

**The missing step.** For each $i \ge 1$, $\lfloor n/p^i \rfloor = \sum_{j \ge i} a_j p^{j-i}$.

*Reason.* Split $n = p^i \sum_{j \ge i} a_j p^{j-i} + \sum_{j < i} a_j p^j$. The first sum is a whole number, and the remainder satisfies

$$0 \le \sum_{j<i} a_j p^j \le \sum_{j<i} (p - 1) p^j = p^i - 1 < p^i .$$

So dividing by $p^i$ gives the whole number $\sum_{j \ge i} a_j p^{j-i}$ plus a fraction in $[0, 1)$, and the floor is that whole number. (In base $p$, dividing by $p^i$ and dropping the fraction deletes the last $i$ digits.)

**Techniques.** None from the registry. The step is division with remainder.

**Where else.** The formula is part 1 of [[grp.sylow.sylow-of-sn]]; Exercise 18 turns it into a count of carries.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.10 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 10.** True or false? Give a proof or a witness for each.

(a) Every element of $A_5$ lies in some Sylow subgroup of $A_5$ (for some prime).
(b) Every element of $S_6$ lies in some Sylow subgroup of $S_6$.
(c) Every element of $GL_2(\mathbb{F}_3)$ lies in some Sylow subgroup of $GL_2(\mathbb{F}_3)$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False.

An element of a $p$-group has order a power of $p$. Conversely, an element $x$ of order $p^c$ generates a $p$-subgroup, which lies in a Sylow $p$-subgroup ([[grp.sylow.first-facts]], part (a)). So an element lies in a Sylow subgroup exactly when its order is a prime power (with $e$ in all of them).

(a) The orders in $A_5$ are $1$, $2$, $3$ and $5$ (by cycle type: $e$, $(a\,b)(c\,d)$, $3$-cycles, $5$-cycles). All are prime powers.

(b) $(1\,2)(3\,4\,5)$ has order $6$ ([[grp.permutations.order-from-cycle-type]]).

(c) Let $u$ have rows $(1, 1)$ and $(0, 1)$, of order $3$. Then $-u$ has order $6$. Since $-I$ is central, $(-u)^m = (-1)^m u^m$. For even $m$ this is $u^m$, which is $I$ exactly when $3 \mid m$. For odd $m$ it is $-u^m$, which is $I$ only if $u^m = -I$; but $u^m$ is one of $I$, $u$, $u^2$, of orders $1$ and $3$, while $-I$ has order $2$. So $(-u)^m = I$ exactly when $m$ is even and divisible by $3$. The argument uses only that $u$ has order $3$, so $-g$ has order $6$ for every $g$ of order $3$.

**Techniques.** None from the registry. Each part reads element orders.

**Where else.** The element count in [[grp.sylow.eg-a5]] shows more for $A_5$: each element other than $e$ lies in exactly one Sylow subgroup. Groups in which every element has prime power order are studied in [[grp.sylow.elements-of-order-p]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.11 form=prove marking=judged level=3 check=attacked -->
**Exercise 11.** Let $p$ be a prime.

(a) Let $n < p^2$ and $m = \lfloor n/p \rfloor$. Show that $m$ disjoint $p$-cycles in $S_n$ generate a Sylow $p$-subgroup, and that it is isomorphic to a direct product of $m$ cyclic groups of order $p$.
(b) Show that for $n \ge p^2$ the Sylow $p$-subgroups of $S_n$ are not abelian.

<details>
<summary>Solution</summary>

(a) Since $n < p^2$, its base-$p$ digits are $a_0$ and $a_1 = m$, so by part 1 of [[grp.sylow.sylow-of-sn]] the full power of $p$ in $n!$ is $p^m$. Let $c_1, \dots, c_m$ be disjoint $p$-cycles. Disjoint cycles commute, so $(i_1, \dots, i_m) \mapsto c_1^{i_1} \cdots c_m^{i_m}$ is a homomorphism from the product of $m$ cyclic groups of order $p$ into $S_n$. It is injective: restricted to the points of $c_t$, the image acts as $c_t^{i_t}$, which is the identity only if $p \mid i_t$. So the subgroup generated has order $p^m$ and is a Sylow $p$-subgroup ([[grp.sylow.first-facts]], part (c)), isomorphic to that product.

(b) Since $n \ge p^2$, some digit $a_j$ with $j \ge 2$ is not $0$, so a Sylow $p$-subgroup $P$ built as in part 4 contains a copy of $W_j$ with $j \ge 2$. In $W_j$, let $c$ add $1$ to the first digit and leave the others alone, and let $d$ add $1$ to the second digit when the first digit is $0$ and leave everything else alone (that is, $f_2(x_1) = 1$ if $x_1 = 0$ and $0$ otherwise, all other data $0$). Then $cdc^{-1}$ subtracts $1$ from the first digit, adds $1$ to the second digit when the new first digit is $0$, and adds $1$ back to the first digit: it adds $1$ to the second digit exactly when the first digit is $1$. Since $0 \ne 1$ in $\mathbb{Z}/p$, $cdc^{-1} \ne d$, so $c$ and $d$ do not commute. All Sylow $p$-subgroups are conjugate ([[grp.sylow.conjugacy]]), so none is abelian. $\blacksquare$

So the Sylow $p$-subgroups of $S_n$ are abelian exactly when $n < p^2$.

**Techniques.** None from the registry. Part (a) counts by the formula and part (b) computes one commutator in the triangular description.

**Where else.** The least non-abelian cases are $S_4$ for $p = 2$ (the pair) and $S_9$ for $p = 3$; [[grp.sylow.false-disjoint-cycles-give-sylow-of-sn]] is the same boundary seen from the other side.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $q$ be a power of the prime $p$ and let $Q$ be a subgroup of $GL_n(\mathbb{F}_q)$ whose order is a power of $p$. Show that for some invertible matrix $g$ every matrix in $g^{-1} Q g$ is upper unitriangular, and deduce that $Q$ fixes some non-zero vector.

<details>
<summary>Solution</summary>

By part 1 of [[grp.sylow.sylow-of-gl]], the unitriangular group $U$ is a Sylow $p$-subgroup of $GL_n(\mathbb{F}_q)$. Every $p$-subgroup lies in a conjugate of any given Sylow $p$-subgroup ([[grp.sylow.containment]]), so $Q \le gUg^{-1}$ for some $g$, that is, $g^{-1} Q g \le U$. Every matrix of $U$ fixes $e_1$, since its first column is $e_1$. So for $x \in Q$, $g^{-1} x g \, e_1 = e_1$, that is, $x (g e_1) = g e_1$, and $Q$ fixes the non-zero vector $g e_1$. $\blacksquare$

**Techniques.** None from the registry. The solution applies the containment theorem to the Sylow subgroup $U$ and reads off a fixed vector.

**Where else.** Step 1 of [[grp.sylow.sylow-of-gl.proof-flag-stabiliser]] proves the same thing the other way round, from the fixed-point congruence and without any Sylow theorem; the statement is [[grp.linear.p-subgroups-fix-a-vector]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.13 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 13.** Find a Sylow $2$-subgroup of $A_6$, list its elements, identify it up to isomorphism, and find $n_2(A_6)$.

<details>
<summary>Solution</summary>

**Answer.** One Sylow $2$-subgroup is $Q = \lbrace e,\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3),\ (1\,2)(5\,6),\ (3\,4)(5\,6),\ (1\,3\,2\,4)(5\,6),\ (1\,4\,2\,3)(5\,6) \rbrace$, isomorphic to $D_4$; $n_2(A_6) = 45$.

$|A_6| = 360 = 8 \cdot 45$. By part 4 of [[grp.sylow.sylow-of-sn]] ($6 = 4 + 2$), a Sylow $2$-subgroup of $S_6$ is $P = W \times \langle (5\,6) \rangle$, where $W$ is the stabiliser of the splitting $12 \mid 34$ of the points $1, 2, 3, 4$:

$$W = \lbrace e,\ (1\,2),\ (3\,4),\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3),\ (1\,3\,2\,4),\ (1\,4\,2\,3) \rbrace .$$

$A_6$ is normal in $S_6$, so $P \cap A_6$ is a Sylow $2$-subgroup of $A_6$ ([[grp.sylow.sylow-of-normal-subgroup]]). The even elements of $P$ are the even elements of $W$, and the odd elements of $W$ times $(5\,6)$: that is the list $Q$ above, $8$ elements. Restricting to the points $1, 2, 3, 4$ maps $Q$ isomorphically onto $W$, the symmetry group of a square, so $Q \cong D_4$.

For $n_2$: an element $g$ normalising $Q$ permutes the orbits of $Q$ on the six points, since $g$ carries the orbit of a point $x$ to $(gQg^{-1}) \cdot g(x) = Q \cdot g(x)$; the orbits are the set of $1, 2, 3, 4$ and the set of $5, 6$, and having different sizes each is carried to itself. So $N_{A_6}(Q)$ lies in the group $Y$ of even permutations keeping the set of $5, 6$; $|Y| = 24$, and restriction to $1, 2, 3, 4$ maps $Y$ isomorphically onto $S_4$ (the action on $5, 6$ is determined by the sign), carrying $Q$ to $W$. In $S_4$, $W$ has three conjugates, so it is not normal, and $Q$ is not normal in $Y$. So $N_{A_6}(Q)$ is a subgroup of $Y$ containing $Q$, of order $8$ or $24$, and not $24$; it is $Q$. Hence $n_2(A_6) = 360 / 8 = 45$.

**Techniques.** [[tech.follow-a-sylow-into-subgroup-or-quotient]]; [[tech.compare-sizes-to-force-equality]] at the end, where $Q \le N_{A_6}(Q)$ and both have $8$ elements.

**Where else.** [[grp.sylow.sylow-of-normal-subgroup]] is used the same way for $A_n$ inside $S_n$ in general; Exercise 17 asks when Sylow subgroups of $S_n$ are self-normalising.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.14 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 14.** Let $SL_2(\mathbb{F}_3)$ be the group of $2 \times 2$ matrices over $\mathbb{F}_3$ with determinant $1$. Find a subgroup of $SL_2(\mathbb{F}_3)$ isomorphic to the quaternion group $Q_8$, or show that none exists. Is it normal?

<details>
<summary>Solution</summary>

**Answer.** $\lbrace \pm I, \pm i, \pm j, \pm k \rbrace$ with $i$, $j$ below and $k = ij$. It is normal; it is the only Sylow $2$-subgroup of $SL_2(\mathbb{F}_3)$.

The determinant is a homomorphism from $GL_2(\mathbb{F}_3)$ onto $\mathbb{F}_3^\times$, of order $2$, so $SL_2(\mathbb{F}_3)$ is a normal subgroup of order $24 = 8 \cdot 3$. By [[grp.sylow.sylow-of-normal-subgroup]], the matrices of determinant $1$ in the Sylow $2$-subgroup $S$ of [[grp.sylow.eg-gl2-f3]] form a Sylow $2$-subgroup of $SL_2(\mathbb{F}_3)$. Two of them are

$$i = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}, \qquad j = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix},$$

with determinants $1$ and $-1 - 1 = -2 = 1$. Computing, $i^2 = j^2 = -I$, and $k = ij$ has rows $(-1, 1)$ and $(1, 1)$, with $k^2 = -I$ and $ji = -k$. The eight matrices $\pm I, \pm i, \pm j, \pm k$ multiply by the rules of $Q_8$ ($i^2 = j^2 = k^2 = -I$, $ij = k = -ji$, $-I$ central), so they form a subgroup isomorphic to $Q_8$; it has a single element of order $2$, $-I$.

*Normal.* By [[grp.sylow.sylow-of-gl]] the elements of order $3$ in $GL_2(\mathbb{F}_3)$ are the eight non-identity elements of the four conjugates of $U$; they have determinant $1$. Their negatives have the same determinant, since $\det(-g) = (-1)^2 \det g$, and they have order $6$, by the argument of Exercise 10 (c), which uses only that $g$ has order $3$. So $SL_2(\mathbb{F}_3)$ contains these $16$ different elements, whose orders $3$ and $6$ are not powers of $2$. A Sylow $2$-subgroup of $SL_2(\mathbb{F}_3)$ has $8$ elements, each of $2$-power order, so it contains none of the $16$ and lies in the set of the remaining $24 - 16 = 8$ elements. Having $8$ elements, it is that set. So there is only one Sylow $2$-subgroup, the subgroup $\lbrace \pm I, \pm i, \pm j, \pm k \rbrace$ found above, and it is normal ([[grp.sylow.normal-iff-unique]]).

**Techniques.** [[tech.follow-a-sylow-into-subgroup-or-quotient]], [[tech.count-elements-by-order]]; [[tech.compare-sizes-to-force-equality]] at the end, where the Sylow $2$-subgroup lies in a set of $8$ elements and has $8$ elements.

**Where else.** The group $SL_2(\mathbb{F}_3)$ appears as [[grp.zoo.sl2-f3]]; the quaternion group is [[grp.zoo.q8]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $G$ be a subgroup of $S_p$ that acts transitively on the $p$ points. Show that $p$ divides $|G|$ but $p^2$ does not, and that if $G$ has only one Sylow $p$-subgroup then the points can be numbered by $\mathbb{Z}/p$ so that every element of $G$ is a map $x \mapsto ax + b$.

<details>
<summary>Solution</summary>

Since $G$ is transitive, the orbit of a point has $p$ elements, and by [[grp.actions.orbit-stabiliser]] $p$ divides $|G|$. Also $|G|$ divides $|S_p| = p!$, which $p^2$ does not divide. So a Sylow $p$-subgroup $P$ of $G$ has order $p$; it is generated by an element of order $p$ in $S_p$, which is a $p$-cycle $(y_0\ y_1\ \dots\ y_{p-1})$. Number the points so that $y_i$ gets the number $i$; then the generator is $c : x \mapsto x + 1$ on $\mathbb{Z}/p$. If $P$ is the only Sylow $p$-subgroup of $G$, it is normal in $G$ ([[grp.sylow.normal-iff-unique]]), so $G \le N_{S_p}(P)$, which is the group of affine maps by part 3 of [[grp.sylow.sylow-of-sp]]. $\blacksquare$

**Techniques.** None from the registry. The solution places $G$ inside a known normaliser.

**Where else.** A transitive group of prime degree with a normal Sylow $p$-subgroup is thus a subgroup of the affine group of the line, the starting point of [[grp.linear.subgroups-of-the-affine-group-of-a-prime-field]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.16 form=compute marking=rule level=3 check=attacked -->
**Exercise 16.** How many elements of $W_2$, the Sylow $p$-subgroup of $S_{p^2}$, have order $p^2$, and how many have order $p$?

<details>
<summary>Solution</summary>

**Answer.** $(p-1)^2 p^{p-1}$ of order $p^2$, and $p^p - 1 + (p-1)p^{p-1}$ of order $p$; no other orders occur except $1$.

An element $g$ of $W_2$ is given by $u = f_1 \in \mathbb{Z}/p$ and a function $f = f_2$ from $\mathbb{Z}/p$ to $\mathbb{Z}/p$: $g(x_1, x_2) = (x_1 + u, x_2 + f(x_1))$. By induction on $m$,

$$g^m(x_1, x_2) = \Bigl( x_1 + mu,\ x_2 + \sum_{i=0}^{m-1} f(x_1 + iu) \Bigr) .$$

*$u = 0$.* Then $g^m$ adds $m f(x_1)$ to the second digit, so $g$ has order $p$ unless $f = 0$. This gives $p^p - 1$ elements of order $p$.

*$u \ne 0$.* For $1 \le m < p$, $g^m$ moves the first digit, so $g^m \ne e$. At $m = p$ the first digit returns, and $x_1 + iu$ runs through all of $\mathbb{Z}/p$ as $i$ runs from $0$ to $p - 1$, so $g^p$ adds $\Sigma = \sum_{y \in \mathbb{Z}/p} f(y)$ to the second digit everywhere. If $\Sigma = 0$, $g$ has order $p$; otherwise $g^p$ has order $p$ and $g$ has order $p^2$. The functions $f$ with $\Sigma = 0$ number $p^{p-1}$ (choose $f(1), \dots, f(p-1)$ freely; $f(0)$ is then fixed). So there are $(p-1) p^{p-1}$ elements of order $p$ and $(p - 1)(p^p - p^{p-1}) = (p-1)^2 p^{p-1}$ of order $p^2$.

*Check.* $1 + (p^p - 1) + (p-1)p^{p-1} + (p-1)^2 p^{p-1} = p^p + (p-1)p^{p-1} \cdot p = p^{p+1} = |W_2|$. For $p = 2$: two elements of order $4$ and five of order $2$, as in $D_4$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** Counting elements of order $2$ is how [[grp.sylow.eg-gl2-f3]] tells its Sylow $2$-subgroup apart from the dihedral group of order $16$; element orders also refute [[grp.sylow.false-sylow-2-of-sn-is-dihedral]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.17 form=explore marking=judged level=3 check=attacked -->
**Exercise 17.** When is a Sylow $p$-subgroup of $S_n$ its own normaliser?

(a) Compute $n_2(S_n)$ for $2 \le n \le 6$ and compare it with the largest odd divisor of $n!$.
(b) State a conjecture for $p = 2$.
(c) Let $p$ be odd and $n \ge p$. Show that a Sylow $p$-subgroup of $S_n$ is never its own normaliser.

<details>
<summary>Solution</summary>

(a) $n_2(S_2) = 1$ (the group itself). $n_2(S_3) = 3$: the three subgroups generated by a transposition. $n_2(S_4) = 3$, by the pair. $n_2(S_5) = 15$, by Exercise 2. For $S_6$: the Sylow $2$-subgroup $P = W \times \langle (5\,6) \rangle$ of order $16$, with $W$ as in the solution of Exercise 13, has orbits $\lbrace 1, 2, 3, 4 \rbrace$ (since $W$ contains the $4$-cycle $(1\,3\,2\,4)$) and $\lbrace 5, 6 \rbrace$, of sizes $4$ and $2$, so its normaliser keeps the set of the points $5, 6$ and lies in the group $S_4 \times S_2$ of order $48$; in that group $P$ is $W \times S_2$ with $W$ a subgroup of order $8$ of $S_4$, and an element $(x, y)$ of $S_4 \times S_2$ normalises $W \times S_2$ exactly when $x$ normalises $W$; since $W$ is its own normaliser in $S_4$ (the pair), the normaliser of $P$ is $W \times S_2 = P$, and $n_2(S_6) = 720 / 16 = 45$. The largest odd divisors of $2!, \dots, 6!$ are $1, 3, 3, 15, 45$: equal in every case. The script checks the same for $n = 7$ and $n = 8$ ($315$ both times).

(b) By [[grp.sylow.self-normalising-sylow]], $n_2 = [S_n : P]$, which is the largest odd divisor of $n!$, exactly when $N(P) = P$. *Conjecture:* the Sylow $2$-subgroups of $S_n$ are self-normalising for every $n$. It is true; here is a proof.

*Step 1: $N(W_k) = W_k$ in $S_{2^k}$.* Take $p = 2$ and $k \ge 1$, and let $g \in S_{2^k}$ normalise $W_k$. For a point $x$, a triangular map fixes $x$ exactly when $f_1 = 0$ and $f_j(x_1, \dots, x_{j-1}) = 0$ for $2 \le j \le k$, its other values being free. Let $y \ne x$, and let $i$ be the first position where the digits of $y$ and $x$ differ. For $j \le i$ the first $j - 1$ digits of $y$ are those of $x$, so a map fixing $x$ leaves digit $j$ of $y$ unchanged; for $j > i$ they are not, so such a map may add any amount to digit $j$ of $y$. So the orbit of $y$ under the stabiliser of $x$ in $W_k$ is the set of points that agree with $y$ in the first $i$ digits. Since $p = 2$, digit $i$ of $y$ is the one value other than $x_i$, and that orbit is the set $O_i(x)$ of points that agree with $x$ in the first $i - 1$ digits and differ from it in digit $i$, of size $2^{k-i}$. So the orbits of the stabiliser of $x$ are $\lbrace x \rbrace$ and $O_1(x), \dots, O_k(x)$, of sizes $1$ and $2^{k-1}, \dots, 2, 1$.

Since $gW_kg^{-1} = W_k$, and $h$ fixes $x$ exactly when $ghg^{-1}$ fixes $g(x)$, conjugation by $g$ carries the stabiliser of $x$ onto the stabiliser of $g(x)$; so $g$ carries each orbit of the first, $H \cdot y$, onto the orbit $(gHg^{-1}) \cdot g(y)$ of the second, of the same size. It carries $\lbrace x \rbrace$ to $\lbrace g(x) \rbrace$, and the remaining orbits $O_1(x), \dots, O_k(x)$ have pairwise different sizes, so $g(O_i(x)) = O_i(g(x))$ for every $i$. The points that agree with $x$ in the first $m$ digits form the set $\lbrace x \rbrace \cup O_{m+1}(x) \cup \dots \cup O_k(x)$, so: if two points agree in their first $m$ digits, so do their images under $g$, and, as $g^{-1}$ also normalises $W_k$, the converse holds. Hence digit $m$ of $g(x)$ depends only on $x_1, \dots, x_m$, and for fixed $x_1, \dots, x_{m-1}$ the two values of $x_m$ give two different values of it. A bijection of $\mathbb{Z}/2$ is $t \mapsto t + c$ for some $c$, so digit $m$ of $g(x)$ is $x_m + f_m(x_1, \dots, x_{m-1})$ for some function $f_m$ (a constant $f_1$ when $m = 1$). So $g$ is triangular, and $g \in W_k$.

*Step 2: general $n$.* Let $P$ be the Sylow $2$-subgroup of part 4 of [[grp.sylow.sylow-of-sn]]: a copy of $W_j$ on a block of $2^j$ points for each binary digit $1$ of $n$, so the blocks have different sizes. Each $W_j$ is transitive on its block, since the triangular map with constant data $f_1 = y_1 - x_1$ and $f_j = y_j - x_j$ carries $x$ to $y$; so the orbits of $P$ are the blocks, a block of size $1$ being a fixed point. An element $g$ of $N(P)$ carries the orbit $P \cdot x$ onto $(gPg^{-1}) \cdot g(x) = P \cdot g(x)$, an orbit of the same size, so it carries each block onto itself. So $g$ is the product of permutations $g_j$ of the separate blocks, and $gPg^{-1}$ is the product of the groups $g_j W_j g_j^{-1}$; it equals $P$ exactly when each $g_j$ normalises $W_j$. By Step 1 each $g_j$ lies in $W_j$, so $g \in P$. Hence $N(P) = P$, and since all Sylow $2$-subgroups are conjugate to $P$ ([[grp.sylow.conjugacy]]), each is its own normaliser.

(c) Choose $a \in (\mathbb{Z}/p)^\times$ with $a \ne 1$, which exists since $p \ge 3$. Take the Sylow $p$-subgroup $P$ of part 4 of [[grp.sylow.sylow-of-sn]], and let $\mu$ be the permutation that multiplies every digit of every point by $a$, inside each block of size $p^j$ with $j \ge 1$, and fixes the points in blocks of size $1$. For a triangular map $g$ with data $f_1, f_2, \dots$ on one block,

$$\mu g \mu^{-1}(x) = \bigl( x_1 + a f_1,\ x_2 + a f_2(a^{-1} x_1),\ \dots \bigr),$$

again triangular. So $\mu$ normalises each copy of $W_j$, hence $P$. Since $n \ge p$ there is a block of size $p^j$ with $j \ge 1$, and $\mu$ moves its point with digits $(1, 0, \dots, 0)$; so $\mu \ne e$. The order of $\mu$ is the order of $a$ modulo $p$, which divides $p - 1$ and so is prime to $p$; a non-identity element of order prime to $p$ is not in the $p$-group $P$. So $N(P) \ne P$. All Sylow $p$-subgroups are conjugate, so none is self-normalising.

*What else a reader might find.* For $S_p$, (c) is part 3 of [[grp.sylow.sylow-of-sp]]: the normaliser is $p - 1$ times larger than $P$. For $p = 2$ the map $\mu$ does not exist, since $(\mathbb{Z}/2)^\times$ is trivial, which is where the difference between (b) and (c) comes from. The proof in (b) uses $p = 2$ twice, and both uses fail for odd $p$: the stabiliser of a point then has $p - 1$ orbits of each size $p^{k-i}$, and a bijection of $\mathbb{Z}/p$ need not be a translation, which is exactly the room that $\mu$ uses.

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** The criterion "self-normalising exactly when $n_p$ is the full index" is [[grp.sylow.self-normalising-sylow]]; Exercise 19 asks the same question for $GL_n(\mathbb{F}_p)$, where again $p = 2$ is the exception.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.18 form=prove marking=judged level=4 check=attacked -->
**Exercise 18.** Let $n = m + l$ with $m, l \ge 1$, and let $Y$ be the subgroup of $S_n$ of the permutations that carry the set of the points $1, \dots, m$ to itself.

(a) Show that $Y$ contains a Sylow $p$-subgroup of $S_n$ if and only if $p$ does not divide $\binom{n}{m}$.
(b) Show that the exponent of the largest power of $p$ dividing $\binom{n}{m}$ is the number of carries when $m$ and $l$ are added in base $p$.
(c) For which $m$ with $1 \le m \le 5$ does $Y$ contain a Sylow $2$-subgroup of $S_6$?

<details>
<summary>Solution</summary>

(a) $S_n$ acts transitively on the subsets of size $m$, and $Y$ is the stabiliser of one of them, so $[S_n : Y] = \binom{n}{m}$ ([[grp.actions.orbit-stabiliser]]). If $Y$ contains a Sylow $p$-subgroup $P$ of $S_n$, then $[S_n : Y]$ divides $[S_n : P]$, which is prime to $p$. Conversely, if $p \nmid [S_n : Y]$ then $|Y| = n!/[S_n:Y]$ has the same $p$-part as $n!$, so a Sylow $p$-subgroup of $Y$ has the full $p$-power order of $S_n$ and is a Sylow $p$-subgroup of $S_n$.

(b) By part 1 of [[grp.sylow.sylow-of-sn]],

$$v_p\binom{n}{m} = v_p(n!) - v_p(m!) - v_p(l!) = \frac{s_p(m) + s_p(l) - s_p(n)}{p - 1} .$$

Add $m$ and $l$ digit by digit, with carries $c_0 = 0, c_1, c_2, \dots \in \lbrace 0, 1 \rbrace$: at position $j$, $m_j + l_j + c_j = n_j + p\, c_{j+1}$, where $m_j, l_j, n_j$ are the digits. Summing over all positions, and using that the last carry out is $0$ because the sum is $n$,

$$s_p(m) + s_p(l) + \sum_j c_j = s_p(n) + p \sum_j c_{j+1} .$$

Both sums of carries equal the number $C$ of carries, since $c_0 = 0$. So $s_p(m) + s_p(l) - s_p(n) = (p - 1) C$, and $v_p \binom{n}{m} = C$.

(c) $6 = 110$ in base $2$. Adding $m$ and $6 - m$ in base $2$ without a carry means their digits $1$ fall in different positions and together make $110$: $m = 2$ ($010 + 100$) or $m = 4$. For $m = 1, 3, 5$ there is a carry; indeed $\binom{6}{1} = 6$, $\binom{6}{3} = 20$, $\binom{6}{5} = 6$ are even and $\binom{6}{2} = \binom{6}{4} = 15$ is odd. So $m = 2$ or $m = 4$, matching the blocks $4 + 2$ of a Sylow $2$-subgroup of $S_6$.

**Techniques.** [[tech.compute-order-by-orbit-and-stabiliser]].

**Where else.** Part (a) is the general fact that a subgroup contains a Sylow $p$-subgroup exactly when its index is prime to $p$, used in Proof B of [[grp.sylow.sylow-of-sn]]; the congruence behind it is [[grp.sylow.binomial-congruence]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.sylow-in-concrete-groups.19 form=true-false marking=rule level=2 check=attacked -->
**Exercise 19.** True or false? Give a proof or a witness for each.

(a) For every prime $p$ and every $n \ge 2$, the Sylow $p$-subgroups of $GL_n(\mathbb{F}_p)$ are their own normalisers.
(b) For every prime $p$ and $n \ge 1$, the number of complete flags in $\mathbb{F}_p^n$ is congruent to $1$ modulo $p$.
(c) In $GL_2(\mathbb{F}_p)$ two different Sylow $p$-subgroups meet only in $I$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True.

(a) By part 2 of [[grp.sylow.sylow-of-gl]], $N(U) = B$, and $|B| = (p - 1)^n |U|$, so $B = U$ exactly when $p = 2$. Witness: $GL_2(\mathbb{F}_3)$, where $B$ has order $12$ and $U$ order $3$; the diagonal matrix $\mathrm{diag}(1, -1)$ normalises $U$ and is not in it.

(b) The number is $\prod_{i=1}^{n} (1 + p + \dots + p^{i-1})$, and each factor is $1$ modulo $p$. (This is $n_p \equiv 1$ for $GL_n(\mathbb{F}_p)$, seen directly.)

(c) The Sylow $p$-subgroups have order $p^{n(n-1)/2} = p$ for $n = 2$; two different ones meet in a subgroup of order dividing $p$ and less than $p$, so in $I$.

**Techniques.** None from the registry. Each part is read off the theorem on $GL_n$.

**Where else.** The same comparison of $n_p$ with the index is Exercise 17 for symmetric groups; in $GL_3(\mathbb{F}_p)$ different Sylow $p$-subgroups can share more than $I$, which is the situation studied in [[grp.sylow.sylow-intersection-normaliser]].

</details>

## Techniques in this lesson

**[[tech.realise-inside-a-concrete-group]]: model the group as permutations, matrices or affine maps.** Used here for $W_k$, written as triangular maps on digits; for the normaliser in $S_p$, recognised as the affine maps of $\mathbb{Z}/p$; and in [[grp.sylow.eg-gl2-f3]], where $GL_2(\mathbb{F}_3)$ is mapped onto $S_4$ by its action on lines. Where else: [[grp.sylow.existence.proof-embed-in-gl]]; [[grp.sylow.eg-affine-maps]].

**[[tech.act-on-lines]]: let a linear group act on the one-dimensional subspaces.** Used in Case 2 of the pair (the Sylow $3$-subgroups belong to lines), in [[grp.sylow.eg-gl2-f3]] (the homomorphism onto $S_4$ with kernel the scalars), and in Step 1 of [[grp.sylow.sylow-of-gl.proof-flag-stabiliser]] (a fixed line). Where else: [[grp.linear.kernel-on-lines]]; [[grp.linear.psl2-f7-is-gl3-f2]].

**[[tech.stabilise-a-flag]]: see $B$ as the stabiliser of a chain of subspaces and $U$ as its unipotent part.** Used in both proofs of [[grp.sylow.sylow-of-gl]] and in Exercise 4. Where else: [[grp.linear.borel-self-normalising]]; [[grp.linear.flag-action]]; [[x.grp.sylow.existence.10]].

**[[tech.count-by-successive-choices]]: choose one piece at a time and multiply.** Used for the order of $GL_n(\mathbb{F}_q)$ and the number of flags (both proofs of [[grp.sylow.sylow-of-gl]], Exercise 4), and for the ordered lists of blocks in Proof B of [[grp.sylow.sylow-of-sn]]. Where else: [[grp.linear.order-of-gl]]; [[grp.permutations.count-by-cycle-type]].

**[[tech.compute-order-by-orbit-and-stabiliser]]: an order or an index as orbit size times stabiliser.** Used for the number of flags as $[G:B]$ in Proof A of [[grp.sylow.sylow-of-gl]] and, the other way round, for $|G|$ as the number of flags times $|B|$ in Proof B, the index of the block stabiliser in Proof B of [[grp.sylow.sylow-of-sn]], and the index of $Y$ in Exercise 18. Where else: [[grp.linear.order-of-gl.proof-orbit-stabiliser-on-non-zero-vectors]]; [[grp.actions.eg-cube-rotations]].

**[[tech.conjugate-by-relabelling]]: conjugating a permutation applies the conjugator to its entries.** Used in Case 1 of the pair ($\sigma P_\Pi \sigma^{-1} = P_{\sigma(\Pi)}$), in [[grp.sylow.eg-a5]] (the even permutations fixing $5$ normalise the Klein four-group, and the $5$-cycle does not), and in Step 5 of Proof A of [[grp.sylow.sylow-of-sn]] (conjugates of the block subgroup are block subgroups). Where else: [[grp.permutations.conjugacy-is-cycle-type]]; [[grp.zoo.s4-sylow-subgroups]].

**[[tech.count-elements-by-order]]: sort elements by order and use that subgroups of prime order share only $e$.** Used in Proof A of [[grp.sylow.sylow-of-sp]], the counts for $p = 3, 5$ and the element count in [[grp.sylow.eg-a5]], and Exercises 2, 3, 7, 14 and 16. Where else: [[grp.sylow.elements-of-order-p]]; [[grp.sylow.eg-orders-with-one-group]].

**[[tech.count-two-ways]]: count one set in two ways.** Used for Legendre's formula in Proof A of [[grp.sylow.sylow-of-sn]] (the pairs $(m, i)$ with $p^i \mid m$). Where else: [[grp.actions.orbit-stabiliser.proof-count-fibres]]; [[grp.sylow.existence.proof-wielandt-subsets]].

**[[tech.count-fixed-points-mod-p]]: a $p$-group's fixed points are congruent to the size of the set modulo $p$.** Used in Step 1 of [[grp.sylow.sylow-of-gl.proof-flag-stabiliser]] (a fixed non-zero vector) and in Exercise 2 (a fixed point of a Sylow $2$-subgroup of $S_5$). Where else: [[grp.sylow.counting]]; [[grp.pgroups.centre-nontrivial]].

**[[tech.act-by-conjugation-on-subgroups]]: let the group act on its Sylow subgroups.** Used in Proof A of [[grp.sylow.sylow-of-dihedral]] ($r$ shifts the index of $H_j$ by $-2$) and in the pair. Where else: [[grp.sylow.counting.proof-orbit-stabiliser-on-sylows]]; [[grp.sylow.sylow-count-factorial]].

**[[tech.narrow-the-sylow-count]]: list the divisors of the index that are $1$ modulo $p$.** Used in [[grp.sylow.eg-a5]], where $n_2 \in \lbrace 1, 3, 5, 15 \rbrace$ is then cut down by the normaliser. Where else: [[grp.sylow.forced-means-normal]]; [[grp.sylow.eg-order-twenty]].

**[[tech.act-on-normal-subgroup-by-automorphisms]]: the normaliser modulo the centraliser embeds in the automorphisms.** Used in Proof B of [[grp.sylow.sylow-of-sp]]. Where else: [[grp.sylow.order-pq]]; [[grp.homs.n-over-c]].

**[[tech.compare-sizes-to-force-equality]]: prove one inclusion and let the count give the other.** Used in Proof A of [[grp.sylow.sylow-of-sp]] (the $p(p-1)$ affine maps fill a normaliser of that order), in [[grp.sylow.eg-a5]] ($A \le N(V)$, both of order $12$) and in Exercises 13 and 14. Where else: [[grp.sylow.pair-order-15-and-order-21]]; [[grp.sylow.maximal-has-full-order]].

**[[tech.partition-and-compare-sizes]]: split a set into pieces of equal size and divide.** Used in Proof B of [[grp.sylow.sylow-of-dihedral]] (the reflections split into sets of $2^a$) and in Proof A of [[grp.sylow.sylow-of-sp]] (the $p$-cycles split into sets of $p - 1$). Where else: [[grp.cosets.lagrange]]; [[grp.actions.orbit-stabiliser.proof-count-fibres]].

**[[tech.follow-a-sylow-into-subgroup-or-quotient]] and [[tech.lift-from-a-quotient]]: pass a Sylow subgroup through a normal subgroup or a quotient.** Used in [[grp.sylow.eg-gl2-f3]] (Sylow $2$-subgroups as preimages from $S_4$) and Exercises 13 and 14 (intersecting with $A_6$ and $SL_2(\mathbb{F}_3)$). Where else: [[grp.sylow.sylow-of-quotient]]; [[grp.sylow.sylow-of-normal-subgroup]].

**[[tech.tabulate-and-guess]]: compute a run of cases and look for the pattern.** Used in Exercise 17. Where else: [[x.grp.sylow.conjugacy-and-counting.01]]; [[grp.sylow.eg-unforced-orders]].

Exercises 1, 5, 6, 8, 9, 10, 11, 12, 15 and 19 use none of these techniques; each says so and says what it does instead.

## Connections

- **What the lesson uses.** The Sylow theorems in collected form ([[grp.sylow.sylow-theorems]]); the order of $GL_n(\mathbb{F}_q)$ and the triangular groups from the linear cluster ([[grp.linear.order-of-gl]], [[grp.linear.triangular-and-diagonal-groups]], [[grp.linear.unitriangular-normal-in-triangular]]); cycle types and their counts from the cluster on permutations; the binomial congruence ([[grp.sylow.binomial-congruence]]) in Proof B for symmetric groups; the fixed-point congruence ([[grp.actions.fixed-point-congruence]]) in Proof B for $GL_n$.
- **No circle with the existence lesson.** The embedding proof of existence, [[grp.sylow.existence.proof-embed-in-gl]], needs a subgroup of $GL_N(\mathbb{F}_p)$ of the full $p$-power order, and gets it from the count of ordered bases. Part 1 of [[grp.sylow.sylow-of-gl]] is that same count in Proof A, and a count of flags in Proof B; neither uses a Sylow theorem. The parts of this lesson that do use the Sylow theorems (parts 2 and 3 in Proof A) are not used there, and Proof B uses none at all.
- **What it is the same idea as.** The block form of $W_k$ is the iterated wreath product of cyclic groups ([[grp.products.wreath-product]], [[grp.products.iterated-wreath-of-cp]]), and Proof B for symmetric groups is the comparison of recursions planned for that statement. The normaliser of the unitriangular group is the stabiliser of the standard flag in any field ([[grp.linear.borel-self-normalising]]); Steps 1, 3 and 4 of Proof B for $GL_n$ give [[grp.linear.p-subgroups-fix-a-vector]] over a finite field. Wilson's theorem appears here as $n_p(S_p) \equiv 1$; it is also proved by pairing units with their inverses ([[grp.foundations.wilson-theorem]]) and by letting a cyclic group act on $p$-cycles ([[grp.actions.fermat-and-wilson]]).
- **What specialises it.** The Sylow subgroups of $S_4$ as symmetries of squares ([[grp.zoo.s4-sylow-subgroups]]) are part 3 of the theorem on symmetric groups with $p = 2$, $k = 2$. The Sylow subgroups of the dihedral groups are among the subgroups listed in [[grp.zoo.dn-subgroups]].
- **What uses it.** The later lessons of this cluster test their arguments on these groups: $A_5$ in the recognition of simple groups of order $60$ ([[grp.sylow.simple-of-order-60]]), $GL_3(\mathbb{F}_2)$ in the first look at order $168$ ([[grp.sylow.eg-gl3-f2]]), and the order of a Sylow subgroup of $S_n$ in the test of whether a group of given order can embed in $S_n$ ([[grp.sylow.prime-power-factorial-test]]). The self-normalising question for $D_n$ is [[x.grp.sylow.normalisers-and-inheritance.04]].
- **What it is easily confused with.** The unitriangular group is a Sylow subgroup only for the characteristic. The Sylow $2$-subgroups of $S_n$ are dihedral for $n = 4, 5$ and for no $n \ge 6$ (proved in [[grp.sylow.false-sylow-2-of-sn-is-dihedral]]). Disjoint $p$-cycles give a Sylow subgroup of $S_n$ only below $p^2$. The congruence for subgroups generated by $n$-cycles holds only for prime $n$. Each is a false statement above with a witness. The example [[grp.sylow.eg-a5]] finds $n_2(A_5) = 5$ by a normaliser; [[x.grp.sylow.conjugacy-and-counting.02]] finds it by listing the subgroups.

## Check record

**Attack, round 1 (5 December 2026).** One attacking agent, given only this lesson file, read every unit: the front matter, the pair, the four theorems and their eight proofs with the comparisons, the two examples, the four false statements, Exercises 1 to 19, and the techniques and connections sections. It re-derived every proof and solution by hand and recomputed every concrete claim with its own Python (permutations composed right to left, matrices over $\mathbb{F}_2$, $\mathbb{F}_3$, $\mathbb{F}_5$ and its own arithmetic for $\mathbb{F}_4$, normalisers by brute force, sympy only for Sylow subgroups and orders). Every number it recomputed agreed with the lesson, and it found no proof wrong. It noted three general claims that the lesson stated but only checked in small cases. It raised 13 objections: 0 errors, 4 gaps, 2 unclear, 7 nits. The writer re-verified each before answering it; all 13 were accepted, none is open and no unit is disputed.

1. *Gap, [[grp.sylow.pair-squares-and-lines]].* Case 1 showed only $n_2(S_4) \le 3$: it never showed the three subgroups $P_\Pi$ to be different. **Accepted and fixed:** the transposition $(1\,3)$ lies in $P_{13 \mid 24}$ and keeps neither other splitting, and by relabelling each $P_\Pi$ has such a transposition.
2. *Nit, the same unit.* "The diagonal ones among them normalise $P_L$ without lying in it" included $I$. **Accepted and fixed:** "other than $I$".
3. *Nit, [[grp.sylow.sylow-of-sn.proof-recursion-and-index]].* The start $w_1 = 1$ came from the count of Proof A that this proof claims to replace, and the block form is stated only for $k \ge 2$. **Accepted and fixed:** $|W_1| = p$ is now read off the definition (the maps $x \mapsto x + f_1$), and $e_1 = 1$ off the recursion for $k = 1$.
4. *Gap, [[grp.sylow.sylow-of-gl.proof-flag-stabiliser]].* Presented as a full proof, it proved neither part 1 nor that $U$ has the full $p$-power order, and so reached only maximality, which is formulation A, not the lesson's definition. **Accepted and fixed, in a different way from the one proposed:** Proof B is now a complete proof of all three parts. A new Step 3 shows that $G$ acts transitively on complete flags with stabiliser $B$, counts the flags, and gets $|G|$ as their number times $|B|$ by orbit–stabiliser, which gives part 1 without counting bases. Step 5 is written for both formulations of the definition of a Sylow subgroup (full order, using Step 3; maximal, using Step 4), so the proof uses no Sylow theorem, not even that a maximal $p$-subgroup has the full order, and it cannot create a circle with [[grp.sylow.existence.proof-embed-in-gl]]. Its Idea, Uses and Packaging, the comparison of the two proofs, the "No circle" bullet of Connections and the `assumes` reason for [[grp.actions.orbit-stabiliser]] were rewritten to match. The direct proof that $U$ is maximal is kept as a remark in Step 4, and [[grp.sylow.sylow-subgroup]] is added to `assumes` and to the Uses line.
5. *Gap, [[grp.sylow.false-sylow-2-of-sn-is-dihedral]] and Connections.* "Dihedral for no $n \ge 6$" was checked only for $n = 6, 7, 8$. **Accepted and fixed:** the attacker's argument was verified and is now in the unit, in the writer's words. A dihedral group of order $2^e$ needs an element of order $2^{e-1}$, which in $S_n$ needs $2^{e-1} \le n$; writing $n = 2^r + s$, $e \ge 2^r - 1$, and $2^{e-1} > n$ both for $r \ge 3$ (from $2^r \ge r + 3$) and for $r = 2$ ($e = 4$). The Connections sentence now points to the unit.
6. *Gap, [[x.grp.sylow.sylow-in-concrete-groups.14]].* The solution assumed that the $16$ elements of order $3$ and $6$ were all the elements of $SL_2(\mathbb{F}_3)$ of order divisible by $3$. **Accepted and fixed** as proposed: a Sylow $2$-subgroup contains none of the $16$, so it lies in the other $8$ elements and, having $8$ elements, is that set. The claim about all elements of order divisible by $3$ is no longer made.
7. *Unclear, [[x.grp.sylow.sylow-in-concrete-groups.07]].* Line G is true for $p = 2$. **Accepted and fixed:** G is now called false for every $p \ge 3$, with the remark that for $p = 2$ both its halves hold but a line true only for $p = 2$ cannot be a step of a proof for every prime. The answer is unchanged.
8. *Nit, [[x.grp.sylow.sylow-in-concrete-groups.10]].* Part (c) did not say why odd $m$ fails. **Accepted and fixed:** for odd $m$, $(-u)^m = -u^m$, and $u^m$ is one of $I, u, u^2$, none of which is $-I$ (orders $1$, $3$ against $2$); the argument is noted to need only that $u$ has order $3$, which Exercise 14 now uses.
9. *Nit, [[x.grp.sylow.sylow-in-concrete-groups.17]].* Part (b) asserted that Sylow $2$-subgroups of $S_n$ are self-normalising for every $n$ without proof. **Accepted and fixed:** the solution now proves it. Step 1 shows $N(W_k) = W_k$ in $S_{2^k}$: the stabiliser of a point $x$ in $W_k$ has orbits $\lbrace x \rbrace$, $O_1(x), \dots, O_k(x)$ of sizes $1, 2^{k-1}, \dots, 1$; a normalising permutation carries them to the orbits for its image, so it respects agreement in the first $m$ digits for every $m$, and since every bijection of $\mathbb{Z}/2$ is a translation it is triangular. Step 2 reduces general $n$ to Step 1, since the orbits of $P$ are blocks of different sizes. The solution also says where the two uses of $p = 2$ fail for odd $p$.
10. *Unclear, front matter, the connection from [[grp.sylow.sylow-of-gl.proof-flag-stabiliser]] to [[grp.linear.p-subgroups-fix-a-vector]].* Labelled `generalises`, while the text said Step 1 is that statement over a finite field. **Accepted and fixed, with a different label from the ones proposed:** the linear statement, as planned in its blueprint, covers any field of characteristic $p$ and concludes both a fixed vector and conjugacy into $U$, which is a fixed complete flag; so Step 1 is its case $F = \mathbb{F}_q$, and the relation is now `specialises`, with the reason saying so.
11. *Nit, front matter.* [[grp.sylow.sylow-subgroup]] and [[grp.products.wreath-product]] were cited but not in `assumes`, and the reason for [[grp.sylow.conjugacy]] omitted Proof A for $GL_n$ and Exercises 11 (b) and 17 (c). **Accepted and fixed:** both added, the second marked as naming only; the conjugacy reason extended.
12. *Nit, techniques section and [[x.grp.sylow.sylow-in-concrete-groups.13]].* The section listed Exercise 13 under [[tech.compare-sizes-to-force-equality]], but the exercise's own Techniques line did not. **Accepted and fixed:** the solution does make the move ($Q \le N_{A_6}(Q)$, both of order $8$), so the exercise's Techniques line now names it.
13. *Nit, [[x.grp.sylow.sylow-in-concrete-groups.02]].* "Where else" said the false statement on dihedral Sylow subgroups reduces $S_5$ to $S_4$ by a fixed point; it does not. **Accepted and fixed:** it now says that this exercise proves the description of the Sylow $2$-subgroups of $S_5$ which that false statement takes for granted.

**Units whose text changed after round 1:** grp.sylow.pair-squares-and-lines, grp.sylow.sylow-of-sn.proof-recursion-and-index, grp.sylow.sylow-of-gl.proof-flag-stabiliser (rewritten in large part, with the comparison that ends it), grp.sylow.false-sylow-2-of-sn-is-dihedral, x.grp.sylow.sylow-in-concrete-groups.02, x.grp.sylow.sylow-in-concrete-groups.07, x.grp.sylow.sylow-in-concrete-groups.10, x.grp.sylow.sylow-in-concrete-groups.13, x.grp.sylow.sylow-in-concrete-groups.14 and x.grp.sylow.sylow-in-concrete-groups.17. The front matter (`assumes`, one connection, `checks`), the techniques section, the Connections section and this Check record changed as well. These changes were examined by a second attacker in round 2, below, which covered the changed units and the units of the four gaps (all among the changed units). Every unit is marked `attacked` because round 1 examined every unit.

**Attack, round 2 (5 December 2026).** A fresh attacking agent, given only this lesson file, read the front matter and this Check record, then re-derived by hand the ten units that changed after round 1: the pair, Proof B for symmetric groups, Proof B for $GL_n$ (Steps 1 to 5, its Idea, Uses and the comparison that ends it), the false statement on dihedral Sylow $2$-subgroups (the witness and the argument for $n \ge 6$), and Exercises 2, 7, 10, 13, 14 and 17; it also read the techniques section and the Connections section. In Proof B for $GL_n$ it looked for a hidden circle and found none: $|G|$ comes from orbit–stabiliser on flags, the flags are counted by induction and $|B|$ directly, without a Sylow theorem or a count of bases, and Step 5 holds under both formulations of the definition. It recomputed the concrete claims with its own Python (among them the pair, $n_2(S_5) = 15$, Exercise 13, Exercises 14 and 10 (c), $n_2(S_n)$ equal to the odd part of $n!$ for $2 \le n \le 11$ by brute-force normalisers, the orbit structure of point stabilisers in $W_k$ for $k \le 4$, the map $\mu$ for $(p, k) = (3, 1), (3, 2), (5, 1), (5, 2)$, the steps of Proof B for $GL_n$ for six pairs $(n, q)$ up to $GL_3(\mathbb{F}_3)$ and $GL_4(\mathbb{F}_2)$, and $2^{e-1} > n$ for $6 \le n < 5000$), and everything agreed with the lesson. It judged all four gaps of round 1 resolved and the round-1 record, its counts and the `check` attributes of the changed units accurate. It raised 6 objections: 0 errors, 0 gaps, 0 unclear, 6 nits. The writer re-verified each before answering it; all 6 were accepted, none is open and no unit is disputed.

1. *Nit, [[grp.sylow.sylow-of-gl.proof-flag-stabiliser]] and the front-matter connection to [[grp.linear.p-subgroups-fix-a-vector]].* The comparison said Step 1 shows every $p$-subgroup conjugate into $U$, but Step 1 gives only a fixed flag; conjugacy into $U$ also needs the transitivity of Step 3 and Step 4. The Uses line omitted [[grp.cosets.lagrange]], used in Steps 1 and 4. **Accepted and fixed:** the comparison now says "Steps 1, 3 and 4" and gives the chain (a fixed flag $gF_0$, so inside $gBg^{-1}$, hence inside $gUg^{-1}$); the connection reason and the matching sentence of the Connections section say the same; Lagrange's theorem is added to the Uses line.
2. *Nit, [[grp.sylow.sylow-of-sn.proof-recursion-and-index]].* Step 2 took $|P| = \prod_j |W_j|^{a_j}$, which needs $P$ to be the direct product of its copies of $W_j$, proved in Step 5 of Proof A, outside the steps this proof says it shares. **Accepted and fixed:** Step 2 now proves the direct product in one sentence (copies on disjoint blocks commute, and an element of $P$ is the product of its restrictions to the blocks, each in the copy there) and states $|P| = \prod_j |W_j|^{a_j}$.
3. *Nit, [[grp.sylow.false-sylow-2-of-sn-is-dihedral]].* "Where the argument fails" said that from six points on the blocks have two different sizes, but $S_5$ already has blocks of sizes $4$ and $1$. **Accepted and fixed:** it now says that from six points on there are two blocks with at least two points each (sizes $4$ and $2$ for $n = 6, 7$) or a block of size $2^r$ with $r \ge 3$ (for $n \ge 8$).
4. *Nit, [[x.grp.sylow.sylow-in-concrete-groups.14]].* The last step (a Sylow $2$-subgroup lies in a set of $8$ elements and has $8$ elements) is [[tech.compare-sizes-to-force-equality]], which neither the exercise's Techniques line nor the techniques section named. **Accepted and fixed:** both now name it.
5. *Nit, front matter (`assumes`).* The reason for [[grp.sylow.conjugacy]] omitted Exercise 17 (b), Step 2; the reason for [[grp.actions.orbit-stabiliser]] omitted Proof B of the theorem on $S_p$; the reason for [[grp.permutations.conjugacy-is-cycle-type]] omitted Step 5 of Proof A for symmetric groups. **Accepted and fixed:** all three reasons now name these uses.
6. *Nit, [[x.grp.sylow.sylow-in-concrete-groups.17]].* In (a), the $S_6$ case cited Exercise 13 for the orbits of $P$, which that exercise computes only for $Q = P \cap A_6$; in Step 1 of (b), "the other orbits have different sizes" could be misread, since $O_k(x)$ has the size of $\lbrace x \rbrace$. **Accepted and fixed:** (a) now gives $P = W \times \langle (5\,6) \rangle$ and its orbits $\lbrace 1, 2, 3, 4 \rbrace$ (because $W$ contains a $4$-cycle) and $\lbrace 5, 6 \rbrace$ directly; (b) now says that the remaining orbits $O_1(x), \dots, O_k(x)$ have pairwise different sizes.

**Units whose text changed after round 2:** grp.sylow.sylow-of-sn.proof-recursion-and-index (Step 2), grp.sylow.sylow-of-gl.proof-flag-stabiliser (the Uses line and the comparison), grp.sylow.false-sylow-2-of-sn-is-dihedral ("Where the argument fails"), x.grp.sylow.sylow-in-concrete-groups.14 (the Techniques line) and x.grp.sylow.sylow-in-concrete-groups.17 ((a) and Step 1 of (b)). The front matter (three `assumes` reasons, one connection reason, `checks`), the techniques section, one sentence of the Connections section and this Check record changed as well. There is no third round: these small edits have not been re-examined by an attacker.

**Script.** `checks/sylow_in_concrete_groups.py` builds permutations as tuples and matrices over prime fields as tuples of rows, with its own products (the right-hand factor acts first, as in the lesson); sympy is used only to cross-check the orders of Sylow subgroups of symmetric groups and of $GL_2(\mathbb{F}_3)$, the latter as permutations of its eight non-zero vectors. It asserts:

- every concrete claim of the pair (including that $(1\,3)$ keeps only the splitting $13 \mid 24$, and that each $P_\Pi$ has a transposition keeping only $\Pi$), of [[grp.sylow.eg-a5]], of [[grp.sylow.eg-gl2-f3]], of the false statements on the unitriangular group and on dihedral Sylow subgroups of $S_n$, and of Exercises 1, 2, 3, 4, 8, 10, 13 and 14, which are the units marked `script`. For the dihedral false statement this includes $e = 3$ for $n = 4, 5$, and, for every $n$ from $6$ to $2999$, the bounds $e \ge 2^r - 1$, $2^r \ge r + 3$ when $r \ge 3$, $e = 4$ when $r = 2$, and $2^{e-1} > n$, and that each such $n$ has two binary digits $1$ in positions $\ge 1$ or a digit $1$ in a position $\ge 3$ (the blocks named in "Where the argument fails"). For Exercise 10 it includes that $u^m$ is always one of $I, u, u^2$ and that $-g$ has order $6$ for each of the eight $g$ of order $3$; for Exercise 14, that the eight elements of order $3$ and their negatives are $16$ different elements of $SL_2(\mathbb{F}_3)$ whose complement is the subgroup $Q_8$;
- instances of the theorems, which do not earn the mark: Legendre's formula in all three forms for $p \le 13$ and $n \le 120$; that the triangular maps form a group of the stated order, equal to the group generated by the block shift and a copy of $W_{k-1}$, for $(p, k) = (2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (5, 1)$; $|W_1| = p$ and $e_1 = 1$; the orders of the product subgroups for $n \le 10$; the recursion $e_k = p e_{k-1} + 1$ and the binomial residues of Proof B for $n \le 60$; for $p \le 7$, the counts and the normaliser and centraliser in $S_p$, and Wilson's theorem for $p < 200$; for seven pairs $(n, q)$ up to $GL_3(\mathbb{F}_3)$ and $GL_4(\mathbb{F}_2)$, the orders of $G$, $B$ and $U$, $N(U) = B$, the number of conjugates of $U$ and of complete flags, the fixed vectors of $U$ and the claim $X_j = V_{n-j}$ of Proof A; for the steps of Proof B and five pairs $(n, q)$ up to $GL_3(\mathbb{F}_3)$, that $U$ fixes exactly one flag, every $p$-element fixes a non-zero vector, $|G|$ is the number of flags times $|B|$, $G$ is transitive on flags with stabiliser $B$, every $p$-element of $B$ lies in $U$, and each conjugate of $U$ fixes exactly one flag, different conjugates different flags; for $3 \le n \le 40$, the Sylow subgroups of $D_n$ found by brute force, their conjugation and types, and the intersections in Proof B;
- instances of the remaining exercises: Exercise 5 for $D_{12}$ and, through the dihedral checks, for $n \le 40$; the boundary $n < p^2$ for $p = 2, 3$ and $n < 12$ (Exercises 6 and 11); the digit identity for $n < 400$ (Exercise 9); the counts of Exercise 16 for $p = 2, 3, 5$; for Exercise 17, the table up to $n = 8$, the orbits $\lbrace 1, 2, 3, 4 \rbrace$ and $\lbrace 5, 6 \rbrace$ of $W \times \langle (5\,6) \rangle$ in $S_6$ and the $4$-cycle in $W$, the orbits $O_i(x)$ of every point stabiliser in $W_k$ for $p = 2$, $k \le 4$ (and, for contrast, $p = 3$, $k = 2$, with $p - 1$ orbits of each size), the transitivity of $W_k$, and the map $\mu$ for $p = 3, 5, 7$ and $n \le 7$; Kummer's count of carries for $n \le 40$ (Exercise 18); and Exercise 19 for small cases; and the witnesses of the false statements on disjoint cycles and on $n$-cycles.

The script finishes in about twenty-five seconds.

**What nothing checks.** The proofs, read as arguments, and every general statement: the four theorems, the general claims of the exercises, the proof in Exercise 17 (b) that the Sylow $2$-subgroups of $S_n$ are self-normalising for every $n$ (the script checks it only for $n \le 8$, and the orbit structure it rests on only for $k \le 4$), and the proof that no $n \ge 6$ has dihedral Sylow $2$-subgroups (the script checks its inequalities for $n < 3000$, not the reasoning). Round 1 read all of these, and round 2 re-read the parts rewritten after round 1; the small edits made after round 2 have not been re-read. The pair, the two examples, two of the four false statements and eight exercises are marked `script`; every unit is marked `attacked`.
