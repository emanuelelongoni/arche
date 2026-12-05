---
id: lesson.grp.pgroups.counting-subgroups
title: Counting subgroups modulo p
cluster: grp.pgroups
state: draft
assumes:
  - id: grp.pgroups.p-group
    reason: Every theorem except the one on solutions of x^p = e is about a group of order p^n; the example on infinite 2-groups uses the element-wise definition.
  - id: grp.pgroups.maximal-subgroups
    reason: The lemma on maximal subgroups containing a subgroup uses that the maximal subgroups are the subgroups of index p and that they are normal; Exercise 10(b) uses that every proper subgroup lies in a maximal one.
  - id: grp.nilpotent.frattini-subgroup
    reason: The lemma and Proof A use the Frattini subgroup, the intersection of the maximal subgroups, and that every maximal subgroup contains it.
  - id: grp.pgroups.burnside-basis
    reason: The lemma uses that G/Phi(G) is elementary abelian of order p^d and that a subset of G whose image generates G/Phi(G) generates G.
  - id: grp.pgroups.rank-of-p-group
    reason: The lemma, Proof A and Exercises 8, 9 and 16 write d(G) for the dimension of G/Phi(G).
  - id: grp.pgroups.maximal-subgroup-count
    reason: Proof A uses that G has (p^d - 1)/(p - 1) maximal subgroups; it is the case H = e of the lemma. Exercise 15 sums over the maximal subgroups and uses that their number is 1 modulo p; Exercise 16 reads the number modulo p^2.
  - id: grp.pgroups.cyclic-iff-one-maximal
    reason: Exercises 11 and 16 use that a p-group with d(G) = 1, equivalently with one maximal subgroup, is cyclic.
  - id: grp.pgroups.elementary-abelian-classification
    reason: The lemma and the proof of the theorem on normal subgroups identify an elementary abelian group of order p^e with C_p^e.
  - id: grp.pgroups.elementary-abelian-subgroup-count
    reason: The lemma counts the subgroups of index p of C_p^e, and the proof on normal subgroups the subgroups of order p of C_p^a, by the Gaussian binomial coefficients; the example on C_p^n quotes the theorem in full.
  - id: grp.pgroups.omega-and-p-th-powers
    reason: The proof on normal subgroups uses that the elements x with x^p = e of a finite abelian p-group form an elementary abelian subgroup.
  - id: grp.pgroups.centre-nontrivial
    reason: The proof on normal subgroups starts from a non-trivial centre.
  - id: grp.pgroups.order-p-squared
    reason: Exercise 10(a) uses that every group of order p^2 is abelian, so that for k <= 2 the abelian subgroups of order p^k are all the subgroups of order p^k.
  - id: grp.pgroups.normal-meets-centre
    reason: The proof on normal subgroups uses that a non-trivial normal subgroup meets the centre in more than e; Exercise 1 uses it for the Heisenberg group.
  - id: grp.pgroups.subgroups-of-every-order
    reason: The lesson gives a further proof of it, from the count of subgroups by Proof A, which does not depend on it; the theorem on normal subgroups and the Connections compare the two.
  - id: grp.actions.fixed-point-congruence
    reason: The proof on solutions of x^p = e lets a group of order p act on tuples; Proof B, the further proof of the theorem on subgroups of every order and Exercises 14 and 15 let G act on subgroups by conjugation; all read the number of fixed points modulo p.
  - id: grp.actions.orbit-stabiliser
    reason: The further proof of the theorem on subgroups of every order reads the size of a conjugation orbit as the index of a normaliser.
  - id: grp.homs.correspondence
    reason: The lemma, the proof on normal subgroups and Exercises 1, 8, 13 and 14 match subgroups (and normal subgroups) of G containing N with subgroups of G/N.
  - id: grp.cosets.lagrange
    reason: The proof on solutions of x^p = e uses that each element other than e of a group of order p has order p, and the remark under that theorem that no element other than e has x^p = e when p does not divide |G|; the lemma gets |M/Phi| = |M|/|Phi|; Exercise 4 uses that every subgroup of G has order p^k with k <= n; Exercise 12 uses that the order of an element of a cyclic group of order p^k divides p^k.
  - id: grp.foundations.order-of-power
    reason: The proof on normal subgroups finds an element of order p as a power of any element other than e.
  - id: grp.zoo.cn-subgroup-lattice
    reason: The example on groups of order 8 and Exercises 12 and 17 use that a cyclic group has exactly one subgroup of each order dividing its order.
  - id: grp.zoo.index-two-subgroup-contains-squares
    reason: Exercise 1 finds the subgroups of index 2 of D_8, Q_16 and C_4 x C_4 as the subgroups containing all squares.
  - id: grp.zoo.d4
    reason: The pair, the example of the double count and several exercises work in D_4 = <r, s>.
  - id: grp.zoo.q8
    reason: The pair and the false statement on a unique subgroup of order p work in Q_8.
  - id: grp.zoo.heisenberg-p
    reason: Exercises 1, 6 and 16 use the Heisenberg group of upper unitriangular 3 x 3 matrices over F_p.
  - id: grp.zoo.s4-subgroups
    reason: The example on orders that are not prime powers and Exercise 18 quote the numbers of subgroups of S_4 of each order.
  - id: grp.zoo.a4-subgroup-lattice
    reason: The example on orders that are not prime powers and Exercise 18 quote the subgroups of A_4.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: Exercises 2 and 18 count the elements of S_4 and A_4 of orders 2 and 3 by cycle type.
  - id: grp.pgroups.unique-subgroup-of-order-p
    reason: Exercises 11 and 17 use that a p-group with a unique subgroup of order p is cyclic or generalised quaternion.
  - id: grp.pgroups.generalised-quaternion-properties
    reason: Exercise 17 uses that a generalised quaternion group has a cyclic subgroup of index 2 and an element of order 4 outside it.
  - id: grp.zoo.q-and-q-mod-z
    reason: The example on infinite 2-groups uses the group of complex roots of unity of 2-power order.
techniques: [tech.count-two-ways, tech.count-fixed-points-mod-p, tech.act-by-conjugation-on-subgroups, tech.interpret-the-fixed-points, tech.induct-on-the-order, tech.induct-through-the-centre, tech.do-linear-algebra-over-fp, tech.lift-from-a-quotient, tech.build-a-set-to-act-on, tech.pair-off-with-an-involution, tech.count-elements-by-order, tech.tabulate-and-guess, tech.search-the-small-groups-first]
connections:
  - from: grp.pgroups.counting-subgroups
    rel: generalises
    to: grp.pgroups.elementary-abelian-subgroup-count
    reason: For G = C_p^n the subgroups of order p^k are the k-dimensional subspaces of F_p^n, so the theorem gives the congruence of the Gaussian binomial coefficient to 1 modulo p.
  - from: grp.pgroups.counting-subgroups-containing
    rel: generalises
    to: grp.pgroups.counting-subgroups
    reason: The theorem on subgroups of order p^k is the case H = e of the theorem on subgroups of order p^k containing H, and the proof of the second is the proof of the first restricted to pairs above H.
  - from: grp.pgroups.counting-elements-of-order-p
    rel: equivalent-to
    to: grp.actions.solutions-of-x-to-the-p
    reason: Both state that, when p divides |G|, the number of solutions of x^p = e is divisible by p, with the same consequences for elements and subgroups of order p; both are proved by rotating the p-tuples with product e.
  - from: grp.pgroups.counting-subgroups
    rel: uses
    to: grp.pgroups.maximal-subgroup-count
    reason: Proof A counts pairs (H, M) by M and needs the number of maximal subgroups, (p^d - 1)/(p - 1), modulo p.
  - from: grp.pgroups.counting-subgroups
    rel: uses
    to: grp.actions.fixed-point-congruence
    reason: Proof B lets G act by conjugation on its subgroups of order p^k; the fixed points are the normal ones, so the two counts agree modulo p.
  - from: grp.pgroups.counting-subgroups
    rel: same-idea-as
    to: grp.sylow.counting
    reason: In both, a p-group acts by conjugation on a set of subgroups and the count is read modulo p through the fixed points; for Sylow subgroups the acting group is one Sylow subgroup and it fixes only itself.
  - from: grp.pgroups.counting-normal-subgroups
    rel: generalises
    to: grp.pgroups.subgroups-of-every-order
    reason: A number congruent to 1 modulo p is not 0, so the count of normal subgroups of order p^k shows that one exists.
  - from: grp.pgroups.false-unique-subgroup-of-order-p-cyclic
    rel: contrasts-with
    to: grp.pgroups.unique-subgroup-of-order-p
    reason: A unique subgroup of order p does not force a p-group to be cyclic, and the theorem names the only other groups that can occur, the generalised quaternion groups.
checks:
  scripts: [checks/counting_subgroups.py]
  attack: {date: 2026-12-05, objections: 15, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 8 changed units, the front matter, Techniques and the Check record"}
---

# Counting subgroups modulo p

Throughout, $p$ is a prime and $G$ is a group of order $p^n$ with $n \ge 0$, unless a statement says otherwise. For $0 \le k \le n$ write $s_k(G)$ for the number of subgroups of $G$ of order $p^k$ and $\nu_k(G)$ for the number of those that are normal in $G$. The Frattini subgroup $\Phi(G)$ is the intersection of the maximal subgroups of $G$ ([[grp.nilpotent.frattini-subgroup]]), and $d(G)$ is the number with $|G / \Phi(G)| = p^{d(G)}$ ([[grp.pgroups.rank-of-p-group]]). $D_4 = \langle r, s \rangle$ is the group of symmetries of a square, with $r$ a quarter turn, $s$ a reflection and $s r s^{-1} = r^{-1}$.

## Two cases first

<!-- unit: kind=pair id=grp.pgroups.pair-subgroup-counts-of-d4-and-q8 check=attacked,script -->
**The subgroups of $D_4$ and of $Q_8$, counted by order.**

*Case 1: $D_4$.* Its elements are $e, r, r^2, r^3$ and $s, rs, r^2 s, r^3 s$. The rotations $r$ and $r^3$ have order $4$, and $r^2$ and the four reflections $r^i s$ have order $2$ (for the reflections, $r^i s\, r^i s = r^i r^{-i} = e$, because $s r^i s^{-1} = r^{-i}$). A subgroup of order $2$ is $\lbrace e, x \rbrace$ for an element $x$ of order $2$, so there are five. A group of order $4$ is cyclic or has three elements of order $2$. The only cyclic one here is $\langle r \rangle = \langle r^3 \rangle$. A non-cyclic one contains two reflections $r^i s$ and $r^j s$, whose product $r^i s\, r^j s = r^{i-j}$ must be its third element of order $2$, so $i - j \equiv 2 \pmod 4$ and the third element is $r^2$. That gives $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$. So the numbers of subgroups of orders $1, 2, 4, 8$ are

$$1, \quad 5, \quad 3, \quad 1 .$$

Which are normal? The three subgroups of order $4$ have index $2$, so they are normal. Of order $2$, only $\langle r^2 \rangle$ is: $r^2$ commutes with $r$ and with $s$, while $r s r^{-1} = r^2 s$ and $r (rs) r^{-1} = r^3 s$, so conjugation by $r$ swaps $\langle s \rangle$ with $\langle r^2 s \rangle$ and $\langle rs \rangle$ with $\langle r^3 s \rangle$. The numbers of normal subgroups are $1, 1, 3, 1$.

*Case 2: $Q_8$.* Its elements are $\pm 1, \pm i, \pm j, \pm k$ with $i^2 = j^2 = k^2 = -1$ and $ij = k$, $jk = i$, $ki = j$. Only $-1$ has order $2$; the other six non-identity elements have order $4$. So there is one subgroup of order $2$. A subgroup of order $4$ cannot have three elements of order $2$, so it is cyclic, generated by an element of order $4$: it is $\langle i \rangle$, $\langle j \rangle$ or $\langle k \rangle$, each $\lbrace \pm 1, \pm x \rbrace$. The numbers of subgroups of orders $1, 2, 4, 8$ are

$$1, \quad 1, \quad 3, \quad 1 ,$$

and every one of these subgroups is normal: $\langle -1 \rangle$ is the centre, and the others have index $2$ or are trivial or the whole group.

**Prompt.** Write the eight numbers of subgroups and the eight numbers of normal subgroups side by side. What do they have in common? In $D_4$, how do the subgroups that are not normal arrange themselves under conjugation?

<details>
<summary>What the two cases share</summary>

Every count is odd: $1, 5, 3, 1$ and $1, 1, 3, 1$ for all subgroups, and $1, 1, 3, 1$ for normal subgroups in both groups. The groups are different, the counts are different, and the parity is the same.

The subgroups of $D_4$ that are not normal come in pairs, $\lbrace \langle s \rangle, \langle r^2 s \rangle \rbrace$ and $\lbrace \langle rs \rangle, \langle r^3 s \rangle \rbrace$, each pair an orbit of conjugation. Orbits of a group of order $8$ have size $1$, $2$, $4$ or $8$, so the number of subgroups of a given order and the number of normal ones always have the same parity. That moves the question to normal subgroups, and there the counts are odd for a reason this lesson finds: in any group of order $p^n$, the number of subgroups of order $p^k$, and the number of normal ones, is congruent to $1$ modulo $p$ ([[grp.pgroups.counting-subgroups]], [[grp.pgroups.counting-normal-subgroups]]).

</details>

## Statements

<!-- unit: kind=theorem id=grp.pgroups.counting-subgroups check=attacked -->
**Theorem (subgroups of a $p$-group, counted modulo $p$).** Let $G$ be a group of order $p^n$. For every $k$ with $0 \le k \le n$,

$$s_k(G) \equiv 1 \pmod p .$$

In particular $s_k(G) \ge 1$: $G$ has a subgroup of every order dividing $|G|$. That $|G|$ is a power of $p$ is used in both proofs: in Proof A to make the maximal subgroups those of index $p$ and to read them in the vector space $G/\Phi(G)$, in Proof B to make every orbit of conjugation other than a fixed point have size divisible by $p$ and, through the theorem on normal subgroups, to give $G$ a non-trivial centre that every non-trivial normal subgroup meets. Neither use can be dropped from its proof, although for $S_3$ the conclusion survives. In $S_3$, of order $6$, the maximal subgroups are the subgroup of order $3$, of index $2$, and the three subgroups of order $2$, of index $3$, so they are not the subgroups of one index and $S_3/\Phi(S_3) = S_3$ is not a vector space: the count of maximal subgroups on which Proof A rests has no analogue. Conjugation moves the three subgroups of order $2$ in one orbit of size $3$, not divisible by $2$, and none of them is normal: the step of Proof B from all subgroups of order $2$ to the normal ones fails ([[grp.pgroups.eg-orders-that-are-not-prime-powers]]). Still $S_3$ has $3$ subgroups of order $2$, an odd number, as the theorem on solutions of $x^p = e$ below predicts for every finite group; what fails is the proofs, not that conclusion.

<!-- unit: kind=theorem id=grp.pgroups.counting-normal-subgroups check=attacked -->
**Theorem (normal subgroups, counted modulo $p$).** Let $G$ be a group of order $p^n$. For every $k$ with $0 \le k \le n$,

$$\nu_k(G) \equiv 1 \pmod p .$$

<!-- unit: kind=theorem id=grp.pgroups.counting-elements-of-order-p check=attacked -->
**Theorem (solutions of $x^p = e$).** Let $G$ be any finite group and $p$ a prime dividing $|G|$. The number of elements $x \in G$ with $x^p = e$ is divisible by $p$. Consequently the number of elements of order $p$ is congruent to $-1$ modulo $p$, and the number of subgroups of order $p$ is congruent to $1$ modulo $p$.

Here $G$ need not be a $p$-group. For a $p$-group the last part is the case $k = 1$ of [[grp.pgroups.counting-subgroups]]. If $p$ does not divide $|G|$, the only solution is $e$, by Lagrange's theorem, and $1$ is not divisible by $p$.

<!-- unit: kind=theorem id=grp.pgroups.maximal-subgroups-containing-a-subgroup check=attacked -->
**Lemma (maximal subgroups containing a subgroup).** Let $G$ have order $p^n$ with $n \ge 1$, let $d = d(G)$ and $\Phi = \Phi(G)$, and let $H$ be a subgroup with $H \ne G$. Then $H\Phi$ is a subgroup; write $|H\Phi / \Phi| = p^w$. Then $w < d$, and $H$ lies in exactly

$$\frac{p^{d-w} - 1}{p - 1} = 1 + p + \cdots + p^{d-w-1} \equiv 1 \pmod p$$

maximal subgroups of $G$. They are the preimages in $G$ of the subgroups of index $p$ of $G/\Phi$ that contain $H\Phi/\Phi$. For $H = \lbrace e \rbrace$ this is the count of all maximal subgroups, [[grp.pgroups.maximal-subgroup-count]]. The number depends on $H$ through $w$; only its residue modulo $p$ does not.

<!-- unit: kind=theorem id=grp.pgroups.counting-subgroups-containing check=attacked -->
**Theorem (subgroups containing a given subgroup).** Let $G$ have order $p^n$, let $H$ be a subgroup of order $p^j$, and let $j \le k \le n$. The number of subgroups $K$ of $G$ with $H \le K$ and $|K| = p^k$ is congruent to $1$ modulo $p$.

For $H = \lbrace e \rbrace$ this is [[grp.pgroups.counting-subgroups]].

## Proofs

<!-- unit: kind=proof id=grp.pgroups.counting-elements-of-order-p.proof-cyclic-shift-on-p-tuples of=grp.pgroups.counting-elements-of-order-p check=attacked -->
**Proof of the theorem on solutions of $x^p = e$: rotate the tuples with product $e$.**

*Idea.* A cyclic group of order $p$ rotates the $p$-tuples of elements of $G$ whose product is $e$. There are $|G|^{p-1}$ of them, a multiple of $p$, and the tuples fixed by rotation are the constant tuples $(x, \dots, x)$ with $x^p = e$.

Let $X$ be the set of $p$-tuples $(x_1, \dots, x_p)$ of elements of $G$ with $x_1 x_2 \cdots x_p = e$. For each choice of $x_1, \dots, x_{p-1}$ there is exactly one $x_p$ that completes a tuple of $X$, namely $(x_1 \cdots x_{p-1})^{-1}$. So $|X| = |G|^{p-1}$, and since $p$ divides $|G|$ and $p - 1 \ge 1$, $p$ divides $|X|$.

Let $\rho$ send $(x_1, x_2, \dots, x_p)$ to $(x_2, \dots, x_p, x_1)$. If $(x_1, \dots, x_p) \in X$ then

$$x_2 \cdots x_p x_1 = x_1^{-1} (x_1 x_2 \cdots x_p) x_1 = x_1^{-1} e\, x_1 = e ,$$

so $\rho$ maps $X$ to $X$. Rotating $p$ times returns every tuple to itself, so $\rho^p$ is the identity map of $X$. Let $C = \langle c \rangle$ be cyclic of order $p$ and let $c^i$ act on $X$ as $\rho^i$. This is well defined because $\rho^p$ is the identity, and it is an action: $c^0$ acts as the identity and $c^i c^j = c^{i+j}$ acts as $\rho^{i+j} = \rho^i \rho^j$.

A tuple is fixed by every element of $C$ exactly when it is fixed by the generator $c$, that is when $\rho(x_1, \dots, x_p) = (x_1, \dots, x_p)$. Comparing entries, this says $x_1 = x_2$, $x_2 = x_3$, ..., $x_{p-1} = x_p$: all entries are equal. A constant tuple $(x, \dots, x)$ lies in $X$ exactly when $x^p = e$. So $x \mapsto (x, \dots, x)$ is a bijection from the set of solutions of $x^p = e$ to the set of fixed points of $C$ on $X$.

$C$ has order $p$, so by the fixed-point congruence ([[grp.actions.fixed-point-congruence]]) the number of fixed points is congruent to $|X|$ modulo $p$, hence to $0$. This proves the first statement.

*The consequences.* The solutions of $x^p = e$ are $e$ and the elements of order $p$: an element $x \ne e$ with $x^p = e$ has order dividing $p$ and not $1$. So the number of elements of order $p$ is the number of solutions minus $1$, which is congruent to $-1$ modulo $p$. A subgroup of order $p$ is cyclic and each of its $p - 1$ elements other than $e$ has order $p$ ([[grp.cosets.lagrange]]). An element $x$ of order $p$ lies in exactly one subgroup of order $p$, namely $\langle x \rangle$: if $x \in K$ with $|K| = p$, then $\langle x \rangle \le K$ and both have order $p$. So, if $t$ is the number of subgroups of order $p$, the number of elements of order $p$ is $(p - 1) t$. Then $(p - 1) t \equiv -1 \pmod p$, and since $p - 1 \equiv -1$, this says $-t \equiv -1$, that is $t \equiv 1 \pmod p$. $\blacksquare$

*Uses.* [[grp.actions.fixed-point-congruence]], [[grp.cosets.lagrange]].
*Packaging.* Direct: a count of fixed points of a group of order $p$.

<!-- unit: kind=proof id=grp.pgroups.maximal-subgroups-containing-a-subgroup.proof-hyperplanes-containing-the-image of=grp.pgroups.maximal-subgroups-containing-a-subgroup check=attacked -->
**Proof of the lemma: hyperplanes containing the image of $H$.**

*Idea.* The maximal subgroups of $G$ are the preimages of the hyperplanes (subspaces of codimension $1$) of the vector space $V = G/\Phi$, and $M$ contains $H$ exactly when its hyperplane contains the image of $H$. The hyperplanes containing a subspace $W$ are the hyperplanes of $V/W$.

*Setting up.* Every maximal subgroup is normal ([[grp.pgroups.maximal-subgroups]], part 3), and an intersection of normal subgroups is normal, so $\Phi$ is normal in $G$. Hence $H\Phi$ is a subgroup and $W = H\Phi/\Phi$ is a subgroup of $V = G/\Phi$, of order $p^w$ by [[grp.cosets.lagrange]]. By the Burnside basis theorem ([[grp.pgroups.burnside-basis]]), $V$ is elementary abelian of order $p^d$.

*Step 1: $w < d$.* If $w = d$ then $W = V$, so the image of $H$ in $V$ generates $V$. By the Burnside basis theorem a subset of $G$ whose image generates $G/\Phi$ generates $G$, so $H$ generates $G$; $H$ is a subgroup, so $H = G$. That contradicts $H \ne G$.

*Step 2: from $G$ to $V$.* By the definition of $\Phi$ every maximal subgroup contains $\Phi$. By the correspondence theorem ([[grp.homs.correspondence]]), $M \mapsto M/\Phi$ is a bijection from the subgroups of $G$ containing $\Phi$ to the subgroups of $V$; it preserves inclusion, and $[G : M] = [V : M/\Phi]$ because $|M/\Phi| = |M|/|\Phi|$. The maximal subgroups of $G$ are exactly its subgroups of index $p$ ([[grp.pgroups.maximal-subgroups]], part 2), and they all contain $\Phi$, so they correspond to the subgroups of index $p$ of $V$. For such an $M$: if $H \le M$ then $H\Phi \le M$, because $M$ contains $H$ and $\Phi$ and is closed under products; conversely $H \le H\Phi$. So $H \le M$ exactly when $H\Phi \le M$, and by the correspondence exactly when $W \le M/\Phi$. Hence the maximal subgroups containing $H$ correspond to the subgroups of index $p$ of $V$ that contain $W$.

*Step 3: counting in $V$.* $V$ is abelian, so $W$ is normal in $V$, and by the correspondence theorem again $U \mapsto U/W$ is a bijection from the subgroups of $V$ containing $W$ to the subgroups of $V/W$, preserving the index. The group $V/W$ is abelian and $(vW)^p = v^p W = W$ for every $v$, so it is elementary abelian of order $p^e$ with $e = d - w \ge 1$, by Step 1. By [[grp.pgroups.elementary-abelian-classification]] it is isomorphic to $C_p^e$, and by [[grp.pgroups.elementary-abelian-subgroup-count]] its number of subgroups of order $p^{e-1}$, which are those of index $p$, is

$$\binom{e}{e-1}_p = \prod_{i=0}^{e-2} \frac{p^{e-i} - 1}{p^{e-1-i} - 1} = \frac{p^e - 1}{p - 1} ,$$

because the product telescopes (each numerator after the first cancels the denominator before it). This is $1 + p + \cdots + p^{e-1}$, which is congruent to $1$ modulo $p$. $\blacksquare$

*Uses.* [[grp.pgroups.maximal-subgroups]], [[grp.nilpotent.frattini-subgroup]], [[grp.pgroups.burnside-basis]], [[grp.homs.correspondence]], [[grp.pgroups.elementary-abelian-classification]], [[grp.pgroups.elementary-abelian-subgroup-count]], [[grp.cosets.lagrange]].
*Packaging.* Direct: two correspondences, then a count of hyperplanes.

<!-- unit: kind=proof id=grp.pgroups.counting-subgroups.proof-count-pairs-with-maximal-subgroups of=grp.pgroups.counting-subgroups check=attacked -->
**Proof A of the theorem on subgroups: count pairs $(H, M)$ with $M$ maximal.**

*Idea.* Count the pairs $(H, M)$ with $|H| = p^k$, $M$ maximal and $H \le M$. Counted by $M$: there are $1$ modulo $p$ maximal subgroups, and by induction each holds $1$ modulo $p$ subgroups of order $p^k$. Counted by $H$: each $H$ lies in $1$ modulo $p$ maximal subgroups. So the number of $H$ is $1$ modulo $p$.

The proof is by induction on $n$, for all $k$ at once: the statement to prove for $n$ is that every group of order $p^n$ has $s_k \equiv 1 \pmod p$ for every $k$ with $0 \le k \le n$. If $n = 0$, then $G$ is trivial and $s_0(G) = 1$. Let $n \ge 1$ and suppose the statement holds for $n - 1$. For $k = n$ the only subgroup of order $p^n$ is $G$, so $s_n(G) = 1$. Let $0 \le k \le n - 1$, let $\mathcal{M}$ be the set of maximal subgroups of $G$, and let

$$P = \lbrace (H, M) : M \in \mathcal{M},\ H \le M,\ |H| = p^k \rbrace .$$

*Counted by $M$.* Each $M \in \mathcal{M}$ has index $p$ ([[grp.pgroups.maximal-subgroups]]), so order $p^{n-1}$, and $k \le n - 1$. By the induction hypothesis $s_k(M) \equiv 1 \pmod p$. The number of maximal subgroups is $(p^d - 1)/(p - 1)$ with $d = d(G)$, and $d \ge 1$ because $G \ne \lbrace e \rbrace$ ([[grp.pgroups.maximal-subgroup-count]], or the lemma with $H = \lbrace e \rbrace$), which is congruent to $1$ modulo $p$. So

$$|P| = \sum_{M \in \mathcal{M}} s_k(M) \equiv |\mathcal{M}| \equiv 1 \pmod p .$$

*Counted by $H$.* Each subgroup $H$ of order $p^k$ is not $G$, because $k < n$. By the lemma [[grp.pgroups.maximal-subgroups-containing-a-subgroup]] it lies in a number $c(H)$ of maximal subgroups with $c(H) \equiv 1 \pmod p$. So

$$|P| = \sum_{|H| = p^k} c(H) \equiv s_k(G) \pmod p .$$

Comparing, $s_k(G) \equiv 1 \pmod p$. $\blacksquare$

The number $c(H)$ is not the same for all $H$ (in $D_4$ it is $3$ for $\langle r^2 \rangle$ and $1$ for $\langle s \rangle$; see [[grp.pgroups.eg-double-count-in-d4]]). The proof needs only that all the $c(H)$ have the same residue.

*Uses.* [[grp.pgroups.maximal-subgroups]], [[grp.pgroups.maximal-subgroup-count]], [[grp.pgroups.maximal-subgroups-containing-a-subgroup]].
*Packaging.* Induction on $n$; in the step, one set counted in two ways, modulo $p$.

<!-- unit: kind=proof id=grp.pgroups.counting-normal-subgroups.proof-pairs-with-central-subgroups-of-order-p of=grp.pgroups.counting-normal-subgroups check=attacked -->
**Proof of the theorem on normal subgroups: pair each normal subgroup with the central subgroups of order $p$ inside it.**

*Idea.* Count the pairs $(N, Z)$ with $N$ normal of order $p^k$ and $Z$ a central subgroup of order $p$ inside $N$. Each $N$ holds $1$ modulo $p$ such $Z$, because $N$ meets the centre; each $Z$ lies in $1$ modulo $p$ such $N$, by induction in $G/Z$; and there are $1$ modulo $p$ such $Z$.

*A count first.* Let $A$ be a non-trivial finite abelian $p$-group. Then the number of subgroups of order $p$ of $A$ is $(p^a - 1)/(p - 1)$ for some $a \ge 1$, so it is congruent to $1$ modulo $p$. Reason: $\Omega_1(A) = \lbrace x \in A : x^p = e \rbrace$ is an elementary abelian subgroup of $A$ ([[grp.pgroups.omega-and-p-th-powers]]), of order $p^a$ for some $a$ by [[grp.cosets.lagrange]]. Every subgroup of $A$ of order $p$ lies in $\Omega_1(A)$, since its elements satisfy $x^p = e$. And $a \ge 1$: $A$ has an element $y \ne e$, of order $p^t$ with $t \ge 1$, and $y^{p^{t-1}}$ has order $p$ ([[grp.foundations.order-of-power]]) and lies in $\Omega_1(A)$. So the subgroups of order $p$ of $A$ are those of $\Omega_1(A) \cong C_p^a$ ([[grp.pgroups.elementary-abelian-classification]]), and there are $(p^a - 1)/(p - 1) = 1 + p + \cdots + p^{a-1}$ of them ([[grp.pgroups.elementary-abelian-subgroup-count]], the case $k = 1$).

*The induction.* The proof is by induction on $n$, for all $k$ at once. For every $n$, $\nu_0(G) = 1$, since $\lbrace e \rbrace$ is normal; this covers $n = 0$. Let $n \ge 1$, suppose the statement holds for groups of order $p^{n-1}$, and let $1 \le k \le n$. The centre $Z(G)$ is a non-trivial abelian $p$-group ([[grp.pgroups.centre-nontrivial]]); let $\mathcal{Z}$ be the set of its subgroups of order $p$. By the count above, $|\mathcal{Z}| \equiv 1 \pmod p$. Let

$$P = \lbrace (N, Z) : N \trianglelefteq G,\ |N| = p^k,\ Z \in \mathcal{Z},\ Z \le N \rbrace .$$

*Counted by $N$.* For a normal subgroup $N$ of order $p^k$, the $Z \in \mathcal{Z}$ with $Z \le N$ are the subgroups of order $p$ of $N \cap Z(G)$. This is an abelian $p$-group, and it is not trivial because $N \ne \lbrace e \rbrace$ ($k \ge 1$) and a non-trivial normal subgroup of a $p$-group meets the centre in more than $e$ ([[grp.pgroups.normal-meets-centre]]). By the count above it has a number of subgroups of order $p$ congruent to $1$ modulo $p$. So $|P| \equiv \nu_k(G) \pmod p$.

*Counted by $Z$.* A subgroup $Z \in \mathcal{Z}$ is central, so normal: $g z g^{-1} = z$ for all $g$ and $z \in Z$. By the correspondence theorem ([[grp.homs.correspondence]]), $N \mapsto N/Z$ is a bijection from the normal subgroups of $G$ containing $Z$ to the normal subgroups of $G/Z$, with $|N/Z| = |N|/p$. So the number of $N$ paired with $Z$ is $\nu_{k-1}(G/Z)$. Since $|G/Z| = p^{n-1}$ and $0 \le k - 1 \le n - 1$, the induction hypothesis gives $\nu_{k-1}(G/Z) \equiv 1 \pmod p$. So $|P| \equiv |\mathcal{Z}| \equiv 1 \pmod p$.

Comparing, $\nu_k(G) \equiv 1 \pmod p$. $\blacksquare$

*Uses.* [[grp.pgroups.centre-nontrivial]], [[grp.pgroups.normal-meets-centre]], [[grp.pgroups.omega-and-p-th-powers]], [[grp.pgroups.elementary-abelian-classification]], [[grp.pgroups.elementary-abelian-subgroup-count]], [[grp.homs.correspondence]], [[grp.foundations.order-of-power]], [[grp.cosets.lagrange]].
*Packaging.* Induction on $n$, through the quotients by central subgroups of order $p$; in the step, one set counted in two ways, modulo $p$.

<!-- unit: kind=proof id=grp.pgroups.counting-subgroups.proof-conjugation-then-induct-through-the-centre of=grp.pgroups.counting-subgroups check=attacked -->
**Proof B of the theorem on subgroups: conjugation reduces the count to normal subgroups.**

*Idea.* $G$ permutes its subgroups of order $p^k$ by conjugation. Every orbit other than a fixed point has size divisible by $p$, and the fixed points are the normal subgroups. So $s_k \equiv \nu_k$, and $\nu_k \equiv 1$ by induction through the centre.

Let $\mathcal{S}_k$ be the set of subgroups of $G$ of order $p^k$. For $g \in G$ and $H \in \mathcal{S}_k$, the conjugate $g H g^{-1}$ is a subgroup, and it has order $p^k$ because $h \mapsto g h g^{-1}$ is a bijection from $H$ to it. The rule $g \cdot H = g H g^{-1}$ is an action of $G$ on $\mathcal{S}_k$: $e H e^{-1} = H$, and $(g g') H (g g')^{-1} = g (g' H g'^{-1}) g^{-1}$. A subgroup $H$ is a fixed point exactly when $g H g^{-1} = H$ for all $g \in G$, that is when $H$ is normal. Since $|G| = p^n$, the fixed-point congruence ([[grp.actions.fixed-point-congruence]]) gives

$$s_k(G) = |\mathcal{S}_k| \equiv \nu_k(G) \pmod p ,$$

and $\nu_k(G) \equiv 1 \pmod p$ by [[grp.pgroups.counting-normal-subgroups]], proved above by induction through central subgroups of order $p$. $\blacksquare$

*Uses.* [[grp.actions.fixed-point-congruence]], [[grp.pgroups.counting-normal-subgroups]] (with its proof [[grp.pgroups.counting-normal-subgroups.proof-pairs-with-central-subgroups-of-order-p]]).
*Packaging.* Direct, given the theorem on normal subgroups, which is proved by induction on $n$.

**Comparing the two proofs.** They are different ideas.

- *What each uses.* Proof A goes down: it passes to the maximal subgroups and reads them in the vector space $G/\Phi(G)$, so it needs the Burnside basis theorem and the count of hyperplanes. Proof B goes up: it passes to quotients by central subgroups and needs only that the centre is non-trivial, that normal subgroups meet it, and the count of lines in an elementary abelian group. Both make one double count modulo $p$ in the inductive step.
- *What each shows that the other hides.* Proof B proves the stronger statement on normal subgroups on the way, and it shows that the non-normal subgroups of each order are a multiple of $p$ in number. Proof A shows that the count is controlled by $G/\Phi(G)$ alone at each step: how many maximal subgroups there are, and how many contain a given subgroup.
- *Which generalises.* Proof A carries over word for word to the subgroups containing a fixed subgroup $H$ ([[grp.pgroups.counting-subgroups-containing]]): restrict the pairs to those above $H$. Proof B does not, unless $H$ is normal, when one can pass to $G/H$ instead (Exercise 13). The conjugation step of Proof B applies to any set of subgroups that conjugation preserves, which is why it reappears in [[grp.sylow.counting]].
- Proof A never uses that subgroups of order $p^k$ exist, and the results it quotes (maximal subgroups have index $p$, the Frattini quotient, the counts in $C_p^n$) are proved in lessons 05 to 07 without [[grp.pgroups.subgroups-of-every-order]]. So Proof A can be used to prove existence, as the next proof does.

<!-- unit: kind=proof id=grp.pgroups.counting-subgroups-containing.proof-pairs-with-maximal-subgroups-containing-h of=grp.pgroups.counting-subgroups-containing check=attacked -->
**Proof of the theorem on subgroups containing $H$: the same double count, above $H$.**

*Idea.* Count the pairs $(K, M)$ with $H \le K \le M$, $|K| = p^k$ and $M$ maximal. Every maximal subgroup that occurs contains $H$; there are $1$ modulo $p$ of those, and by induction each holds $1$ modulo $p$ subgroups $K$. Every $K$ lies in $1$ modulo $p$ maximal subgroups.

The proof is by induction on $n$, for all subgroups $H$ and all $k$ at once. For a subgroup $H$ of order $p^j$ and $j \le k \le n$, write $t_k(G, H)$ for the number of subgroups of order $p^k$ containing $H$. If $n = 0$ then $H = G$ and $t_0(G, H) = 1$. Let $n \ge 1$ and suppose the statement holds for groups of order $p^{n-1}$. If $k = n$, the only candidate is $G$, so $t_n(G, H) = 1$. Let $j \le k \le n - 1$; then $H \ne G$. Let

$$P = \lbrace (K, M) : M \text{ maximal in } G,\ H \le K \le M,\ |K| = p^k \rbrace .$$

*Counted by $M$.* Only maximal subgroups containing $H$ occur. By the lemma [[grp.pgroups.maximal-subgroups-containing-a-subgroup]] there are $c(H) \equiv 1 \pmod p$ of them. Each such $M$ has order $p^{n-1}$, contains $H$, and $j \le k \le n - 1$, so by the induction hypothesis applied to $M$ and $H$ it has $t_k(M, H) \equiv 1 \pmod p$ subgroups of order $p^k$ containing $H$. So $|P| \equiv c(H) \equiv 1 \pmod p$.

*Counted by $K$.* Each $K$ of order $p^k$ containing $H$ is not $G$, since $k < n$, so by the lemma it lies in $c(K) \equiv 1 \pmod p$ maximal subgroups. So $|P| \equiv t_k(G, H) \pmod p$.

Comparing, $t_k(G, H) \equiv 1 \pmod p$. $\blacksquare$

With $H = \lbrace e \rbrace$ this is Proof A of [[grp.pgroups.counting-subgroups]] again.

*Uses.* [[grp.pgroups.maximal-subgroups-containing-a-subgroup]].
*Packaging.* Induction on $n$, with a double count modulo $p$ in the step.

<!-- unit: kind=proof id=grp.pgroups.subgroups-of-every-order.proof-conjugation-fixes-a-subgroup of=grp.pgroups.subgroups-of-every-order check=attacked -->
**A further proof that a group of order $p^n$ has a normal subgroup of every order $p^k$: conjugation must fix one.**

*Idea.* There are $1$ modulo $p$ subgroups of order $p^k$, and conjugation moves them in orbits whose sizes are powers of $p$. The orbits cannot all have size divisible by $p$, so one has size $1$: a normal subgroup.

Let $0 \le k \le n$. By [[grp.pgroups.counting-subgroups]], with Proof A, $s_k(G) \equiv 1 \pmod p$; Proof A does not assume that a subgroup of order $p^k$ exists. Let $G$ act on the set $\mathcal{S}_k$ of subgroups of order $p^k$ by conjugation, as in Proof B. The orbit of $H$ has size $[G : N_G(H)]$ by [[grp.actions.orbit-stabiliser]], a divisor of $p^n$, so a power of $p$. The sizes of the orbits add up to $s_k(G)$, which is not divisible by $p$, so not every orbit has size divisible by $p$: some orbit has size $1$. Its one member $H$ satisfies $g H g^{-1} = H$ for all $g$, so $H$ is a normal subgroup of order $p^k$. In the language of the fixed-point congruence ([[grp.actions.fixed-point-congruence]]): $\nu_k(G) \equiv s_k(G) \equiv 1 \pmod p$, so $\nu_k(G) \ne 0$. $\blacksquare$

Using Proof B here instead of Proof A would not be circular, only roundabout: Proof B goes through [[grp.pgroups.counting-normal-subgroups]], which already says $\nu_k(G) \equiv 1$, hence $\nu_k(G) \ne 0$.

*Uses.* [[grp.pgroups.counting-subgroups]] (by Proof A), [[grp.actions.orbit-stabiliser]], [[grp.actions.fixed-point-congruence]].
*Packaging.* Direct; an existence proof by counting, with no subgroup constructed.

## Examples and false neighbours

<!-- unit: kind=example id=grp.pgroups.eg-subgroup-counts-of-order-8 check=attacked,script -->
**Example (the five groups of order $8$).** The numbers of subgroups, and of normal subgroups, of each order:

| Group | Subgroups of orders 1, 2, 4, 8 | Normal subgroups of orders 1, 2, 4, 8 |
|---|---|---|
| $C_8$ | 1, 1, 1, 1 | 1, 1, 1, 1 |
| $C_4 \times C_2$ | 1, 3, 3, 1 | 1, 3, 3, 1 |
| $C_2 \times C_2 \times C_2$ | 1, 7, 7, 1 | 1, 7, 7, 1 |
| $D_4$ | 1, 5, 3, 1 | 1, 1, 3, 1 |
| $Q_8$ | 1, 1, 3, 1 | 1, 1, 3, 1 |

*Reasons.* A cyclic group has exactly one subgroup of each order dividing its order ([[grp.zoo.cn-subgroup-lattice]]). In $C_4 \times C_2$ (written additively) the elements of order $2$ are $(2, 0)$, $(0, 1)$, $(2, 1)$, giving three subgroups of order $2$; the elements of order $4$ are $(1, 0), (3, 0), (1, 1), (3, 1)$, giving two cyclic subgroups of order $4$, $\langle (1, 0) \rangle$ and $\langle (1, 1) \rangle$; and the one non-cyclic subgroup of order $4$ is the set of the three elements of order $2$ with $(0, 0)$. In $C_2^3 = \mathbb{F}_2^3$ the subgroups of orders $2$ and $4$ are the lines and planes, $7$ of each ([[grp.pgroups.elementary-abelian-subgroup-count]]). $D_4$ and $Q_8$ are in [[grp.pgroups.pair-subgroup-counts-of-d4-and-q8]]. In the abelian groups every subgroup is normal. Every entry is odd, and in each row the two counts differ by a multiple of $2$ (by $4$ for the subgroups of order $2$ of $D_4$).

<!-- unit: kind=example id=grp.pgroups.eg-double-count-in-d4 check=attacked,script -->
**Example (Proof A, run in $D_4$ for $k = 1$).** The maximal subgroups of $D_4$ are $\langle r \rangle$, $V = \lbrace e, r^2, s, r^2 s \rbrace$ and $V' = \lbrace e, r^2, rs, r^3 s \rbrace$, the three subgroups of order $4$. Their intersection is $\Phi(D_4) = \langle r^2 \rangle$, so $d(D_4) = 2$, and indeed $(2^2 - 1)/(2 - 1) = 3$.

*Pairs counted by $M$.* $\langle r \rangle$ has $1$ subgroup of order $2$, and $V$ and $V'$ have $3$ each: $|P| = 1 + 3 + 3 = 7$.

*Pairs counted by $H$.* $\langle r^2 \rangle = \Phi(D_4)$ has trivial image in $D_4/\Phi(D_4)$, so $w = 0$ and it lies in $(2^2 - 1)/(2 - 1) = 3$ maximal subgroups: all of them. Each of the four reflection subgroups $\langle r^i s \rangle$ has image of order $2$, so $w = 1$ and it lies in $(2^1 - 1)/(2 - 1) = 1$ maximal subgroup: $\langle s \rangle$ and $\langle r^2 s \rangle$ only in $V$, $\langle rs \rangle$ and $\langle r^3 s \rangle$ only in $V'$. So $|P| = 3 + 1 + 1 + 1 + 1 = 7$.

The two counts agree, and modulo $2$ they read $1 \equiv s_1(D_4) = 5$. The numbers $c(H)$ are $3$ and $1$: different, with the same residue.

<!-- unit: kind=example id=grp.pgroups.eg-gaussian-binomial-congruence check=attacked,script -->
**Example ($C_p^n$, where the theorem is a congruence of Gaussian binomial coefficients).** The subgroups of $C_p^n$ of order $p^k$ number $\binom{n}{k}_p$ ([[grp.pgroups.elementary-abelian-subgroup-count]]). For $C_2^4$, $C_3^4$ and $C_5^3$ the counts by order are

$$1, 15, 35, 15, 1; \qquad 1, 40, 130, 40, 1; \qquad 1, 31, 31, 1 .$$

Each is $1$ modulo $2$, $3$ and $5$ respectively ($15 = 7 \cdot 2 + 1$, $35 = 17 \cdot 2 + 1$, $40 = 13 \cdot 3 + 1$, $130 = 43 \cdot 3 + 1$, $31 = 6 \cdot 5 + 1$). Lesson 06 proves $\binom{n}{k}_p \equiv 1 \pmod p$ inside the vector space, by splitting along a hyperplane ([[grp.pgroups.elementary-abelian-subgroup-count.proof-split-by-a-hyperplane]]); [[grp.pgroups.counting-subgroups]] proves it again, as a statement about groups.

<!-- unit: kind=example id=grp.pgroups.eg-orders-that-are-not-prime-powers check=attacked,script -->
**Example (orders that are not powers of $p$, and groups that are not $p$-groups).**

- *Composite orders.* $A_4$, of order $12$, has no subgroup of order $6$ ([[grp.zoo.a4-subgroup-lattice]]), and $S_4$ has four ([[grp.zoo.s4-subgroups]]). For an order that is not a prime power no congruence of this kind holds: $4$ is $0$ modulo $2$, and $0$ is $0$ modulo both $2$ and $3$.
- *Prime power orders in groups that are not $p$-groups.* $S_4$ has $9$ subgroups of order $2$, $7$ of order $4$, $3$ of order $8$ and $4$ of order $3$; $A_4$ has $3$ of order $2$, $1$ of order $4$ and $4$ of order $3$ ([[grp.zoo.s4-subgroups]], [[grp.zoo.a4-subgroup-lattice]]). Each is $1$ modulo the prime. For order $p$ this is [[grp.pgroups.counting-elements-of-order-p]], and for the largest power of $p$ it is the Sylow count [[grp.sylow.counting]]. That it holds for every power of $p$ dividing $|G|$, in every finite group, is a theorem of Frobenius that this library does not prove; Exercise 18 explores it.
- *Normal subgroups need the $p$-group.* $S_3$ has three subgroups of order $2$ (odd, as [[grp.pgroups.counting-elements-of-order-p]] says), and none of them is normal: conjugating $(1\,2)$ by $(1\,3)$ gives $(2\,3)$. So $\nu_1 = 0$ for $p = 2$, and [[grp.pgroups.counting-normal-subgroups]] fails when the hypothesis that $|G|$ is a power of $p$ is dropped. The conjugation step of Proof B breaks as well: here $s_1 = 3$ and $\nu_1 = 0$ are not congruent modulo $2$, because the three subgroups of order $2$ form one orbit of conjugation, of size $3$, prime to $2$.

<!-- unit: kind=example id=grp.pgroups.eg-infinite-abelian-2-groups check=attacked -->
**Example (infinite $2$-groups: the hypothesis that $G$ is finite).** Let $E$ be the group of sequences $(a_1, a_2, \dots)$ of elements of $\mathbb{F}_2$ with only finitely many entries $1$, added entry by entry. Every element other than $0$ has order $2$, and there are infinitely many, so $E$ has infinitely many subgroups of order $2$: there is no number to reduce modulo $2$. On the other hand, the group $\mu_{2^\infty}$ of complex roots of unity of $2$-power order ([[grp.zoo.q-and-q-mod-z]]) has exactly one subgroup of order $2^k$ for every $k$: a subgroup of order $2^k$ consists of roots of $z^{2^k} = 1$ by Lagrange's theorem, and that polynomial has exactly $2^k$ complex roots, which form the group $\mu_{2^k}$. Without finiteness the count may be infinite, as for $E$, or may be $1$ for every $k$, as for $\mu_{2^\infty}$. Both proofs need finiteness from their first line: Proof A is an induction on the order of the group, and Proof B counts the fixed points of a finite $p$-group acting on a finite set of subgroups and rests on the theorem on normal subgroups, which is proved by induction on the order.

<!-- unit: kind=false-statement id=grp.pgroups.false-count-mod-p-squared check=attacked,script -->
**False: "the number of subgroups of order $p^k$ of a group of order $p^n$ is congruent to $1$ modulo $p^2$."**

*Why it is tempting.* It holds for cyclic groups, where every count is $1$, and for the subgroups of order $2$ of $D_4$ ($5 \equiv 1 \pmod 4$) and of $Q_8$ ($1$); and the congruence modulo $p$ comes from orbits whose sizes are powers of $p$, many of them larger than $p$.

*Witness.* $V_4 = C_2 \times C_2$ has three subgroups of order $2$, and $3 \not\equiv 1 \pmod 4$. For odd $p$, $C_p \times C_p$ has $p + 1$ subgroups of order $p$, and $p + 1 \not\equiv 1 \pmod{p^2}$.

*Where the argument fails.* In Proof B every subgroup of an abelian group is a fixed point, so all the information comes from the count of normal subgroups, and there the count of lines in $C_p^a$ is $1 + p + \cdots + p^{a-1}$, which is $1 + p$ modulo $p^2$ as soon as $a \ge 2$. Modulo $p^2$ the right guess for non-cyclic groups of odd order, and for $0 < k < n$, is $1 + p$ (for $k = 0$ and $k = n$ the count is $1$); Exercise 16 tests it.

<!-- unit: kind=false-statement id=grp.pgroups.false-cyclic-subgroup-count check=attacked,script -->
**False: "the number of cyclic subgroups of order $p^k$ of a $p$-group is congruent to $1$ modulo $p$."**

*Why it is tempting.* For $k \le 1$ every subgroup of order $p^k$ is cyclic, so the statement holds; and the conjugation step of Proof B works for cyclic subgroups, since a conjugate of a cyclic subgroup is cyclic.

*Witness.* $C_4 \times C_2$ has exactly two cyclic subgroups of order $4$, $\langle (1, 0) \rangle$ and $\langle (1, 1) \rangle$: its four elements of order $4$ are $(1, 0), (3, 0), (1, 1), (3, 1)$, two in each.

*Where the argument fails.* The conjugation step only reduces the count to the normal cyclic subgroups, and in an abelian group that is no reduction. In Proof A the induction has nothing to stand on: the maximal subgroup $\lbrace (0, 0), (2, 0), (0, 1), (2, 1) \rbrace \cong V_4$ of $C_4 \times C_2$ has no cyclic subgroup of order $4$, so the counts over the three maximal subgroups are $1, 1, 0$, and they add up to $2$.

<!-- unit: kind=false-statement id=grp.pgroups.false-subgroups-of-given-type-count check=attacked,script -->
**False: "the number of subgroups of a $p$-group isomorphic to a given group is congruent to $1$ modulo $p$."**

*Why it is tempting.* Isomorphism type is preserved by conjugation, so the conjugation step of Proof B applies, and it is natural to expect the subgroups of order $p^k$ to share out their congruence among the types.

*Witness.* $D_4$ has exactly two subgroups isomorphic to $V_4$, namely $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$, and one cyclic subgroup of order $4$; $2$ is even. The three subgroups of order $4$ together satisfy the theorem; the types separately do not.

*Where the argument fails.* Conjugation reduces the count of the subgroups of a given type to the count of the normal ones of that type, and nothing makes that count $1$ modulo $p$: here both copies of $V_4$ are normal, having index $2$. Proof A fails as in the false statement on cyclic subgroups: the maximal subgroup $\langle r \rangle$ of $D_4$ contains no copy of $V_4$.

<!-- unit: kind=false-statement id=grp.pgroups.false-unique-subgroup-of-order-p-cyclic check=attacked,script -->
**False: "a $p$-group with exactly one subgroup of order $p$ is cyclic."**

*Why it is tempting.* It is true for abelian $p$-groups, and for subgroups of order $p^k$ with $1 < k < n$ in place of order $p$ it is true for all $p$-groups (Exercise 17). A cyclic group has one subgroup of each order, so the statement looks like the converse of a fact.

*Witness.* $Q_8$: its only element of order $2$ is $-1$, so $\langle -1 \rangle$ is its only subgroup of order $2$, and $Q_8$ is not cyclic, since it has no element of order $8$.

*Where the argument fails.* The proof for abelian groups takes $x$ of largest order and $y$ outside $\langle x \rangle$ with $y^p \in \langle x \rangle$, writes $y^p = x^{pm}$, and observes that $y x^{-m}$ has order $p$ and lies outside $\langle x \rangle$. The last step uses $(y x^{-m})^p = y^p x^{-mp}$, which needs $x$ and $y$ to commute. In $Q_8$ with $x = i$ and $y = j$: $j^2 = -1 = i^2$, so $m = 1$, and $j i^{-1} = j(-i) = k$ has order $4$, not $2$. The full answer is [[grp.pgroups.unique-subgroup-of-order-p]]: cyclic, or generalised quaternion.

## Exercises

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.01 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 1.** Count the subgroups of each order in each of the following groups, and check each count modulo $p$.

(a) $D_8 = \langle r, s \rangle$, of order $16$, with $r^8 = s^2 = e$ and $s r s^{-1} = r^{-1}$.
(b) $Q_{16} = \langle x, y \rangle$, of order $16$, with $x^8 = e$, $y^2 = x^4$ and $y x y^{-1} = x^{-1}$; its elements are $x^i$ and $y x^i$ for $0 \le i \le 7$.
(c) $C_4 \times C_4$.
(d) The Heisenberg group $\mathrm{He}_3$ of order $27$: triples $(a, b, c)$ over $\mathbb{F}_3$ with $(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a b')$.

<details>
<summary>Solution</summary>

**Answer.** By orders $1, p, p^2, \dots$: (a) $1, 9, 5, 3, 1$; (b) $1, 1, 5, 3, 1$; (c) $1, 3, 7, 3, 1$; (d) $1, 13, 4, 1$. All the counts in (a) to (c) are odd, and $13 \equiv 4 \equiv 1 \pmod 3$.

Two facts are used for the subgroups of index $2$. First, such a subgroup contains every square ([[grp.zoo.index-two-subgroup-contains-squares]]), so it contains the subgroup $Q$ generated by the squares. Second, $Q$ is normal, since a conjugate of a square is a square ($g x^2 g^{-1} = (g x g^{-1})^2$), and every element of $G/Q$ squares to the identity, because $(gQ)^2 = g^2 Q = Q$. So if $|G/Q| = 4$, then $G/Q$ is a group of order $4$ with no element of order $4$, hence $V_4$, with three subgroups of order $2$, and by the correspondence theorem ([[grp.homs.correspondence]]) $G$ has exactly three subgroups of index $2$.

(a) $(r^i s)^2 = r^i (s r^i s^{-1}) = e$, so the eight reflections $r^i s$ have order $2$; $r^i$ has order $8 / \gcd(i, 8)$, which is $2$ only for $r^4$ and $4$ only for $r^2, r^6$. *Order $2$*: $9$ elements of order $2$, so $9$ subgroups. *Order $4$*: one cyclic subgroup, $\langle r^2 \rangle$. A non-cyclic one has three elements of order $2$, so at least two reflections $r^i s, r^j s$, whose product $r^{i-j}$ must have order $2$: $i - j \equiv 4 \pmod 8$. So it is $\lbrace e, r^4, r^i s, r^{i+4} s \rbrace$ for $i = 0, 1, 2, 3$: four of them. Total $5$. *Order $8$*: the squares are the $r^{2i}$, which form $\langle r^2 \rangle$ of order $4$, and the quotient has order $4$ with every element squaring into $\langle r^2 \rangle$. So there are $3$: $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$.

(b) From $y x y^{-1} = x^{-1}$ we get $y^{-1} x y = x^{-1}$ (conjugate both sides by $y^{-1}$ and invert), so $(y x^i)^2 = y^2 (y^{-1} x^i y) x^i = x^4 x^{-i} x^i = x^4$. So the eight elements $y x^i$ have order $4$, and the only element of order $2$ is $x^4$. *Order $2$*: $1$. *Order $4$*: a subgroup of order $4$ with one element of order $2$ is cyclic; the elements of order $4$ are $x^2, x^6$ and the eight $y x^i$, ten in all, two in each cyclic subgroup of order $4$: $5$. *Order $8$*: the squares are $x^{2i}$ and $x^4$, generating $\langle x^2 \rangle$ of order $4$, and the quotient has order $4$ with all squares trivial. So $3$: $\langle x \rangle$, $\langle x^2, y \rangle$, $\langle x^2, xy \rangle$.

(c) Write $C_4 \times C_4$ additively. The elements with $2v = 0$ are the four with both entries in $\lbrace 0, 2 \rbrace$. *Order $2$*: $3$. *Order $4$*: the $12$ elements of order $4$ give $6$ cyclic subgroups; the only non-cyclic one consists of the four elements with $2v = 0$. Total $7$. *Order $8$*: the doubles $2v$ form the same subgroup of order $4$, and the quotient by it has order $4$ with every element of order at most $2$, so there are $3$ subgroups of index $2$.

(d) By induction on $m$, $(a, b, c)^m = (ma, mb, mc + ab\, m(m-1)/2)$; for $m = 3$ the last entry is $3c + 3ab \equiv 0$. So every element other than $e$ has order $3$: $26$ elements, $13$ subgroups of order $3$. The centre is $Z = \lbrace (0, 0, c) \rbrace$, of order $3$: $(a, b, c)$ commutes with all $(a', b', c')$ exactly when $a b' = a' b$ for all $a', b'$, that is $a = b = 0$. A subgroup of order $9$ has index $3$, so it is maximal and normal, and it meets $Z$ in more than $e$ ([[grp.pgroups.normal-meets-centre]]), so it contains $Z$. By the correspondence theorem the subgroups of order $9$ correspond to the subgroups of order $3$ of $\mathrm{He}_3 / Z$, which is $C_3 \times C_3$ (the map $(a, b, c) \mapsto (a, b)$ is a homomorphism onto $\mathbb{F}_3^2$ with kernel $Z$); there are $4$.

**Techniques.** [[tech.count-elements-by-order]], [[tech.lift-from-a-quotient]].

**Where else.** The same counts of elements by order are made for the groups of order $8$ in [[grp.pgroups.eg-subgroup-counts-of-order-8]] and for $D_n$ in [[grp.zoo.dn-subgroup-count]]; the subgroups of index $p$ through the Frattini quotient in [[grp.pgroups.maximal-subgroup-count]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Count the solutions of $x^2 = e$ in $D_n$ (of order $2n$, for $n \ge 3$), in $Q_8$ and in $S_4$, and the solutions of $x^3 = e$ in $A_4$ and in $S_4$. Check that each count is divisible by the prime.

<details>
<summary>Solution</summary>

**Answer.** $x^2 = e$: in $D_n$, $n + 1$ solutions if $n$ is odd and $n + 2$ if $n$ is even; in $Q_8$, $2$; in $S_4$, $10$. $x^3 = e$: in $A_4$, $9$; in $S_4$, $9$. All are divisible by the prime.

*$D_n$.* With $D_n = \langle r, s \rangle$, $r$ of order $n$: the $n$ reflections $r^i s$ satisfy $(r^i s)^2 = e$; a rotation $r^i$ satisfies $r^{2i} = e$ exactly when $n$ divides $2i$, which for $0 \le i < n$ means $i = 0$, or $i = n/2$ when $n$ is even. So $n + 1$ solutions for $n$ odd and $n + 2$ for $n$ even: even in both cases.

*$Q_8$.* $\pm 1$; the other six elements have order $4$. So $2$.

*$S_4$.* The order of a permutation is the least common multiple of its cycle lengths, so $x^2 = e$ for the identity, the $6$ transpositions and the $3$ products of two disjoint transpositions: $10$. The elements of order $3$ are the $3$-cycles: $4$ choices of the fixed point, $2$ cycles on the other three points, $8$ in all. They are even permutations, so they all lie in $A_4$, and $x^3 = e$ has $1 + 8 = 9$ solutions in each of $A_4$ and $S_4$ ([[grp.permutations.conjugacy-is-cycle-type]] lists the cycle types).

The numbers of elements of order $p$ are $n$ or $n + 1$, then $1$, $9$, $8$, $8$: each is $-1$ modulo the prime, and the numbers of subgroups of order $p$ ($n$ or $n + 1$; $1$; $9$; $4$; $4$) are $1$ modulo it, as [[grp.pgroups.counting-elements-of-order-p]] says. None of these groups is a $p$-group except $Q_8$ and $D_n$ for $n$ a power of $2$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** Cycle types in [[grp.permutations.conjugacy-is-cycle-type]]; the subgroups of order $2$ of $D_n$ in [[grp.zoo.dn-subgroup-count]]; the count of elements of order $p$ in [[grp.actions.solutions-of-x-to-the-p]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.03 form=example-hunt marking=rule level=1 check=attacked,script -->
**Exercise 3.** In each part find a non-trivial $p$-group with the property, for some prime $p$, or show that none exists.

(a) Exactly $p + 1$ subgroups of order $p$.
(b) Exactly one subgroup of order $p$, and not cyclic.
(c) Exactly two subgroups of order $p$.
(d) Exactly three subgroups of order $p$; for which primes $p$ is this possible?

<details>
<summary>Solution</summary>

**Answer.** (a) $C_p \times C_p$. (b) $Q_8$, with $p = 2$. (c) None. (d) Only $p = 2$; for example $V_4$ or $C_4 \times C_2$.

(a) $C_p \times C_p$ has $p^2 - 1$ elements of order $p$, and each subgroup of order $p$ holds $p - 1$ of them, so it has $p + 1$ such subgroups.

(b) $Q_8$ has one element of order $2$ ([[grp.pgroups.false-unique-subgroup-of-order-p-cyclic]]).

(c) By [[grp.pgroups.counting-subgroups]] with $k = 1$, the number is $1$ modulo $p$. If it were $2$, then $p$ would divide $2 - 1 = 1$, which is impossible.

(d) If the number is $3$, then $p$ divides $3 - 1 = 2$, so $p = 2$. $V_4$ has three elements of order $2$, hence three subgroups of order $2$; so does $C_4 \times C_2$.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The same arithmetic on the Sylow count rules out $n_p = 2$ in [[grp.sylow.counting]]; the groups with exactly one subgroup of order $p$ are [[grp.pgroups.unique-subgroup-of-order-p]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.04 form=prove marking=judged level=1 check=attacked,script -->
**Exercise 4.** Prove that a group of order $p^n$ has a total number of subgroups congruent to $n + 1$ modulo $p$. Check it for $D_4$, $Q_8$ and the Heisenberg group of order $27$.

<details>
<summary>Solution</summary>

Every subgroup has order $p^k$ for some $k$ with $0 \le k \le n$, by Lagrange's theorem, so the total number of subgroups is $s_0(G) + s_1(G) + \cdots + s_n(G)$. By [[grp.pgroups.counting-subgroups]] each of these $n + 1$ terms is $1$ modulo $p$, so the sum is $n + 1$ modulo $p$. $\blacksquare$

*Checks.* $D_4$: $1 + 5 + 3 + 1 = 10$, and $n + 1 = 4$; both are even. $Q_8$: $1 + 1 + 3 + 1 = 6$, even. The Heisenberg group of order $27$: $1 + 13 + 4 + 1 = 19 \equiv 1$, and $n + 1 = 4 \equiv 1 \pmod 3$ (Exercise 1(d)).

**Techniques.** None from the registry. The solution adds up the congruences of [[grp.pgroups.counting-subgroups]] over the possible orders.

**Where else.** The same sum, with normal subgroups, gives that a group of order $p^n$ has $n + 1$ normal subgroups modulo $p$ ([[grp.pgroups.counting-normal-subgroups]]); the non-normal subgroups are $0$ modulo $p$ in number, as in [[x.grp.pgroups.normalisers-grow.15]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** Let $G$ be any finite group. Prove that the number of solutions of $x^2 = e$ in $G$ has the same parity as $|G|$, without letting a group act on tuples. Deduce that a finite group of even order has an odd number of elements of order $2$ and an odd number of subgroups of order $2$.

<details>
<summary>Solution</summary>

The map $x \mapsto x^{-1}$ from $G$ to $G$ is its own inverse. So $G$ splits into the sets $\lbrace x, x^{-1} \rbrace$: those with $x \ne x^{-1}$ have two elements, and those with $x = x^{-1}$ have one. An element with $x = x^{-1}$ is exactly a solution of $x^2 = e$. Hence $|G| = 2a + b$, where $a$ is the number of two-element sets and $b$ the number of solutions, and $b \equiv |G| \pmod 2$. $\blacksquare$

If $|G|$ is even, $b$ is even. The solutions are $e$ and the elements of order $2$, so there are $b - 1$ elements of order $2$, an odd number. A subgroup of order $2$ is $\lbrace e, t \rbrace$ with $t$ of order $2$, and different $t$ give different subgroups, so the number of subgroups of order $2$ is also $b - 1$, odd.

This is the case $p = 2$ of [[grp.pgroups.counting-elements-of-order-p]]. For $p = 2$ the rotation of pairs $(x_1, x_2)$ with $x_1 x_2 = e$ is the swap $(x, x^{-1}) \mapsto (x^{-1}, x)$, which is the pairing used here.

**Techniques.** [[tech.pair-off-with-an-involution]].

**Where else.** The same pairing proves Cauchy's theorem for $p = 2$ ([[grp.actions.cauchy]]); [[grp.zoo.dn-subgroup-count]] counts the involutions of $D_n$ directly.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** Let $p$ be an odd prime.

(a) Let $M_{p^3} = \langle x, y \rangle$ have order $p^3$, with $x^{p^2} = e$, $y^p = e$ and $y x y^{-1} = x^{1+p}$; every element is $x^a y^b$ with $0 \le a < p^2$ and $0 \le b < p$, in exactly one way. Find the number of elements of order $p$ and the number of subgroups of order $p$.
(b) The same for the Heisenberg group $\mathrm{He}_p$ of order $p^3$: triples $(a, b, c)$ over $\mathbb{F}_p$ with $(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a b')$.
(c) What are the answers for $p = 2$, and which step of your computation fails there?

<details>
<summary>Solution</summary>

**Answer.** (a) $p^2 - 1$ elements of order $p$ and $p + 1$ subgroups of order $p$. (b) $p^3 - 1$ elements and $p^2 + p + 1$ subgroups. (c) For $p = 2$ both groups are isomorphic to $D_4$, with $5$ elements and $5$ subgroups of order $2$.

(a) Conjugation by $y$ is an automorphism sending $x$ to $x^{1+p}$, so conjugation by $y^b$ sends $x$ to $x^{(1+p)^b}$, and $(1+p)^b \equiv 1 + bp \pmod{p^2}$ by the binomial theorem. Since $x$ has order $p^2$, $y^b x^a y^{-b} = x^{a(1+bp)}$, that is $y^b x^a = x^{a(1 + bp)} y^b$. By induction on $m \ge 1$,

$$(x^a y^b)^m = x^{a S_m} y^{bm}, \qquad S_m = m + bp \cdot \frac{m(m-1)}{2} :$$

for the step, $(x^a y^b)^{m+1} = x^{a S_m} y^{bm} x^a y^b = x^{a S_m} x^{a(1 + bmp)} y^{bm} y^b$, and $S_m + 1 + bmp = S_{m+1}$. For $m = p$, $S_p = p + b p^2 (p-1)/2$, and $(p-1)/2$ is a whole number because $p$ is odd, so $S_p \equiv p \pmod{p^2}$. Hence $(x^a y^b)^p = x^{ap} y^{bp} = x^{ap}$, which is $e$ exactly when $p^2$ divides $ap$, that is when $p$ divides $a$. So the solutions of $g^p = e$ are the $p \cdot p = p^2$ elements $x^a y^b$ with $p \mid a$; $p^2 - 1$ of them have order $p$, and dividing by $p - 1$ gives $p + 1$ subgroups.

(b) By induction on $m$, $(a, b, c)^m = (ma, mb, mc + ab\, m(m-1)/2)$: the step multiplies by $(a, b, c)$ and adds $ma \cdot b$ to the last entry, and $m(m-1)/2 + m = (m+1)m/2$. For $m = p$ odd, $p$ divides $p(p-1)/2$, so $(a, b, c)^p = e$ for every element. Hence all $p^3 - 1$ elements other than $e$ have order $p$, and there are $(p^3 - 1)/(p - 1) = p^2 + p + 1$ subgroups of order $p$.

(c) For $p = 2$ both formulas fail at the same step: $(p - 1)/2$ and $p(p-1)/2$ are $1/2$ and $1$, not a whole number and not a multiple of $p$. In $M_8$, $y x y^{-1} = x^3 = x^{-1}$ with $x$ of order $4$ and $y$ of order $2$: that is $D_4$, with $5$ elements of order $2$ ($x^2$ and the four $x^a y$). In $\mathrm{He}_2$, $(1, 1, 0)^2 = (0, 0, 1) \ne e$, and $\mathrm{He}_2$ is also isomorphic to $D_4$. The answer $5$ is $1$ modulo $2$, while the formulas would give $3$ and $7$. In every case the number of subgroups of order $p$ is $1$ modulo $p$, as it must be.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** The groups are [[grp.pgroups.modular-group]] and [[grp.zoo.heisenberg-p]]; the $p$-th power map in groups like these is studied in [[grp.pgroups.p-th-power-map-class-two]], and the same exponent $p(p-1)/2$ separates $p = 2$ from odd $p$ in [[grp.pgroups.false-heisenberg-exponent-p-for-all-p]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.07 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 7.** Let $G$ be a finite group and $p$ a prime dividing $|G|$. Put the lines below in order to prove that the number of solutions of $x^p = e$ in $G$ is divisible by $p$. Two lines do not belong; name them.

- **A.** Let $X$ be the set of $p$-tuples $(x_1, \dots, x_p)$ of elements of $G$ with $x_1 x_2 \cdots x_p = e$. The first $p - 1$ entries can be chosen freely and then $x_p$ is determined, so $|X| = |G|^{p-1}$, which is divisible by $p$.
- **B.** For a tuple of $X$, $x_2 \cdots x_p x_1 = x_1^{-1} (x_1 x_2 \cdots x_p) x_1 = e$; so rotating a tuple of $X$ one place gives a tuple of $X$, and a cyclic group $C$ of order $p$ acts on $X$ by rotation.
- **C.** A tuple of $X$ is fixed by this action of $C$ exactly when it equals its rotation, that is when all its entries are equal: the fixed tuples are the tuples $(x, \dots, x)$ with $x^p = e$.
- **D.** By the fixed-point congruence for $C$ acting on $X$, the number of these constant tuples is congruent to $|X|$ modulo $p$.
- **E.** So the number of solutions of $x^p = e$ is congruent to $0$ modulo $p$.
- **F.** Since $|G|$ is a power of $p$, every orbit of $G$ on $X$ has size divisible by $p$.
- **G.** The tuple $(e, \dots, e)$ lies in an orbit of $C$ of size $p$.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D, E. Lines F and G do not belong.

A defines $X$, which B uses; B defines the action of $C$, which C refers to; D counts "these constant tuples", which C describes; E reads off the conclusion from C and D, using that $|X|$ is divisible by $p$ (A). Line F assumes that $G$ is a $p$-group, which is not given, and the group that acts here is $C$, not $G$. Line G is false: $(e, \dots, e)$ is fixed by every rotation, so its orbit has size $1$; it is the fixed point that, together with the others, makes the count divisible by $p$.

**Techniques.** [[tech.build-a-set-to-act-on]], [[tech.count-fixed-points-mod-p]].

**Where else.** The proof is [[grp.pgroups.counting-elements-of-order-p.proof-cyclic-shift-on-p-tuples]]; the same set of tuples proves Cauchy's theorem ([[grp.actions.cauchy]]), and rotating a set of columns proves [[grp.actions.lucas-congruence]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.08 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 8.** Supply the missing step (3), with its reasons, in this proof that $s_k(G) \equiv 1 \pmod p$ for a group $G$ of order $p^n$, where $n \ge 1$ and $0 \le k \le n - 1$, assuming the result for groups of order $p^{n-1}$. Let $P$ be the set of pairs $(H, M)$ with $|H| = p^k$, $M$ a maximal subgroup and $H \le M$.

> (1) Each maximal subgroup $M$ has order $p^{n-1}$, so it has a number of subgroups of order $p^k$ congruent to $1$ modulo $p$.
> (2) There are $(p^d - 1)/(p - 1)$ maximal subgroups, where $d = d(G) \ge 1$, and this is $1$ modulo $p$. So, counting by $M$, $|P| \equiv 1 \pmod p$.
> (3) $\underline{\qquad\qquad}$
> (4) So, counting by $H$, $|P| \equiv s_k(G) \pmod p$, and therefore $s_k(G) \equiv 1 \pmod p$.

<details>
<summary>Solution</summary>

**Answer.** (3): *Each subgroup $H$ of order $p^k$ lies in a number of maximal subgroups congruent to $1$ modulo $p$.*

*Reasons.* Write $\Phi = \Phi(G)$ and $V = G/\Phi$, elementary abelian of order $p^d$. Every maximal subgroup contains $\Phi$, so it contains $H$ exactly when it contains $H\Phi$, and by the correspondence theorem the maximal subgroups containing $H$ correspond to the subgroups of index $p$ of $V$ containing $W = H\Phi/\Phi$, of order $p^w$ say. Since $k < n$, $H \ne G$, and so $W \ne V$: otherwise the image of $H$ would generate $V$, and by the Burnside basis theorem $H$ would generate $G$. The subgroups of index $p$ of $V$ containing $W$ correspond to those of $V/W \cong C_p^{d-w}$, and there are $(p^{d-w} - 1)/(p - 1) = 1 + p + \cdots + p^{d-w-1}$ of them, with $d - w \ge 1$. This is $1$ modulo $p$.

The number itself depends on $H$, through $w$; only its residue is the same for all $H$, and that is all step (4) needs.

**Techniques.** [[tech.do-linear-algebra-over-fp]], [[tech.lift-from-a-quotient]].

**Where else.** The step is the lemma [[grp.pgroups.maximal-subgroups-containing-a-subgroup]]; the full proof is [[grp.pgroups.counting-subgroups.proof-count-pairs-with-maximal-subgroups]]. Reading the maximal subgroups as hyperplanes of $G/\Phi(G)$ is [[grp.pgroups.maximal-subgroup-count]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** The argument below claims a formula for the number $s_1(G)$ of subgroups of order $p$ of a group $G$ of order $p^n$ with $d = d(G) \ge 2$. Exactly one step is wrong. Which, and why? Test the formula on $D_4$.

> Let $\Phi = \Phi(G)$, $V = G/\Phi$, and let $P$ be the set of pairs $(H, M)$ with $|H| = p$, $M$ maximal and $H \le M$.
> (1) Counting by $M$, $|P| = \sum_M s_1(M)$.
> (2) For each $H$ of order $p$, the image $H\Phi/\Phi$ is a subgroup of $V$ of order $p$, since $H \cap \Phi = \lbrace e \rbrace$.
> (3) The maximal subgroups containing $H$ correspond to the subgroups of index $p$ of $V$ containing the line $H\Phi/\Phi$, and there are $(p^{d-1} - 1)/(p - 1)$ of these.
> (4) So, counting by $H$, $|P| = s_1(G) \cdot (p^{d-1} - 1)/(p - 1)$.
> (5) Hence $s_1(G) = \dfrac{p - 1}{p^{d-1} - 1} \sum_M s_1(M)$.

<details>
<summary>Solution</summary>

**Answer.** Step (2).

A subgroup $H$ of order $p$ may lie inside $\Phi$, and then $H \cap \Phi = H$ and $H\Phi/\Phi$ is trivial. Then $H$ lies in every maximal subgroup, $(p^d - 1)/(p - 1)$ of them, not $(p^{d-1} - 1)/(p - 1)$. Step (3) is correct for those $H$ with $H \cap \Phi = \lbrace e \rbrace$, and step (4) uses (3) for all $H$, which is where the false claim of (2) enters.

*Test on $D_4$.* $d = 2$ and $\Phi(D_4) = \langle r^2 \rangle$. The maximal subgroups $\langle r \rangle$, $V$, $V'$ have $1, 3, 3$ subgroups of order $2$, so the formula gives $s_1(D_4) = \frac{1}{1} \cdot 7 = 7$, but $D_4$ has $5$. The correct count of $P$ by $H$ is $3$ for $\langle r^2 \rangle = \Phi(D_4)$ and $1$ for each of the four reflection subgroups: $3 + 4 = 7$ ([[grp.pgroups.eg-double-count-in-d4]]).

**Techniques.** [[tech.count-two-ways]].

**Where else.** The correct version of the count is Proof A, [[grp.pgroups.counting-subgroups.proof-count-pairs-with-maximal-subgroups]], which uses only the residue of the number of maximal subgroups containing $H$. An element of $\Phi(G)$ is a non-generator, which is the content of [[grp.pgroups.burnside-basis]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.10 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 10.** True or false? Give a proof or a witness for each.

(a) For every group $G$ of order $p^n$ and every $k$ with $0 \le k \le n$, the number of abelian subgroups of $G$ of order $p^k$ is congruent to $1$ modulo $p$.
(b) A $p$-group with exactly one subgroup of index $p$ is cyclic.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True.

(a) *Witness.* $D_4$ with $k = 3$: its only subgroup of order $8$ is $D_4$, which is not abelian, so it has $0$ abelian subgroups of order $8$. For $k \le 2$ the statement is true, because every group of order $p$ or $p^2$ is abelian ([[grp.pgroups.order-p-squared]]), so the abelian subgroups of order $p^k$ are all the subgroups of order $p^k$. A witness with $k < n$ exists too. Let $G$ be the group of order $32$ obtained from $D_4 \times D_4$ by dividing by the central subgroup $\lbrace (e, e), (r^2, r^2) \rbrace$, and let $z$ be the image of $(r^2, e)$, which is also the image of $(e, r^2)$. Then $G$ has $0$ abelian subgroups of order $16$.

*Reason.* Write $[x, y] = x y x^{-1} y^{-1}$ and $Z = \lbrace e, z \rbrace$. Every commutator of $D_4$ lies in $\lbrace e, r^2 \rbrace$, so every commutator of $G$ lies in $Z$, which is central. In fact $Z(G) = Z$: if the image of $(a, b)$ is central, then for every $c \in D_4$ the commutator $([a, c], e)$ of $(a, b)$ with $(c, e)$ lies in $\lbrace (e, e), (r^2, r^2) \rbrace$, so $[a, c] = e$; thus $a$, and in the same way $b$, lies in $Z(D_4) = \lbrace e, r^2 \rbrace$, and the image of $(a, b)$ lies in $Z$. Since commutators are central, expanding gives $[x, y y'] = [x, y][x, y']$ and $[x x', y] = [x, y][x', y]$ for all $x, x', y, y'$; with $x x' = e$ the second gives $[x^{-1}, y] = [x, y]^{-1}$. Now let $A \le G$ be abelian of order $16$. If $z \notin A$, then $AZ$ is an abelian subgroup of order $32$, so it is $G$; but $G$ is not abelian, since in $D_4$ the commutator $[r, s] = r s r^{-1} s^{-1} = r \cdot r = r^2$ (because $s r^{-1} s^{-1} = r$), so the images of $(r, e)$ and $(s, e)$ have commutator the image of $(r^2, e)$, which is $z \ne e$. So $Z \le A$. For $x \in A$ outside $Z$, the map $y \mapsto [x, y]$ is a homomorphism from $G$ onto $Z$ (onto, because $x$ is not central), so its kernel has index $2$; the kernel contains $A$, which has index $2$, so it is $A$. A homomorphism onto a group of order $2$ is determined by its kernel, so all $x \in A$ outside $Z$ give the same map. Then for two such elements $x, x'$ and every $y$, $[x'^{-1} x, y] = [x', y]^{-1} [x, y] = e$, so $x'^{-1} x \in Z(G) = Z$. So the $14$ elements of $A$ outside $Z$ all lie in the coset $x' Z$, which has $2$ elements: a contradiction. (The group $G$ is extraspecial, and [[grp.pgroups.extraspecial-classes]] gives the general bound on its abelian subgroups.)

No witness of order $16$ with $k < n$ exists: for $k \le 2$ by the argument above, and for $k = 3$ because a computer search over the fourteen groups of order $16$ finds that each has an odd number of abelian subgroups of order $8$.

(b) *Proof.* Let $G$ have order $p^n$ with exactly one subgroup $M$ of index $p$. Then $n \ge 1$ and, since the maximal subgroups are the subgroups of index $p$ ([[grp.pgroups.maximal-subgroups]]), $M$ is the only maximal subgroup. Take $g \in G$ with $g \notin M$. If $\langle g \rangle \ne G$, then $\langle g \rangle$ lies in some maximal subgroup ([[grp.pgroups.maximal-subgroups]], part 1), which can only be $M$; but $g \notin M$. So $\langle g \rangle = G$ and $G$ is cyclic. $\blacksquare$

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** Part (b) is one of the equivalences of [[grp.pgroups.cyclic-iff-one-maximal]]. Part (a) fails for the same reason as [[grp.pgroups.false-subgroups-of-given-type-count]]: being abelian is preserved by conjugation, so the count reduces to the normal abelian subgroups, and nothing makes their number $1$ modulo $p$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $G$ be a $p$-group that is not cyclic. Prove that $G$ has at least $p + 1$ maximal subgroups, and at least $p + 1$ subgroups of order $p$ unless $p = 2$ and $G$ is a generalised quaternion group.

<details>
<summary>Solution</summary>

$G$ is not trivial, since the trivial group is cyclic; let $|G| = p^n$ with $n \ge 1$. The maximal subgroups are the subgroups of order $p^{n-1}$, so by [[grp.pgroups.counting-subgroups]] their number $m$ is $1$ modulo $p$. If $m = 1$, then $G$ is cyclic ([[grp.pgroups.cyclic-iff-one-maximal]], or Exercise 10(b)). So $m \ne 1$, and the least number greater than $1$ that is $1$ modulo $p$ is $p + 1$. Hence $m \ge p + 1$.

Likewise the number $t$ of subgroups of order $p$ is $1$ modulo $p$. If $t = 1$, then by [[grp.pgroups.unique-subgroup-of-order-p]] $G$ is cyclic or $p = 2$ and $G$ is generalised quaternion; the first is excluded. Otherwise $t \ge p + 1$. $\blacksquare$

Both bounds are attained by $C_p \times C_p$, which has $p + 1$ subgroups of order $p$ and they are also its maximal subgroups. The exception is real: $Q_8$ has one subgroup of order $2$.

**Techniques.** None from the registry. The solution combines the congruence with the two characterisations of the case "exactly one".

**Where else.** The count of maximal subgroups is [[grp.pgroups.maximal-subgroup-count]], where $m = p + 1$ exactly when $d(G) = 2$; the same "$1$ modulo $p$ and not $1$" step gives $n_p \ge p + 1$ for a Sylow subgroup that is not normal ([[grp.sylow.counting]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.12 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 12.** Let $G$ be a finite group and $k \ge 1$, and let $c_k$ be the number of cyclic subgroups of $G$ of order $p^k$.

(a) Prove that $G$ has exactly $(p^k - p^{k-1})\, c_k$ elements of order $p^k$. Deduce that this number is divisible by $p - 1$, and also by $p$ when $k \ge 2$.
(b) Deduce that every finite group has an even number of elements of order $4$, and show by an example that $c_2$ can be even in a $2$-group.

<details>
<summary>Solution</summary>

(a) An element $g$ of order $p^k$ generates a cyclic subgroup $\langle g \rangle$ of order $p^k$. If $g$ lies in a cyclic subgroup $C$ of order $p^k$, then $\langle g \rangle \le C$ and both have order $p^k$, so $C = \langle g \rangle$: each element of order $p^k$ lies in exactly one cyclic subgroup of order $p^k$. A cyclic group $C$ of order $p^k$ has a unique subgroup of order $p^{k-1}$ ([[grp.zoo.cn-subgroup-lattice]]), consisting of the $p^{k-1}$ elements of order dividing $p^{k-1}$; the other $p^k - p^{k-1}$ elements have order $p^k$ (their order divides $p^k$ by Lagrange's theorem and does not divide $p^{k-1}$). So the elements of order $p^k$ fall into $c_k$ sets of $p^k - p^{k-1}$ each. Since $p^k - p^{k-1} = p^{k-1}(p - 1)$, the number is divisible by $p - 1$, and by $p$ when $k \ge 2$. $\blacksquare$

(b) With $p = 2$ and $k = 2$: $2 c_2$ elements of order $4$, an even number. In $C_4 \times C_2$ the elements of order $4$ are $(1, 0), (3, 0), (1, 1), (3, 1)$, and $c_2 = 2$ ([[grp.pgroups.false-cyclic-subgroup-count]]). So the number of elements of order $p^2$ is $0$ modulo $p$, but the number of cyclic subgroups of order $p^2$ obeys no congruence modulo $p$, unlike the number of all subgroups of order $p^2$ (in $C_4 \times C_2$, three). The same holds for every prime $p$: $C_{p^2}$ has $c_2 = 1$, while $C_{p^2} \times C_p$ has $p^3 - p^2$ elements of order $p^2$ (all but the $p^2$ elements killed by $p$), so by (a) $c_2 = (p^3 - p^2)/(p^2 - p) = p \equiv 0 \pmod p$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** For $k = 1$, (a) gives $(p - 1) c_1$ elements of order $p$, the last step of [[grp.pgroups.counting-elements-of-order-p.proof-cyclic-shift-on-p-tuples]]; Exercise 1 uses the same count with $k = 2$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.13 form=prove marking=judged level=2 check=attacked -->
**Exercise 13.** Let $G$ have order $p^n$ and let $N$ be a normal subgroup of order $p^j$. Prove, without using the theorem on subgroups containing a given subgroup, that for $j \le k \le n$ the number of subgroups of order $p^k$ containing $N$ is congruent to $1$ modulo $p$. Where does your proof use that $N$ is normal, and what does the proof of [[grp.pgroups.counting-subgroups-containing]] use instead?

<details>
<summary>Solution</summary>

Since $N$ is normal, $G/N$ is a group, of order $p^{n-j}$. By the correspondence theorem ([[grp.homs.correspondence]]), $K \mapsto K/N$ is a bijection from the subgroups of $G$ containing $N$ to the subgroups of $G/N$, with $|K/N| = |K|/p^j$. So the subgroups of order $p^k$ containing $N$ correspond to the subgroups of $G/N$ of order $p^{k-j}$, and $0 \le k - j \le n - j$. By [[grp.pgroups.counting-subgroups]] applied to $G/N$, their number is $1$ modulo $p$. $\blacksquare$

*Where normality is used.* Only to form the group $G/N$. For a subgroup $H$ that is not normal, the cosets of $H$ do not form a group, and the subgroups containing $H$ need not lie inside $N_G(H)$, so there is no quotient to pass to. The proof of [[grp.pgroups.counting-subgroups-containing]] avoids quotients by $H$ altogether: it counts pairs $(K, M)$ with $M$ maximal, and it divides only by the Frattini subgroup, which is normal whatever $H$ is. In the language of that proof, $H$ is seen through its image in $G/\Phi(G)$.

**Techniques.** [[tech.lift-from-a-quotient]].

**Where else.** The same passage to $G/N$ is the step of [[grp.pgroups.counting-normal-subgroups.proof-pairs-with-central-subgroups-of-order-p]], with $N$ central of order $p$, and of [[grp.pgroups.normal-subgroups-around-a-normal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $G$ have order $p^n$ and let $N$ be a normal subgroup of order $p^j$. Prove that for every $k$ with $j \le k \le n$ there is a normal subgroup of $G$ of order $p^k$ that contains $N$, and that for every $i$ with $0 \le i \le j$ there is a normal subgroup of $G$ of order $p^i$ contained in $N$. Do not pass to the centre of $G$ or of any quotient of $G$, and quote a result only if it has a proof that does not either.

<details>
<summary>Solution</summary>

*Above $N$.* Let $\mathcal{T}$ be the set of subgroups of order $p^k$ that contain $N$. Its size is $1$ modulo $p$, by [[grp.pgroups.counting-subgroups-containing]] (or Exercise 13). For $g \in G$ and $K \in \mathcal{T}$, the conjugate $g K g^{-1}$ has order $p^k$ and contains $g N g^{-1} = N$, so $G$ acts on $\mathcal{T}$ by conjugation. A fixed point is a $K$ with $g K g^{-1} = K$ for all $g$, that is a normal subgroup. By the fixed-point congruence ([[grp.actions.fixed-point-congruence]]) the number of fixed points is congruent to $|\mathcal{T}|$ modulo $p$, hence to $1$, so it is not $0$.

*Inside $N$.* Let $\mathcal{U}$ be the set of subgroups of $N$ of order $p^i$. By [[grp.pgroups.counting-subgroups]] applied to $N$, $|\mathcal{U}| \equiv 1 \pmod p$. For $g \in G$ and $L \in \mathcal{U}$, the conjugate $g L g^{-1}$ has order $p^i$ and lies in $g N g^{-1} = N$, so $G$ acts on $\mathcal{U}$ by conjugation, and its fixed points are the subgroups of $N$ of order $p^i$ that are normal in $G$. By the fixed-point congruence their number is congruent to $|\mathcal{U}|$ modulo $p$, hence to $1$, so it is not $0$. $\blacksquare$

The two parts together are [[grp.pgroups.normal-subgroups-around-a-normal-subgroup]], proved in lesson 04 through the centre. The argument above makes no step through the centre, and neither need the results it quotes. They rest on the lemma, hence on [[grp.pgroups.maximal-subgroups]], the Frattini quotient and the counts in $C_p^e$; [[grp.pgroups.maximal-subgroups]] has a proof that never uses the centre ([[grp.pgroups.maximal-subgroups.proof-normaliser-of-a-maximal-subgroup]], with [[grp.pgroups.normalisers-grow.proof-h-acts-on-its-own-cosets]]), and the Frattini quotient and the counts in $C_p^e$ are built from it and from linear algebra over $\mathbb{F}_p$. A proof that went through [[grp.pgroups.counting-normal-subgroups]] would use the centre if it rested on the proof in the main text, [[grp.pgroups.counting-normal-subgroups.proof-pairs-with-central-subgroups-of-order-p]]; the proof of Exercise 15 does not, and with it the first part has a second route: by the correspondence theorem ([[grp.homs.correspondence]]) the normal subgroups of $G$ of order $p^k$ containing $N$ match the normal subgroups of $G/N$ of order $p^{k-j}$, whose number is $1$ modulo $p$ by Exercise 15 applied to $G/N$.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]], [[tech.count-fixed-points-mod-p]], [[tech.interpret-the-fixed-points]].

**Where else.** [[grp.pgroups.subgroups-of-every-order.proof-conjugation-fixes-a-subgroup]] is the case $N = \lbrace e \rbrace$ of the first part; the second proof in lesson 04 is [[grp.pgroups.normal-subgroups-around-a-normal-subgroup.proof-central-element-inside-n]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Give a second proof that $\nu_k(G) \equiv 1 \pmod p$ for every group $G$ of order $p^n$ and every $k \le n$, by counting pairs $(N, M)$ in which $N$ is a normal subgroup of $G$ of order $p^k$ and $M$ is a maximal subgroup containing $N$.

<details>
<summary>Solution</summary>

By induction on $n$, for all $k$ at once. If $k = n$ then $\nu_n(G) = 1$; this covers $n = 0$. Let $n \ge 1$, $0 \le k \le n - 1$, and suppose the statement for groups of order $p^{n-1}$. Let $P$ be the set of pairs $(N, M)$ with $N \trianglelefteq G$, $|N| = p^k$, $M$ maximal and $N \le M$.

*Counted by $N$.* Each such $N$ is not $G$, so it lies in a number of maximal subgroups that is $1$ modulo $p$ ([[grp.pgroups.maximal-subgroups-containing-a-subgroup]]). So $|P| \equiv \nu_k(G) \pmod p$.

*Counted by $M$.* Fix a maximal subgroup $M$; it is normal in $G$ and has order $p^{n-1}$ ([[grp.pgroups.maximal-subgroups]]). Let $\mathcal{T}_M$ be the set of subgroups of $M$ of order $p^k$ that are normal in $M$; by the induction hypothesis $|\mathcal{T}_M| = \nu_k(M) \equiv 1 \pmod p$. For $g \in G$ and $L \in \mathcal{T}_M$: $g L g^{-1} \le g M g^{-1} = M$, it has order $p^k$, and it is normal in $M$, because for $m \in M$,

$$m (g L g^{-1}) m^{-1} = g\, (g^{-1} m g)\, L\, (g^{-1} m g)^{-1} g^{-1} = g L g^{-1} ,$$

since $g^{-1} m g \in M$ normalises $L$. So $G$ acts on $\mathcal{T}_M$ by conjugation. Its fixed points are the members of $\mathcal{T}_M$ that are normal in $G$; and every subgroup of $M$ of order $p^k$ that is normal in $G$ is normal in $M$, so these are exactly the $N$ with $(N, M) \in P$. By the fixed-point congruence ([[grp.actions.fixed-point-congruence]]) their number is congruent to $|\mathcal{T}_M|$ modulo $p$, hence to $1$. Summing over the maximal subgroups, whose number is $1$ modulo $p$ ([[grp.pgroups.maximal-subgroup-count]]), $|P| \equiv 1 \pmod p$.

So $\nu_k(G) \equiv 1 \pmod p$. $\blacksquare$

This proof uses the induction hypothesis on normal subgroups of $M$, not on normal subgroups of $G$ inside $M$, and conjugation by $G$ bridges the two. It is Proof A with the conjugation step of Proof B inserted in the count by $M$.

**Techniques.** [[tech.count-two-ways]], [[tech.act-by-conjugation-on-subgroups]], [[tech.count-fixed-points-mod-p]], [[tech.interpret-the-fixed-points]], [[tech.induct-on-the-order]].

**Where else.** The first proof is [[grp.pgroups.counting-normal-subgroups.proof-pairs-with-central-subgroups-of-order-p]]; letting $G$ act on the normal subgroups of a normal subgroup is also the move of [[x.grp.pgroups.counting-subgroups.14]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.16 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 16.** (a) For the non-cyclic groups of order $27$ ($C_9 \times C_3$, $C_3^3$, the Heisenberg group $\mathrm{He}_3$, and $C_9 \rtimes C_3$ with a generator of $C_3$ acting by $x \mapsto x^4$), and for the groups $C_3^4$, $C_9 \times C_9$, $\mathrm{He}_3 \times C_3$ and $C_3 \wr C_3$ of order $81$, compute $s_k(G)$ modulo $9$ for $0 < k < n$. (Here $C_3 \wr C_3$ is $\mathbb{F}_3^3 \rtimes C_3$, with a generator of $C_3$ permuting the three coordinates cyclically.)
(b) State a conjecture about $s_k(G)$ modulo $p^2$.
(c) Prove it for $k = n - 1$, for every prime $p$.
(d) Test the conjecture for $p = 2$ and $k = 1$.

<details>
<summary>Solution</summary>

(a) By a computer count:

| Group | $s_1, s_2, \dots$ | Modulo 9 |
|---|---|---|
| $C_9 \times C_3$ | 4, 4 | 4, 4 |
| $C_3^3$ | 13, 13 | 4, 4 |
| $\mathrm{He}_3$ | 13, 4 | 4, 4 |
| $C_9 \rtimes C_3$ | 4, 4 | 4, 4 |
| $C_3^4$ | 40, 130, 40 | 4, 4, 4 |
| $C_9 \times C_9$ | 4, 13, 4 | 4, 4, 4 |
| $\mathrm{He}_3 \times C_3$ | 40, 49, 13 | 4, 4, 4 |
| $C_3 \wr C_3$ | 22, 22, 4 | 4, 4, 4 |

(b) *Conjecture.* For an odd prime $p$ and a non-cyclic group $G$ of order $p^n$, $s_k(G) \equiv 1 + p \pmod{p^2}$ for every $k$ with $0 < k < n$. (For cyclic groups every count is $1$, and for $k = 0$ or $k = n$ the count is $1$.)

(c) For $k = n - 1$ the subgroups of order $p^{n-1}$ are the maximal subgroups, and there are $(p^d - 1)/(p - 1) = 1 + p + p^2 + \cdots + p^{d-1}$ of them, with $d = d(G)$ ([[grp.pgroups.maximal-subgroup-count]]). $G$ is not cyclic, so $d \ge 2$ ([[grp.pgroups.cyclic-iff-one-maximal]]), and every term from $p^2$ on is divisible by $p^2$. So $s_{n-1}(G) \equiv 1 + p \pmod{p^2}$, for every prime $p$, including $2$. $\blacksquare$

(d) For $p = 2$ and $k = 1$ the conjecture fails: $D_4$ has $5$ subgroups of order $2$ and $Q_8$ has $1$, while $1 + p = 3$ and $5 \equiv 1 \not\equiv 3 \pmod 4$. For $k = n - 1$ (c) applies: $D_4$ and $Q_8$ each have $3$ maximal subgroups, which is $3$.

*What else a reader might find.* For odd $p$ the conjecture holds for every $k$; it is a known theorem on $p$-groups, and its proof needs more than this lesson. For $k = 1$ it can be restated through elements: since $p - 1$ is invertible modulo $p^2$ and $(p - 1)(1 + p) = p^2 - 1$, the number of subgroups of order $p$ is $1 + p$ modulo $p^2$ exactly when the number of elements of order $p$ is $-1$ modulo $p^2$.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.do-linear-algebra-over-fp]].

**Where else.** The congruence modulo $p$ is [[grp.pgroups.counting-subgroups]]; the false statement [[grp.pgroups.false-count-mod-p-squared]] shows why $1$ is the wrong guess modulo $p^2$; the groups of order $27$ are [[grp.pgroups.order-p-cubed]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.17 form=prove marking=judged level=4 check=attacked -->
**Exercise 17.** Let $G$ have order $p^n$ and let $1 < k < n$. Suppose $G$ has exactly one subgroup of order $p^k$. Prove that $G$ is cyclic. You may use that a $p$-group with exactly one subgroup of order $p$ is cyclic or generalised quaternion, and that a generalised quaternion group of order $2^m$, $m \ge 3$, has a cyclic subgroup of order $2^{m-1}$ and an element of order $4$ outside it. Why must $k > 1$?

<details>
<summary>Solution</summary>

Let $K$ be the unique subgroup of order $p^k$.

*Step 1: every subgroup of order at most $p^k$ lies in $K$.* Let $L$ have order $p^i$ with $i \le k$. By [[grp.pgroups.counting-subgroups-containing]] the number of subgroups of order $p^k$ containing $L$ is $1$ modulo $p$, so at least one exists, and it can only be $K$.

*Step 2: $K$ is cyclic.* Since $k < n$, there is $x \in G$ with $x \notin K$. If $\langle x \rangle$ had order at most $p^k$, it would lie in $K$ by Step 1; so $|\langle x \rangle| > p^k$. The cyclic group $\langle x \rangle$ has a subgroup of order $p^k$ ([[grp.zoo.cn-subgroup-lattice]]), which is a subgroup of $G$ of order $p^k$, hence equal to $K$. So $K \le \langle x \rangle$, and $K$ is cyclic.

*Step 3: one subgroup of order $p$ and one of order $p^2$.* Every subgroup of $G$ of order $p$, and, since $k \ge 2$, every subgroup of order $p^2$, lies in $K$ by Step 1. The cyclic group $K$ has exactly one subgroup of each of these orders. So $G$ has exactly one subgroup of order $p$ and exactly one of order $p^2$.

*Step 4.* By [[grp.pgroups.unique-subgroup-of-order-p]], $G$ is cyclic, or $p = 2$ and $G$ is generalised quaternion of order $2^m$ with $m \ge 3$. In the second case let $C$ be its cyclic subgroup of order $2^{m-1} \ge 4$ and $y \notin C$ an element of order $4$ ([[grp.pgroups.generalised-quaternion-properties]]). Then $\langle y \rangle$ and the subgroup of order $4$ of $C$ are two different subgroups of order $4$, since $y$ lies in the first and not the second. That contradicts Step 3. So $G$ is cyclic. $\blacksquare$

*Why $k > 1$.* $Q_8$ has exactly one subgroup of order $2$ and is not cyclic ([[grp.pgroups.false-unique-subgroup-of-order-p-cyclic]]). The proof uses $k \ge 2$ in Step 3, to get a unique subgroup of order $4$, which is what rules out the quaternion groups. And $k < n$ is needed for Step 2: every group has exactly one subgroup of order $p^n$.

**Techniques.** None from the registry. The solution uses the congruence for subgroups containing a given subgroup only to know that one exists, and then two characterisations from other lessons.

**Where else.** For $k = n - 1$ the statement is Exercise 10(b), and [[grp.pgroups.cyclic-iff-one-maximal]]; for $k = 1$ the answer is [[grp.pgroups.unique-subgroup-of-order-p]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.counting-subgroups.18 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 18.** (a) Count the subgroups of $S_4$ of orders $2$, $4$, $8$ and $3$, and those of $A_4$ of orders $2$, $4$ and $3$. Reduce each count modulo the prime involved.
(b) State a conjecture for an arbitrary finite group $G$ and a power $p^k$ of a prime dividing $|G|$.
(c) Prove it for $k = 1$. Which other case is already in the library?
(d) Does the conjecture extend to divisors of $|G|$ that are not prime powers?

<details>
<summary>Solution</summary>

(a) $S_4$: $9$, $7$, $3$ and $4$ ([[grp.zoo.s4-subgroups]]); modulo $2$, $2$, $2$ and $3$ these are all $1$. $A_4$: $3$, $1$ and $4$ ([[grp.zoo.a4-subgroup-lattice]]); again all $1$. For instance, the $9$ subgroups of order $2$ of $S_4$ come from its $9$ elements of order $2$, the $6$ transpositions and the $3$ double transpositions, and the $4$ subgroups of order $3$ from its eight $3$-cycles, two in each.

(b) *Conjecture.* If $p^k$ divides $|G|$, the number of subgroups of $G$ of order $p^k$ is congruent to $1$ modulo $p$.

(c) For $k = 1$ this is [[grp.pgroups.counting-elements-of-order-p]], proved by rotating the $p$-tuples with product $e$. When $p^k$ is the largest power of $p$ dividing $|G|$, it is the congruence for the number of Sylow subgroups, [[grp.sylow.counting]]. When $G$ is a $p$-group, it is [[grp.pgroups.counting-subgroups]].

(d) No. $S_4$ has four subgroups of order $6$, which is $0$ modulo $2$, and $A_4$ has none ([[grp.pgroups.eg-orders-that-are-not-prime-powers]]).

*What else a reader might find.* The conjecture in (b) is true in general: it is a theorem of Frobenius, which this library does not prove. Neither proof in this lesson extends directly, because a group that is not a $p$-group has maximal subgroups of other indices and conjugation orbits of sizes prime to $p$.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.count-elements-by-order]].

**Where else.** The Sylow congruence [[grp.sylow.counting]]; Cauchy's theorem [[grp.actions.cauchy]] is the statement that the count for $k = 1$ is not $0$.

</details>

## Techniques in this lesson

**[[tech.count-two-ways]]: count one set in two ways, here modulo $p$.** Used in Proof A (pairs $(H, M)$ with $M$ maximal), in the proof on normal subgroups (pairs $(N, Z)$ with $Z$ central of order $p$), in the proof on subgroups containing $H$, in the example of the double count in $D_4$, and in Exercises 9 and 15. Where else: [[grp.actions.orbit-counting]], [[grp.cosets.product-formula]], [[grp.pgroups.elementary-abelian-subgroup-count.proof-count-independent-tuples]].

**[[tech.count-fixed-points-mod-p]]: a $p$-group acting on a finite set fixes as many points as the set has, modulo $p$.** Used in the proof on solutions of $x^p = e$ (a group of order $p$ rotating tuples), in Proof B and the further proof of the theorem on subgroups of every order (conjugation on subgroups), and in Exercises 7, 14 and 15. Where else: [[grp.actions.cauchy]], [[grp.sylow.counting]], [[grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation]].

**[[tech.act-by-conjugation-on-subgroups]].** Used in Proof B, in the further proof of the theorem on subgroups of every order, and in Exercises 14 and 15. Where else: [[grp.sylow.counting]], [[grp.actions.number-of-conjugates]], [[x.grp.pgroups.normalisers-grow.15]].

**[[tech.interpret-the-fixed-points]]: a subgroup fixed by conjugation is normal.** Used in Proof B, in the further proof of the theorem on subgroups of every order and in Exercises 14 and 15 (in Exercise 15 the fixed points of $G$ on the normal subgroups of $M$ are the subgroups normal in $G$). Where else: [[grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation]], [[grp.actions.cosets-fixed-by-a-subgroup]].

**[[tech.build-a-set-to-act-on]]: tuples with product $e$.** Used in the proof on solutions of $x^p = e$ and in Exercise 7. Where else: [[grp.actions.cauchy]], [[grp.actions.lucas-congruence]].

**[[tech.induct-on-the-order]].** Used in Proof A, the proof on subgroups containing $H$, and Exercise 15, each by induction on $n$ through the maximal subgroups. Where else: [[grp.sylow.existence]], [[grp.pgroups.subgroups-of-every-order]].

**[[tech.induct-through-the-centre]].** Used in the proof on normal subgroups, which passes to $G/Z$ for each central subgroup $Z$ of order $p$. Where else: [[grp.pgroups.subgroups-of-every-order.proof-quotient-by-central-element]], [[grp.pgroups.normalisers-grow]].

**[[tech.do-linear-algebra-over-fp]]: read $G/\Phi(G)$ as a vector space.** Used in the proof of the lemma on maximal subgroups containing a subgroup (hyperplanes containing a subspace), and in Exercises 8 and 16(c). Where else: [[grp.pgroups.burnside-basis]], [[grp.pgroups.elementary-abelian]].

**[[tech.lift-from-a-quotient]].** Used in the lemma (subgroups of $G$ containing $\Phi$, and of $V$ containing $W$), in the proof on normal subgroups (normal subgroups of $G$ containing $Z$), and in Exercises 1, 8 and 13. Where else: [[grp.pgroups.maximal-subgroups.proof-centre-inside-or-outside]], [[grp.sylow.existence]].

**[[tech.pair-off-with-an-involution]].** Used in Exercise 5, pairing $x$ with $x^{-1}$. Where else: [[grp.actions.cauchy]] for $p = 2$, [[grp.zoo.dn-subgroup-count]].

**[[tech.count-elements-by-order]].** Used in the last part of the proof on solutions of $x^p = e$ ($p - 1$ elements of order $p$ in each subgroup of order $p$), and in Exercises 1, 2, 6, 12 and 18. Where else: [[grp.zoo.dn-subgroup-count]], [[grp.pgroups.subgroups-of-order-p-squared-group]].

**[[tech.tabulate-and-guess]].** Used in Exercises 16 and 18. Where else: [[grp.foundations.totient-sum]], [[x.grp.pgroups.subgroups-of-every-order.13]].

**[[tech.search-the-small-groups-first]].** Used in Exercises 3 and 10, where the smallest groups ($C_p \times C_p$, $V_4$, $Q_8$, $C_4 \times C_2$ and $D_4$) settle the parts that ask for a witness, 3(a), 3(b), 3(d) and 10(a), the last together with a constructed group of order $32$ for $k < n$; 3(c) and 10(b) are proofs. Where else: [[grp.pgroups.false-converse-of-lagrange]], [[grp.pgroups.false-unique-subgroup-of-order-p-cyclic]].

Exercises 4, 11 and 17 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the theorems use.** Proof A uses the structure of maximal subgroups ([[grp.pgroups.maximal-subgroups]]) and the Frattini quotient ([[grp.pgroups.burnside-basis]], [[grp.pgroups.maximal-subgroup-count]]); Proof B uses the fixed-point congruence ([[grp.actions.fixed-point-congruence]]) and, through the theorem on normal subgroups, the centre ([[grp.pgroups.centre-nontrivial]], [[grp.pgroups.normal-meets-centre]]). Both use the count of subgroups of $C_p^n$ ([[grp.pgroups.elementary-abelian-subgroup-count]]).
- **What they generalise.** For $C_p^n$ the theorem is the congruence $\binom{n}{k}_p \equiv 1 \pmod p$. The theorem on subgroups containing a given subgroup contains the theorem on subgroups as the case $H = \lbrace e \rbrace$. The theorem on normal subgroups strengthens [[grp.pgroups.subgroups-of-every-order]], which the lesson proves again by counting.
- **What it is the same idea as.** The conjugation step of Proof B is the argument of [[grp.sylow.counting]]. The theorem on solutions of $x^p = e$ is [[grp.actions.solutions-of-x-to-the-p]] of the cluster on actions, by the same proof, the rotation proof of [[grp.actions.cauchy]].
- **What uses it.** Exercises 11 and 17 combine it with [[grp.pgroups.cyclic-iff-one-maximal]] and [[grp.pgroups.unique-subgroup-of-order-p]]; the count of subgroups of order $p$ is the first step in recognising the groups with a unique subgroup of order $p$.
- **What it is easily confused with.** The congruence is about all subgroups of a given order, or all normal ones. It fails for cyclic subgroups, for subgroups of a given isomorphism type, for abelian subgroups, modulo $p^2$, and for orders that are not prime powers; and it does not say that one subgroup of order $p$ forces a cyclic group. Each of these is a false statement or an exercise above, with a witness.
- **Beyond this library.** The congruence holds for subgroups of order $p^k$ in any finite group whose order $p^k$ divides (a theorem of Frobenius, not proved here), and for odd $p$ it improves to $1 + p$ modulo $p^2$ for non-cyclic $p$-groups and $0 < k < n$ (Exercise 16 proves the case $k = n - 1$).

## Check record

**Attack, round 1 (2026-12-05).** A second agent, given only the text, examined all 40 units, which are now marked `attacked`, and re-derived every proof and solution by hand. Its own brute-force scripts confirmed the pair (element orders, counts $1, 5, 3, 1$ and $1, 1, 3, 1$, the normal subgroups and the orbits), the table of the groups of order $8$, the double count in $D_4$, the Gaussian counts for $C_2^4$, $C_3^4$ and $C_5^3$, the counts for $S_4$, $A_4$ and $S_3$, the witnesses of the four false statements, and the answers to Exercises 1, 2, 4, 6, 10 and 16, as well as the lemma and the theorem on subgroups containing a given subgroup for every subgroup of twenty groups of order $8$, $16$ and $27$. It found no false mathematical claim. It raised nine objections, about remarks, wording, the front matter and the Techniques section; none is open and no unit is disputed.

1. [[grp.pgroups.counting-subgroups]], the remark after the theorem (unclear): it said that Proof B uses the hypothesis that $|G|$ is a power of $p$ only to make the orbits of conjugation other than fixed points have size divisible by $p$; Proof B also uses it through the theorem on normal subgroups, for a non-trivial centre that every non-trivial normal subgroup meets. Fixed: the remark now names both uses and points to $S_3$, where both fail.
2. [[grp.pgroups.eg-infinite-abelian-2-groups]] (nit): it called both proofs inductions on the order, while Proof B is direct given the theorem on normal subgroups. Fixed: Proof A is an induction on the order; Proof B counts the fixed points of a finite $p$-group on a finite set of subgroups and rests on the theorem on normal subgroups, which is proved by induction on the order.
3. [[grp.pgroups.false-count-mod-p-squared]], "where the argument fails" (nit): the guess $1 + p$ modulo $p^2$ was stated without the range of $k$. Fixed: it now says $0 < k < n$, and that the count is $1$ for $k = 0$ and $k = n$.
4. [[x.grp.pgroups.counting-subgroups.10]] (nit): part (a) cited [[grp.pgroups.order-p-squared]], which was missing from `assumes`, and the witness of order $32$ rested only on a computer search. Fixed: the entry is added to `assumes`, and the solution now proves that the group has no abelian subgroup of order $16$: commutators lie in the centre $Z$ of order $2$, so $y \mapsto [x, y]$ is a homomorphism onto $Z$ with kernel $A$ for every $x$ in an abelian $A$ of order $16$ outside $Z$, which forces the $14$ elements of $A$ outside $Z$ into one coset of $Z$. The remark on groups of order $16$ now says it concerns $k < n$ (for $k = n$ every non-abelian group of order $16$ is a witness). The script asserts the centre, that commutators lie in it, the two commutator identities, and that the group is not abelian.
5. [[x.grp.pgroups.counting-subgroups.14]] (unclear): "use counting, not the centre" seemed met only on the surface, since the quoted counting theorems rest on [[grp.pgroups.maximal-subgroups]]. Answered, and the wording sharpened: [[grp.pgroups.maximal-subgroups]] has a proof that never uses the centre (by [[grp.pgroups.maximal-subgroups.proof-normaliser-of-a-maximal-subgroup]] with [[grp.pgroups.normalisers-grow.proof-h-acts-on-its-own-cosets]]), and the Frattini quotient and the counts in $C_p^e$ are built on it and on linear algebra, so the restriction can be met all the way down. The statement now reads "Do not pass to the centre of $G$ or of any quotient of $G$" (the attacker's wording, "use the counting theorems of this lesson", would point the reader at the theorem to use, which section 5 of the format forbids), and the solution ends with a paragraph saying this.
6. Front matter `assumes` (nit): three reasons disagreed with the body. Fixed: [[grp.pgroups.minimal-normal-order-p]] is dropped, since nothing in the lesson uses it; the reason for [[grp.pgroups.subgroups-of-every-order]] no longer claims a use in Exercise 17, which uses [[grp.zoo.cn-subgroup-lattice]] for the cyclic subgroup $\langle x \rangle$; the reason for [[grp.homs.correspondence]] now names Exercises 1, 8 and 13, not 15.
7. Techniques section (nit). (a) The "where else" of [[tech.count-two-ways]] named [[grp.zoo.elementary-abelian-subgroup-count]], which exists, but the lesson elsewhere cites the count in this cluster. Fixed: it now names the proof in lesson 06 that counts independent tuples in two ways, [[grp.pgroups.elementary-abelian-subgroup-count.proof-count-independent-tuples]]. (b) The entry for [[tech.do-linear-algebra-over-fp]] held an authoring note about the blueprint. Fixed: removed. (c) Exercise 15 reads the fixed points of $G$ on the normal subgroups of $M$ as the subgroups normal in $G$, but was not listed under [[tech.interpret-the-fixed-points]]. Fixed: added to the entry and to the Techniques line of Exercise 15.
8. [[x.grp.pgroups.counting-subgroups.01]] (nit): the "two facts" paragraph formed $G/Q$ without saying that $Q$ is normal, and stated as a hypothesis that every element of $G/Q$ squares to the identity, which is automatic; level 1 seemed light for four groups. Fixed: the paragraph proves both ($g x^2 g^{-1} = (g x g^{-1})^2$; $(gQ)^2 = g^2 Q = Q$), and the exercise is now level 2. The script asserts that $Q$ is normal in $D_8$, $Q_{16}$ and $C_4 \times C_4$.
9. [[x.grp.pgroups.counting-subgroups.12]], part (b) (nit): it said for every $p$ that the number of cyclic subgroups of order $p^2$ obeys no congruence modulo $p$, with an example only for $p = 2$. Fixed: the solution adds $C_{p^2}$, with $c_2 = 1$, and $C_{p^2} \times C_p$, with $c_2 = p$, for every prime $p$. The script asserts both for $p = 2, 3, 5$.

**Attack, round 2 (2026-12-05).** A second agent, given only the text, examined the eight units changed in round 1 ([[grp.pgroups.counting-subgroups]], [[grp.pgroups.eg-infinite-abelian-2-groups]], [[grp.pgroups.false-count-mod-p-squared]] and Exercises 1, 10, 12, 14 and 15), together with the front matter, the Techniques section and this Check record. It found no error or gap in the mathematics and re-derived the hand proof of Exercise 10(a) step by step. Its own scripts confirmed the group of order $32$ (centre $\lbrace e, z \rbrace$, commutators in it, the two identities, not abelian, the kernel of $y \mapsto [x, y]$ of order $16$, no abelian subgroup of order $16$, and $1, 19, 39, 15$ abelian subgroups of orders $1, 2, 4, 8$), that each of the fourteen groups of order $16$ has $1$, $3$, $7$ or $15$ abelian subgroups of order $8$, the counts of Exercise 1, Exercise 12 for $p = 2, 3, 5, 7$, the $p + 1$ subgroups of order $p$ of $C_p \times C_p$ for $p = 2, 3, 5, 7$, instances of Exercise 14 in $D_8$, $Q_{16}$, $\mathrm{He}_3$, $C_9 \rtimes C_3$ and the group of order $32$, Exercise 15, and items 1 to 9 above; and it noted that the $1 + p$ modulo $p^2$ statement agrees with Kulakoff's theorem. It raised six objections, about a remark, wording, the front matter and the Techniques section; none is open and no unit is disputed. The units changed in this round are [[grp.pgroups.counting-subgroups]], [[x.grp.pgroups.counting-subgroups.10]], [[x.grp.pgroups.counting-subgroups.14]] and [[x.grp.pgroups.counting-subgroups.15]].

10. [[grp.pgroups.counting-subgroups]], the remark after the theorem (unclear): "neither use can be dropped" was followed only by $S_3$, which showed the two uses in Proof B and nothing about Proof A, and $S_3$ does not show that the conclusion needs the hypothesis, since it has $3$ subgroups of order $2$, an odd number. Fixed: the remark now says that the steps of the proofs fail without the hypothesis, not the conclusion for $S_3$; it adds that the maximal subgroups of $S_3$ have indices $2$ and $3$ and that $S_3/\Phi(S_3) = S_3$ is not a vector space (for Proof A), keeps the orbit of size $3$ with no normal member (for Proof B), and notes that $3$ is odd, as the theorem on solutions of $x^p = e$ predicts for every finite group. The script checks the indices, $\Phi(S_3) = \lbrace e \rbrace$ and the count, as an instance.
11. [[x.grp.pgroups.counting-subgroups.14]], closing paragraph (unclear): "a proof that went through [[grp.pgroups.counting-normal-subgroups]] would use the centre, through its proof" was false, since Exercise 15 proves that theorem without the centre; and the restriction in the statement did not say whether quoted results may rest on the centre. Fixed: the statement now adds "and quote a result only if it has a proof that does not either"; the paragraph says the centre enters only through the proof in the main text, [[grp.pgroups.counting-normal-subgroups.proof-pairs-with-central-subgroups-of-order-p]], not through the proof of Exercise 15, and gives the second route to the first part that the attacker found (the normal subgroups of $G$ of order $p^k$ containing $N$ match the normal subgroups of $G/N$ of order $p^{k-j}$, counted by Exercise 15). [[grp.homs.correspondence]] now names Exercise 14 in `assumes`.
12. [[x.grp.pgroups.counting-subgroups.14]] and [[x.grp.pgroups.counting-subgroups.15]] (nit): "the number of fixed points is $|\mathcal{T}| \equiv 1 \pmod p$" read as an equality with $|\mathcal{T}|$. Fixed in all three places (both parts of Exercise 14 and the count by $M$ in Exercise 15): the number is congruent to the size of the set modulo $p$, hence to $1$.
13. [[x.grp.pgroups.counting-subgroups.10]] (nit): "$G$ is not abelian, since $D_4$ is not" skipped that $D_4$ embeds in $G$. Fixed: the solution computes $[r, s] = r^2$ in $D_4$, so the images of $(r, e)$ and $(s, e)$ have commutator $z \ne e$. The script asserts $s r^{-1} s^{-1} = r$, $[r, s] = r^2$ and that commutator in $G$.
14. Techniques section, [[tech.search-the-small-groups-first]] (nit): it said that $V_4$, $Q_8$ and $D_4$ settle each part of Exercises 3 and 10, while 3(c) and 10(b) are proofs and 10(a) also needs the group of order $32$. Fixed: the entry now says the small groups settle the parts that ask for a witness, 3(a), 3(b), 3(d) and 10(a), the last with the constructed group of order $32$, and that 3(c) and 10(b) are proofs.
15. Front matter `assumes` (nit): the reason for [[grp.cosets.lagrange]] gave Exercise 12 the wrong use, and the reason for [[grp.pgroups.maximal-subgroup-count]] omitted Exercise 15. Fixed: the first now says that Exercise 12 uses that the order of an element of a cyclic group of order $p^k$ divides $p^k$, and also names the remark under the theorem on solutions of $x^p = e$ and Exercise 4; the second adds that Exercise 15 sums over the maximal subgroups and uses that their number is $1$ modulo $p$.

**Script.** `checks/counting_subgroups.py` builds every group it uses explicitly (permutation groups as tuples of images, abelian groups as tuples of residues, $Q_8$ by its multiplication table, $Q_{16}$, $M_{p^3}$ and $C_9 \rtimes C_3$ as pairs $x^a y^b$, the Heisenberg groups as triples, $C_3 \wr C_3$ as pairs (vector, rotation), and the group of order $32$ as a quotient of $D_4 \times D_4$), checks the group axioms for each group of order at most $32$, and finds all subgroups of a $p$-group level by level, each subgroup of order $p^{i+1}$ as $H \langle g \rangle$ for a subgroup $H$ of order $p^i$ and an element $g$ outside $H$ that normalises $H$ and has $g^p \in H$. A general proof is not a concrete claim. For a claim about a family indexed by $p$ or $n$, the script asserts the members listed below and the rest rests on the proof; that is what `script` means on such a unit. It asserts:

- [[grp.pgroups.pair-subgroup-counts-of-d4-and-q8]]: the orders of the elements of $D_4$ and $Q_8$, the lists of subgroups of orders $2$ and $4$ given, the counts $1, 5, 3, 1$ and $1, 1, 3, 1$, the normal ones, the conjugations by $r$, and that the non-normal subgroups of $D_4$ form two orbits of size $2$;
- [[grp.pgroups.eg-subgroup-counts-of-order-8]]: the whole table, and the named elements and subgroups of $C_4 \times C_2$;
- [[grp.pgroups.eg-double-count-in-d4]]: the maximal subgroups, $\Phi(D_4) = \langle r^2 \rangle$, $d = 2$, both counts of the pairs ($7$), and $c(H)$ for each $H$, with $w$;
- [[grp.pgroups.eg-gaussian-binomial-congruence]]: the counts for $C_2^4$, $C_3^4$, $C_5^3$ by enumeration, their agreement with the Gaussian binomial coefficients, and the residues;
- [[grp.pgroups.eg-orders-that-are-not-prime-powers]]: the counts for $S_4$ and $A_4$ by order (including $4$ and $0$ subgroups of order $6$), the three subgroups of order $2$ of $S_3$, that none is normal, and the conjugation of $(1\,2)$ by $(1\,3)$;
- [[grp.pgroups.false-count-mod-p-squared]]: $V_4$; and $p + 1$ subgroups of order $p$ in $C_p \times C_p$ for $p = 3, 5, 7$;
- [[grp.pgroups.false-cyclic-subgroup-count]]: the elements of order $4$ and the two cyclic subgroups of $C_4 \times C_2$, and the counts $1, 1, 0$ over its maximal subgroups;
- [[grp.pgroups.false-subgroups-of-given-type-count]]: the two subgroups of $D_4$ isomorphic to $V_4$ (non-cyclic, of order $4$), that both are normal, and that $\langle r \rangle$ contains neither;
- [[grp.pgroups.false-unique-subgroup-of-order-p-cyclic]]: $Q_8$ has one element of order $2$, no element of order $8$, $j^2 = i^2$, and $j i^{-1} = k$ has order $4$;
- Exercise 1: all the counts for $D_8$, $Q_{16}$, $C_4 \times C_4$ and $\mathrm{He}_3$, the elements of orders $2$ and $4$, the named subgroups of index $2$, the squares, that the subgroup they generate is normal and that conjugates of squares are squares, the centre of $\mathrm{He}_3$, and that every subgroup of order $9$ contains it;
- Exercise 2: the counts for $D_n$ for $3 \le n \le 12$, for $Q_8$, $S_4$ and $A_4$, and the numbers of elements and subgroups of order $p$ quoted;
- Exercise 3: the counts for $C_p \times C_p$ ($p = 2, 3, 5$), $Q_8$, $V_4$ and $C_4 \times C_2$, and that no group of order $2^n$, $n \le 4$, or $3^n$, $n \le 3$, built here has exactly two subgroups of order $p$ (an instance of the argument, which is general);
- Exercise 4: the totals for $D_4$, $Q_8$ and $\mathrm{He}_3$, and the congruence with $n + 1$ for every group of order $8$, $16$, $27$ and $81$ built here;
- Exercise 6: for $p = 3, 5, 7$, that $M_{p^3}$ and $\mathrm{He}_p$ have order $p^3$ and the stated numbers of elements and subgroups of order $p$, that the solutions of $g^p = e$ in $M_{p^3}$ are the $x^a y^b$ with $p \mid a$, and the power formulas for all elements; for $p = 2$, that both groups have $5$ elements of order $2$, that $(1, 1, 0)^2 = (0, 0, 1)$ in $\mathrm{He}_2$, and that both are isomorphic to $D_4$ (by an explicit isomorphism);
- Exercise 9: the counts in $D_4$ ($1, 3, 3$; the formula's $7$ against $5$);
- Exercise 10: $0$ abelian subgroups of order $8$ in $D_4$; that the group of order $32$ has $0$ abelian subgroups of order $16$, and the facts its reason uses (the images of $(r^2, e)$ and $(e, r^2)$ agree, the centre is $\lbrace e, z \rbrace$, every commutator of $D_4$ lies in $\lbrace e, r^2 \rbrace$ and every commutator of the group in its centre, the two commutator identities, $[r, s] = r^2$ in $D_4$, and that the images of $(r, e)$ and $(s, e)$ have commutator $z$, so the group is not abelian); that every group of order $16$ built here (all fourteen) has an odd number of abelian subgroups of order $8$;
- Exercise 12: the elements of order $4$ and $c_2 = 2$ in $C_4 \times C_2$, its three subgroups of order $4$, $c_2 = 1$ in $C_{p^2}$ and $c_2 = p$ in $C_{p^2} \times C_p$ with $p^3 - p^2$ elements of order $p^2$ for $p = 2, 3, 5$, and the formula $(p^k - p^{k-1}) c_k$ for every group of order $8$, $16$ and $27$ built here and every $k$;
- Exercise 16: the table, for the eight groups named;
- Exercise 18: the counts for $S_4$ and $A_4$ and their residues.

It also checks instances of general theorems, which do not earn the mark and whose units are marked `attacked` without `script`: the theorem on subgroups, the theorem on normal subgroups and the theorem on subgroups containing a given subgroup on every group of order $8$, $16$, $27$ and $81$ built here (for the last, every subgroup $H$ and every $k$, for the groups of order at most $27$); the lemma on maximal subgroups containing a subgroup, with its formula through $w$, on the same groups of order at most $27$; the theorem on solutions of $x^p = e$ on $S_3$, $S_4$, $A_4$, $D_5$, $D_6$ and the $p$-groups above; for the remark after the theorem on subgroups, that the maximal subgroups of $S_3$ have indices $2, 3, 3, 3$, that $\Phi(S_3) = \lbrace e \rbrace$ and that $S_3$ has $3$ subgroups of order $2$; and that each conjugation orbit on subgroups has size a power of $p$.
