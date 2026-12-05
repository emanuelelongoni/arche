---
id: lesson.grp.sylow.order-60-and-168
title: A simple group of order 60 is A_5; a first look at order 168
cluster: grp.sylow
state: draft
assumes:
  - id: grp.sylow.sylow-theorems
    reason: Every proof reads the possible values of n_p from the counting conditions (n_p is 1 modulo p, divides the index of a Sylow p-subgroup, and equals the index of its normaliser) and uses that the Sylow p-subgroups are conjugate, so that conjugation permutes them transitively.
  - id: grp.sylow.normal-iff-unique
    reason: In a simple group n_p is not 1 for any prime p dividing the order; the proof of the theorem on several Sylow 5-subgroups and the solutions of Exercises 10, 12 and 18 use that a normal Sylow subgroup of a subgroup is the only Sylow subgroup of that subgroup for its prime, and the solution of Exercise 16(c) the converse, that the only Sylow 5-subgroup of a subgroup of order 10 is normal in it.
  - id: grp.sylow.conjugacy
    reason: Step 1 of the proof of the theorem on several Sylow 5-subgroups, Step 1 of Proof B of the theorem on order 60 and the solutions of Exercises 4, 12 and 16 use that the Sylow p-subgroups are conjugate.
  - id: grp.sylow.counting
    reason: Every proof narrows n_p by the conditions that n_p divides the index of a Sylow p-subgroup, is 1 modulo p and equals the index of its normaliser.
  - id: grp.cosets.lagrange
    reason: Step 2 of the proof of the theorem on several Sylow 5-subgroups and Proof A of the theorem on order 60 list the possible orders of subgroups as divisors of the order of the group.
  - id: grp.sylow.elements-of-order-p
    reason: Six subgroups of order 5 give 24 elements of order 5, and eight of order 7 give 48 elements of order 7; the proof of the theorem on several Sylow 5-subgroups, Proof A of the theorem on order 60, Part 2 of the proof on order 168 and the solutions of Exercises 1, 9 and 11 count with it.
  - id: grp.sylow.order-30
    reason: Steps 1 and 3 of the proof of the theorem on several Sylow 5-subgroups, the false statement on several Sylow 5-subgroups and the solutions of Exercises 12 and 18 use that a group of order 30 has exactly one subgroup of order 5.
  - id: grp.sylow.order-12
    reason: The proof of the theorem on several Sylow 5-subgroups passes from a normal subgroup of order 12 to a normal Sylow subgroup of it; Proof A of the Sylow numbers of a simple group of order 60 and the solutions of Exercises 9, 10 and 18 use part 1 or part 2.
  - id: grp.sylow.order-pq-structure
    reason: Step 3 of the proof of the theorem on several Sylow 5-subgroups and the solution of Exercise 18 use that a group of order 15 has one subgroup of order 5; the solution of Exercise 15 uses that a non-abelian group of order 21 has seven subgroups of order 3.
  - id: grp.sylow.order-pq
    reason: Part 3 of the proof on order 168 and the solution of Exercise 8 use that a group of order 21 is cyclic or the non-abelian group of order 21.
  - id: grp.sylow.sylow-count-factorial
    reason: Proof B of the theorem on order 60, the theorem on order 168 and the solutions of Exercises 7, 8 (line C), 11 and 12 turn n_p = k Sylow subgroups into a homomorphism to S_k whose kernel is the intersection of their normalisers and is not the whole group.
  - id: grp.sylow.sylow-of-quotient
    reason: The solution of Exercise 12 uses that the Sylow 5-subgroups of G/K are the images PK/K of those of G.
  - id: grp.sylow.eg-a5
    reason: The opening pair, the proof of the simplicity of A_5 from the theorem on several Sylow 5-subgroups, Proof B of the Sylow numbers and the solutions of Exercises 2, 3 and 4 take the Sylow subgroups of A_5 and their normalisers from it.
  - id: grp.sylow.sylow-of-gl
    reason: The example of GL_3(F_2) takes from it that the unitriangular matrices form a Sylow 2-subgroup, equal to its own normaliser, and that n_2 = 21.
  - id: grp.actions.coset-action
    reason: Proof A of the theorem on order 60 lets G act on the cosets of a subgroup of index 5 and Proof B lets A_6 act on the cosets of a subgroup of index 6; in both the kernel is the core of the subgroup. Part 1 of the proof on order 168, Proof B of the Sylow numbers and the solutions of Exercises 12 and 17 use the same action.
  - id: grp.actions.n-factorial
    reason: A simple group of order 60 has no subgroup of index 2, 3 or 4, and one of order 168 none of index below 7, because the order does not divide k! for those k.
  - id: grp.permutations.sign
    reason: A homomorphism into S_n from a group with no subgroup of index 2 lands in A_n, because its composite with the sign has kernel of index 1 or 2; Proofs A and B of the theorem on order 60 use this.
  - id: grp.cosets.index-two-normal
    reason: A non-abelian simple group has no subgroup of index 2, because such a subgroup would be normal.
  - id: grp.permutations.an-simple
    reason: Proof B of the theorem on order 60 uses that A_6 is simple, so that its action on the six cosets of a subgroup of order 60 is faithful; the solution of Exercise 16 uses it too.
  - id: grp.permutations.order-from-cycle-type
    reason: The theorem on order 168 uses that no permutation of eight points has order 21; the solution of Exercise 6 reads orders in A_5 from cycle types.
  - id: grp.homs.characteristic-subgroup
    reason: The proof of the theorem on several Sylow 5-subgroups and the solution of Exercise 18 use that a characteristic subgroup of a normal subgroup is normal.
  - id: grp.homs.correspondence
    reason: Step 3 of the proof of the theorem on several Sylow 5-subgroups pulls back a normal subgroup of order 5 of G/N to a normal subgroup of G of order 5|N|; Exercise 12 compares subgroups containing K.
  - id: grp.pgroups.order-p-squared
    reason: Proof A of the theorem on order 60 uses that a Sylow 2-subgroup, of order 4, is abelian, so that it normalises each of its subgroups.
  - id: grp.cosets.product-formula
    reason: Part 3 of the proof on order 168 and the solutions of Exercises 12, 13 and 18 compute the orders of products of two subgroups.
  - id: grp.cosets.product-is-subgroup
    reason: The solution of Exercise 18 uses that PL is a subgroup when P normalises L.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The solution of Exercise 2 uses that a cyclic group of order 30 has exactly one subgroup of order 5.
  - id: grp.actions.orbit-stabiliser
    reason: The solution of Exercise 16 reads the orbit sizes of a subgroup of A_6 of order 60 as indices of point stabilisers.
  - id: grp.actions.transitive-is-coset-action
    reason: The solution of Exercise 16 identifies two transitive actions on six points whose point stabilisers correspond, which is the argument of that statement.
  - id: grp.foundations.commuting-coprime-orders
    reason: The theorem on order 168 multiplies commuting elements of orders 7 and 3 to get one of order 21.
  - id: grp.actions.cauchy
    reason: The proofs take elements, and subgroups, of prime order from Cauchy's theorem, for example of orders 3 and 7 in a group of order 21.
  - id: grp.homs.aut-of-cyclic
    reason: The solution of Exercise 5 uses that the automorphism group of a cyclic group of order 5 has order 4.
  - id: grp.linear.order-of-gl
    reason: The example of GL_3(F_2) counts its 168 elements by choosing the columns one at a time.
  - id: grp.linear.psl-simple
    reason: The example of GL_3(F_2), and the solutions of Exercises 13 and 14, use that GL_3(F_2) = PSL_3(F_2) is simple.
  - id: grp.permutations.normal-subgroups-of-sn
    reason: The solutions of Exercises 7 and 12 use that the only normal subgroups of S_6 are the identity, A_6 and S_6.
  - id: grp.permutations.classes-of-a5
    reason: The solution of Exercise 3 uses that the fifteen elements of order 2 of A_5 are conjugate in A_5.
  - id: grp.permutations.count-by-cycle-type
    reason: The solution of Exercise 11 counts the 144 five-cycles of A_6.
  - id: grp.permutations.a4-no-subgroup-of-order-6
    reason: The comparison of the two proofs of the theorem on order 60 uses that A_4 has no subgroup of index 2, to show that the general principle behind Proof A needs simplicity.
  - id: grp.permutations.small-index-in-an
    reason: The solution of Exercise 16(b) uses that A_6 has no proper subgroup of index 2 or 3.
  - id: grp.homs.simple-group
    reason: The definition of a simple group; every theorem of the lesson is about simple groups or proves simplicity.
techniques: [tech.identify-by-a-faithful-action-and-order, tech.act-on-cosets, tech.act-by-conjugation-on-subgroups, tech.normalise-a-sylow-intersection, tech.count-elements-until-no-room, tech.follow-a-sylow-into-subgroup-or-quotient, tech.pass-through-a-characteristic-subgroup, tech.lift-from-a-quotient, tech.compare-the-order-with-n-factorial, tech.narrow-the-sylow-count, tech.list-the-possible-kernels, tech.count-elements-by-order, tech.count-two-ways, tech.orbit-sizes-divide-the-order, tech.interpret-the-fixed-points, tech.act-on-normal-subgroup-by-automorphisms, tech.distinguish-by-an-invariant, tech.conjugate-by-relabelling, tech.realise-inside-a-concrete-group, tech.show-normal-by-uniqueness]
connections:
  - from: grp.sylow.order-60-several-sylow-5
    rel: generalises
    to: grp.permutations.a5-simple
    reason: A_5 has order 60 and six Sylow 5-subgroups, so the theorem gives its simplicity; the proof counts subgroups and uses no conjugacy classes of A_5.
  - from: grp.sylow.simple-of-order-60
    rel: uses
    to: grp.permutations.an-simple
    reason: Proof B needs that A_6 is simple, so that A_6 acts faithfully on the six cosets of the image of G; Proof A needs nothing about A_6.
  - from: grp.sylow.simple-of-order-60
    rel: specialises
    to: grp.sylow.simple-embeds-in-alternating
    reason: Proof A is the case n = 5 of the embedding into A_n of a simple group that has a proper subgroup of index n and no subgroup of index 2 (every non-abelian simple group qualifies), in the case where the orders are equal, so that the embedding is onto.
  - from: grp.sylow.order-60-sylow-numbers
    rel: uses
    to: grp.sylow.order-12
    reason: Proof A rules out n_2 = 15 by finding a subgroup of order 12 with two Sylow 2-subgroups, which the theorem on order 12 forces to have a normal subgroup of order 3.
  - from: grp.linear.psl2-f5-is-a5
    rel: uses
    to: grp.sylow.simple-of-order-60
    reason: One planned proof that PSL_2(F_5) is A_5 shows that it is simple of order 60 and applies the theorem.
  - from: grp.sylow.eg-gl3-f2
    rel: illuminates
    to: grp.sylow.simple-168-first-facts
    reason: Every conclusion of the theorem is computed in GL_3(F_2), together with the values n_3 = 28 and n_2 = 21 that the theorem leaves open.
  - from: grp.classification.simple-up-to-200
    rel: uses
    to: grp.sylow.simple-168-first-facts
    reason: Identifying a simple group of order 168 starts from its eight Sylow 7-subgroups, their non-abelian normalisers of order 21 and the absence of subgroups of small index.
  - from: grp.sylow.simple-168-first-facts
    rel: uses
    to: grp.zoo.c7-c3
    reason: The normaliser of a Sylow 7-subgroup has order 21 and is not abelian, so it is the non-abelian group of order 21.
  - from: grp.sylow.false-six-sylow-5-in-order-120
    rel: same-idea-as
    to: grp.linear.false-sl2-f5-is-s5
    reason: Both are refuted by the single element of order 2 of SL_2(F_5), which S_5 does not share.
  - from: grp.sylow.false-six-sylow-5-in-order-120
    rel: contrasts-with
    to: grp.sylow.simple-of-order-60
    reason: In order 60 six Sylow 5-subgroups force simplicity and so a faithful action on them; in order 120 the kernel of that action can have order 2.
checks:
  scripts: [checks/order_60_and_168.py]
  attack: {date: 2026-12-05, objections: 17, open: 0, note: "two rounds: round 1 read the whole lesson (13 objections); round 2 the eight changed units including the error and gap units, the front matter, introduction, Techniques, Connections and the Check record (4 objections); all 17 answered; the small edits after round 2 have not been re-examined"}
---

# A simple group of order $60$ is $A_5$; a first look at order $168$

Throughout, $G$ is a finite group and $p$ a prime. We write $\mathrm{Syl}_p(G)$ for the set of Sylow $p$-subgroups of $G$ and $n_p = n_p(G)$ for their number. From the Sylow theorems ([[grp.sylow.sylow-theorems]]) we use: if $|G| = p^a m$ with $p \nmid m$, the Sylow $p$-subgroups are the subgroups of order $p^a$; they are conjugate; $n_p = [G : N_G(P)]$ for each $P \in \mathrm{Syl}_p(G)$, $n_p$ divides $m$ and $n_p \equiv 1 \pmod p$; and $P$ is normal exactly when $n_p = 1$. A group is *simple* if it is not $\lbrace e \rbrace$ and its only normal subgroups are $\lbrace e \rbrace$ and itself ([[grp.homs.simple-group]]). Neither $60$ nor $168$ is a power of a prime, so if $|G|$ is one of them and $p$ divides $|G|$, a Sylow $p$-subgroup of $G$ is neither $\lbrace e \rbrace$ nor $G$; in a simple group of order $60$ or $168$ it is therefore not normal, and $n_p \ne 1$ for every prime $p$ dividing $|G|$. (Such a group is also not abelian, since an abelian simple group has prime order.)

Two moves recur, and each proof below spells them out where it uses them.

- *Faithful actions.* If a simple group $G$ acts on a set of $k > 1$ points and some element moves some point, the kernel of the action is a normal subgroup other than $G$, so it is $\lbrace e \rbrace$ and $G$ is isomorphic to a group of permutations of the $k$ points. Acting on the cosets of a proper subgroup, or by conjugation on $k > 1$ Sylow subgroups, always moves some point.
- *Even images.* If a group $H$ has no subgroup of index $2$, then every homomorphism $\varphi : H \to S_k$ has image in $A_k$: the composite of $\varphi$ with the sign is a homomorphism onto a subgroup of $\lbrace 1, -1 \rbrace$, and its kernel has index $1$ or $2$ in $H$, so index $1$ ([[grp.permutations.sign]]). A non-abelian simple group has no subgroup of index $2$, since such a subgroup would be normal ([[grp.cosets.index-two-normal]]). Together these are the statement [[grp.sylow.simple-embeds-in-alternating]] of the lesson on orders below $60$.

## Two cases first

<!-- unit: kind=pair id=grp.sylow.pair-sylow-2-and-sylow-5-in-a5 check=attacked,script -->
**$A_5$ permuting two families of its Sylow subgroups.**

*Case 1: the five Sylow $2$-subgroups.* For each point $i \in \lbrace 1, \dots, 5 \rbrace$ let $V_i$ consist of $e$ and the three products of two disjoint transpositions that fix $i$; for example $V_5 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$. These are the five Sylow $2$-subgroups of $A_5$ ([[grp.sylow.eg-a5]]). For $g \in A_5$, conjugating $(a\,b)(c\,d)$ by $g$ gives $(g(a)\,g(b))(g(c)\,g(d))$, which fixes $g(i)$ when $(a\,b)(c\,d)$ fixes $i$. So

$$g V_i g^{-1} = V_{g(i)} \qquad (g \in A_5,\ 1 \le i \le 5).$$

If $V_i$ is labelled by the point $i$, the conjugation action of $A_5$ on its Sylow $2$-subgroups *is* its action on the five points. The stabiliser of $V_5$ is its normaliser, the group of even permutations of $1, 2, 3, 4$, of order $12$ and index $5$.

*Case 2: the six Sylow $5$-subgroups.* A subgroup $P$ of order $5$ is generated by a $5$-cycle $\sigma$, and $\sigma, \sigma^2, \sigma^3, \sigma^4$ send the point $1$ to four different points, so exactly one element of $P$ sends $1$ to $2$. Write it $(1\,2\,a\,b\,c)$ and call $P$ by the word $abc$, an arrangement of $3, 4, 5$. Number the six subgroups

$$1 : 345, \quad 2 : 354, \quad 3 : 435, \quad 4 : 453, \quad 5 : 534, \quad 6 : 543 .$$

Conjugation by $g$ sends $P$ to $gPg^{-1}$, and $gPg^{-1}$ is found by applying $g$ to the entries of a $5$-cycle in $P$. For instance $s = (1\,2)(3\,4)$ sends $(1\,2\,3\,4\,5)$, in subgroup $1$, to $(2\,1\,4\,3\,5)$, whose inverse is $(1\,2\,5\,3\,4)$; so $s$ sends subgroup $1$ to subgroup $5$. Doing this for every subgroup gives, as permutations of the six numbers,

$$(1\,2\,3\,4\,5) \mapsto (2\,4\,6\,5\,3), \qquad (1\,2\,3) \mapsto (1\,3\,4)(2\,5\,6), \qquad (1\,2)(3\,4) \mapsto (1\,5)(3\,6).$$

The $60$ resulting permutations of six points are all different and all even. Every element of order $5$ fixes exactly one of the six subgroups and moves the other five in a $5$-cycle; every element of order $3$ acts as a product of two $3$-cycles; every element of order $2$ fixes two of the subgroups and swaps the other four in two pairs. So the image is a subgroup of $A_6$ of order $60$ and index $6$ that moves every point and contains no $3$-cycle.

**Prompt.** What makes each of the two actions faithful, and why do both land among the even permutations? In Case 1 the image is the familiar $A_5$. Is the image in Case 2 the group of even permutations of five of the six points? If not, how could one still recognise it as a copy of $A_5$, using only its order and the group $A_6$ around it?

<details>
<summary>What the two cases share, and where they part</summary>

Both actions come from conjugation on a set of Sylow subgroups. The kernel of each is a normal subgroup of $A_5$, and it is not all of $A_5$ because the Sylow subgroups are conjugate and there is more than one; since $A_5$ is simple, the kernel is $\lbrace e \rbrace$. Both images are even because $A_5$ has no subgroup of index $2$.

They part in what the image looks like. In Case 1 it is $A_5$ itself, acting on five points. In Case 2 it fixes no point, so it is not the group of even permutations of five of the six points, although it is isomorphic to $A_5$. Each case is one of the two proofs below that a simple group $G$ of order $60$ is $A_5$. Proof A finds a subgroup of index $5$ (here the normaliser of $V_5$) and lets $G$ act on its five cosets; the image is a subgroup of $A_5$ of order $60$, so it is all of $A_5$. Proof B uses the six Sylow $5$-subgroups, which gives a subgroup $K$ of $A_6$ of index $6$ like the one in Case 2; then $A_6$ acts on the six cosets of $K$, and in that action $K$ becomes exactly the stabiliser of a point, the even permutations of the other five. Exercise 16 shows that $A_6$ has two classes of subgroups isomorphic to $A_5$, one made of point stabilisers and one containing the image of Case 2.

</details>

## Statements

<!-- unit: kind=theorem id=grp.sylow.order-60-several-sylow-5 check=attacked -->
**Theorem (order $60$ with several Sylow $5$-subgroups).** Let $|G| = 60$. If $G$ has more than one Sylow $5$-subgroup, then $n_5 = 6$ and $G$ is simple.

Equivalently: a group of order $60$ that is not simple has exactly one subgroup of order $5$, which is normal. With the next two theorems, a group of order $60$ is simple exactly when $n_5 = 6$, and then it is isomorphic to $A_5$. Since $A_5$ has six Sylow $5$-subgroups ([[grp.sylow.eg-a5]]), the theorem proves again that $A_5$ is simple ([[grp.permutations.a5-simple]]); the proof is written out below as a proof of that statement.

<!-- unit: kind=theorem id=grp.sylow.simple-of-order-60 check=attacked -->
**Theorem (the simple group of order $60$).** Every simple group of order $60$ is isomorphic to $A_5$.

<!-- unit: kind=theorem id=grp.sylow.order-60-sylow-numbers check=attacked -->
**Theorem (Sylow numbers of a simple group of order $60$).** Let $G$ be a simple group of order $60 = 2^2 \cdot 3 \cdot 5$. Then

1. $G$ has no subgroup of index $2$, $3$ or $4$;
2. $n_5 = 6$, $n_3 = 10$ and $n_2 = 5$;
3. the normaliser of a Sylow $5$-, $3$- or $2$-subgroup has order $10$, $6$ or $12$ respectively.

Simplicity is needed for each value in part 2: $C_{60}$ has $n_5 = n_3 = n_2 = 1$, and $D_{30}$ has $n_2 = 15$ (Exercise 4).

<!-- unit: kind=theorem id=grp.sylow.simple-168-first-facts check=attacked -->
**Theorem (first facts about a simple group of order $168$).** Let $G$ be a simple group of order $168 = 2^3 \cdot 3 \cdot 7$, and let $P$ be a Sylow $7$-subgroup of $G$. Then:

1. $G$ has no subgroup of index $k$ with $1 < k < 7$;
2. $n_7 = 8$, $|N_G(P)| = 21$, and $G$ has exactly $48$ elements of order $7$;
3. $N_G(P)$ is not abelian, so it is the non-abelian group of order $21$ ([[grp.zoo.c7-c3]]); moreover $C_G(P) = P$, and $G$ has no element of order $14$ or $21$;
4. $n_3 \in \lbrace 7, 28 \rbrace$ and $n_2 \in \lbrace 7, 21 \rbrace$.

Part 4 is all the arithmetic gives. Exercise 15 shows that $n_3 = 28$ by counting pairs. This lesson does not decide $n_2$ for an arbitrary simple group of order $168$; in $GL_3(\mathbb{F}_2)$, which is simple of order $168$ ([[grp.sylow.eg-gl3-f2]]), $n_2 = 21$. That a simple group of order $168$ exists, and that there is only one up to isomorphism, belong to the clusters on linear groups and on classification ([[grp.linear.psl-simple]], [[grp.classification.simple-up-to-200]]).

## Proofs

<!-- unit: kind=proof id=grp.sylow.order-60-several-sylow-5.proof-orders-of-a-normal-subgroup of=grp.sylow.order-60-several-sylow-5 check=attacked -->
**Proof of the theorem on several Sylow $5$-subgroups: the possible orders of a normal subgroup.**

*Idea.* A proper normal subgroup whose order is divisible by $5$ contains all the Sylow $5$-subgroups, hence $24$ elements of order $5$, so it has order $30$, which has only one subgroup of order $5$. A proper normal subgroup of order prime to $5$ either has order $12$, and then contains a normal subgroup of order $3$ or $4$ that is characteristic in it and so normal in $G$, or has order $2$, $3$, $4$ or $6$, and then the quotient has a normal subgroup of order $5$ whose preimage is a proper normal subgroup of the first kind.

Since $60 = 5 \cdot 12$, $n_5$ divides $12$ and is $1$ modulo $5$; of the divisors $1, 2, 3, 4, 6, 12$ only $1$ and $6$ qualify. By hypothesis $n_5 \ne 1$, so $n_5 = 6$. Two different subgroups of order $5$ meet in $\lbrace e \rbrace$, so the six Sylow $5$-subgroups hold $6 \cdot 4 = 24$ elements of order $5$ ([[grp.sylow.elements-of-order-p]]).

Suppose, for a contradiction, that $N$ is a normal subgroup of $G$ with $N \ne \lbrace e \rbrace$ and $N \ne G$.

*Step 1: $5$ does not divide $|N|$.* Suppose it does. By Cauchy's theorem ([[grp.actions.cauchy]]) $N$ has a subgroup $Q$ of order $5$, which is a Sylow $5$-subgroup of $G$. Every Sylow $5$-subgroup of $G$ is $gQg^{-1}$ for some $g \in G$ ([[grp.sylow.conjugacy]]), and $gQg^{-1} \le gNg^{-1} = N$. So $N$ contains all six Sylow $5$-subgroups, hence the $24$ elements of order $5$ and $e$, and $|N| \ge 25$. Now $|N|$ is a multiple of $5$ dividing $60$, at least $25$ and less than $60$; the only such number is $30$. But a group of order $30$ has exactly one subgroup of order $5$ ([[grp.sylow.order-30]]), and $N$ has six. This contradiction proves Step 1.

*Step 2: no normal subgroup of order $12$.* By Lagrange's theorem and Step 1, $|N| \in \lbrace 2, 3, 4, 6, 12 \rbrace$. Suppose $|N| = 12$. By part 1 of [[grp.sylow.order-12]], $N$ has a normal Sylow $2$-subgroup or a normal Sylow $3$-subgroup; call it $M$, so $|M| = 4$ or $3$. Being normal in $N$, $M$ is the only subgroup of $N$ of its order ([[grp.sylow.normal-iff-unique]]). An automorphism of $N$ carries $M$ to a subgroup of $N$ of the same order, so to $M$: $M$ is characteristic in $N$. Since $N$ is normal in $G$, $M$ is normal in $G$ ([[grp.homs.characteristic-subgroup]]), and $M \ne \lbrace e \rbrace, G$. So if $G$ has a normal subgroup of order $12$, it also has one of order $3$ or $4$. It remains to rule out $|N| \in \lbrace 2, 3, 4, 6 \rbrace$.

*Step 3: no normal subgroup of order $2$, $3$, $4$ or $6$.* Suppose $|N| \in \lbrace 2, 3, 4, 6 \rbrace$. The quotient $\bar G = G/N$ has order $30$, $20$, $15$ or $10$. In each case $\bar G$ has exactly one subgroup $\bar L$ of order $5$, which is therefore normal in $\bar G$: for order $30$ by [[grp.sylow.order-30]]; for order $15$ by part 1 of [[grp.sylow.order-pq-structure]]; for orders $20$ and $10$ because $n_5(\bar G)$ divides $4$, respectively $2$, and is $1$ modulo $5$, so it is $1$. Let $L$ be the set of $g \in G$ whose coset $gN$ lies in $\bar L$. By the correspondence theorem ([[grp.homs.correspondence]]) $L$ is a subgroup of $G$ containing $N$, normal because $\bar L$ is normal in $\bar G$, and $|L| = 5\,|N| \in \lbrace 10, 15, 20, 30 \rbrace$. So $L$ is a normal subgroup of $G$, neither $\lbrace e \rbrace$ nor $G$, whose order is divisible by $5$, which Step 1 has ruled out.

So no such $N$ exists, and $G$ is simple. $\blacksquare$

*Uses.* [[grp.sylow.counting]], [[grp.sylow.elements-of-order-p]], [[grp.actions.cauchy]], [[grp.sylow.conjugacy]], [[grp.cosets.lagrange]], [[grp.sylow.order-30]], [[grp.sylow.order-12]], [[grp.sylow.normal-iff-unique]], [[grp.homs.characteristic-subgroup]], [[grp.sylow.order-pq-structure]], [[grp.homs.correspondence]].
*Packaging.* Contradiction, with a case split on whether $5$ divides $|N|$; Steps 2 and 3 reduce the second case to the first, Step 2 by passing to a smaller normal subgroup and Step 3 by lifting from a quotient.

The step that most needs the number $60$ is Step 1: the $25$ elements forced into $N$ leave only one possible order, and it is an order with a forced normal Sylow $5$-subgroup. The false statement on several Sylow $5$-subgroups below shows the theorem failing in order $55$, and there Step 3 is the step that breaks.

<!-- unit: kind=proof id=grp.permutations.a5-simple.proof-six-sylow-5-subgroups of=grp.permutations.a5-simple check=attacked -->
**Proof that $A_5$ is simple, from its six Sylow $5$-subgroups.**

*Idea.* $A_5$ has order $60$ and more than one subgroup of order $5$; the theorem on several Sylow $5$-subgroups does the rest.

$|A_5| = 60$, and $\langle (1\,2\,3\,4\,5) \rangle$ and $\langle (1\,2\,3\,5\,4) \rangle$ are two different subgroups of order $5$ of $A_5$, since the first does not contain $(1\,2\,3\,5\,4)$: its elements other than $e$ send $1$ to $2, 3, 4, 5$ by the powers $1, 2, 3, 4$, and the only one sending $1$ to $2$ is $(1\,2\,3\,4\,5)$ itself. So $n_5(A_5) > 1$, and [[grp.sylow.order-60-several-sylow-5]] shows that $A_5$ is simple. (In fact $n_5(A_5) = 6$, [[grp.sylow.eg-a5]].) $\blacksquare$

*Uses.* [[grp.sylow.order-60-several-sylow-5]]. That theorem's proof uses the theorems on orders $12$, $15$ and $30$ and the Sylow theorems, none of which rests on the simplicity of $A_5$, so the argument is not circular.
*Packaging.* Direct.

The usual proof in the cluster on permutation groups lists the conjugacy classes of $A_5$, of sizes $1, 15, 20, 12, 12$ ([[grp.permutations.classes-of-a5]]), and observes that a normal subgroup is a union of classes containing the class of $e$ whose size divides $60$, which leaves only $1$ and $60$. That proof uses the cycle structure of $A_5$ at every step; the proof here uses only the order $60$ and one fact about $A_5$, that it has two subgroups of order $5$, and so applies to every group of order $60$ at once.

<!-- unit: kind=proof id=grp.sylow.simple-of-order-60.proof-index-five-subgroup of=grp.sylow.simple-of-order-60 check=attacked -->
**Proof A of the theorem on the simple group of order $60$: a subgroup of index $5$.**

*Idea.* Find a subgroup of index $5$: the normaliser of a Sylow $2$-subgroup if there are five of them, and otherwise the normaliser of the intersection of two Sylow $2$-subgroups that overlap. Acting on its five cosets embeds $G$ in $A_5$, and the orders are equal.

Let $G$ be simple of order $60$.

*Step 0: no subgroup of index $2$, $3$ or $4$.* Let $H \le G$ have index $k \in \lbrace 2, 3, 4 \rbrace$. The action of $G$ on the $k$ left cosets of $H$ by left multiplication is a homomorphism $G \to S_k$ whose kernel is the core of $H$, a normal subgroup of $G$ contained in $H$ ([[grp.actions.coset-action]]). It is not $G$, since $H \ne G$, so it is $\lbrace e \rbrace$, and $G$ is isomorphic to a subgroup of $S_k$. Then $60$ divides $k! \le 24$, which is false ([[grp.actions.n-factorial]]).

*Step 1: the Sylow numbers allowed.* $n_5 \in \lbrace 1, 6 \rbrace$, $n_3 \in \lbrace 1, 4, 10 \rbrace$ (divisors of $20$ that are $1$ modulo $3$) and $n_2 \in \lbrace 1, 3, 5, 15 \rbrace$ (odd divisors of $15$). Since $G$ is simple, none of them is $1$. Since $n_p = [G : N_G(S)]$ for $S \in \mathrm{Syl}_p(G)$, Step 0 rules out $n_3 = 4$ and $n_2 = 3$. So $n_5 = 6$, $n_3 = 10$ and $n_2 \in \lbrace 5, 15 \rbrace$.

*Step 2: a subgroup $H$ of index $5$.* If $n_2 = 5$, take $H = N_G(S)$ for a Sylow $2$-subgroup $S$; its index is $n_2 = 5$.

If $n_2 = 15$: the six Sylow $5$-subgroups hold $24$ elements of order $5$ ([[grp.sylow.elements-of-order-p]]). If every two of the fifteen Sylow $2$-subgroups met only in $e$, their elements other than $e$ would be $15 \cdot 3 = 45$ different elements of order $2$ or $4$, and with the $24$ of order $5$ and $e$ that makes $70 > 60$. So there are Sylow $2$-subgroups $S \ne S'$ with $D = S \cap S' \ne \lbrace e \rbrace$, and $|D| = 2$, since $D$ is a proper subgroup of $S$, of order $4$. A group of order $4$ is abelian ([[grp.pgroups.order-p-squared]]), so $S$ normalises each of its subgroups, in particular $D$; so does $S'$. Let $M = N_G(D)$. Then $S \le M$, so $4$ divides $|M|$; and $S' \le M$ with $S' \ne S$, so $M \ne S$ and $|M| > 4$. The multiples of $4$ that divide $60$ and exceed $4$ are $12$, $20$ and $60$. If $|M| = 60$, $D$ is normal in $G$, which is impossible since $|D| = 2$. If $|M| = 20$, $M$ has index $3$, which Step 0 rules out. So $|M| = 12$; take $H = M$.

*Step 3: the embedding.* Let $G$ act on the five left cosets of $H$ by left multiplication, and number the cosets $1, \dots, 5$. This is a homomorphism $\varphi : G \to S_5$ whose kernel is the core of $H$, a normal subgroup of $G$ inside $H \ne G$; so the kernel is $\lbrace e \rbrace$, and $\varphi$ is injective. $G$ has no subgroup of index $2$ (Step 0), so the composite of $\varphi$ with the sign is trivial and $\varphi(G) \le A_5$ ([[grp.permutations.sign]]). Now $|\varphi(G)| = 60 = |A_5|$, so $\varphi(G) = A_5$, and $\varphi$ is an isomorphism from $G$ onto $A_5$. $\blacksquare$

*Uses.* [[grp.actions.coset-action]], [[grp.actions.n-factorial]], [[grp.sylow.counting]], [[grp.sylow.elements-of-order-p]], [[grp.pgroups.order-p-squared]], [[grp.permutations.sign]], [[grp.cosets.lagrange]].
*Packaging.* Direct, with a case split on $n_2$ in Step 2.

The theorem on the Sylow numbers shows that the case $n_2 = 15$ never happens, but its first proof uses Steps 0 to 2 of this one, and its second proof uses the theorem being proved here, so this proof keeps both cases.

<!-- unit: kind=proof id=grp.sylow.simple-of-order-60.proof-six-sylow-5-subgroups of=grp.sylow.simple-of-order-60 check=attacked -->
**Proof B of the theorem on the simple group of order $60$: six Sylow $5$-subgroups and the group $A_6$.**

*Idea.* Acting on its six Sylow $5$-subgroups, $G$ becomes a subgroup $K$ of $A_6$ of index $6$. Then $A_6$ acts on the six cosets of $K$; since $A_6$ is simple, this is an isomorphism of $A_6$ onto $A_6$, and it carries $K$ onto the stabiliser of a point, the even permutations of the other five points.

Let $G$ be simple of order $60$. As in Step 1 of Proof A, $n_5 \in \lbrace 1, 6 \rbrace$ and $n_5 \ne 1$, so $n_5 = 6$; nothing about the other primes is used.

*Step 1: $G$ is a subgroup of $A_6$ of index $6$.* Conjugation permutes the six Sylow $5$-subgroups; numbering them $1, \dots, 6$ gives a homomorphism $\varphi : G \to S_6$ ([[grp.sylow.sylow-count-factorial]]). The Sylow $5$-subgroups are conjugate, so some element of $G$ moves subgroup $1$ to subgroup $2$, and the kernel of $\varphi$ is not $G$. The kernel is normal and $G$ is simple, so it is $\lbrace e \rbrace$ and $\varphi$ is injective. $G$ is a non-abelian simple group, so it has no subgroup of index $2$ ([[grp.cosets.index-two-normal]]); hence the composite of $\varphi$ with the sign is trivial and $\varphi(G) \le A_6$ ([[grp.permutations.sign]]). Put $K = \varphi(G)$. Then $K \cong G$, $|K| = 60$ and $[A_6 : K] = 360/60 = 6$.

*Step 2: $A_6$ acting on the cosets of $K$.* Let $A_6$ act by left multiplication on the six left cosets of $K$, numbered $1, \dots, 6$ so that $K$ itself is number $6$. This gives a homomorphism $\psi : A_6 \to S_6$ whose kernel is the core of $K$, a normal subgroup of $A_6$ contained in $K$ ([[grp.actions.coset-action]]). The kernel is not $A_6$, since $K \ne A_6$. The group $A_6$ is simple ([[grp.permutations.an-simple]]), so the kernel is $\lbrace e \rbrace$ and $\psi$ is injective. $A_6$ is simple and not abelian, so it has no subgroup of index $2$, and as before $\psi(A_6) \le A_6$. Both have order $360$, so $\psi(A_6) = A_6$.

*Step 3: $K$ becomes a point stabiliser.* For $x \in A_6$, $xK = K$ exactly when $x \in K$. So the elements of $A_6$ whose image under $\psi$ fixes the point $6$ are exactly the elements of $K$, and $\psi(K)$ is the set of elements of $\psi(A_6) = A_6$ that fix $6$. That set is the group of even permutations of $1, \dots, 5$, which is $A_5$. Since $\psi$ is injective, $K \cong \psi(K) = A_5$, and so $G \cong K \cong A_5$. $\blacksquare$

*Uses.* [[grp.sylow.counting]], [[grp.sylow.conjugacy]], [[grp.sylow.sylow-count-factorial]], [[grp.cosets.index-two-normal]], [[grp.permutations.sign]], [[grp.actions.coset-action]], [[grp.permutations.an-simple]].
*Packaging.* Direct: two faithful actions and two comparisons of orders.

The proof that $A_n$ is simple for $n \ge 5$ in the cluster on permutation groups works with $3$-cycles and does not use this lesson, so Proof B is not circular even though $A_5$ is the case $n = 5$ of that theorem.

**Comparing the two proofs.** Proof A works with the prime $2$: it needs the Sylow numbers, a count of elements and, when $n_2 = 15$, the normaliser of an intersection of two Sylow $2$-subgroups, but after that only the factorial bound and the sign. Proof B works with the prime $5$ alone and needs only $n_5 = 6$; it pays with a much deeper fact, the simplicity of $A_6$. Proof A is an instance of a general principle, which uses these hypotheses: if a simple group $G$ has a proper subgroup of index $n$ and has no subgroup of index $2$ (every non-abelian simple group qualifies, since a subgroup of index $2$ is normal), then $G$ is isomorphic to a subgroup of $A_n$; if moreover $|G| = n!/2$, then $G \cong A_n$. The coset action gives the embedding in $S_n$ because the subgroup is proper and $G$ is simple, and the image is even because there is no subgroup of index $2$. Neither hypothesis can be dropped. Without the condition on index $2$: $C_2$ is simple and its subgroup $\lbrace e \rbrace$ has index $2$, but $A_2$ is trivial. Without simplicity: $A_4$ has no subgroup of index $2$, since it has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]), and its normal subgroup $V_4$ has index $3$, but $A_4$, of order $12$, does not embed in $A_3$, of order $3$. What the argument uses of simplicity is only that the subgroup contains no normal subgroup of $G$ other than $\lbrace e \rbrace$, so that the kernel of the coset action, the core of the subgroup, is trivial. Proof B shows something Proof A hides: *every* subgroup of $A_6$ of index $6$ is isomorphic to $A_5$ and becomes a point stabiliser after an automorphism of $A_6$, even when it moves every point, like the image in Case 2 of the opening pair (Exercise 16). Step 1 alone shows that a simple group of order $360$ with six Sylow $5$-subgroups would be isomorphic to $A_6$, which has $36$; so no simple group of order $360$ has six (Exercise 11). The two-step argument fails in order $120$ when the first action is not faithful ([[grp.sylow.false-six-sylow-5-in-order-120]]).

<!-- unit: kind=proof id=grp.sylow.order-60-sylow-numbers.proof-narrow-and-normalise of=grp.sylow.order-60-sylow-numbers check=attacked -->
**Proof A of the theorem on the Sylow numbers: narrow the counts, then normalise an intersection.**

*Idea.* The arithmetic and the bound on the index leave only $n_2 \in \lbrace 5, 15 \rbrace$. If $n_2 = 15$, a subgroup of order $12$ appears that has two Sylow $2$-subgroups; the theorem on order $12$ then gives it a normal subgroup of order $3$, so it lies in a normaliser of order $6$.

Part 1 is Step 0 of Proof A of [[grp.sylow.simple-of-order-60]], and Step 1 of that proof gives $n_5 = 6$, $n_3 = 10$ and $n_2 \in \lbrace 5, 15 \rbrace$. Suppose $n_2 = 15$. Step 2 of the same proof gives two different Sylow $2$-subgroups $S, S'$ and a subgroup $M = N_G(S \cap S')$ of order $12$ containing both. They have order $4$, so they are Sylow $2$-subgroups of $M$, and $n_2(M) \ge 2$. By part 1 of [[grp.sylow.order-12]], $n_3(M) = 1$: $M$ has a normal subgroup $T$ of order $3$. So $M \le N_G(T)$. But $T$ is a Sylow $3$-subgroup of $G$ and $n_3 = 10$, so $|N_G(T)| = 60/10 = 6 < 12$. This contradiction shows $n_2 = 5$.

Part 3 follows from $n_p = [G : N_G(S)]$: the normalisers have orders $60/6 = 10$, $60/10 = 6$ and $60/5 = 12$. $\blacksquare$

*Uses.* [[grp.sylow.simple-of-order-60.proof-index-five-subgroup]] (Steps 0 to 2 only, which do not use the theorem it proves), [[grp.sylow.order-12]], [[grp.sylow.counting]].
*Packaging.* Contradiction for $n_2 = 15$; the rest direct.

<!-- unit: kind=proof id=grp.sylow.order-60-sylow-numbers.proof-read-off-a5 of=grp.sylow.order-60-sylow-numbers check=attacked -->
**Proof B of the theorem on the Sylow numbers: read them off $A_5$.**

*Idea.* An isomorphism carries Sylow subgroups to Sylow subgroups and normalisers to normalisers, and $G \cong A_5$.

By [[grp.sylow.simple-of-order-60]] (either proof), there is an isomorphism $\theta : G \to A_5$. It carries subgroups of order $p^a$ to subgroups of order $p^a$, and $\theta(N_G(S)) = N_{A_5}(\theta(S))$, so $n_p(G) = n_p(A_5)$ and the normalisers have the same orders. In $A_5$, $n_5 = 6$, $n_3 = 10$, $n_2 = 5$, with normalisers of orders $10$, $6$ and $12$ ([[grp.sylow.eg-a5]]). For part 1, a subgroup of index $k \in \lbrace 2, 3, 4 \rbrace$ would give, by the coset action, an injective homomorphism into $S_k$, as in Step 0 of Proof A of [[grp.sylow.simple-of-order-60]]. $\blacksquare$

*Uses.* [[grp.sylow.simple-of-order-60]], [[grp.sylow.eg-a5]], [[grp.actions.coset-action]].
*Packaging.* Direct, through an isomorphism.

**Comparing the two proofs.** Proof B is shorter only because the work was done twice before: in identifying $G$ with $A_5$, and in computing the Sylow subgroups of $A_5$ from its cycle types. With Proof B of the theorem on order $60$ behind it, it never needs to rule out $n_2 = 15$ directly. Proof A shows how the value $n_2 = 15$ dies inside $G$ without naming $G$: two Sylow $2$-subgroups that overlap have a large common normaliser, and a subgroup of order $12$ with two Sylow $2$-subgroups must have a normal subgroup of order $3$, which no subgroup of order $12$ of $G$ can afford. Proof A carries over to other orders; Proof B needs the group to be known first.

<!-- unit: kind=proof id=grp.sylow.simple-168-first-facts.proof-factorials-and-eight-points of=grp.sylow.simple-168-first-facts check=attacked -->
**Proof of the first facts about a simple group of order $168$.**

*Idea.* The factorial bound forbids small indices; the arithmetic then gives $n_7 = 8$; the action on the eight Sylow $7$-subgroups puts $G$ inside $S_8$, where no element has order $21$, and that keeps the normaliser of order $21$ from being abelian.

*Part 1.* Let $H \le G$ have index $k$ with $1 < k < 7$. The action on the cosets of $H$ is a homomorphism $G \to S_k$ whose kernel is a normal subgroup inside $H \ne G$ ([[grp.actions.coset-action]]), so it is $\lbrace e \rbrace$ and $168$ divides $k!$. But $7$ divides $168$ and does not divide $k!$ for $k < 7$, since $k!$ is a product of numbers less than $7$ ([[grp.actions.n-factorial]]).

*Part 2.* $n_7$ divides $24$ and is $1$ modulo $7$; the divisors of $24$ are $1, 2, 3, 4, 6, 8, 12, 24$, with remainders $1, 2, 3, 4, 6, 1, 5, 3$ modulo $7$. So $n_7 \in \lbrace 1, 8 \rbrace$, and $n_7 = 8$ since $G$ is simple. Then $|N_G(P)| = 168/8 = 21$, and the eight subgroups of order $7$ hold $8 \cdot 6 = 48$ elements of order $7$ ([[grp.sylow.elements-of-order-p]]).

*Part 3.* Conjugation on the eight Sylow $7$-subgroups gives a homomorphism $G \to S_8$ whose kernel is not $G$, since the Sylow $7$-subgroups are conjugate and there are eight ([[grp.sylow.sylow-count-factorial]]). The kernel is normal, so it is $\lbrace e \rbrace$, and $G$ is isomorphic to a subgroup of $S_8$. The order of a permutation is the least common multiple of its cycle lengths ([[grp.permutations.order-from-cycle-type]]). A permutation of order $21$ would need a cycle whose length is divisible by $7$, hence of length $7$ (lengths $14$ and $21$ exceed $8$), and a cycle whose length is divisible by $3$, of length $3$ or $6$, disjoint from it; that needs at least $10$ points. So $S_8$, and hence $G$, has no element of order $21$.

Suppose $N_G(P)$ were abelian. By Cauchy's theorem it has an element $x$ of order $7$ and an element $y$ of order $3$; they commute and have coprime orders, so $xy$ has order $21$ ([[grp.foundations.commuting-coprime-orders]]), which is impossible. So $N_G(P)$ is not abelian, and it is the non-abelian group of order $21$ by [[grp.sylow.order-pq]].

The centraliser $C_G(P)$ lies in $N_G(P)$ and contains $P$, since $P$ is cyclic, so its order is $7$ or $21$. If it were $21$, every element of $N_G(P)$ would commute with $P$; then, with $y$ as before, $N_G(P) = P\langle y \rangle$ (orders $7 \cdot 3 = 21$, [[grp.cosets.product-formula]]) would be generated by two commuting cyclic subgroups and would be abelian. So $C_G(P) = P$. An element $g$ of order $14$ or $21$ has $g^2$, respectively $g^3$, of order $7$; then $g$ commutes with $g^2$ (respectively $g^3$), so $g$ centralises the Sylow $7$-subgroup $\langle g^2 \rangle$ (respectively $\langle g^3 \rangle$), and lies in it by what was just shown, so $g$ has order $7$. This contradiction shows there is no such element.

*Part 4.* $n_3$ divides $56$ and is $1$ modulo $3$: of $1, 2, 4, 7, 8, 14, 28, 56$ this leaves $1, 4, 7, 28$. Simplicity rules out $1$, and $n_3 = 4$ would give $N_G(T)$ of index $4$ for a Sylow $3$-subgroup $T$, which Part 1 rules out. $n_2$ is an odd divisor of $21$, so $n_2 \in \lbrace 1, 3, 7, 21 \rbrace$; simplicity rules out $1$ and Part 1 rules out $3$. $\blacksquare$

*Uses.* [[grp.actions.coset-action]], [[grp.actions.n-factorial]], [[grp.sylow.counting]], [[grp.sylow.elements-of-order-p]], [[grp.sylow.sylow-count-factorial]], [[grp.permutations.order-from-cycle-type]], [[grp.actions.cauchy]], [[grp.foundations.commuting-coprime-orders]], [[grp.sylow.order-pq]], [[grp.cosets.product-formula]].
*Packaging.* Direct for parts 1, 2 and 4; contradiction for part 3.

The image of $G$ in $S_8$ lies in $A_8$, since $G$ has no subgroup of index $2$, but the argument does not need this: $S_8$ already has no element of order $21$. Only one proof is given. A second route to part 3 through the transfer (if the normaliser of $P$ centralised $P$, Burnside's theorem [[grp.extensions.burnside-normal-complement]] would give $P$ a normal complement) is not cheaper, since it rests on the transfer.

## Examples and false neighbours

<!-- unit: kind=example id=grp.sylow.eg-gl3-f2 check=attacked,script -->
**Example ($GL_3(\mathbb{F}_2)$, a simple group of order $168$).** Let $G = GL_3(\mathbb{F}_2)$, the invertible $3 \times 3$ matrices over the field with two elements, acting on column vectors. Number the seven non-zero vectors by $(x_1, x_2, x_3) \mapsto x_1 + 2x_2 + 4x_3$, so that $e_1, e_2, e_3$ are $1, 2, 4$ and $e_1 + e_2$, $e_1 + e_3$, $e_2 + e_3$, $e_1 + e_2 + e_3$ are $3, 5, 6, 7$. A matrix is the list of its columns $g e_1, g e_2, g e_3$, which must be a basis: there are $7$ choices for the first column, $6$ for the second (not $0$ and not the first) and $4$ for the third (not in the span of the first two), so $|G| = 7 \cdot 6 \cdot 4 = 168$ ([[grp.linear.order-of-gl]]). Each matrix permutes the seven non-zero vectors, only the identity fixes them all, and the product of matrices is the composite of the permutations, so $G$ is a group of permutations of $\lbrace 1, \dots, 7 \rbrace$. Every determinant is $1$ and the only scalar matrix is $I$, so $G = PSL_3(\mathbb{F}_2)$, which is simple ([[grp.linear.psl-simple]]); the script confirms that every element other than $e$ has $G$ as its normal closure.

*Sylow $7$.* The matrix $A$ with $A e_1 = e_2$, $A e_2 = e_3$, $A e_3 = e_1 + e_2$ is the permutation $A = (1\,2\,4\,3\,6\,7\,5)$, of order $7$. Here $n_7 = 8$ and $N_G(\langle A \rangle)$ has order $21$: it is generated by $A$ and the matrix $B$ with $B e_1 = e_1$, $B e_2 = e_3$, $B e_3 = e_2 + e_3$, that is $B = (2\,4\,6)(3\,5\,7)$, and $BAB^{-1} = A^2$ (Exercise 13), so it is not abelian.

*Sylow $3$.* $n_3 = 28$, and the normaliser of a Sylow $3$-subgroup has order $6$. Each Sylow $3$-subgroup lies in exactly two of the eight normalisers $N_G(P)$ of Sylow $7$-subgroups ($8 \cdot 7 = 56 = 28 \cdot 2$; Exercise 15).

*Sylow $2$.* The upper unitriangular matrices form a Sylow $2$-subgroup $U$, which is its own normaliser, and $n_2 = 1 \cdot 3 \cdot 7 = 21$, the number of complete flags in $\mathbb{F}_2^3$ ([[grp.sylow.sylow-of-gl]]). $U$ is not abelian and has five elements of order $2$ and two of order $4$, so it is dihedral of order $8$ (the other non-abelian group of order $8$, the quaternion group, has only one element of order $2$).

*Element orders.* $G$ has $1$ element of order $1$, $21$ of order $2$, $56$ of order $3$, $42$ of order $4$ and $48$ of order $7$. There is none of order $6$, $14$ or $21$.

*Index $7$.* The stabiliser of a non-zero vector has $168/7 = 24$ elements: the bound of part 1 of [[grp.sylow.simple-168-first-facts]] is attained.

So $G$ shows every part of the theorem on simple groups of order $168$, and it settles, for this one group, the two values the theorem leaves open: $n_3 = 28$ and $n_2 = 21$. The script builds $G$ from its $168$ matrices, checks that matrix product and composition agree, and asserts every number in this example.

<!-- unit: kind=false-statement id=grp.sylow.false-order-60-means-a5 check=attacked,script -->
**False statement: every group of order $60$ is isomorphic to $A_5$.**

*Why it is tempting.* The two proofs that a simple group of order $60$ is $A_5$ seem to use nothing but the number $60$ and the Sylow theorems.

*Witnesses.* $C_{60}$, $A_4 \times C_5$ and $D_{30}$ all have order $60$, and each has a normal subgroup of order $5$, so none is simple: in $C_{60}$ every subgroup is normal; in $A_4 \times C_5$ the subgroup $\lbrace e \rbrace \times C_5$ is normal, being a factor; in $D_{30}$ the rotations by multiples of a fifth of a turn form the only subgroup of order $5$. In all three $n_5 = 1$, while $A_5$ has $n_5 = 6$. The element orders also differ: the elements of $A_5$ have orders $1$, $2$, $3$ and $5$ only, while $C_{60}$, $A_4 \times C_5$ and $D_{30}$ each have elements of order $10$ or more ($C_{60}$ has $16$ elements of order $60$, $A_4 \times C_5$ has elements of order $15$, and $D_{30}$ has elements of order $30$).

*Where the argument fails.* Both proofs use simplicity early: Proof A to rule out subgroups of index $2$, $3$ and $4$ and to discard $n_p = 1$, Proof B to discard $n_5 = 1$; and the faithfulness of each action uses simplicity again. Without simplicity the arithmetic allows $n_5 = 1$, and the theorem on several Sylow $5$-subgroups shows that for order $60$ the two cases are exactly the two values: $n_5 = 6$ gives $A_5$, and otherwise $n_5 = 1$.

<!-- unit: kind=false-statement id=grp.sylow.false-several-sylow-5-means-simple check=attacked,script -->
**False statement: a group with more than one Sylow $5$-subgroup is simple.**

*Why it is tempting.* It holds for every group of order $60$, and the proof seemed to use only the $24$ elements of order $5$.

*Witness.* The smallest is of order $55$. Let $G$ be the group of maps $x \mapsto ax + b$ of $\mathbb{Z}/11$ with $a \in \lbrace 1, 3, 4, 5, 9 \rbrace$, the squares modulo $11$, which form a subgroup of order $5$ of the units. It has order $55$. A map with $a \ne 1$ fixes exactly one residue and has order $5$, so the subgroups of order $5$ are the eleven stabilisers of points and $n_5 = 11$. But the translations $x \mapsto x + b$ form a normal subgroup of order $11$, so $G$ is not simple. Another witness is $S_5$, with $n_5 = 6$ and the normal subgroup $A_5$.

No smaller order works: if $5$ divides $|G| < 55$ and $|G| \ne 30$, then the divisors of $|G|/5^a$ that are $1$ modulo $5$ reduce to $1$, and for $|G| = 30$ the theorem on order $30$ gives $n_5 = 1$ ([[grp.sylow.order-30]]).

*Where the argument fails.* In order $55$ the normal subgroup $N$ of order $11$ has order prime to $5$, and Step 3 of the proof for order $60$ lifts the subgroup of order $5$ of $G/N$ to a subgroup of order $5 \cdot 11 = 55$, which is all of $G$ and gives no contradiction. In order $60$ this could not happen because the only normal subgroup of order prime to $5$ with quotient of order $5$ would have order $12$, and Step 2 replaced it by a smaller one; a group of order $11$ has no smaller normal subgroup to pass to.

<!-- unit: kind=false-statement id=grp.sylow.false-six-sylow-5-in-order-120 check=attacked,script -->
**False statement: a group of order $120$ with exactly six Sylow $5$-subgroups is isomorphic to $S_5$.**

*Why it is tempting.* In order $60$ six Sylow $5$-subgroups pin the group down as $A_5$. $S_5$ has order $120$ and six Sylow $5$-subgroups, and Proof B seems to copy over with $S_6$ in place of $A_6$ (Exercise 12 shows that it does, when the action is faithful).

*Witnesses.* Three groups of order $120$ with $n_5 = 6$ that are pairwise not isomorphic:

- $S_5$, with $25$ elements of order $2$ (ten transpositions and fifteen double transpositions) and trivial centre;
- $SL_2(\mathbb{F}_5)$, the $2 \times 2$ matrices of determinant $1$ over $\mathbb{F}_5$, with exactly one element of order $2$;
- $A_5 \times C_2$, with $15 + 1 + 15 = 31$ elements of order $2$ and centre of order $2$.

For $SL_2(\mathbb{F}_5)$: it has order $120$, as the script counts. The upper and the lower unitriangular matrices give two different subgroups of order $5$, so $n_5 \ne 1$, and $n_5 \in \lbrace 1, 6 \rbrace$ since $n_5$ divides $24$; so $n_5 = 6$. If $A \in SL_2(\mathbb{F}_5)$ has $A^2 = I$, write $t$ for its trace; the Cayley–Hamilton theorem gives $A^2 - tA + I = 0$, so $tA = 2I$. If $t = 0$ this says $2I = 0$, false in $\mathbb{F}_5$. So $t \ne 0$ and $A = (2/t) I$ is scalar, $A = \lambda I$ with $\lambda^2 = \det A = 1$, so $A = \pm I$. The only element of order $2$ is $-I$. The script also builds the group as permutations of the $24$ non-zero vectors of $\mathbb{F}_5^2$.

*Where the argument fails.* The step "the kernel of the action on the six Sylow $5$-subgroups is $\lbrace e \rbrace$" used simplicity. In $SL_2(\mathbb{F}_5)$ the central subgroup $\lbrace I, -I \rbrace$ normalises every subgroup, so it is the kernel; in $A_5 \times C_2$ the kernel is the factor $C_2$. For $S_5$ the kernel is trivial, but the image is not inside $A_6$ (a transposition acts as an odd permutation), so the step "the image is even" fails too; Exercise 12 shows that a trivial kernel already forces $S_5$.

## Exercises

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.01 form=compute marking=rule level=1 check=attacked -->
**Exercise 1.** Let $G$ be a group of order $60$ with six Sylow $5$-subgroups and ten Sylow $3$-subgroups.

(a) How many elements of $G$ have order $5$? How many have order $3$?

(b) How many elements of $G$, counting $e$, have an order that is neither $3$ nor $5$?

(c) Suppose $n_2 = 5$ and that every two different Sylow $2$-subgroups meet only in $e$. How many elements lie in some Sylow $2$-subgroup, and what does that say about the elements of order $6$, $10$ or $15$?

(d) Suppose instead $n_2 = 15$. Can the Sylow $2$-subgroups meet pairwise only in $e$?

<details>
<summary>Solution</summary>

**Answer.** (a) $24$ and $20$. (b) $16$. (c) $16$; there are none. (d) No.

(a) $5$ and $3$ each divide $60$ exactly once, so the Sylow subgroups for these primes have prime order and meet pairwise in $e$; each contributes $p - 1$ elements of order $p$ ([[grp.sylow.elements-of-order-p]]). So there are $6 \cdot 4 = 24$ elements of order $5$ and $10 \cdot 2 = 20$ of order $3$.

(b) $60 - 24 - 20 = 16$.

(c) Five subgroups of order $4$ meeting pairwise in $e$ hold $1 + 5 \cdot 3 = 16$ elements. Each has order $1$, $2$ or $4$, so none of them is among the $44$ elements of orders $3$ and $5$; hence they are exactly the $16$ elements of (b). Every element of $G$ then has order $1$, $2$, $3$, $4$ or $5$, and there is no element of order $6$, $10$ or $15$.

(d) No: they would hold $15 \cdot 3 = 45$ elements of order $2$ or $4$, but only $16 - 1 = 15$ elements other than $e$ are left. So two of them overlap, which is the first step of ruling out $n_2 = 15$.

**Techniques.** [[tech.count-elements-by-order]], [[tech.count-elements-until-no-room]].

**Where else.** The same count is the opening pair of [[lesson.grp.sylow.counting-elements]] for order $30$, and it is the element count at the end of [[grp.sylow.eg-a5]]; part (d) is the first step of Step 2 of [[grp.sylow.simple-of-order-60.proof-index-five-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.02 form=true-false marking=rule level=1 check=attacked -->
**Exercise 2.** True or false? Give a proof or a witness for each.

(a) Every group of order $60$ that is not simple has a normal subgroup of order $5$.

(b) Every group of order $60$ has a normal subgroup of order $5$.

(c) A group of order $60$ with a normal subgroup of order $3$ has exactly one subgroup of order $5$.

(d) A group of order $60$ with exactly one subgroup of order $5$ is abelian.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False.

(a) If $n_5 > 1$ the group is simple by [[grp.sylow.order-60-several-sylow-5]]. So a group of order $60$ that is not simple has $n_5 = 1$, and its Sylow $5$-subgroup is normal.

(b) $A_5$ has six subgroups of order $5$ ([[grp.sylow.eg-a5]]), so none of them is normal.

(c) A normal subgroup of order $3$ is neither $\lbrace e \rbrace$ nor the group, so the group is not simple, and (a) applies.

(d) In $D_{30}$ the reflections have order $2$, so every element of order $5$ is a rotation; the rotations form a cyclic group of order $30$, which has exactly one subgroup of order $5$ ([[grp.foundations.subgroups-of-cyclic]]). So $D_{30}$ has exactly one subgroup of order $5$; but it is not abelian, since a reflection $s$ and the rotation $r$ by $1/30$ of a turn satisfy $srs^{-1} = r^{-1} \ne r$. $A_4 \times C_5$ is another witness.

**Techniques.** None from the registry. Parts (a) and (c) apply the theorem and its contrapositive; (b) and (d) are settled by witnesses already computed.

**Where else.** The contrapositive form is how [[grp.sylow.false-order-60-means-a5]] is answered; witnesses of the kind in (d) appear in [[grp.sylow.eg-sylow-numbers-of-orders-12-and-30]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** $A_5$ acts by conjugation on its six Sylow $5$-subgroups. For an element of order $2$, one of order $3$ and one of order $5$, find the cycle type of the permutation it induces on the six subgroups. Do not compute the permutations: count fixed points.

<details>
<summary>Solution</summary>

**Answer.** Order $5$: a $5$-cycle and a fixed point. Order $3$: two $3$-cycles. Order $2$: two transpositions and two fixed points.

An element $g$ fixes the subgroup $P$ exactly when $gPg^{-1} = P$, that is when $g \in N_{A_5}(P)$. That normaliser has order $10$; for $P = \langle c \rangle$ with $c = (1\,2\,3\,4\,5)$ it is $\langle c, r \rangle$ with $r = (2\,5)(3\,4)$ and $rcr^{-1} = c^{-1}$ ([[grp.sylow.eg-a5]]). Its elements are $c^i$ and $c^i r$ for $0 \le i < 5$, and $(c^i r)^2 = c^i (r c^i r^{-1}) = c^i c^{-i} = e$; so it holds $e$, the four elements of order $5$ of $P$ and five elements of order $2$. The same holds for every Sylow $5$-subgroup, since they are conjugate.

*Order $5$.* If $x$ has order $5$ and $x \in N(Q)$, then $\langle x \rangle$ is a subgroup of order $5$ of $N(Q)$, and $Q$ is the only one, so $\langle x \rangle = Q$. Hence $x$ fixes exactly one of the six subgroups, namely $\langle x \rangle$. The orbits of $\langle x \rangle$ have size $1$ or $5$, so the other five form one orbit: a $5$-cycle.

*Order $3$.* No normaliser contains an element of order $3$, since $3 \nmid 10$; so an element of order $3$ fixes none of the six, and its orbits, of size $1$ or $3$, are two of size $3$.

*Order $2$.* Count the pairs $(s, Q)$ with $s$ of order $2$ and $s \in N(Q)$: each of the six normalisers has five such $s$, so there are $30$ pairs. If $s$ fixes $Q$ then $gsg^{-1}$ fixes $gQg^{-1}$, so conjugate elements fix equally many subgroups; the fifteen elements of order $2$ form one conjugacy class of $A_5$ ([[grp.permutations.classes-of-a5]]). So each fixes $30/15 = 2$ subgroups, and moves the other four in orbits of size $2$.

All three types are even. In the numbering of the opening pair, $(1\,2)(3\,4) \mapsto (1\,5)(3\,6)$, $(1\,2\,3) \mapsto (1\,3\,4)(2\,5\,6)$ and $(1\,2\,3\,4\,5) \mapsto (2\,4\,6\,5\,3)$.

**Techniques.** [[tech.interpret-the-fixed-points]], [[tech.count-two-ways]], [[tech.orbit-sizes-divide-the-order]].

**Where else.** Fixed points read as normalising elements in [[grp.sylow.conjugacy.proof-fixed-point-among-conjugates]]; counting pairs of an element and a subgroup it normalises is the solution of Exercise 15; orbit sizes force the shape of an action in [[grp.sylow.counting.proof-orbit-stabiliser-on-sylows]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.04 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 4.** Find a group of order $60$ with fifteen Sylow $2$-subgroups.

<details>
<summary>Solution</summary>

**Answer.** The dihedral group $D_{30}$.

Let $r$ be the rotation of the regular $30$-gon by $1/30$ of a turn and $s$ a reflection, so $D_{30}$ consists of $r^i$ and $sr^i$ for $0 \le i < 30$, with $srs^{-1} = r^{-1}$; it has order $60 = 2^2 \cdot 15$, and its Sylow $2$-subgroups have order $4$. The half-turn $z = r^{15}$ commutes with every element: it commutes with $r$, and $s z s^{-1} = r^{-15} = r^{15}$. For each $k$ the reflection $x = sr^k$ has order $2$ and commutes with $z$, so $\lbrace e, z, x, xz \rbrace$ is a subgroup of order $4$; and $xz = sr^{k+15}$. For $k = 0, 1, \dots, 14$ these are fifteen subgroups, all different, since the reflections in the $k$-th one are $sr^k$ and $sr^{k+15}$. So $n_2 \ge 15$; and $n_2$ divides $15$, so $n_2 = 15$.

So the simplicity hypothesis in [[grp.sylow.order-60-sylow-numbers]] cannot be dropped for $n_2$: without it, every value allowed by the arithmetic, $1$, $3$, $5$ and $15$, occurs. $C_{60}$ has $n_2 = 1$, $A_5$ has $n_2 = 5$ ([[grp.sylow.eg-a5]]) and $D_{30}$ has $n_2 = 15$. For $3$, take $S_3 \times C_{10}$, of order $60$, and identify $S_3$ and $C_{10}$ with the factors $S_3 \times \lbrace e \rbrace$ and $\lbrace e \rbrace \times C_{10}$, which commute elementwise. If $z$ is the element of order $2$ of $C_{10}$ and $t$ one of the three transpositions of $S_3$, then $\lbrace e, t, z, tz \rbrace$ is a subgroup of order $4$, since $t$ and $z$ commute and have order $2$. These three subgroups are different Sylow $2$-subgroups, and there are no others: every Sylow $2$-subgroup is conjugate to one of them ([[grp.sylow.conjugacy]]), and conjugating $\lbrace e, t, z, tz \rbrace$ by an element $gy$ ($g \in S_3$, $y \in C_{10}$) gives $\lbrace e, gtg^{-1}, z, gtg^{-1}z \rbrace$, because $z$ is central, and $gtg^{-1}$ is again a transposition of $S_3$. So $n_2 = 3$.

**Techniques.** [[tech.narrow-the-sylow-count]].

**Where else.** The Sylow $2$-subgroups of dihedral groups are found the same way in [[grp.sylow.sylow-of-dihedral]]; a group in which every allowed value occurs is the theme of [[grp.sylow.false-every-allowed-count-occurs]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.05 form=example-hunt marking=rule level=3 check=attacked -->
**Exercise 5.** Find a group of order $60$ that has exactly ten subgroups of order $3$ and is not isomorphic to $A_5$, or show that none exists.

<details>
<summary>Solution</summary>

**Answer.** None exists.

Let $|G| = 60$ and suppose $G \not\cong A_5$. Then $G$ is not simple ([[grp.sylow.simple-of-order-60]]), so it has a normal subgroup $P$ of order $5$ ([[grp.sylow.order-60-several-sylow-5]]). Let $T$ be a subgroup of order $3$. Since $P$ is normal, each $t \in T$ gives an automorphism $x \mapsto txt^{-1}$ of $P$, and this is a homomorphism from $T$ to $\mathrm{Aut}(P)$. The group $\mathrm{Aut}(P)$ has order $4$ ([[grp.homs.aut-of-cyclic]]), and the image of $T$ has order dividing both $3$ and $4$, so it is trivial: every element of $T$ commutes with every element of $P$. So $P \le N_G(T)$, and $T \le N_G(T)$, so $15$ divides $|N_G(T)|$ and $n_3 = [G : N_G(T)]$ divides $4$. Hence $n_3 \in \lbrace 1, 4 \rbrace$, not $10$.

So a group of order $60$ is isomorphic to $A_5$ exactly when $n_3 = 10$, exactly when $n_5 = 6$. Both other values occur: $C_{60}$ has $n_3 = 1$ and $A_4 \times C_5$ has $n_3 = 4$.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.narrow-the-sylow-count]].

**Where else.** The same move, conjugation on a normal subgroup of prime order with a small automorphism group, is Proof B of [[grp.sylow.order-pqr]] and the semidirect-product proof [[grp.sylow.order-pq.proof-semidirect-and-aut-of-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.06 form=true-false marking=rule level=2 check=attacked -->
**Exercise 6.** Let $G$ be a simple group of order $60$. True or false?

(a) $G$ has a subgroup of order $12$.

(b) $G$ has a subgroup of order $15$.

(c) $G$ has a subgroup of order $20$.

(d) $G$ has an element of order $6$.

(e) $G$ has an element of order $4$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b), (c), (d), (e) False.

(a) The normaliser of a Sylow $2$-subgroup has order $12$ ([[grp.sylow.order-60-sylow-numbers]], part 3).

(b), (c) Such subgroups would have index $4$ or $3$, which part 1 of the same theorem rules out.

(d), (e) By [[grp.sylow.simple-of-order-60]], $G \cong A_5$. The order of a permutation is the least common multiple of its cycle lengths ([[grp.permutations.order-from-cycle-type]]). On five points, order $6$ needs cycles of lengths $3$ and $2$, and order $4$ needs a $4$-cycle; the permutations $(a\,b\,c)(d\,e)$ and $(a\,b\,c\,d)$ are odd, so neither lies in $A_5$.

**Techniques.** [[tech.compare-the-order-with-n-factorial]].

**Where else.** The bound on the index is Step 0 of [[grp.sylow.simple-of-order-60.proof-index-five-subgroup]]; [[grp.permutations.false-a5-has-a-subgroup-of-order-30]] uses the index $2$ case of the same move; orders read from cycle types are used in part 3 of [[grp.sylow.simple-168-first-facts]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.07 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 7.** Here is a proof that a group $G$ of order $120$ with exactly six Sylow $5$-subgroups is isomorphic to $S_5$. Exactly one step is wrong. Which, and why?

(a) Conjugation permutes the six Sylow $5$-subgroups; numbering them gives a homomorphism $\varphi : G \to S_6$.

(b) The Sylow $5$-subgroups are conjugate, so the action is transitive and the kernel $K$ of $\varphi$ is not all of $G$.

(c) $K$ is the intersection of the six normalisers $N_G(P)$, and each has order $120/6 = 20$.

(d) So $K$ is a normal subgroup of $G$ contained in the proper subgroup $N_G(P)$. A normal subgroup contained in a proper subgroup is trivial, so $K = \lbrace e \rbrace$.

(e) So $\varphi$ is injective, and $\varphi(G)$ is a subgroup of $S_6$ of order $120$ and index $6$.

(f) $S_6$ acts on the six left cosets of $\varphi(G)$. The kernel is a normal subgroup of $S_6$ inside $\varphi(G)$; the normal subgroups of $S_6$ are $\lbrace e \rbrace$, $A_6$ and $S_6$, and $|\varphi(G)| < 360$, so the kernel is $\lbrace e \rbrace$.

(g) So this action is an isomorphism of $S_6$ onto $S_6$ that carries $\varphi(G)$ onto the stabiliser of a point, which is isomorphic to $S_5$; so $G \cong S_5$.

<details>
<summary>Solution</summary>

**Answer.** Step (d).

A normal subgroup can lie inside a proper subgroup without being trivial: the Klein four-group of double transpositions is normal in $S_4$ and lies in a subgroup of order $8$. Here the witness is $G = SL_2(\mathbb{F}_5)$, which has six Sylow $5$-subgroups; the central subgroup $\lbrace I, -I \rbrace$ normalises every subgroup, so it lies in $K$, and $K = \lbrace I, -I \rbrace$ has order $2$ ([[grp.sylow.false-six-sylow-5-in-order-120]]). Steps (a) to (c) are correct ([[grp.sylow.sylow-count-factorial]]), and (e) to (g) are correct once $K = \lbrace e \rbrace$ is known ([[grp.permutations.normal-subgroups-of-sn]]); Exercise 12 shows what can be said about $K$.

**Techniques.** [[tech.list-the-possible-kernels]].

**Where else.** Faithfulness from simplicity is Step 1 of [[grp.sylow.simple-of-order-60.proof-six-sylow-5-subgroups]]; the same gap, a kernel assumed trivial without simplicity, is [[grp.sylow.false-four-sylow-3-means-s4]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** Put the lines in order to prove that in a simple group $G$ of order $168$ the normaliser of a Sylow $7$-subgroup $P$ is not abelian. Two lines do not belong.

A. Suppose $N_G(P)$ is abelian; it has order $168/8 = 21$.

B. Then $N_G(P)$ has commuting elements $x$ of order $7$ and $y$ of order $3$, and $xy$ has order $21$.

C. Since $n_7 = 8$, conjugation on the eight Sylow $7$-subgroups is a homomorphism $G \to S_8$ whose kernel is not $G$.

D. The kernel is normal and $G$ is simple, so $G$ is isomorphic to a subgroup of $S_8$.

E. A permutation of eight points of order $21$ would need a $7$-cycle (a cycle of length $14$ or $21$ does not fit) and a disjoint cycle of length $3$ or $6$, so at least $10$ points; so $S_8$ has no element of order $21$.

F. So $xy$ would be an element of order $21$ in a group isomorphic to a subgroup of $S_8$, a contradiction.

X. Every group of order $21$ is non-abelian, since $3$ divides $7 - 1$.

Y. The image of $G$ in $S_8$ lies in $A_8$, which has index $2$ in $S_8$.

<details>
<summary>Solution</summary>

**Answer.** C, D, A, B, E, F; lines X and Y do not belong. Any order in which A comes before B, C before D, and B, D and E all come before F is also correct, for example A, B, C, D, E, F.

Line X is false: $C_{21}$ is abelian, and $3 \mid 7 - 1$ only allows a non-abelian group of order $21$ ([[grp.sylow.order-pq]]). Line Y is true but not used: $S_8$ already has no element of order $21$. The value $n_7 = 8$ in lines A and C comes from part 2 of [[grp.sylow.simple-168-first-facts]].

**Techniques.** [[tech.list-the-possible-kernels]], [[tech.compare-the-order-with-n-factorial]].

**Where else.** The same embedding into a symmetric group, followed by an element order it cannot have, settles Exercise 6(d) and (e); embedding by conjugation on Sylow subgroups is [[grp.sylow.sylow-count-factorial]]; listing cycle types to rule out an order is used in [[grp.sylow.false-element-of-full-p-power-order]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.09 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 9.** Fill in the missing step of this proof that a simple group $G$ of order $60$ does not have fifteen Sylow $2$-subgroups.

Suppose $n_2 = 15$. We already know that $n_5 = 6$ and $n_3 = 10$, and that $G$ has no subgroup of index $2$, $3$ or $4$.

[Missing step: there are Sylow $2$-subgroups $S \ne S'$ with $|S \cap S'| = 2$.]

Let $D = S \cap S'$. Groups of order $4$ are abelian, so $S$ and $S'$ normalise $D$, and $M = N_G(D)$ has order a multiple of $4$, greater than $4$ and dividing $60$: $12$, $20$ or $60$. It is not $60$, since $D$ is not normal, and not $20$, since $M$ would have index $3$. So $|M| = 12$. $M$ has at least two Sylow $2$-subgroups, so by the theorem on order $12$ it has a normal subgroup $T$ of order $3$, and $M \le N_G(T)$, of order $60/10 = 6$, a contradiction.

<details>
<summary>Solution</summary>

**Answer.** Count elements: the Sylow $5$-subgroups hold $24$ elements of order $5$, and fifteen Sylow $2$-subgroups meeting pairwise in $e$ would hold $45$ elements of order $2$ or $4$, too many; so two of them meet in a subgroup of order $2$.

In full: six subgroups of order $5$ meet pairwise in $e$, so they hold $6 \cdot 4 = 24$ elements of order $5$ ([[grp.sylow.elements-of-order-p]]). If every two of the fifteen Sylow $2$-subgroups met only in $e$, their elements other than $e$ would be $15 \cdot 3 = 45$ different elements, of order $2$ or $4$, so different from the elements of order $5$; with $e$ that is $45 + 24 + 1 = 70 > 60$ elements. So some $S \ne S'$ have $S \cap S' \ne \lbrace e \rbrace$. The intersection is a subgroup of $S$, of order $4$, other than $\lbrace e \rbrace$ and other than $S$ (as $S' \ne S$ have the same order), so it has order $2$.

**Techniques.** [[tech.count-elements-until-no-room]], [[tech.normalise-a-sylow-intersection]].

**Where else.** The full argument is [[grp.sylow.order-60-sylow-numbers.proof-narrow-and-normalise]]; the planned statement [[grp.sylow.sylow-intersection-normaliser]] makes the normaliser step general; counting that fails when Sylow subgroups overlap is the first false statement of [[lesson.grp.sylow.counting-elements]], with $S_4$ as witness.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.10 form=prove marking=judged level=3 check=attacked -->
**Exercise 10.** Let $G$ be a simple group of order $60$. Prove that $G$ has exactly five subgroups of order $12$, that they are conjugate in $G$, and that each is isomorphic to $A_4$.

<details>
<summary>Solution</summary>

Let $H \le G$ with $|H| = 12$. By [[grp.sylow.order-60-sylow-numbers]], $n_3(G) = 10$ and $n_2(G) = 5$, so a Sylow $3$-subgroup $T$ of $G$ has $|N_G(T)| = 6$ and a Sylow $2$-subgroup $S$ has $|N_G(S)| = 12$.

The Sylow $3$-subgroups of $H$ have order $3$. If $H$ had only one, $T$, it would be normal in $H$ ([[grp.sylow.normal-iff-unique]]), so $H \le N_G(T)$, which has only $6$ elements. So $n_3(H) \ne 1$, and by part 2 of [[grp.sylow.order-12]], $H \cong A_4$; by part 1 of the same theorem, $n_2(H) = 1$. So $H$ has a normal subgroup $S$ of order $4$, which is a Sylow $2$-subgroup of $G$. Then $H \le N_G(S)$, and both have order $12$, so $H = N_G(S)$.

Conversely $N_G(S)$ has order $12$ for each of the five Sylow $2$-subgroups $S$. Different $S$ give different normalisers: $S$ is a normal Sylow $2$-subgroup of $N_G(S)$, so it is the only subgroup of order $4$ in $N_G(S)$, and $S$ can be recovered from $N_G(S)$. So there are exactly five subgroups of order $12$. The Sylow $2$-subgroups are conjugate, and $g N_G(S) g^{-1} = N_G(gSg^{-1})$, so the five subgroups of order $12$ are conjugate.

**Techniques.** [[tech.show-normal-by-uniqueness]], [[tech.follow-a-sylow-into-subgroup-or-quotient]].

**Where else.** In $A_5$ these are the five stabilisers of points of Case 1 of the opening pair; the same uniqueness move gives Step 2 of [[grp.sylow.order-60-several-sylow-5.proof-orders-of-a-normal-subgroup]]; the theorem on order $12$ is proved in [[grp.sylow.order-12.proof-act-on-four-sylows]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.11 form=prove marking=judged level=3 check=attacked -->
**Exercise 11.** Let $G$ be a simple group of order $360$. Prove that $G$ has exactly $36$ Sylow $5$-subgroups.

<details>
<summary>Solution</summary>

$360 = 2^3 \cdot 3^2 \cdot 5$, so $n_5$ divides $72$ and is $1$ modulo $5$. The divisors of $72$ are $1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72$, and those that are $1$ modulo $5$ are $1$, $6$ and $36$. Since $G$ is simple, $n_5 \ne 1$.

Suppose $n_5 = 6$. Conjugation on the six Sylow $5$-subgroups gives a homomorphism $\varphi : G \to S_6$ whose kernel is not $G$, since the six are conjugate ([[grp.sylow.sylow-count-factorial]]); as $G$ is simple, $\varphi$ is injective. $G$ is simple and not abelian, so it has no subgroup of index $2$, and the composite of $\varphi$ with the sign is trivial: $\varphi(G) \le A_6$. Both have order $360$, so $\varphi(G) = A_6$ and $G \cong A_6$. Then $n_5(G) = n_5(A_6)$. In $A_6$ the elements of order $5$ are the $5$-cycles, which are even: there are $6$ choices of the point left fixed and $4! = 24$ five-cycles on the other five points ([[grp.permutations.count-by-cycle-type]]), so $144$ of them, and $n_5(A_6) = 144/4 = 36$ ([[grp.sylow.elements-of-order-p]]). This contradicts $n_5 = 6$. So $n_5 = 36$.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.identify-by-a-faithful-action-and-order]].

**Where else.** The same identification is Step 1 of [[grp.sylow.simple-of-order-60.proof-six-sylow-5-subgroups]]; recognising a group as $S_n$ or $A_n$ by a faithful action and its order also gives $A_4$ in [[grp.sylow.order-12]]; counting cycles to get Sylow numbers is [[grp.sylow.sylow-of-sp]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.12 form=prove marking=judged level=4 check=attacked -->
**Exercise 12.** Let $|G| = 120$ with $n_5(G) = 6$, and let $K$ be the kernel of the action of $G$ by conjugation on its six Sylow $5$-subgroups.

(a) Prove that $|K| \in \lbrace 1, 2 \rbrace$.

(b) Prove that if $K = \lbrace e \rbrace$ then $G \cong S_5$.

(c) Give groups showing that both values in (a) occur.

<details>
<summary>Solution</summary>

(a) $K$ is normal and is the intersection of the normalisers $N_G(P)$, $P \in \mathrm{Syl}_5(G)$, each of order $120/6 = 20$ ([[grp.sylow.sylow-count-factorial]]). So $|K|$ divides $20$. In $N_G(P)$ the subgroup $P$ is a normal Sylow $5$-subgroup, so it is the only subgroup of order $5$ of $N_G(P)$ ([[grp.sylow.normal-iff-unique]]). If $5$ divided $|K|$, then $K$ would contain a subgroup $Q$ of order $5$ (Cauchy), a Sylow $5$-subgroup of $G$; being normal, $K$ would contain all six Sylow $5$-subgroups ([[grp.sylow.conjugacy]]), but $K \le N_G(P)$ contains only one. So $|K|$ divides $4$.

Suppose $|K| = 4$; then $|G/K| = 30$. The Sylow $5$-subgroups of $G/K$ are the subgroups $PK/K$ with $P \in \mathrm{Syl}_5(G)$ ([[grp.sylow.sylow-of-quotient]]). If $PK/K = QK/K$ for $P, Q \in \mathrm{Syl}_5(G)$, then $PK = QK$ ([[grp.homs.correspondence]]); this is a subgroup, since $K$ is normal, of order $|P||K|/|P \cap K| = 20$ ([[grp.cosets.product-formula]]), and it contains $P$ and $Q$. In a group of order $20$, $n_5$ divides $4$ and is $1$ modulo $5$, so it is $1$; hence $P = Q$. So $G/K$ has six Sylow $5$-subgroups, but a group of order $30$ has one ([[grp.sylow.order-30]]). So $|K| \ne 4$, and $|K| \in \lbrace 1, 2 \rbrace$.

(b) If $K = \lbrace e \rbrace$, numbering the Sylow $5$-subgroups gives an injective homomorphism $\varphi : G \to S_6$; let $J = \varphi(G)$, of order $120$ and index $6$. Let $S_6$ act on the six left cosets of $J$, numbered so that $J$ is number $6$. The kernel is a normal subgroup of $S_6$ contained in $J$ ([[grp.actions.coset-action]]); the normal subgroups of $S_6$ are $\lbrace e \rbrace$, $A_6$ and $S_6$ ([[grp.permutations.normal-subgroups-of-sn]]), and $|J| = 120 < 360$, so the kernel is $\lbrace e \rbrace$. So the action is an injective homomorphism $\psi : S_6 \to S_6$, hence a bijection. As in Step 3 of [[grp.sylow.simple-of-order-60.proof-six-sylow-5-subgroups]], $\psi(J)$ is the set of permutations in $\psi(S_6) = S_6$ fixing $6$, which is the symmetric group on $1, \dots, 5$. So $G \cong J \cong S_5$.

(c) $S_5$ has $n_5 = 6$ and $K = \lbrace e \rbrace$, since $K$ is a normal subgroup of $S_5$ of order at most $2$ and the normal subgroups of $S_5$ are $\lbrace e \rbrace$, $A_5$ and $S_5$ ([[grp.permutations.normal-subgroups-of-sn]]). $SL_2(\mathbb{F}_5)$ and $A_5 \times C_2$ have $n_5 = 6$ and $|K| = 2$: in each, the central subgroup of order $2$ normalises every subgroup, so it lies in $K$ ([[grp.sylow.false-six-sylow-5-in-order-120]]).

When $|K| = 2$, $K$ is central (a normal subgroup of order $2$ is fixed elementwise by conjugation), and the argument of (a), with $PK$ of order $10$, shows that $G/K$ has six Sylow $5$-subgroups; so $G/K \cong A_5$ by [[grp.sylow.order-60-several-sylow-5]] and [[grp.sylow.simple-of-order-60]].

**Techniques.** [[tech.follow-a-sylow-into-subgroup-or-quotient]], [[tech.list-the-possible-kernels]], [[tech.identify-by-a-faithful-action-and-order]], [[tech.act-on-cosets]].

**Where else.** Part (b) is Proof B of [[grp.sylow.simple-of-order-60]] with $S_6$ in place of $A_6$; following Sylow subgroups into a quotient is [[grp.sylow.sylow-of-quotient]]; the find-flaw of Exercise 7 assumes $K$ trivial without proof.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.13 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 13.** In $GL_3(\mathbb{F}_2)$, with the non-zero vectors numbered $x_1 + 2x_2 + 4x_3$ as in [[grp.sylow.eg-gl3-f2]], let

$$A = \begin{pmatrix} 0 & 0 & 1 \\ 1 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix}, \qquad B = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 0 & 1 \\ 0 & 1 & 1 \end{pmatrix}.$$

(a) Write $A$ and $B$ as permutations of $1, \dots, 7$, in cycle notation.

(b) Compute $BAB^{-1}$ and $A^2$ as permutations.

(c) Find the order of $\langle A, B \rangle$, and say whether it is abelian.

<details>
<summary>Solution</summary>

**Answer.** (a) $A = (1\,2\,4\,3\,6\,7\,5)$, $B = (2\,4\,6)(3\,5\,7)$. (b) Both are $(1\,4\,6\,5\,2\,3\,7)$. (c) $21$; not abelian.

(a) The columns give $Ae_1 = e_2$, $Ae_2 = e_3$, $Ae_3 = e_1 + e_2$, so $1 \mapsto 2 \mapsto 4 \mapsto 3$; then $A(e_1 + e_2) = e_2 + e_3$, so $3 \mapsto 6$; $A(e_2 + e_3) = e_1 + e_2 + e_3$, so $6 \mapsto 7$; $A(e_1 + e_2 + e_3) = e_1 + e_3$, so $7 \mapsto 5$; and $A(e_1 + e_3) = e_1$, so $5 \mapsto 1$. For $B$: $Be_1 = e_1$, $Be_2 = e_3$, $Be_3 = e_2 + e_3$, so $1$ is fixed and $2 \mapsto 4 \mapsto 6$; $B(e_2 + e_3) = e_2$ closes the cycle $(2\,4\,6)$; and $3 = e_1 + e_2 \mapsto e_1 + e_3 = 5$, $5 \mapsto e_1 + e_2 + e_3 = 7$, $7 \mapsto e_1 + e_2 = 3$.

(b) $BAB^{-1}$ is obtained by applying $B$ to each entry of the cycle of $A$: $(B1\; B2\; B4\; B3\; B6\; B7\; B5) = (1\,4\,6\,5\,2\,3\,7)$. And $A^2$ sends each entry of the cycle of $A$ two places on: $1 \mapsto 4 \mapsto 6 \mapsto 5 \mapsto 2 \mapsto 3 \mapsto 7 \mapsto 1$. They agree.

(c) $B$ normalises $\langle A \rangle$, by (b), so $\langle A \rangle \langle B \rangle$ is a subgroup; $\langle A \rangle \cap \langle B \rangle = \lbrace e \rbrace$ since the orders $7$ and $3$ are coprime, so it has order $21$ ([[grp.cosets.product-formula]]) and contains $A$ and $B$; so $\langle A, B \rangle = \langle A \rangle \langle B \rangle$ has order $21$. It is not abelian, since $BAB^{-1} = A^2 \ne A$. Since $GL_3(\mathbb{F}_2)$ is simple of order $168$, the normaliser of $\langle A \rangle$ has order $21$ ([[grp.sylow.simple-168-first-facts]]), so it is $\langle A, B \rangle$.

There is a reason behind the choice: identify $\mathbb{F}_2^3$ with the field $\mathbb{F}_8 = \mathbb{F}_2[\alpha]$, $\alpha^3 = \alpha + 1$, sending $e_1, e_2, e_3$ to $1, \alpha, \alpha^2$. Then $A$ is multiplication by $\alpha$ and $B$ is the squaring map $x \mapsto x^2$, which is additive over $\mathbb{F}_2$; and $B A B^{-1}$ sends $x$ to $(\alpha \sqrt{x})^2 = \alpha^2 x$.

**Techniques.** [[tech.conjugate-by-relabelling]], [[tech.realise-inside-a-concrete-group]].

**Where else.** Conjugating a cycle by relabelling its entries is used in Case 2 of the opening pair and in [[grp.sylow.eg-a5]]; the non-abelian group of order $21$ as affine maps modulo $7$ is in [[grp.sylow.pair-order-15-and-order-21]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.14 form=true-false marking=rule level=2 check=attacked -->
**Exercise 14.** True or false?

(a) A simple group of order $168$ can have an element of order $14$.

(b) A simple group of order $168$ can have a subgroup of order $56$.

(c) A simple group of order $168$ can have a subgroup of order $42$.

(d) Some simple group of order $168$ has a subgroup of order $24$.

(e) Every simple group of order $168$ has exactly $48$ elements of order $7$.

<details>
<summary>Solution</summary>

**Answer.** (a), (b), (c) False. (d), (e) True.

(a) Part 3 of [[grp.sylow.simple-168-first-facts]]: an element $g$ of order $14$ would centralise the subgroup $\langle g^2 \rangle$ of order $7$, whose centraliser is that subgroup itself.

(b), (c) Indices $3$ and $4$ are ruled out by part 1.

(d) $GL_3(\mathbb{F}_2)$ is simple of order $168$, and the stabiliser of a non-zero vector has $168/7 = 24$ elements ([[grp.sylow.eg-gl3-f2]]).

(e) Part 2.

**Techniques.** [[tech.compare-the-order-with-n-factorial]].

**Where else.** The same bound on the index appears in Exercise 6 for order $60$ and in [[grp.sylow.sylow-count-factorial]]; part (d) shows the bound $7$ is attained, as index $5$ is attained in order $60$.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.15 form=prove marking=judged level=4 check=attacked -->
**Exercise 15.** Let $G$ be a simple group of order $168$. Prove that $G$ has exactly $28$ Sylow $3$-subgroups.

<details>
<summary>Solution</summary>

By part 4 of [[grp.sylow.simple-168-first-facts]], $n_3 \in \lbrace 7, 28 \rbrace$; we rule out $7$ by counting pairs.

Let $P_1, \dots, P_8$ be the Sylow $7$-subgroups and $N_i = N_G(P_i)$, of order $21$ and not abelian (parts 2 and 3). A non-abelian group of order $21$ has exactly $7$ subgroups of order $3$ ([[grp.sylow.order-pq-structure]], part 3, with $p = 3$, $q = 7$). Each of them is a subgroup of order $3$ of $G$, that is a Sylow $3$-subgroup of $G$. Count the set of pairs $(T, i)$ with $T \in \mathrm{Syl}_3(G)$ and $T \le N_i$. For each $i$ there are $7$ choices of $T$, so the set has $8 \cdot 7 = 56$ elements.

Suppose $n_3 = 7$. For each $T$ the number of $i$ with $T \le N_i$ is at most $8$, and these seven numbers add up to $56 = 7 \cdot 8$; so each is $8$. Take any $T$: it lies in every $N_i$, so it normalises every Sylow $7$-subgroup, and so it lies in the kernel of the action of $G$ by conjugation on the eight Sylow $7$-subgroups. That kernel is $\lbrace e \rbrace$, by the proof of part 3. This contradiction shows $n_3 \ne 7$, so $n_3 = 28$.

With $n_3 = 28$ the count says that a Sylow $3$-subgroup lies in two of the $N_i$ on average; in $GL_3(\mathbb{F}_2)$ each lies in exactly two ([[grp.sylow.eg-gl3-f2]]).

**Techniques.** [[tech.count-two-ways]], [[tech.interpret-the-fixed-points]].

**Where else.** Counting pairs of a small subgroup and a normaliser containing it is the order-$2$ part of Exercise 3; the faithful action on Sylow $7$-subgroups is part 3 of [[grp.sylow.simple-168-first-facts]]; counting a set of pairs two ways is the proof [[grp.sylow.binomial-congruence.proof-count-in-a-cyclic-group]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.16 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 16.** This exercise studies the subgroups of $A_6$ of order $60$.

(a) Let $K$ be the image of $A_5$ in $A_6$ under its action on its six Sylow $5$-subgroups (Case 2 of the opening pair). Show that $K$ is not conjugate in $A_6$ to the group of even permutations of $1, \dots, 5$.

(b) Show that every subgroup of $A_6$ of order $60$ is isomorphic to $A_5$ and is its own normaliser in $A_6$. Deduce that $A_6$ has at least twelve subgroups of order $60$.

(c) Are there more than twelve?

<details>
<summary>Solution</summary>

(a) A conjugate $g H g^{-1}$ of the group $H$ of even permutations fixing $6$ is the group of even permutations fixing $g(6)$, so every element of it fixes the point $g(6)$. But $K$ moves every point: in the opening pair, $(1\,2\,3) \mapsto (1\,3\,4)(2\,5\,6)$ fixes no point. So $K$ is not conjugate to $H$.

(b) Let $J \le A_6$ have order $60$. Steps 2 and 3 of [[grp.sylow.simple-of-order-60.proof-six-sylow-5-subgroups]] used about $K$ only that it is a subgroup of $A_6$ of index $6$; so they show that $J \cong A_5$. Its normaliser $N_{A_6}(J)$ contains $J$, so its order is $60$, $120$, $180$ or $360$. It is not $360$, because $J$ is not normal in the simple group $A_6$ ([[grp.permutations.an-simple]]); it is not $120$ or $180$, because $A_6$ has no proper subgroup of index $3$ or $2$ ([[grp.permutations.small-index-in-an]]). So $N_{A_6}(J) = J$, and $J$ has $[A_6 : J] = 6$ conjugates. The six point stabilisers form one class of six. The conjugates of $K$ form a second class of six, different from the first by (a). So there are at least twelve.

(c) No: there are exactly twelve. Let $J \le A_6$ have order $60$, and let $H_i$ be the group of even permutations fixing the point $i$, for $1 \le i \le 6$. We show that $J$ is one of the six $H_i$ or one of the six conjugates of $K$ in $A_6$.

*Orbits.* By (b), $J \cong A_5$, so $J$ is a simple group of order $60$ and has no subgroup of index $2$, $3$ or $4$ (part 1 of [[grp.sylow.order-60-sylow-numbers]]). The size of an orbit of $J$ on $\lbrace 1, \dots, 6 \rbrace$ is the index of a point stabiliser in $J$ ([[grp.actions.orbit-stabiliser]]), so it is at most $6$, divides $60$ and is not $2$, $3$ or $4$: it is $1$, $5$ or $6$. The orbit sizes add up to $6$. They are not all $1$, since $J \ne \lbrace e \rbrace$; so they are $5 + 1$ or $6$.

*If $J$ fixes a point $i$*, then $J \le H_i$, and both have order $60$, so $J = H_i$.

*If $J$ is transitive*, each point stabiliser $J_i$ (the elements of $J$ fixing $i$) has index $6$, so order $10$. The same holds for the point stabilisers $K_i$ of $K$: $K$ is isomorphic to $A_5$ and fixes no point (the opening pair), so by the *Orbits* paragraph applied to $K$ it is transitive, and its point stabilisers have order $10$. In a group $X$ isomorphic to $A_5$, every subgroup $L$ of order $10$ is the normaliser of a Sylow $5$-subgroup: $n_5(L)$ divides $2$ and is $1$ modulo $5$, so $L$ has exactly one subgroup $Q$ of order $5$, which is normal in $L$ ([[grp.sylow.normal-iff-unique]]), and $L \le N_X(Q)$, which has order $10$ by part 3 of [[grp.sylow.order-60-sylow-numbers]]; so $L = N_X(Q)$. The Sylow $5$-subgroups of $X$ are conjugate ([[grp.sylow.conjugacy]]), so the subgroups of order $10$ of $X$ are all conjugate in $X$.

Choose an isomorphism $\theta : J \to K$. Then $\theta(J_1)$ has order $10$, so $\theta(J_1) = k K_1 k^{-1}$ for some $k \in K$, and $k K_1 k^{-1} = K_m$ with $m = k(1)$. Define $\sigma$ on $\lbrace 1, \dots, 6 \rbrace$ by $\sigma(j(1)) = \theta(j)(m)$ for $j \in J$. This is well defined and injective, because for $j, j' \in J$

$$j(1) = j'(1) \iff j^{-1}j' \in J_1 \iff \theta(j)^{-1}\theta(j') \in K_m \iff \theta(j)(m) = \theta(j')(m);$$

and it is a bijection, because $J$ is transitive and the set is finite. For $j, j' \in J$, $\sigma(j(j'(1))) = \theta(j j')(m) = \theta(j)\bigl(\sigma(j'(1))\bigr)$, so $\sigma j = \theta(j) \sigma$ for every $j \in J$ (this is the argument of [[grp.actions.transitive-is-coset-action]]). Hence $\sigma J \sigma^{-1} = K$, with $\sigma \in S_6$.

*Making the conjugating element even.* $S_5$ also acts by conjugation on the six Sylow $5$-subgroups of $A_5$, which are its own Sylow $5$-subgroups, since $5$-cycles are even. Number them as in the opening pair; this gives a homomorphism $\Phi : S_5 \to S_6$ whose restriction to $A_5$ has image $K$. Applying $(1\,2)$ to the entries of $(1\,2\,a\,b\,c)$ gives $(2\,1\,a\,b\,c)$, whose inverse is $(1\,2\,c\,b\,a)$; so $(1\,2)$ sends the subgroup with word $abc$ to the one with word $cba$, and $\tau = \Phi((1\,2)) = (1\,6)(2\,4)(3\,5)$, a product of three transpositions, which is odd. For $h \in A_5$, $(1\,2) h (1\,2)^{-1} \in A_5$, so $\tau \Phi(h) \tau^{-1} = \Phi((1\,2) h (1\,2)^{-1}) \in K$: $\tau$ normalises $K$. If $\sigma$ is odd, replace it by $\tau\sigma$, which is even and satisfies $(\tau\sigma) J (\tau\sigma)^{-1} = \tau K \tau^{-1} = K$. So $J = g^{-1} K g$ for some $g \in A_6$: $J$ is one of the six conjugates of $K$ in $A_6$.

So $A_6$ has exactly twelve subgroups of order $60$: the six $H_i$ and the six conjugates of $K$. The script confirms the count, the two classes, the permutation $\tau$, and that each of the twelve is conjugate in $A_6$ to $H_6$ or to $K$.

A reader might go further. The same phenomenon occurs for $S_5$ inside $S_6$: $\Phi(S_5)$ is a transitive subgroup of $S_6$ of index $6$, and the action of $S_6$ on its six cosets gives an automorphism of $S_6$ that is not inner ([[grp.permutations.outer-automorphism-of-s6]]). For $n \ne 6$, every subgroup of index $n$ of $S_n$ fixes a point ([[grp.permutations.index-n-subgroups]]).

**Techniques.** [[tech.act-on-cosets]], [[tech.identify-by-a-faithful-action-and-order]], [[tech.act-by-conjugation-on-subgroups]], [[tech.orbit-sizes-divide-the-order]], [[tech.conjugate-by-relabelling]].

**Where else.** The count of conjugates as an index is [[grp.sylow.counting]]; part (b) is Proof B of [[grp.sylow.simple-of-order-60]] read in the other direction; transitive subgroups of index $n$ that fix no point are the subject of [[grp.permutations.false-index-n-subgroup-fixes-a-point]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.17 form=compute marking=rule level=1 check=attacked -->
**Exercise 17.** Let $G$ be a simple group of order $60$ and $H$ a subgroup of order $12$. $G$ acts on the left cosets of $H$ by left multiplication. Find (a) the number of points, (b) the kernel of the action, (c) the image, as a subgroup of the symmetric group on those points.

<details>
<summary>Solution</summary>

**Answer.** (a) $5$. (b) $\lbrace e \rbrace$. (c) The whole alternating group $A_5$ on the five cosets.

(a) The number of cosets is $[G : H] = 60/12 = 5$.

(b) The kernel is the core of $H$, a normal subgroup of $G$ contained in $H$ ([[grp.actions.coset-action]]). Since $H \ne G$ and $G$ is simple, it is $\lbrace e \rbrace$.

(c) The image is isomorphic to $G$, so it has order $60$. $G$ has no subgroup of index $2$, so the image consists of even permutations; the even permutations of five points number $60$, so the image is all of them.

**Techniques.** [[tech.act-on-cosets]], [[tech.list-the-possible-kernels]].

**Where else.** This is Step 3 of [[grp.sylow.simple-of-order-60.proof-index-five-subgroup]]; Case 1 of the opening pair is the same action written out in $A_5$; the general form is [[grp.sylow.simple-embeds-in-alternating]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.order-60-and-168.18 form=prove marking=judged level=3 check=attacked -->
**Exercise 18.** Let $|G| = 60$ with $n_5(G) = 6$, and let $P$ be a Sylow $5$-subgroup.

(a) Find $|N_G(P)|$.

(b) Prove that $P$ normalises no subgroup of order $3$, $4$ or $6$.

(c) Deduce, without counting elements, that $G$ has no normal subgroup of order $3$, $4$, $6$ or $12$.

(d) For which order of a normal subgroup prime to $5$ does this argument give nothing, and why?

<details>
<summary>Solution</summary>

(a) $|N_G(P)| = 60/n_5 = 10$.

(b) Let $L$ be a subgroup with $|L| \in \lbrace 3, 4, 6 \rbrace$, and suppose $P$ normalises $L$. Then $PL = LP$, since $P \le N_G(L)$, so $PL$ is a subgroup ([[grp.cosets.product-is-subgroup]]), of order $5|L| \in \lbrace 15, 20, 30 \rbrace$ ([[grp.cosets.product-formula]]), since $P \cap L = \lbrace e \rbrace$ by coprimality. In each case $PL$ has exactly one subgroup of order $5$: order $15$ by [[grp.sylow.order-pq-structure]], order $20$ because $n_5$ divides $4$ and is $1$ modulo $5$, order $30$ by [[grp.sylow.order-30]]. So $P$ is normal in $PL$, and $PL \le N_G(P)$. But $|PL| \ge 15 > 10$. This contradiction proves (b).

(c) A normal subgroup of order $3$, $4$ or $6$ is normalised by $P$, which (b) forbids. A normal subgroup $N$ of order $12$ has a normal Sylow $2$- or $3$-subgroup $M$ ([[grp.sylow.order-12]], part 1), which is the only subgroup of $N$ of its order and so characteristic in $N$, hence normal in $G$ ([[grp.homs.characteristic-subgroup]]), of order $4$ or $3$; that has just been ruled out.

(d) Order $2$. If $|N| = 2$, then $PN$ has order $10$, and $P$ is normal in it; so $PN \le N_G(P)$, which has order $10$, and there is no contradiction. In the proof of [[grp.sylow.order-60-several-sylow-5]] this case is done by passing to $G/N$, of order $30$.

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]], [[tech.show-normal-by-uniqueness]].

**Where else.** Step 2 of [[grp.sylow.order-60-several-sylow-5.proof-orders-of-a-normal-subgroup]] makes the same passage to a characteristic subgroup; enlarging a normaliser to rule out a Sylow number is used in [[grp.sylow.false-every-allowed-count-occurs]]; the product of a subgroup with a normalised one is [[grp.sylow.product-with-normal-p-subgroup]].

</details>

## Techniques in this lesson

- [[tech.identify-by-a-faithful-action-and-order]]: embed a group in $S_n$ by a faithful action and compare orders, and the absence of subgroups of index $2$, to name the image. Here: Step 3 of Proof A and Steps 1 to 3 of Proof B of [[grp.sylow.simple-of-order-60]], and Exercises 11, 12 and 16. Elsewhere: [[grp.sylow.order-12]], [[grp.linear.exceptional-isomorphisms]], [[grp.zoo.s4]].
- [[tech.act-on-cosets]]: act on the cosets of a subgroup to get a homomorphism to a symmetric group whose kernel is the core. Here: Step 0 and Step 3 of Proof A, Step 2 of Proof B, part 1 of [[grp.sylow.simple-168-first-facts]], Exercises 12, 16 and 17. Elsewhere: [[grp.actions.coset-action]], [[grp.sylow.order-12.proof-act-on-cosets]], [[grp.sylow.normal-core-of-a-sylow]].
- [[tech.act-by-conjugation-on-subgroups]]: let the group permute a family of conjugate subgroups. Here: the opening pair, Step 1 of Proof B, part 3 of the theorem on order $168$, Exercises 3 and 16. Elsewhere: [[grp.sylow.counting]], [[grp.sylow.sylow-count-factorial]], [[grp.sylow.conjugacy]].
- [[tech.normalise-a-sylow-intersection]]: study the normaliser of the intersection of two overlapping Sylow subgroups. Here: Step 2 of Proof A of [[grp.sylow.simple-of-order-60]] when $n_2 = 15$, Proof A of [[grp.sylow.order-60-sylow-numbers]], Exercise 9. Elsewhere: [[grp.sylow.sylow-intersection-normaliser]], [[grp.sylow.no-simple-below-60]].
- [[tech.count-elements-until-no-room]]: count elements of prime order until the group overflows. Here: Step 2 of Proof A (forcing two Sylow $2$-subgroups to overlap), Exercises 1 and 9. Elsewhere: [[grp.sylow.order-pqr]], [[grp.sylow.order-p2q]], [[grp.sylow.pair-order-56-and-order-30]].
- [[tech.follow-a-sylow-into-subgroup-or-quotient]]: a Sylow subgroup of $G$ inside a normal subgroup or seen in a quotient. Here: Step 1 of the proof of [[grp.sylow.order-60-several-sylow-5]] (a subgroup of order $5$ of $N$ is a Sylow subgroup of $G$), Exercises 10 and 12. Elsewhere: [[grp.sylow.sylow-of-quotient]], [[grp.sylow.sylow-of-normal-subgroup]], [[grp.sylow.frattini-argument]].
- [[tech.pass-through-a-characteristic-subgroup]]: inside a normal subgroup, a subgroup defined without choices is normal in the whole group. Here: Step 2 of the proof of [[grp.sylow.order-60-several-sylow-5]], Exercise 18. Elsewhere: [[grp.sylow.order-30.proof-count-then-cyclic-15]], [[grp.sylow.normal-sylow-of-normal-subgroup]], [[grp.homs.characteristic-subgroup]].
- [[tech.lift-from-a-quotient]]: solve the problem in $G/N$ and take the preimage. Here: Step 3 of the proof of [[grp.sylow.order-60-several-sylow-5]]. Elsewhere: [[grp.homs.correspondence]], [[grp.pgroups.subgroups-of-every-order]], [[grp.sylow.normal-sylow-index]].
- [[tech.compare-the-order-with-n-factorial]]: a subgroup of index $k$ in a simple group forces $|G|$ to divide $k!$. Here: Step 0 of Proof A, part 1 of the theorem on order $168$, Exercises 6, 8 and 14. Elsewhere: [[grp.sylow.sylow-count-factorial]], [[grp.sylow.prime-power-factorial-test]], [[grp.actions.n-factorial]].
- [[tech.narrow-the-sylow-count]]: list the divisors of the index that are $1$ modulo $p$. Here: every proof, and Exercises 4, 5 and 11. Elsewhere: [[grp.sylow.order-pq]], [[grp.sylow.forced-means-normal]], [[grp.sylow.order-p2q]].
- [[tech.list-the-possible-kernels]]: a homomorphism out of a simple group is injective or trivial. Here: every faithful action in the lesson, and Exercises 7, 8, 12 and 17. Elsewhere: [[grp.permutations.homomorphic-images-of-sn]], [[grp.homs.simple-group]].
- [[tech.count-elements-by-order]]: Exercise 1. Elsewhere: [[grp.sylow.elements-of-order-p]], [[grp.foundations.totient-sum]].
- [[tech.count-two-ways]]: Exercises 3 and 15 count pairs of a subgroup and a normaliser containing it. Elsewhere: [[grp.actions.orbit-counting]], [[grp.cosets.product-formula]].
- [[tech.orbit-sizes-divide-the-order]]: Exercise 3, where the cycle type of an element's action is forced by its fixed points, and Exercise 16(c), where the orbits of a subgroup of $A_6$ of order $60$ must have sizes $5 + 1$ or $6$. Elsewhere: [[grp.actions.class-equation]], [[grp.sylow.counting]].
- [[tech.interpret-the-fixed-points]]: a Sylow subgroup fixed by conjugation is normalised. Exercises 3 and 15. Elsewhere: [[grp.sylow.conjugacy]], [[grp.sylow.containment]].
- [[tech.act-on-normal-subgroup-by-automorphisms]]: Exercise 5, where a subgroup of order $3$ acts on a normal subgroup of order $5$ through a group of order $4$. Elsewhere: [[grp.sylow.order-pq.proof-semidirect-and-aut-of-cyclic]], [[grp.homs.n-over-c]].
- [[tech.distinguish-by-an-invariant]]: the false statements on order $60$ and order $120$ tell groups apart by their numbers of elements of each order and their centres. Elsewhere: [[grp.classification.order-8]], [[grp.classification.order-12]].
- [[tech.conjugate-by-relabelling]]: the opening pair computes the six-point action by applying an element to the entries of a $5$-cycle, Exercise 13 computes $BAB^{-1}$ the same way, and Exercise 16(c) finds the action of $(1\,2)$ on the six Sylow $5$-subgroups of $S_5$ by it. Elsewhere: [[grp.permutations.conjugacy-is-cycle-type]], [[grp.sylow.eg-a5]].
- [[tech.realise-inside-a-concrete-group]]: [[grp.sylow.eg-gl3-f2]] and Exercise 13 compute in $GL_3(\mathbb{F}_2)$ as permutations of seven vectors, and the false statement on order $120$ builds $SL_2(\mathbb{F}_5)$. Elsewhere: [[grp.sylow.eg-affine-maps]], [[grp.sylow.eg-gl2-f3]].
- [[tech.show-normal-by-uniqueness]]: Step 2 of the proof of [[grp.sylow.order-60-several-sylow-5]], Exercises 10 and 18. Elsewhere: [[grp.sylow.normal-iff-unique]], [[grp.sylow.order-pq]].

Exercise 2 uses none of these techniques; it says so and says what it does instead. The two recurring moves of the introduction, that a group with no subgroup of index $2$ maps into $A_n$ and that a simple group acts faithfully whenever it moves a point, are not separate entries in the registry; the first is close to [[tech.track-a-parity-invariant]] and the second is [[tech.list-the-possible-kernels]].

## Connections

- **What the lesson uses.** The Sylow theorems in their collected form ([[grp.sylow.sylow-theorems]]), the count of elements of prime order ([[grp.sylow.elements-of-order-p]]), and the theorems on orders $12$, $15$ and $30$ ([[grp.sylow.order-12]], [[grp.sylow.order-pq-structure]], [[grp.sylow.order-30]]). From other clusters: the action on cosets and its kernel ([[grp.actions.coset-action]]), the sign ([[grp.permutations.sign]]), and for Proof B the simplicity of $A_6$ ([[grp.permutations.an-simple]]). The example of $GL_3(\mathbb{F}_2)$ uses [[grp.sylow.sylow-of-gl]] for its Sylow $2$-subgroups and [[grp.linear.psl-simple]] for its simplicity.
- **What it re-proves.** [[grp.sylow.order-60-several-sylow-5]] gives the simplicity of $A_5$ ([[grp.permutations.a5-simple]]) without conjugacy classes; the proof is written out above as [[grp.permutations.a5-simple.proof-six-sylow-5-subgroups]].
- **What it specialises.** Proof A of [[grp.sylow.simple-of-order-60]] is the case of equal orders of the embedding in $A_n$ of a simple group that has a proper subgroup of index $n$ and no subgroup of index $2$ ([[grp.sylow.simple-embeds-in-alternating]]), which the lesson on orders below $60$ states in general.
- **What uses it.** The planned proof that $PSL_2(\mathbb{F}_5) \cong A_5$ by simplicity and order ([[grp.linear.psl2-f5-is-a5]]); the list of simple groups of order at most $200$ ([[grp.classification.simple-up-to-200]]), which needs both the uniqueness at $60$ and, at $168$, the facts proved here as a start; and the mixed sheet of this cluster.
- **What it illuminates.** [[grp.sylow.eg-gl3-f2]] shows every part of [[grp.sylow.simple-168-first-facts]] in one group, the simple group of order $168$ of the zoo ([[grp.zoo.psl2-f7]]); that this group is also $PSL_2(\mathbb{F}_7)$ is [[grp.linear.psl2-f7-is-gl3-f2]].
- **What it is easily confused with.** Order $60$ alone does not give $A_5$ ([[grp.sylow.false-order-60-means-a5]]); several Sylow $5$-subgroups give simplicity only in order $60$ ([[grp.sylow.false-several-sylow-5-means-simple]]); and six Sylow $5$-subgroups do not pin down a group of order $120$ ([[grp.sylow.false-six-sylow-5-in-order-120]]), for the same reason that $SL_2(\mathbb{F}_5)$ is not $S_5$ ([[grp.linear.false-sl2-f5-is-s5]]).

## Check record

**Attack, round 1 (5 December 2026).** One attacking agent, given only this lesson file, read all of it: the front matter, the introduction, every unit, the techniques and the connections. It re-derived every proof and every solution by hand, checked the proofs for circular dependence and found none, and recomputed every number with its own code (permutations, Cayley tables and $3 \times 3$ matrices over $\mathbb{F}_2$) in $A_5$, $A_6$, $S_5$, $S_6$, $GL_3(\mathbb{F}_2)$, $SL_2(\mathbb{F}_5)$, $A_5 \times C_2$, $C_{60}$, $D_{30}$, $A_4 \times C_5$, $S_3 \times C_{10}$, $D_5 \times C_6$ and the affine group of order $55$. It found no wrong number and no invalid step in a main proof. It raised $13$ objections: $2$ errors, $2$ gaps, $6$ unclear, $3$ nits. Each was checked again by the writer before it was answered.

1. *Error*, [[grp.sylow.simple-of-order-60.proof-six-sylow-5-subgroups]]: the "general principle" in the comparison of the two proofs omitted hypotheses; $C_2$ is simple, its subgroup $\lbrace e \rbrace$ has index $2$, and $C_2$ does not embed in $A_2$. Accepted. The principle now says exactly what it needs: a simple group with a proper subgroup of index $n$ and no subgroup of index $2$ (every non-abelian simple group qualifies) embeds in $A_n$, and is $A_n$ when its order is $n!/2$; the paragraph says where each hypothesis is used and gives $C_2$ as the witness. The same omission in the front-matter connection to [[grp.sylow.simple-embeds-in-alternating]] and in the Connections section was corrected the same way.
2. *Unclear*, same unit: the sentence on order $360$ misdescribed Exercise 11. Accepted. It now says that Step 1 alone shows a simple group of order $360$ with six Sylow $5$-subgroups would be $A_6$, which has $36$, so there is none.
3. *Error*, front matter: the reasons for [[grp.sylow.order-30]] and [[grp.homs.correspondence]] named Step 2 where Step 3 was meant, and the first omitted Exercise 18. Accepted and corrected; the reason for [[grp.sylow.order-30]] now names Steps 1 and 3, the false statement on several Sylow $5$-subgroups and Exercises 12 and 18.
4. *Nit*, front matter: several prerequisites cited in proofs and solutions were not in `assumes`, and some reasons were incomplete. Accepted. Added [[grp.sylow.conjugacy]], [[grp.sylow.counting]], [[grp.cosets.lagrange]], [[grp.sylow.order-pq]], [[grp.cosets.product-is-subgroup]] and [[grp.foundations.subgroups-of-cyclic]], and, for the new solution of Exercise 16(c), [[grp.actions.orbit-stabiliser]] and [[grp.actions.transitive-is-coset-action]]; completed the reasons for [[grp.sylow.elements-of-order-p]] and [[grp.sylow.order-pq-structure]].
5. *Unclear*, [[grp.sylow.simple-of-order-60.proof-index-five-subgroup]]: "If any two ... met only in $e$" could be read as "some two". Accepted; now "If every two".
6. *Unclear*, [[x.grp.sylow.order-60-and-168.01]]: the same ambiguity in part (c). Accepted; now "every two different Sylow $2$-subgroups meet only in $e$".
7. *Gap*, [[x.grp.sylow.order-60-and-168.04]]: the claim that every allowed value of $n_2$ occurs had no witness for $3$. Accepted. The solution now lists a witness for each of $1, 3, 5, 15$, with a proof that $S_3 \times C_{10}$ has exactly three Sylow $2$-subgroups; the script asserts it.
8. *Gap*, [[x.grp.sylow.order-60-and-168.16]]: part (c) sketched a proof through automorphisms of $S_6$, applied to an automorphism of $A_6$, without the facts linking the two. Accepted, but not fixed in the way proposed. The attacker proposed citing that every automorphism of $A_6$ extends to $S_6$; that statement is not in the library's plan, so it was not used. Part (c) now has a complete proof that works inside $S_6$ and $A_6$: a subgroup $J$ of order $60$ has orbits $5 + 1$ or $6$; if it fixes a point it is a point stabiliser; if it is transitive, its point stabilisers have order $10$, every subgroup of order $10$ of a copy of $A_5$ is the normaliser of a Sylow $5$-subgroup and they are all conjugate, so an isomorphism $J \to K$ is induced by a permutation $\sigma$ of the six points; and $\sigma$ can be taken even because the odd permutation $\tau = (1\,6)(2\,4)(3\,5)$, the action of $(1\,2) \in S_5$, normalises $K$. Nothing is claimed about automorphisms of $A_6$. The script asserts each concrete step.
9. *Unclear*, [[x.grp.sylow.order-60-and-168.08]]: line E stated a false general claim about permutations of order $21$. Accepted; line E now speaks of permutations of eight points and says why cycles of length $14$ and $21$ do not fit. The answer is unchanged.
10. *Unclear*, [[grp.sylow.order-60-several-sylow-5.proof-orders-of-a-normal-subgroup]]: the *Idea* said every normal subgroup of order prime to $5$ lifts to one of the first kind, which fails for order $12$. Accepted; the *Idea* now separates order $12$ (pass to a characteristic subgroup) from orders $2, 3, 4, 6$ (lift from the quotient).
11. *Nit*, [[grp.sylow.false-order-60-means-a5]]: "$A_5$ has none of order $4$" did not separate $A_5$ from $A_4 \times C_5$ or $D_{30}$, and "the first step of both proofs" misdescribed Proof A. Accepted; the sentence now compares the sets of element orders, and the failure paragraph says where each proof uses simplicity.
12. *Unclear*, Check record and the marks of Exercises 9 and 17: the `script` mark claimed more than a script can check for an exercise about an arbitrary group. Accepted. Exercises 1, 9 and 17 are about an arbitrary group of order $60$; the script checks only their arithmetic (Exercises 1 and 9) or the instance $A_5$ (Exercise 17), so they no longer carry `script`. Exercise 1 was not named in the objection but has the same character.
13. *Nit*, introduction: the reason given for $n_p \ne 1$ was non-commutativity. Accepted; the introduction now says that $60$ and $168$ are not prime powers, so a Sylow subgroup is proper and non-trivial.

No objection was rejected and none is open; no unit is disputed.

**Changed after round 1.** Units whose text changed: [[grp.sylow.order-60-several-sylow-5.proof-orders-of-a-normal-subgroup]], [[grp.sylow.simple-of-order-60.proof-index-five-subgroup]], [[grp.sylow.simple-of-order-60.proof-six-sylow-5-subgroups]], [[grp.sylow.false-order-60-means-a5]], [[x.grp.sylow.order-60-and-168.01]], [[x.grp.sylow.order-60-and-168.04]], [[x.grp.sylow.order-60-and-168.08]] and [[x.grp.sylow.order-60-and-168.16]]. Outside the units, the front matter, the introduction, the Techniques and Connections sections and this record changed. These changes were examined in round 2, below. Every unit is marked `attacked` because round 1 examined every unit and round 2 re-examined the eight changed units.

**Attack, round 2 (5 December 2026).** A fresh attacking agent, given only this lesson file, read the front matter, the introduction, this record, the eight units changed after round 1 (including every unit where round 1 found an error or a gap), the Techniques and Connections sections, and the units that depend on them: [[grp.sylow.false-several-sylow-5-means-simple]], [[grp.sylow.order-60-sylow-numbers.proof-narrow-and-normalise]] and Exercises 9, 12 and 17. It re-derived every step by hand and recomputed with its own permutation code the numbering of the six Sylow $5$-subgroups, the worked conjugation and the displayed images, the properties of $K$, the permutation $\tau$ and the homomorphism $\Phi$; it found by search that $A_6$ has exactly twelve subgroups of order $60$ in two classes of six, and ran the construction of $\sigma$ in Exercise 16(c) for all $720$ pairs of a conjugate $J$ of $K$ and an isomorphism $J \to K$. It confirmed that all four errors and gaps of round 1 are resolved and that the counts of round 1 are right, and found no wrong number and no invalid step. It raised $4$ objections: $0$ errors, $0$ gaps, $1$ unclear, $3$ nits. Each was checked again by the writer before it was answered.

1. *Unclear*, [[grp.sylow.simple-of-order-60.proof-six-sylow-5-subgroups]]: the general principle was said to need "exactly these hypotheses", which claims too much, since the argument uses simplicity only to make the core of the subgroup trivial; and "neither hypothesis can be dropped" was supported by a witness for one hypothesis only. Accepted. The paragraph now says the principle "uses" these hypotheses, adds the witness for simplicity ($A_4$ has no subgroup of index $2$, since it has no subgroup of order $6$, and its normal subgroup $V_4$ has index $3$, but $A_4$ does not embed in $A_3$), and says that what the argument uses of simplicity is only that the subgroup contains no non-trivial normal subgroup of $G$. [[grp.permutations.a4-no-subgroup-of-order-6]] was added to `assumes`, and the script asserts the two witnesses.
2. *Nit*, front matter: several reasons in `assumes` left out places where the prerequisite is cited. Accepted. The reason for [[grp.sylow.conjugacy]] now names Exercise 4; that for [[grp.sylow.eg-a5]] Exercises 2 and 4; that for [[grp.actions.coset-action]] part 1 of the proof on order $168$, Proof B of the Sylow numbers and Exercises 12 and 17; that for [[grp.sylow.sylow-count-factorial]] line C of Exercise 8; and that for [[grp.sylow.normal-iff-unique]] Exercise 16(c), which now also cites it at the step from $n_5(L) = 1$ to a normal subgroup of order $5$.
3. *Nit*, [[x.grp.sylow.order-60-and-168.16]]: part (c) needed $K$ to be transitive but said only that it moves every point, leaving the step to the reader. Accepted. The sentence now says that $K$ fixes no point, so by the *Orbits* paragraph applied to $K$ it is transitive, and its point stabilisers have order $10$; the script asserts that $K$ is transitive with point stabilisers of order $10$.
4. *Nit*, Techniques: the entry for [[tech.identify-by-a-faithful-action-and-order]] said "both steps of Proof B", which has three steps. Accepted; it now says "Steps 1 to 3 of Proof B".

No objection was rejected and none is open; no unit is disputed. Over both rounds there were $17$ objections ($2$ errors, $2$ gaps, $7$ unclear, $6$ nits), all answered.

**Changed after round 2.** Units whose text changed: [[grp.sylow.simple-of-order-60.proof-six-sylow-5-subgroups]] (the comparison paragraph that follows the proof) and [[x.grp.sylow.order-60-and-168.16]]. Outside the units, the front matter (the reasons named in objection 2, the new entry in `assumes` and `checks.attack`), the Techniques section and this record changed. There is no third round: these edits have not been re-examined by an attacker, and the `attacked` mark on the two changed units refers to their text as round 2 read it.

**Script.** `checks/order_60_and_168.py` builds every group it uses from scratch, as Cayley tables of permutations stored as tuples with the lesson's convention (the right factor acts first), of matrices over $\mathbb{F}_2$ and $\mathbb{F}_5$, of affine maps, or of pairs; it does not rely on sympy's convention for multiplying permutations, and uses sympy only for divisors. It asserts:

- for [[grp.sylow.pair-sylow-2-and-sylow-5-in-a5]]: the five subgroups $V_i$ are the Sylow $2$-subgroups of $A_5$ and $gV_ig^{-1} = V_{g(i)}$ for all $g$ and $i$; the stabiliser of $V_5$; the labelling of the six Sylow $5$-subgroups by words $abc$ and the worked conjugation by $s$; the three displayed images; that the six-point action is faithful, even and transitive and contains no $3$-cycle; and the cycle type of the image of every element, by order;
- the arithmetic of the proofs of [[grp.sylow.order-60-several-sylow-5]], [[grp.sylow.order-60-sylow-numbers]] and [[grp.sylow.simple-168-first-facts]] (the allowed Sylow numbers, the factorials, the possible orders of $N$ and of $M$, the element counts, and that no permutation of $8$ points has order $21$), and, as instances, the Sylow numbers and normalisers of $A_5$ and the absence of subgroups of index $2$, $3$, $4$ in $A_5$;
- instances of both proofs of [[grp.sylow.simple-of-order-60]]: the action of $A_5$ on the cosets of $N(V_5)$ is faithful and even; $A_6$ is simple, acts faithfully and evenly on the six cosets of the image $K$, and carries $K$ onto a point stabiliser; and, for the comparison after Proof B, the witnesses $C_2$ (simple, $\lbrace e \rbrace$ of index $2$, $A_2$ trivial) and $A_4$ (not simple, no subgroup of order $6$, $V_4$ normal of index $3$, order larger than that of $A_3$);
- every number in [[grp.sylow.eg-gl3-f2]]: the order $168$, that matrix product is composition, that every determinant is $1$ and $I$ is the only scalar matrix, the census $1, 21, 56, 42, 48$, the Sylow numbers $8, 28, 21$ and the normaliser orders $21, 6, 8$, the permutations $A$ and $B$, $BAB^{-1} = A^2$, the unitriangular Sylow $2$-subgroup and its element orders, the stabiliser of order $24$, simplicity by normal closures, faithfulness of the action on the eight Sylow $7$-subgroups, and that each Sylow $3$-subgroup lies in exactly two of the eight normalisers;
- the witnesses of the three false statements: $C_{60}$, $A_4 \times C_5$ and $D_{30}$ (order $60$, $n_5 = 1$, not simple, the sets of element orders, $16$ elements of order $60$ in $C_{60}$); the affine group of order $55$ ($n_5 = 11$, $n_{11} = 1$) and the arithmetic showing no smaller order other than $30$ allows $n_5 > 1$; $S_5$, $SL_2(\mathbb{F}_5)$ (also as permutations of the $24$ non-zero vectors) and $A_5 \times C_2$, with $n_5 = 6$ and normalisers of order $20$; $25$, $1$ and $31$ elements of order $2$; centres of orders $1, 2, 2$, kernels of the six-point action of orders $1, 2, 2$, and an odd image for $S_5$;
- the answers of Exercises 3, 4, 13 and 16: for Exercise 4, the fifteen Sylow $2$-subgroups of $D_{30}$ as described and the three of $S_3 \times C_{10}$; for Exercise 16, that $A_6$ has exactly twelve subgroups of order $60$, each simple with the element orders of $A_5$ and its own normaliser, in two classes of six, the point stabilisers and the conjugates of $K$; that each has orbits $5 + 1$ or $6$, with point stabilisers of order $10$ when transitive; that $K$ moves every point and is transitive, with point stabilisers of order $10$; that the subgroups of order $10$ of $A_5$ are the six normalisers of Sylow $5$-subgroups, all conjugate; that $(1\,2)$ acts on the six subgroups as $\tau = (1\,6)(2\,4)(3\,5)$, sending $abc$ to $cba$, which is odd and normalises $K$; that the class of $K$ under $S_6$ equals its class under $A_6$; and that the image of $S_5$ is transitive of index $6$;
- the arithmetic of Exercises 1, 8 (line E) and 9, and instances behind Exercises 2, 5, 6, 7, 10, 11, 12, 14, 15, 17 and 18: the five subgroups of order $12$ of $A_5$ are the normalisers $N(V_i)$, each with the census of $A_4$; $n_5(A_6) = 36$ and $A_6$ has $144$ elements of order $5$; the image of $S_5$ in $S_6$ and $S_6$ acting faithfully on its cosets; that $GL_3(\mathbb{F}_2)$ has no elements of order $14$ or $21$ and no subgroup of order $56$; that the action of $A_5$ on five cosets is faithful with image $A_5$; and that in $A_5$ no Sylow $5$-subgroup normalises a subgroup of order $3$ or $4$.

The script prints one line per unit checked and finishes in about two seconds.

**What the marks mean, and what nothing checks.** Units marked `script` (the pair, the example of $GL_3(\mathbb{F}_2)$, the three false statements, and Exercises 3, 4, 13 and 16) are about named groups, and every concrete claim in them is asserted. The theorems, the proofs and the other exercises carry `attacked` only: the script checks instances and arithmetic behind them, which does not earn the mark, and nothing but the attack checks their arguments. In particular, Exercises 1, 9 and 17 are about an arbitrary group of order $60$, and the script checks only their arithmetic or the instance $A_5$; nothing checks the general arguments of Proofs A and B, the proof for order $168$, or the counting argument of Exercise 15 for an arbitrary simple group of order $168$. The simplicity of $GL_3(\mathbb{F}_2)$ is cited and also confirmed by the script for that one group; the uniqueness of the simple group of order $168$ is not claimed.
