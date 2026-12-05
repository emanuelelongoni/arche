---
id: lesson.grp.pgroups.normal-meets-centre
title: Normal subgroups meet the centre
cluster: grp.pgroups
state: draft
assumes:
  - id: grp.pgroups.p-group
    reason: Every statement is about a finite group whose order is a power of the prime p.
  - id: grp.pgroups.centre-nontrivial
    reason: Proof B of the main theorem starts from a central element of order p in every non-trivial p-group; statement 3 of the theorem on minimal normal subgroups and the solutions of Exercises 5, 8, 11 and 16 use that the centre is not trivial.
  - id: grp.pgroups.class-sizes-powers-of-p
    reason: Proof A of the main theorem uses that every conjugacy class of a p-group has p-power size, and size 1 exactly for central elements; the solution of Exercise 17(b) uses the p-power sizes to read the class count modulo p - 1.
  - id: grp.pgroups.order-p-squared
    reason: Proof A of the theorem on normal subgroups of order p^2 uses that such a subgroup is abelian, and so do the solutions of Exercises 2(b) and 11(a) and the second proof in Exercise 5.
  - id: grp.pgroups.order-p-squared-classification
    reason: Proof A of the theorem on normal subgroups of order p^2 treats the two groups of order p^2 separately.
  - id: grp.actions.fixed-point-congruence
    reason: The remark after Proof A of the main theorem repackages the count as a fixed-point congruence.
  - id: grp.actions.orbit-stabiliser
    reason: Proof B of the theorem on normal subgroups of order p^2 turns the size of a conjugacy class into the index of a centraliser, and the solution of Exercise 15(c) finds the size of an orbit from its stabiliser.
  - id: grp.cosets.lagrange
    reason: Used throughout to say that a subgroup of a p-group has p-power order, and that a subgroup of prime order has no proper non-trivial subgroup.
  - id: grp.cosets.normal-subgroup
    reason: Proof A of the main theorem uses that a normal subgroup contains every conjugate of each of its elements.
  - id: grp.cosets.centre
    reason: The centre is the subject of every statement.
  - id: grp.cosets.centraliser
    reason: The theorems on normal subgroups of order p^2 and on maximal normal abelian subgroups are about the centraliser of a subgroup.
  - id: grp.cosets.quotient-group
    reason: Proof B of the main theorem, Proof B of the theorem on normal subgroups of order p^2, the proof on maximal normal abelian subgroups and the solutions of Exercises 4, 11(a) and 14 all pass to a quotient group.
  - id: grp.homs.correspondence
    reason: The image of a normal subgroup in a quotient is normal, and a subgroup or normal subgroup of a quotient pulls back to one of G; used in Proof B of the main theorem, Proof B of the theorem on normal subgroups of order p^2, the proof on maximal normal abelian subgroups and the solutions of Exercises 4, 11(a) and 14.
  - id: grp.homs.n-over-c
    reason: Proof B on normal subgroups of order p, Proof A on normal subgroups of order p^2, the theorem on maximal normal abelian subgroups and the solutions of Exercises 7, 12 and 13(d) embed a quotient G/C_G(N) in Aut(N).
  - id: grp.homs.aut-of-cyclic
    reason: Proof B on normal subgroups of order p uses |Aut(C_p)| = p - 1, Proof A on normal subgroups of order p^2 uses |Aut(C_(p^2))| = p(p - 1), and the solutions of Exercises 7, 11(b), 13(d) and 18 use the order of the automorphism group of a cyclic group.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The theorem on minimal normal subgroups uses that a cyclic group has exactly one subgroup of each order dividing its order.
  - id: grp.actions.smallest-prime-index
    reason: The solutions of Exercise 4 and of the first proof in Exercise 5 use that a subgroup whose index is the smallest prime dividing the order is normal.
  - id: grp.pgroups.centre-index-at-least-p-squared
    reason: The solutions of Exercises 5 and 16(a) use that G/Z(G) is not of order p, to find the order of the centre of a non-abelian group of order p^3.
  - id: grp.cosets.product-is-subgroup
    reason: The second proof in Exercise 5 uses that HZ(G) is a subgroup because Z(G) is central.
  - id: grp.cosets.product-formula
    reason: The second proof in Exercise 5 uses the formula for the order of a product HK of two subgroups to find the order of HZ(G).
  - id: grp.pgroups.subgroups-of-order-p-squared-group
    reason: The solution of Exercise 4 uses that C_p x C_p has exactly p + 1 subgroups of order p.
  - id: grp.abelian.finite-structure
    reason: The solutions of Exercises 13(b) and 18 write a finite abelian p-group as a product of cyclic groups.
  - id: grp.cosets.index-two-normal
    reason: The solution of Exercise 16 uses that a subgroup of index 2 is normal.
  - id: grp.actions.coset-action
    reason: The solution of Exercise 15(b) uses that the kernel of the action on the left cosets of H is the intersection of the conjugates of H.
  - id: grp.linear.order-of-gl
    reason: The solution of Exercise 18 counts the automorphisms of C_p^3 as the invertible 3 x 3 matrices over F_p.
  - id: grp.classification.order-up-to-15
    reason: The false statement on finite groups in general uses the list of groups of order less than 12 to say that no smaller witness exists.
  - id: grp.nilpotent.finite-characterisation
    reason: Only the paragraph comparing the two proofs of the main theorem uses it, to say that every non-trivial quotient of a finite nilpotent group has non-trivial centre.
techniques: [tech.build-normal-subgroups-from-classes, tech.act-by-conjugation-on-elements, tech.count-fixed-points-mod-p, tech.interpret-the-fixed-points, tech.induct-through-the-centre, tech.work-in-a-quotient, tech.lift-from-a-quotient, tech.translate-into-commutator-language, tech.act-on-normal-subgroup-by-automorphisms, tech.count-by-successive-choices, tech.choose-an-extremal-object, tech.take-a-self-centralising-normal-subgroup, tech.find-a-central-element-in-a-normal-subgroup, tech.use-the-smallest-prime-divisor, tech.count-elements-by-order, tech.do-linear-algebra-over-fp, tech.pin-down-a-map-by-generator-images, tech.act-on-cosets, tech.search-the-small-groups-first, tech.tabulate-and-guess]
connections:
  - from: grp.pgroups.normal-meets-centre
    rel: generalises
    to: grp.pgroups.centre-nontrivial
    reason: Taking N = G in the theorem gives that a non-trivial finite p-group has non-trivial centre.
  - from: grp.pgroups.normal-meets-centre.proof-union-of-classes
    rel: same-idea-as
    to: grp.pgroups.centre-nontrivial.proof-class-equation
    reason: Both write a set (N, or G) as a union of conjugacy classes of G, note that the non-central classes have sizes divisible by p, and read off that p divides the number of central elements in the set.
  - from: grp.pgroups.normal-meets-centre.proof-induction-through-central-quotient
    rel: uses
    to: grp.pgroups.centre-nontrivial
    reason: The proof needs a central element of order p in every non-trivial p-group, including the quotients met in the induction.
  - from: grp.pgroups.normal-of-order-p-central.proof-automorphisms-of-c-p
    rel: same-idea-as
    to: grp.actions.smallest-prime-index
    reason: Both bound the image of a homomorphism out of G by the order of a target group (Aut(C_p), of order p - 1, here; S_p there) that shares too few prime factors with |G| for the image to be large.
  - from: grp.pgroups.maximal-normal-abelian-self-centralising
    rel: uses
    to: grp.pgroups.normal-meets-centre
    reason: The proof applies the main theorem to the normal subgroup C_G(A)/A of G/A.
  - from: grp.pgroups.maximal-normal-abelian-self-centralising
    rel: same-idea-as
    to: grp.nilpotent.fitting-self-centralising
    reason: Both produce a normal subgroup that contains its own centraliser, so that the quotient by it acts faithfully on it by conjugation.
  - from: grp.pgroups.normal-subgroups-around-a-normal-subgroup
    rel: uses
    to: grp.pgroups.normal-meets-centre
    reason: Its proof chooses the central element of order p inside the given normal subgroup, which the main theorem provides.
  - from: grp.pgroups.order-p-fourth-abelian-subgroup
    rel: uses
    to: grp.pgroups.normal-of-order-p-squared
    reason: Its proof adjoins to a normal subgroup of order p^2 an element of its centraliser, which has index at most p.
  - from: grp.pgroups.normal-abelian-subgroup-bound
    rel: uses
    to: grp.pgroups.maximal-normal-abelian-self-centralising
    reason: The bound comes from embedding G/A in Aut(A) for a maximal normal abelian subgroup A.
checks:
  scripts: [checks/normal_meets_centre.py]
  attack: {date: 2026-12-05, objections: 14, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 3 changed units, the front matter, the Techniques entry on quotients and the Check record"}
---

# Normal subgroups meet the centre

Throughout, $p$ is a prime and a *$p$-group* is a finite group whose order is a power of $p$ ([[grp.pgroups.p-group]]). For a subset $S$ of a group $G$, the centraliser $C_G(S)$ is the set of elements of $G$ that commute with every element of $S$ ([[grp.cosets.centraliser]]). The commutator of $x$ and $y$ is $[x, y] = x^{-1} y^{-1} x y$; it is $e$ exactly when $x$ and $y$ commute.

## Two cases first

<!-- unit: kind=pair id=grp.pgroups.pair-normal-subgroups-of-d4-and-heisenberg check=attacked,script -->
**Two groups, sorted by which subgroups contain the centre.**

*Case 1: $D_4$.* Let $D_4$ be the group of order $8$ generated by $r$ of order $4$ and $s$ of order $2$ with $s r s^{-1} = r^{-1}$. Its elements are $r^k$ and $r^k s$ for $k = 0, 1, 2, 3$. From $s r^k s^{-1} = r^{-k}$ and $r s r^{-1} = r^2 s$ the conjugacy classes are

$$\lbrace e \rbrace,\quad \lbrace r^2 \rbrace,\quad \lbrace r, r^3 \rbrace,\quad \lbrace s, r^2 s \rbrace,\quad \lbrace rs, r^3 s \rbrace ,$$

so the centre is $Z(D_4) = \lbrace e, r^2 \rbrace$. The subgroups of order $2$ are $\langle r^2 \rangle$, $\langle s \rangle$, $\langle rs \rangle$, $\langle r^2 s \rangle$ and $\langle r^3 s \rangle$. Only $\langle r^2 \rangle$ is normal: conjugating $s$ by $r$ gives $r^2 s$, which is not in $\langle s \rangle$, and the same happens for the other three reflections. The subgroups of order $4$ are $\langle r \rangle$, $\langle s, r^2 \rangle = \lbrace e, r^2, s, r^2 s \rbrace$ and $\langle rs, r^2 \rangle = \lbrace e, r^2, rs, r^3 s \rbrace$; each has index $2$, so each is normal. So the normal subgroups of $D_4$ are

$$1,\quad \langle r^2 \rangle,\quad \langle r \rangle,\quad \langle s, r^2 \rangle,\quad \langle rs, r^2 \rangle,\quad D_4 ,$$

and every one of them except $1$ contains $r^2$. The subgroup $\langle s \rangle$, which is not normal, does not.

*Case 2: the Heisenberg group of order $27$.* Let $H_3$ be the group of upper triangular $3 \times 3$ matrices over the field $\mathbb{F}_3$ with ones on the diagonal ([[grp.zoo.heisenberg-p]]). Write $(a, b, c)$ for the matrix with $a$ in place $(1,2)$, $b$ in place $(2,3)$ and $c$ in place $(1,3)$. Multiplying matrices gives

$$(a, b, c)(a', b', c') = (a + a',\ b + b',\ c + c' + a b') ,$$

and from this, conjugating $x = (a, b, c)$ by $g = (a', b', c')$ gives $g x g^{-1} = (a,\ b,\ c + a' b - a b')$. So $x$ is central exactly when $a = b = 0$: the centre is $Z = \lbrace (0, 0, c) : c \in \mathbb{F}_3 \rbrace$, of order $3$. If $(a, b) \ne (0, 0)$, the conjugates of $x$ are the three elements $(a, b, c + t)$ with $t \in \mathbb{F}_3$, so the class equation is $27 = 1 + 1 + 1 + 3 \cdot 8$. Every non-identity element has order $3$, since $(a, b, c)^3 = (3a, 3b, 3c + 3ab) = (0, 0, 0)$.

- *Subgroups of order $3$.* There are $26 / 2 = 13$: each contains two non-identity elements. One of them is $Z$. For any other, $\langle x \rangle = \lbrace e, x, x^2 \rbrace$ with $x = (a, b, c)$, $(a, b) \ne (0, 0)$: it contains the conjugate $(a, b, c + 1)$ of $x$ only if that equals $x$ or $x^2 = (2a, 2b, 2c + ab)$, and neither holds. So the other twelve are not normal, and each meets $Z$ only in $e$.
- *Subgroups of order $9$.* For each of the four lines $\ell$ through the origin in $\mathbb{F}_3^2$, the set $K_\ell = \lbrace (a, b, c) : (a, b) \in \ell \rbrace$ is a subgroup of order $9$. It is normal, because conjugation changes only the third entry, and it contains $Z$. Exercise 4 shows that these are all the subgroups of order $9$.

**Prompt.** In each group, compare the normal subgroups with the subgroups that are not normal: which of them contain a non-identity central element? Write the class equation of each group and look at how a normal subgroup is built from conjugacy classes. Why might the answer depend on the classes, and not on anything special about these two groups?

<details>
<summary>What the two cases share</summary>

In both groups every normal subgroup other than $1$ contains a non-identity central element, and here, because the centre has prime order, it contains the whole centre. Subgroups that are not normal, such as $\langle s \rangle$ in $D_4$ or $\langle (1, 0, 0) \rangle$ in $H_3$, can miss the centre.

The reason is in the class equations. A normal subgroup contains, with each of its elements, the whole conjugacy class of that element, so it is a union of classes. In $D_4$ the classes have sizes $1$ and $2$; in $H_3$ they have sizes $1$ and $3$. A normal subgroup of $D_4$ of order $4$ is $\lbrace e \rbrace$ together with classes of sizes $1$ or $2$ adding up to $3$, so it must use an odd number of classes of size $1$ besides $\lbrace e \rbrace$, and so at least one. In $H_3$ a normal subgroup of order $9$ is $\lbrace e \rbrace$ together with classes adding up to $8$, which is not a multiple of $3$, so it must contain central elements other than $e$. Only the facts that the order is a power of $p$ and that the classes have $p$-power sizes were used. That is the theorem of this lesson.

</details>

## Statements

<!-- unit: kind=theorem id=grp.pgroups.normal-meets-centre check=attacked -->
**Theorem (normal subgroups meet the centre).** Let $G$ be a finite $p$-group and let $N$ be a normal subgroup of $G$ with $N \ne 1$. Then $N \cap Z(G) \ne 1$. More precisely, $p$ divides $|N \cap Z(G)|$.

All three hypotheses are used: that $N$ is normal (so that it is a union of conjugacy classes), that $G$ is a $p$-group (so that every non-central class has size divisible by the one prime $p$), and that $G$ is finite. Dropping any one of them makes the statement false; see the false statements below.

<!-- unit: kind=theorem id=grp.pgroups.normal-of-order-p-central check=attacked -->
**Corollary (a normal subgroup of order $p$ is central).** Let $G$ be a finite $p$-group and $N$ a normal subgroup of $G$ of order $p$. Then $N \le Z(G)$.

<!-- unit: kind=theorem id=grp.pgroups.minimal-normal-order-p check=attacked -->
**Theorem (minimal normal subgroups).** Let $G$ be a non-trivial finite $p$-group. A *minimal normal subgroup* of $G$ is a normal subgroup $M \ne 1$ such that the only normal subgroups of $G$ contained in $M$ are $1$ and $M$.

1. The minimal normal subgroups of $G$ are exactly the subgroups of order $p$ of $Z(G)$.
2. Every normal subgroup $N \ne 1$ of $G$ contains a minimal normal subgroup of $G$.
3. If $Z(G)$ is cyclic, then $G$ has exactly one minimal normal subgroup, and every normal subgroup $N \ne 1$ of $G$ contains it.

<!-- unit: kind=theorem id=grp.pgroups.normal-of-order-p-squared check=attacked -->
**Theorem (normal subgroups of order $p^2$).** Let $G$ be a finite $p$-group and $N$ a normal subgroup of $G$ of order $p^2$. Then $N$ is abelian, and the index $[G : C_G(N)]$ is $1$ or $p$. It is $1$ exactly when $N \le Z(G)$.

<!-- unit: kind=theorem id=grp.pgroups.maximal-normal-abelian-self-centralising check=attacked -->
**Theorem (a maximal normal abelian subgroup is its own centraliser).** Let $G$ be a finite $p$-group. Call a subgroup $A$ of $G$ a *maximal normal abelian subgroup* if $A$ is normal in $G$ and abelian, and no normal abelian subgroup of $G$ contains $A$ strictly. One exists, since $1$ is normal and abelian and $G$ is finite. For such an $A$:

1. $C_G(A) = A$;
2. $G/A$ is isomorphic to a subgroup of $\mathrm{Aut}(A)$;
3. no abelian subgroup of $G$, normal or not, contains $A$ strictly.

Conversely, in any group $G$, a normal subgroup $A$ with $C_G(A) = A$ is abelian and is a maximal normal abelian subgroup.

Only statements 1 to 3 use that $G$ is a $p$-group, and only through the main theorem applied to $G/A$.

## Proofs

<!-- unit: kind=proof id=grp.pgroups.normal-meets-centre.proof-union-of-classes of=grp.pgroups.normal-meets-centre check=attacked -->
**Proof A of the main theorem: a normal subgroup is a union of conjugacy classes.**

*Idea.* Count the elements of $N$ class by class. The classes of size $1$ inside $N$ are exactly the elements of $N \cap Z(G)$, and every other class has size divisible by $p$; since $|N|$ is divisible by $p$, so is $|N \cap Z(G)|$.

Let $|G| = p^n$. For $x \in N$ and $g \in G$, the conjugate $g x g^{-1}$ lies in $N$ because $N$ is normal ([[grp.cosets.normal-subgroup]]). So the conjugacy class of every element of $N$ lies inside $N$. The conjugacy classes of $G$ partition $G$, so $N$ is the disjoint union of the classes of $G$ that it meets.

By [[grp.pgroups.class-sizes-powers-of-p]], every class has size $p^k$ for some $k \ge 0$. A class $\lbrace g x g^{-1} : g \in G \rbrace$ has size $1$ exactly when $g x g^{-1} = x$ for every $g$, that is when $x \in Z(G)$. So the classes of size $1$ inside $N$ are the singletons $\lbrace x \rbrace$ with $x \in N \cap Z(G)$, and every other class inside $N$ has size divisible by $p$. Adding up,

$$|N| = |N \cap Z(G)| + \sum_{i} |K_i| ,$$

where $K_1, K_2, \dots$ are the classes of size greater than $1$ inside $N$. By Lagrange's theorem ([[grp.cosets.lagrange]]), $|N|$ divides $p^n$, and $|N| > 1$, so $p$ divides $|N|$. Each $|K_i|$ is divisible by $p$. Hence $p$ divides $|N \cap Z(G)|$. Since $e \in N \cap Z(G)$, this number is at least $1$, so it is at least $p$, and $N \cap Z(G) \ne 1$. $\blacksquare$

*Uses.* [[grp.cosets.normal-subgroup]], [[grp.pgroups.class-sizes-powers-of-p]], [[grp.cosets.lagrange]].
*Packaging.* Direct: a count.

*The same count as a fixed-point congruence.* Because $N$ is normal, $G$ acts on the set $N$ by conjugation, $g \cdot x = g x g^{-1}$. The fixed points are the elements of $N$ that commute with all of $G$, that is $N \cap Z(G)$. The fixed-point congruence ([[grp.actions.fixed-point-congruence]]) gives $|N \cap Z(G)| \equiv |N| \equiv 0 \pmod p$. This is Proof A in other words: the orbits are the classes inside $N$, and the congruence is the displayed sum read modulo $p$. It is one idea, not two.

<!-- unit: kind=proof id=grp.pgroups.normal-meets-centre.proof-induction-through-central-quotient of=grp.pgroups.normal-meets-centre check=attacked -->
**Proof B of the main theorem: induction through a central quotient.**

*Idea.* Take a central element $z$ of order $p$. If $z \in N$ there is nothing to do. Otherwise pass to $G/\langle z \rangle$, where by induction the image of $N$ contains an element central modulo $\langle z \rangle$; lifted to $x \in N$, every commutator $[x, g]$ lies both in $N$ and in $\langle z \rangle$, which meet only in the identity, so $x$ is central.

The proof is by strong induction on $|G|$. If $|G| = 1$ there is no normal subgroup $N \ne 1$, so there is nothing to prove. Let $|G| > 1$, and assume the theorem for all $p$-groups of smaller order.

By [[grp.pgroups.centre-nontrivial]] there is $w \in Z(G)$ with $w \ne e$. Its order is $p^k$ with $k \ge 1$, by Lagrange's theorem, so $z = w^{p^{k-1}}$ has order $p$, and $z \in Z(G)$ because $Z(G)$ is a subgroup. Put $Z_0 = \langle z \rangle$, of order $p$. It is normal in $G$, because $g z^i g^{-1} = z^i$ for every $g$.

If $z \in N$, then $z$ is a non-identity element of $N \cap Z(G)$ and we are done. Suppose $z \notin N$. Then $N \cap Z_0$ is a subgroup of $Z_0$ not containing $z$; as $Z_0$ has prime order, its only subgroups are $1$ and $Z_0$, so $N \cap Z_0 = 1$.

Let $\bar G = G/Z_0$, a $p$-group of order $|G|/p < |G|$ ([[grp.cosets.quotient-group]]), and let $\bar N = \lbrace n Z_0 : n \in N \rbrace$ be the image of $N$. It is a normal subgroup of $\bar G$, as the image of a normal subgroup under the quotient map ([[grp.homs.correspondence]]). It is not trivial: $N \ne 1$, and for $n \in N$ with $n \ne e$ we have $n \notin Z_0$ because $N \cap Z_0 = 1$, so $n Z_0 \ne Z_0$. By the induction hypothesis applied to $\bar G$ and $\bar N$, there is an element of $\bar N \cap Z(\bar G)$ other than the identity coset. Every element of $\bar N$ has the form $x Z_0$ with $x \in N$; choose such an $x$. Then $x Z_0 \ne Z_0$, so $x \ne e$.

Let $g \in G$ and put $c = [x, g] = x^{-1} g^{-1} x g$.

- $c = x^{-1} (g^{-1} x g)$, and $g^{-1} x g \in N$ because $N$ is normal, so $c \in N$.
- In $\bar G$, the coset $c Z_0$ is the commutator of $x Z_0$ and $g Z_0$, which is the identity coset because $x Z_0$ is central in $\bar G$. So $c \in Z_0$.

So $c \in N \cap Z_0 = 1$, that is $x g = g x$. As $g$ was arbitrary, $x \in Z(G)$, and $x$ is a non-identity element of $N \cap Z(G)$.

Finally, $N \cap Z(G)$ is a non-trivial subgroup of the $p$-group $G$, so its order is a power of $p$ greater than $1$, and $p$ divides it. $\blacksquare$

*Uses.* [[grp.pgroups.centre-nontrivial]], [[grp.cosets.lagrange]], [[grp.cosets.quotient-group]], [[grp.homs.correspondence]].
*Packaging.* Strong induction on $|G|$, with a case split on whether $z \in N$.

**Comparing the two proofs.** Proof A counts: it uses that a normal subgroup is a union of classes and that all non-central classes have size divisible by one prime. Proof B never looks at a conjugacy class inside $N$. It uses only that every non-trivial $p$-group, including each quotient met on the way, has a central element of prime order; so it shows that the theorem for all $N$ follows from its special case $N = G$, which is [[grp.pgroups.centre-nontrivial]]. That is also why Proof B generalises where Proof A does not. In a finite nilpotent group every non-trivial quotient has non-trivial centre ([[grp.nilpotent.finite-characterisation]]), and Proof B goes through word for word once $z$ is chosen central of some prime order: so every non-trivial normal subgroup of a finite nilpotent group meets the centre. Proof A does not extend as it stands, because the class sizes of a nilpotent group need not share a prime: in $D_4 \times H_3$ there are classes of sizes $2$, $3$ and $6$. Proof A gives the stronger-looking congruence $|N \cap Z(G)| \equiv |N| \pmod p$ directly; Proof B gets the same divisibility only at the end, from Lagrange's theorem.

<!-- unit: kind=proof id=grp.pgroups.normal-of-order-p-central.proof-intersection-is-everything of=grp.pgroups.normal-of-order-p-central check=attacked -->
**Proof A of the corollary: the intersection is everything.**

*Idea.* $N \cap Z(G)$ is a non-trivial subgroup of a group of prime order.

By [[grp.pgroups.normal-meets-centre]], $N \cap Z(G) \ne 1$. It is a subgroup of $N$, and $|N| = p$ is prime, so by Lagrange's theorem its order is $1$ or $p$; it is not $1$, so $N \cap Z(G) = N$, that is $N \le Z(G)$. $\blacksquare$

*Uses.* [[grp.pgroups.normal-meets-centre]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.pgroups.normal-of-order-p-central.proof-automorphisms-of-c-p of=grp.pgroups.normal-of-order-p-central check=attacked -->
**Proof B of the corollary: $G$ has no room to act on $N$.**

*Idea.* Conjugation gives a homomorphism from $G$ to $\mathrm{Aut}(N)$ with kernel $C_G(N)$. The image has order a power of $p$ and divides $|\mathrm{Aut}(C_p)| = p - 1$, so it is trivial.

Since $N$ is normal, each $g \in G$ gives an automorphism $n \mapsto g n g^{-1}$ of $N$, and this defines a homomorphism $G \to \mathrm{Aut}(N)$ whose kernel is $C_G(N)$. By [[grp.homs.n-over-c]] (with $N_G(N) = G$, as $N$ is normal), $G / C_G(N)$ is isomorphic to a subgroup of $\mathrm{Aut}(N)$. A group of prime order $p$ is cyclic, and by [[grp.homs.aut-of-cyclic]] its automorphism group is isomorphic to the unit group of $\mathbb{Z}/p$, of order $p - 1$. So $|G / C_G(N)|$ divides $p - 1$ by Lagrange's theorem. It also divides $|G|$, a power of $p$. The only power of $p$ dividing $p - 1$ is $1$, since $p$ does not divide $p - 1$. So $C_G(N) = G$, which says that every element of $N$ commutes with every element of $G$: $N \le Z(G)$. $\blacksquare$

*Uses.* [[grp.homs.n-over-c]], [[grp.homs.aut-of-cyclic]], [[grp.cosets.lagrange]]. Not the main theorem, and not [[grp.pgroups.centre-nontrivial]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof A is one line once the main theorem is known, and it uses that theorem in an essential way. Proof B uses nothing about $p$-groups beyond the order of $G$: it only needs that no prime factor of $|G|$ divides $p - 1$. So it proves more: in any finite group $G$, a normal subgroup of order $q$, where $q$ is the smallest prime dividing $|G|$, is central (Exercise 13). Proof A cannot give that, because outside $p$-groups normal subgroups need not meet the centre at all ([[grp.pgroups.false-normal-meets-centre-in-general]]). In the other direction, Proof A's idea, that a normal subgroup meets the centre in a subgroup of order divisible by $p$, says something about normal subgroups of every order, while Proof B says nothing about $N$ once $\mathrm{Aut}(N)$ has order divisible by $p$.

<!-- unit: kind=proof id=grp.pgroups.minimal-normal-order-p.proof-central-subgroups-of-order-p of=grp.pgroups.minimal-normal-order-p check=attacked -->
**Proof of the theorem on minimal normal subgroups.**

*Idea.* A subgroup of order $p$ of the centre is normal and has no room inside it. Conversely, a minimal normal subgroup meets the centre, and a central element of order $p$ inside it generates a normal subgroup, which by minimality is all of it.

*Statement 1, one direction.* Let $M \le Z(G)$ with $|M| = p$. For $m \in M$ and $g \in G$ we have $g m g^{-1} = m$, so $M$ is normal. By Lagrange's theorem its only subgroups are $1$ and $M$, so the only normal subgroups of $G$ inside $M$ are $1$ and $M$. So $M$ is minimal normal.

*Statement 1, the other direction.* Let $M$ be a minimal normal subgroup. By [[grp.pgroups.normal-meets-centre]] there is $w \in M \cap Z(G)$ with $w \ne e$. Its order is $p^k$ with $k \ge 1$, so $z = w^{p^{k-1}}$ has order $p$, and $z$ lies in the subgroup $M \cap Z(G)$. The subgroup $\langle z \rangle$ is central, hence normal in $G$, it is not trivial, and it lies in $M$. By minimality, $M = \langle z \rangle$: a subgroup of order $p$ of $Z(G)$.

*Statement 2.* Let $N \ne 1$ be normal. As in the last paragraph, $N \cap Z(G)$ contains an element $z$ of order $p$, and $\langle z \rangle$ is a subgroup of order $p$ of $Z(G)$ inside $N$. By statement 1 it is minimal normal.

*Statement 3.* $Z(G) \ne 1$ by [[grp.pgroups.centre-nontrivial]], so its order is a power of $p$ greater than $1$, and a cyclic group has exactly one subgroup of each order dividing its order ([[grp.foundations.subgroups-of-cyclic]]). So $Z(G)$ has exactly one subgroup of order $p$, and by statement 1 that subgroup is the only minimal normal subgroup of $G$. By statement 2, every normal subgroup $N \ne 1$ contains a minimal normal subgroup, which can only be this one. $\blacksquare$

*Uses.* [[grp.pgroups.normal-meets-centre]], [[grp.pgroups.centre-nontrivial]], [[grp.foundations.subgroups-of-cyclic]], [[grp.cosets.lagrange]].
*Packaging.* Direct, in three parts.

<!-- unit: kind=proof id=grp.pgroups.normal-of-order-p-squared.proof-p-part-of-the-automorphism-group of=grp.pgroups.normal-of-order-p-squared check=attacked -->
**Proof A of the theorem on normal subgroups of order $p^2$: the $p$-part of $\mathrm{Aut}(N)$ is $p$.**

*Idea.* $G/C_G(N)$ is a $p$-group inside $\mathrm{Aut}(N)$, and for each of the two groups of order $p^2$ the highest power of $p$ dividing the order of the automorphism group is $p$.

$N$ has order $p^2$, so it is abelian by [[grp.pgroups.order-p-squared]], and by [[grp.pgroups.order-p-squared-classification]] it is isomorphic to $C_{p^2}$ or to $C_p \times C_p$. As in Proof B of the corollary, conjugation embeds $G/C_G(N)$ in $\mathrm{Aut}(N)$ ([[grp.homs.n-over-c]]), so $|G/C_G(N)|$ divides $|\mathrm{Aut}(N)|$; it is also a power of $p$.

- If $N \cong C_{p^2}$, then $|\mathrm{Aut}(N)|$ is the number of units of $\mathbb{Z}/p^2$ ([[grp.homs.aut-of-cyclic]]), which is $p^2 - p = p(p - 1)$.
- If $N \cong C_p \times C_p$, choose generators $u, v$ of $N$ with $N = \langle u \rangle \times \langle v \rangle$, each of order $p$. An automorphism is determined by the images of $u$ and $v$. The image $u'$ of $u$ must be one of the $p^2 - 1$ non-identity elements, and the image $v'$ of $v$ must lie outside $\langle u' \rangle$, or the image would lie in $\langle u' \rangle$; that leaves $p^2 - p$ choices. Conversely, for any such $u', v'$ the rule $u^i v^j \mapsto u'^i v'^j$ (exponents modulo $p$) is a well-defined homomorphism, because $N$ is abelian and $u', v'$ have order dividing $p$; its image $\langle u', v' \rangle$ strictly contains $\langle u' \rangle$, so has order $p^2$, and the map is a bijection. So $|\mathrm{Aut}(N)| = (p^2 - 1)(p^2 - p) = p (p - 1)^2 (p + 1)$.

In both cases $|\mathrm{Aut}(N)| = p \cdot m$ with $p$ not dividing $m$: $p$ divides neither $p - 1$ nor $p + 1$, because $p - 1$ and $p + 1$ leave remainders $p - 1$ and $1$ on division by $p$ (for $p = 2$: $m = 1 \cdot 3 = 3$ in the second case). A power of $p$ dividing $p m$ divides $p$. So $[G : C_G(N)]$ is $1$ or $p$. It is $1$ exactly when $C_G(N) = G$, that is when every element of $N$ is central. $\blacksquare$

*Uses.* [[grp.pgroups.order-p-squared]], [[grp.pgroups.order-p-squared-classification]], [[grp.homs.n-over-c]], [[grp.homs.aut-of-cyclic]], [[grp.cosets.lagrange]].
*Packaging.* Direct, with two cases.

<!-- unit: kind=proof id=grp.pgroups.normal-of-order-p-squared.proof-class-inside-a-coset of=grp.pgroups.normal-of-order-p-squared check=attacked -->
**Proof B of the theorem on normal subgroups of order $p^2$: the class of a generator lies in one coset.**

*Idea.* If $N$ is not central, it meets the centre in a subgroup $Z_0$ of order $p$, and $N = \langle Z_0, y \rangle$ for any $y \in N$ outside $Z_0$. Modulo $Z_0$, the image of $N$ is normal of order $p$, hence central, so every conjugate of $y$ lies in the coset $y Z_0$. That class has at most $p$ elements, so $C_G(y) = C_G(N)$ has index at most $p$.

If $N \le Z(G)$, then $N$ is abelian and $C_G(N) = G$, so the index is $1$. Suppose $N \not\le Z(G)$. By [[grp.pgroups.normal-meets-centre]], $Z_0 = N \cap Z(G)$ is not trivial, and it is not all of $N$; by Lagrange's theorem $|Z_0| = p$. Choose $y \in N$ with $y \notin Z_0$. The subgroup $\langle Z_0, y \rangle$ of $N$ strictly contains $Z_0$, so its order is a power of $p$ greater than $p$ dividing $p^2$: it is $N$. The elements of $Z_0$ are central, so they commute with $y$, and therefore $N$, being generated by $Z_0$ and $y$, is abelian.

$Z_0$ is central, hence normal in $G$. In the quotient group $\bar G = G/Z_0$ ([[grp.cosets.quotient-group]]) the image $\bar N = N / Z_0$ is a normal subgroup of order $p$ ([[grp.homs.correspondence]]), and $\bar G$ is a $p$-group, so by [[grp.pgroups.normal-of-order-p-central]] $\bar N$ is central in $\bar G$. In particular, for each $g \in G$ the cosets $g y g^{-1} Z_0$ and $y Z_0$ are equal, since $(g Z_0)(y Z_0)(g Z_0)^{-1} = y Z_0$. So every conjugate of $y$ lies in $y Z_0$, which has $p$ elements, and the conjugacy class of $y$ has at most $p$ elements. By [[grp.actions.orbit-stabiliser]], applied to $G$ acting on itself by conjugation, $[G : C_G(y)]$ equals the size of the class of $y$, so it is at most $p$. It is not $1$, as $y \notin Z(G)$, and it divides $|G|$, a power of $p$; so it is exactly $p$. Finally, an element commutes with every element of $N = \langle Z_0, y \rangle$ exactly when it commutes with $y$ (every element commutes with $Z_0$), so $C_G(N) = C_G(y)$, and $[G : C_G(N)] = p$. $\blacksquare$

*Uses.* [[grp.pgroups.normal-meets-centre]], [[grp.pgroups.normal-of-order-p-central]], [[grp.actions.orbit-stabiliser]], [[grp.cosets.quotient-group]], [[grp.homs.correspondence]], [[grp.cosets.lagrange]]. Not the classification of groups of order $p^2$, and no automorphism group.
*Packaging.* Direct, with two cases.

**Comparing the two proofs.** Proof A needs to know both groups of order $p^2$ and to count their automorphisms; Proof B needs neither, and proves on the way that $N$ is abelian. Proof B also shows a little more: when $N$ is not central, $C_G(N)$ is the centraliser of any single element of $N$ outside the centre. (That the index is then exactly $p$ is part of the theorem, and Proof A gives it too.) Proof A generalises differently: for a normal subgroup $N$ of any order, $[G : C_G(N)]$ divides the highest power of $p$ dividing $|\mathrm{Aut}(N)|$, which is how Exercises 12 and 18 bound the order of $G$. Proof B generalises to a normal subgroup $N$ with $[N : N \cap Z(G)] = p$, giving $[G : C_G(N)] \le |N \cap Z(G)|$ by the same argument.

<!-- unit: kind=proof id=grp.pgroups.maximal-normal-abelian-self-centralising.proof-enlarge-by-a-central-element-of-the-quotient of=grp.pgroups.maximal-normal-abelian-self-centralising check=attacked -->
**Proof of the theorem on maximal normal abelian subgroups.**

*Idea.* If $C_G(A)$ were larger than $A$, then $C_G(A)/A$ would be a non-trivial normal subgroup of the $p$-group $G/A$, so it would contain a non-identity central element $xA$. Adjoining $x$ to $A$ gives a larger normal abelian subgroup.

Write $C = C_G(A)$. Since $A$ is abelian, $A \le C$.

*$C$ is normal in $G$.* Let $c \in C$, $g \in G$ and $a \in A$. Then $g^{-1} a g \in A$ because $A$ is normal, so it commutes with $c$, and

$$(g c g^{-1})\, a\, (g c g^{-1})^{-1} = g\, c\, (g^{-1} a g)\, c^{-1}\, g^{-1} = g\, (g^{-1} a g)\, g^{-1} = a .$$

So $g c g^{-1} \in C$.

*Statement 1.* Suppose $C \ne A$. Then $C/A$ is a non-trivial subgroup of $G/A$, and it is normal there, as the image of the normal subgroup $C$ ([[grp.homs.correspondence]]). $G/A$ is a $p$-group, so by [[grp.pgroups.normal-meets-centre]] there is an element of $(C/A) \cap Z(G/A)$ other than the identity coset; write it $xA$ with $x \in C$, so $x \notin A$. Let $B = A \langle x \rangle = \lbrace a x^k : a \in A,\ k \in \mathbb{Z} \rbrace$. It is a subgroup, because $x$ commutes with every element of $A$, so a product of two elements of this form is again of this form, and so is an inverse.

- $B$ is abelian: $A$ is abelian, $x$ commutes with every element of $A$ because $x \in C$, and $x$ commutes with itself.
- $B$ is normal in $G$: let $g \in G$. Since $xA$ is central in $G/A$, $(g x g^{-1}) A = (gA)(xA)(gA)^{-1} = xA$, so $g x g^{-1} \in xA \subseteq B$. Also $g A g^{-1} = A \subseteq B$. So $g a x^k g^{-1} = (g a g^{-1})(g x g^{-1})^k \in B$ for all $a \in A$ and $k$.
- $B$ contains $A$ strictly, as $x \in B$ and $x \notin A$.

This contradicts the choice of $A$. So $C = A$.

*Statement 2.* By [[grp.homs.n-over-c]], with $N_G(A) = G$ because $A$ is normal, $G / C_G(A) = G/A$ is isomorphic to a subgroup of $\mathrm{Aut}(A)$.

*Statement 3.* If $B$ is abelian and $A \le B$, every element of $B$ commutes with every element of $A$, so $B \le C_G(A) = A$, and $B = A$.

*The converse.* Let $A$ be normal in a group $G$ with $C_G(A) = A$. Then $A \le C_G(A)$, which says that any two elements of $A$ commute: $A$ is abelian. If $B$ is a normal abelian subgroup containing $A$, then as in statement 3, $B \le C_G(A) = A$. So $A$ is a maximal normal abelian subgroup. $\blacksquare$

*Uses.* [[grp.pgroups.normal-meets-centre]] (for statement 1 only), [[grp.cosets.quotient-group]], [[grp.homs.correspondence]], [[grp.homs.n-over-c]].
*Packaging.* Statement 1 by contradiction: an extremal choice that could be improved otherwise. The rest direct.

No second proof by a different idea is known to the writer of this lesson. A variant first finds a normal subgroup $M$ of $G$ with $A < M \le C$ and $[M : A] = p$ (possible by [[grp.pgroups.normal-subgroups-around-a-normal-subgroup]]), notes that $M/A$ is central in $G/A$ by [[grp.pgroups.normal-of-order-p-central]], and adjoins a generator. It is the same idea: a central element of $G/A$ inside $C/A$.

## Examples and false neighbours

<!-- unit: kind=example id=grp.pgroups.eg-normal-subgroups-of-q8-and-d8 check=attacked,script -->
**Example (the normal subgroups of $Q_8$ and of $D_8$, against the centre).**

*$Q_8$.* Let $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ with $i^2 = j^2 = k^2 = -1$ and $ij = k = -ji$ ([[grp.zoo.q8]]). The classes are $\lbrace 1 \rbrace$, $\lbrace -1 \rbrace$, $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$, $\lbrace \pm k \rbrace$, and $Z(Q_8) = \lbrace \pm 1 \rbrace$. The subgroups are $1$, $\langle -1 \rangle$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ and $Q_8$. All six are normal: each of $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ is $\lbrace \pm 1 \rbrace$ together with one class. The only element of order $2$ is $-1$, and every non-trivial subgroup contains an element of order $2$ (a suitable power of any non-identity element), so every non-trivial subgroup contains $-1$. Here even the subgroups that the theorem says nothing about meet the centre; Exercise 15 uses this.

*$D_8$.* Let $D_8$ be the group of order $16$ generated by $r$ of order $8$ and $s$ of order $2$ with $s r s^{-1} = r^{-1}$. Using $s r^k s^{-1} = r^{-k}$ and $r^j (r^k s) r^{-j} = r^{k + 2j} s$, the classes are

$$\lbrace e \rbrace,\ \lbrace r^4 \rbrace,\ \lbrace r, r^7 \rbrace,\ \lbrace r^2, r^6 \rbrace,\ \lbrace r^3, r^5 \rbrace,\ \lbrace s, r^2 s, r^4 s, r^6 s \rbrace,\ \lbrace rs, r^3 s, r^5 s, r^7 s \rbrace ,$$

so $16 = 1 + 1 + 2 + 2 + 2 + 4 + 4$ and $Z(D_8) = \langle r^4 \rangle$. The normal subgroups are

$$1,\quad \langle r^4 \rangle,\quad \langle r^2 \rangle,\quad \langle r \rangle,\quad \langle r^2, s \rangle,\quad \langle r^2, rs \rangle,\quad D_8 .$$

The three of order $8$ have index $2$. The subgroup $\langle r^2 \rangle = \lbrace e, r^4 \rbrace \cup \lbrace r^2, r^6 \rbrace$ is a union of classes. No other subgroup of order $4$ is normal: a normal subgroup of order $4$ is a union of classes containing $\lbrace e \rbrace$, and the only way to make $4$ from $\lbrace e \rbrace$ and the class sizes $1, 2, 2, 2, 4, 4$ uses $\lbrace r^4 \rbrace$ and one class of rotations of size $2$; of the three such sets only $\lbrace e, r^4, r^2, r^6 \rbrace$ is closed under multiplication, since $r \cdot r = r^2$ and $r^3 \cdot r^3 = r^6$. Likewise the only union of classes of size $2$ is $\lbrace e, r^4 \rbrace$. Every non-trivial normal subgroup contains $r^4$, as the theorem requires; because $|Z(D_8)| = 2$, meeting the centre and containing it are the same here.

<!-- unit: kind=example id=grp.pgroups.eg-maximal-normal-abelian-subgroups-of-d4 check=attacked,script -->
**Example (the maximal normal abelian subgroups of $D_4$, and how $D_4$ acts on each).** In $D_4$ (notation of the pair), the normal subgroups are $1$, $\langle r^2 \rangle$, $\langle r \rangle$, $\langle s, r^2 \rangle$, $\langle rs, r^2 \rangle$ and $D_4$. All except $D_4$ are abelian, and the three of order $4$ are not contained in any normal abelian subgroup other than themselves. So $D_4$ has three maximal normal abelian subgroups: the cyclic group $\langle r \rangle \cong C_4$ and the two Klein groups $\langle s, r^2 \rangle$ and $\langle rs, r^2 \rangle$. Each is its own centraliser, as the theorem says: no reflection commutes with $r$, and no element outside $\langle s, r^2 \rangle$ commutes with $s$ (the centraliser of $s$ is $\lbrace e, r^2, s, r^2 s \rbrace$).

So $D_4 / A$, of order $2$, embeds in $\mathrm{Aut}(A)$ in each case.

- On $\langle r \rangle$: the non-trivial coset acts by $s r s^{-1} = r^{-1}$, inversion. $\mathrm{Aut}(C_4)$ has order $2$, so the embedding is an isomorphism.
- On $\langle s, r^2 \rangle$: $r$ fixes $r^2$ and swaps $s$ and $r^2 s$, since $r s r^{-1} = r^2 s$. $\mathrm{Aut}(V_4)$ has order $6$ (it permutes the three non-identity elements in every possible way), and the image is one of its three subgroups of order $2$.
- On $\langle rs, r^2 \rangle$: $r$ fixes $r^2$ and swaps $rs$ and $r^3 s$.

So the maximal normal abelian subgroups of a $p$-group need not be unique, and need not be isomorphic to one another.

<!-- unit: kind=example id=grp.pgroups.eg-self-centralising-not-normal-in-d8 check=attacked,script -->
**Non-example (a self-centralising abelian subgroup that is not normal).** In $D_8$ (notation of the first example), let $A = \langle s, r^4 \rangle = \lbrace e, r^4, s, r^4 s \rbrace \cong V_4$. The centraliser of $s$ is exactly $A$: a rotation $r^k$ commutes with $s$ only if $r^k = r^{-k}$, that is $k \in \lbrace 0, 4 \rbrace$, and a reflection $r^k s$ commutes with $s$ only if $r^k s \cdot s = s \cdot r^k s$, that is $r^k = r^{-k}$ again. So $C_{D_8}(A) = A$, and by the argument of statement 3 of the theorem no abelian subgroup contains $A$ strictly. But $A$ is not normal, since $r s r^{-1} = r^2 s \notin A$, and it is not of largest order among the maximal abelian subgroups: $\langle r \rangle$ is abelian of order $8$.

Two lessons come from this. First, being its own centraliser does not make a subgroup normal; the converse in the theorem needs normality as a hypothesis. Second, without normality the bound of [[grp.pgroups.normal-of-order-p-squared]] fails: $A$ has order $p^2 = 4$ and $[D_8 : C_{D_8}(A)] = 4 > p$.

<!-- unit: kind=false-statement id=grp.pgroups.false-every-subgroup-meets-centre check=attacked,script -->
**False: "every non-trivial subgroup of a $p$-group meets the centre in more than the identity."** (The hypothesis that $N$ is normal, dropped.)

*Why it is tempting.* The theorem's conclusion mentions only $N$ and $Z(G)$, and in small examples such as $Q_8$ every non-trivial subgroup does contain a central element.

*Witness.* In $D_4$ the subgroup $\langle s \rangle = \lbrace e, s \rbrace$ meets $Z(D_4) = \lbrace e, r^2 \rbrace$ only in $e$.

*Where the argument fails.* The first step of Proof A: $\langle s \rangle$ is not a union of conjugacy classes, because the class of $s$ is $\lbrace s, r^2 s \rbrace$ and $r^2 s \notin \langle s \rangle$. The count $|H| = |H \cap Z(G)| + \sum |K_i|$ has no meaning for such an $H$. In Proof B, the step "$c = x^{-1} (g^{-1} x g)$ lies in $N$" uses normality and fails here.

<!-- unit: kind=false-statement id=grp.pgroups.false-normal-comparable-with-centre check=attacked,script -->
**False: "a normal subgroup of a $p$-group either contains the centre or lies inside it."**

*Why it is tempting.* When $|Z(G)| = p$, which holds for every non-abelian group of order $p^3$, "meets the centre in more than the identity" and "contains the centre" are the same, and every normal subgroup of an abelian group lies inside the centre. So the statement holds in every $p$-group of order at most $p^3$: in an abelian group $Z(G) = G$, and in a non-abelian group of order $p^3$ the centre has order $p$.

*Witness.* $G = C_2 \times D_4$, of order $16$. Its centre is $C_2 \times \langle r^2 \rangle$, of order $4$. The subgroup $N = 1 \times \langle r \rangle$ is normal, because $\langle r \rangle$ is normal in $D_4$ and conjugation in a direct product is done coordinate by coordinate. $N \cap Z(G) = 1 \times \langle r^2 \rangle$ has order $2$. $N$ does not lie in $Z(G)$, as $r$ is not central in $D_4$, and $Z(G)$ does not lie in $N$, as the element $(c, e)$, where $c$ generates $C_2$, is not in $N$. For $p = 3$ the same shape gives a witness of order $81$: in $C_3 \times H_3$, the normal subgroup $1 \times \lbrace (0, b, c) \rbrace$ meets the centre $C_3 \times Z(H_3)$ in a group of order $3$ and neither contains nor lies in it.

*Where the argument fails.* The theorem gives only $|N \cap Z(G)| \ge p$. That forces $Z(G) \le N$ only when $|Z(G)| = p$.

<!-- unit: kind=false-statement id=grp.pgroups.false-normal-of-order-p-squared-central check=attacked,script -->
**False: "a normal subgroup of order $p^2$ of a $p$-group is central."**

*Why it is tempting.* It holds for order $p$, and a normal subgroup of order $p^2$ is abelian and does meet the centre.

*Witness.* $\langle r \rangle$ in $D_4$: normal, of order $4$, and $r$ is not central. Its centraliser is $\langle r \rangle$, of index $2 = p$, as [[grp.pgroups.normal-of-order-p-squared]] allows.

*Where the argument fails.* Proof A of the corollary uses that $N$ has prime order: a non-trivial subgroup of $N$ is all of $N$. For $|N| = p^2$ the non-trivial subgroup $N \cap Z(G)$ can have order $p$. Proof B fails because $|\mathrm{Aut}(C_4)| = 2$ is divisible by $p = 2$, so $G/C_G(N)$ has room.

<!-- unit: kind=false-statement id=grp.pgroups.false-normal-meets-centre-in-general check=attacked,script -->
**False: "in a finite group with non-trivial centre, every non-trivial normal subgroup meets the centre in more than the identity."** (The hypothesis that $G$ is a $p$-group, dropped.)

*Why it is tempting.* The proof seems to need only a non-trivial centre to aim at.

*Witness.* $G = S_3 \times C_2$, of order $12$, where $C_2 = \lbrace e, t \rbrace$ with $t^2 = e$. Its centre is $\lbrace (e, e), (e, t) \rbrace$, since $Z(S_3) = 1$. The subgroup $N = A_3 \times \lbrace e \rbrace$, of order $3$, is normal and meets the centre only in the identity. No smaller witness exists: in an abelian group the centre is the whole group, and the non-abelian groups of order less than $12$ are $S_3$ and the dihedral group of order $10$, which have trivial centre, and the two non-abelian groups of order $8$, which are $2$-groups ([[grp.classification.order-up-to-15]]).

*Where the argument fails.* In Proof A, $N$ is the union of the classes $\lbrace (e, e) \rbrace$ and $\lbrace (c, e), (c^2, e) \rbrace$, where $c$ is a $3$-cycle. The non-central class has size $2$, which is not divisible by $3$, the only prime dividing $|N| = 3$. Read modulo $3$ or modulo $2$, the sum $3 = |N \cap Z(G)| + 2$ gives only $|N \cap Z(G)| \equiv 1$, which does not force $|N \cap Z(G)| > 1$. In Proof B, the central element $z$ of prime order, here $(e, t)$ of order $2$, is not in $N$; the induction then needs the theorem for $\bar G = S_3$, which has trivial centre, and the image of $N$ there is $A_3$, which meets the trivial centre of $S_3$ only in the identity.

<!-- unit: kind=false-statement id=grp.pgroups.false-normal-of-prime-order-central check=attacked,script -->
**False: "a normal subgroup of prime order of a finite group is central."**

*Why it is tempting.* It is the corollary with "$p$-group" read as a condition on $N$ rather than on $G$.

*Witness.* $A_3$ in $S_3$: normal, of order $3$, and $Z(S_3) = 1$.

*Where the argument fails.* In Proof B of the corollary, $S_3 / C_{S_3}(A_3) = S_3 / A_3$ has order $2$, which divides both $|\mathrm{Aut}(C_3)| = 2$ and $|S_3| = 6$. The step "a power of $p$ dividing $p - 1$ is $1$" needs every prime factor of $|G|$ to be prime to $p - 1$. Exercise 13 states what survives.

<!-- unit: kind=false-statement id=grp.pgroups.false-centraliser-index-in-general check=attacked,script -->
**False: "a normal subgroup of order $p^2$ of any finite group has centraliser of index at most $p$."**

*Why it is tempting.* Proof A of the theorem on normal subgroups of order $p^2$ seems to use only the automorphism group of $N$.

*Witness.* $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ in $A_4$: normal, of order $4$, and its centraliser in $A_4$ is $V_4$ itself, of index $3 > 2$.

*Where the argument fails.* Proof A uses that $G/C_G(N)$ is a $p$-group, so that its order divides the $p$-part of $|\mathrm{Aut}(N)|$. Here $A_4 / V_4$ has order $3$, which divides $|\mathrm{Aut}(V_4)| = 6$ through the factor $p + 1 = 3$.

<!-- unit: kind=false-statement id=grp.pgroups.false-maximal-normal-abelian-self-centralising-in-general check=attacked,script -->
**False: "in any finite group, a maximal normal abelian subgroup is its own centraliser."** (The hypothesis that $G$ is a $p$-group, dropped.)

*Why it is tempting.* The converse half of the theorem holds in every group, and statement 1 was proved by an argument that looks general.

*Witness.* $G = SL_2(\mathbb{F}_3)$, of order $24$ ([[grp.zoo.sl2-f3]]). Its normal subgroups are $1$, the centre $Z = \lbrace \pm I \rbrace$, a normal subgroup isomorphic to $Q_8$, and $G$. The only abelian ones are $1$ and $Z$, so $Z$ is the only maximal normal abelian subgroup. Its centraliser is all of $G$.

*Where the argument fails.* In the proof of statement 1, $C_G(Z)/Z = G/Z$ is a non-trivial normal subgroup of $G/Z$, but $G/Z$ (which is isomorphic to $A_4$) has trivial centre. So there is no central element $xZ$ to adjoin, and the main theorem, applied to the quotient, is exactly the step that is missing.

<!-- unit: kind=false-statement id=grp.pgroups.false-normal-meets-centre-infinite check=attacked -->
**False: "in a group in which every element has $p$-power order, every non-trivial normal subgroup meets the centre."** (The hypothesis that $G$ is finite, dropped.)

*Why it is tempting.* For infinite groups "every element has $p$-power order" is the usual meaning of "$p$-group", and both proofs look local.

*Witness.* The group of [[grp.pgroups.false-infinite-p-group-has-centre]]. Let $A$ be an infinite elementary abelian $p$-group, written additively (for instance the direct sum of countably many copies of $C_p$), and let $B$ be the group of functions $f : A \to \mathbb{Z}/p$ that are zero outside a finite set, under pointwise addition. $A$ acts on $B$ by translation, $(a \cdot f)(x) = f(x - a)$, and $W$ is the semidirect product of $B$ by $A$: pairs $(f, a)$ with $(f, a)(f', a') = (f + a \cdot f', a + a')$. Every element of $W$ has order dividing $p^2$: $(f, a)^p = (f + a \cdot f + \dots + ((p-1)a) \cdot f,\ pa) = (f', 0)$ for some $f' \in B$, and $(f', 0)^p = (p f', 0) = (0, 0)$. The base group $B$ is normal, as the kernel of $(f, a) \mapsto a$. But $Z(W) = 1$. If $(f, a)$ is central, comparing $(f, a)(\delta, 0)$ with $(\delta, 0)(f, a)$, where $\delta$ is the function that is $1$ at $0$ and $0$ elsewhere, gives $a \cdot \delta = \delta$, so $a = 0$. Then comparing $(f, 0)(0, b)$ with $(0, b)(f, 0)$ gives $b \cdot f = f$ for every $b \in A$, so $f$ is constant on the infinite set $A$; as it is zero outside a finite set, $f = 0$. So $B \cap Z(W) = 1$.

*Where the argument fails.* In Proof A, the class of $(\delta, 0)$ contains all the translates $(b \cdot \delta, 0)$, one for each $b \in A$: it is infinite, and no count is possible. In Proof B, the first step, a central element of order $p$, already fails. In a finite wreath product of the same kind, with $A$ finite, the constant functions are finitely supported, they are central, and they lie in $B$; the check script confirms this for $A = C_2 \times C_2$ and $A = C_3$, which shows that it is the finiteness of $A$ that the witness exploits.

## Exercises

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $G = C_2 \times D_4$, where $C_2 = \langle c \rangle$ and $D_4 = \langle r, s \rangle$ with $r$ of order $4$, $s$ of order $2$ and $s r s^{-1} = r^{-1}$. Its centre is $Z(G) = \lbrace (e, e), (c, e), (e, r^2), (c, r^2) \rbrace$. List the minimal normal subgroups of $G$.

<details>
<summary>Solution</summary>

**Answer.** Three: $\langle (c, e) \rangle$, $\langle (e, r^2) \rangle$ and $\langle (c, r^2) \rangle$.

By [[grp.pgroups.minimal-normal-order-p]], the minimal normal subgroups of a non-trivial $p$-group are exactly the subgroups of order $p$ of its centre. Here $p = 2$, and each of the three non-identity elements of $Z(G)$ has order $2$, because $c^2 = e$ and $(r^2)^2 = e$. Each generates a subgroup of order $2$, these three subgroups are distinct, and every subgroup of order $2$ of $Z(G)$ is generated by one of them.

**Techniques.** None from the registry. The solution applies [[grp.pgroups.minimal-normal-order-p]] and lists the elements of order $2$ of the centre.

**Where else.** Exercise 8 counts the minimal normal subgroups of every $p$-group in this way. The group $C_2 \times D_4$ is also the witness in [[grp.pgroups.false-normal-comparable-with-centre]] and in [[grp.pgroups.false-centre-of-order-p]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.02 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 2.** True or false? Give a proof or a witness for each. Throughout, $G$ is a finite $p$-group.

(a) Every normal subgroup $N \ne 1$ of $G$ contains $Z(G)$.
(b) Every normal subgroup of $G$ of order $p^2$ is abelian.
(c) Every subgroup of $Z(G)$ is normal in $G$.
(d) If $N$ is normal in $G$ and $|N \cap Z(G)| = p$, then $|N| = p$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True. (d) False.

(a) Let $G = V_4 = C_2 \times C_2$ and $N = C_2 \times 1$. $G$ is abelian, so $Z(G) = G$, and $N$ is normal of order $2$; it does not contain $Z(G)$, which has order $4$.

(b) A group of order $p^2$ is abelian ([[grp.pgroups.order-p-squared]]); normality is not needed.

(c) If $H \le Z(G)$, then $g h g^{-1} = h$ for all $g \in G$ and $h \in H$, so $g H g^{-1} = H$.

(d) In $D_4$, the subgroup $N = \langle r \rangle$ is normal of order $4$, and $N \cap Z(D_4) = \langle r^2 \rangle$ has order $2$.

**Techniques.** None from the registry. Parts (a) and (d) are settled by witnesses among the smallest $p$-groups, and (b) and (c) by a cited theorem and the definition of the centre.

**Where else.** Part (a) fails even for the trivial subgroup when $Z(G) \ne 1$, which is why the statement excludes it. Part (d) is [[grp.pgroups.false-normal-of-order-p-squared-central]] read another way; part (c) is the first step of the proof of [[grp.pgroups.minimal-normal-order-p]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.03 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 3.** The following proof is missing one step. Supply step (4), with its reason.

> Let $A$ be a maximal normal abelian subgroup of a finite $p$-group $G$, and suppose that $C = C_G(A)$ is strictly larger than $A$.
> (1) $C$ is normal in $G$ and contains $A$, so $C/A$ is a non-trivial normal subgroup of $G/A$.
> (2) Since $G/A$ is a $p$-group, $C/A$ contains an element of the centre of $G/A$ other than the identity coset; write it $xA$ with $x \in C$, so that $x \notin A$.
> (3) Let $B = A \langle x \rangle$. It is a subgroup because $x$ commutes with every element of $A$, and it is abelian because $A$ is abelian and $x$ commutes with $A$ and with itself.
> (4) $\underline{\qquad\qquad}$
> (5) $B$ contains $A$ strictly, since $x \in B$ and $x \notin A$. This contradicts the choice of $A$, so $C_G(A) = A$.

<details>
<summary>Solution</summary>

**Answer.** (4) $B$ is normal in $G$. For $g \in G$, the coset $xA$ is central in $G/A$, so $(g x g^{-1}) A = (gA)(xA)(gA)^{-1} = xA$, that is $g x g^{-1} \in xA \subseteq B$. Also $g A g^{-1} = A$ because $A$ is normal. Every element of $B$ is $a x^k$ with $a \in A$, and $g a x^k g^{-1} = (g a g^{-1}) (g x g^{-1})^k$ is a product of elements of $B$, so it lies in $B$.

Without step (4) the contradiction in step (5) is not reached: $A$ was chosen maximal only among *normal* abelian subgroups, and step (3) alone gives a larger abelian subgroup, which need not be normal.

**Techniques.** None from the registry. The step reads the statement "$xA$ is central in $G/A$" as "every conjugate of $x$ lies in $xA$".

**Where else.** The same reading of a central element of a quotient appears in Proof B of [[grp.pgroups.normal-meets-centre]] and in Proof B of [[grp.pgroups.normal-of-order-p-squared]]. The whole proof is [[grp.pgroups.maximal-normal-abelian-self-centralising.proof-enlarge-by-a-central-element-of-the-quotient]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Let $H_p$ be the group of upper triangular $3 \times 3$ matrices over $\mathbb{F}_p$ with ones on the diagonal, with elements written $(a, b, c)$ and multiplied by $(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a b')$, as in the pair. List all the normal subgroups of $H_p$, say how many there are, and give the intersection of each with $Z(H_p)$.

<details>
<summary>Solution</summary>

**Answer.** There are $p + 4$ normal subgroups: $1$; the centre $Z = \lbrace (0, 0, c) \rbrace$, of order $p$; the $p + 1$ subgroups $K_\ell = \lbrace (a, b, c) : (a, b) \in \ell \rbrace$ of order $p^2$, one for each line $\ell$ through the origin in $\mathbb{F}_p^2$; and $H_p$. Every one except $1$ meets $Z$ in all of $Z$.

*The centre.* $(a, b, c)$ commutes with $(a', b', c')$ exactly when $a b' = a' b$; this holds for all $a', b'$ exactly when $a = b = 0$. So $Z$ has order $p$, and $H_p$ is not abelian.

*Order $p$.* A normal subgroup of order $p$ lies in $Z$ by [[grp.pgroups.normal-of-order-p-central]], and $|Z| = p$, so it equals $Z$.

*Order $p^2$.* A subgroup $K$ of order $p^2$ has index $p$, the smallest prime dividing $p^3$, so it is normal ([[grp.actions.smallest-prime-index]]). Being normal and non-trivial, it meets $Z$ in more than the identity ([[grp.pgroups.normal-meets-centre]]), and as $|Z| = p$ it contains $Z$. The map $(a, b, c) \mapsto (a, b)$ is a homomorphism onto $\mathbb{F}_p^2$, by the multiplication rule, with kernel $Z$; so $H_p / Z \cong C_p \times C_p$. By [[grp.homs.correspondence]], the subgroups of $H_p$ containing $Z$ correspond to the subgroups of $\mathbb{F}_p^2$, and those of order $p^2$ to the subgroups of order $p$ of $\mathbb{F}_p^2$. There are $p + 1$ of these, the lines through the origin ([[grp.pgroups.subgroups-of-order-p-squared-group]]). Their preimages are the $K_\ell$.

*Total.* $1 + 1 + (p + 1) + 1 = p + 4$. For $p = 2$ this is $6$, and indeed $H_2 \cong D_4$, whose six normal subgroups are listed in the pair; for $p = 3$ it is $7$.

**Techniques.** [[tech.use-the-smallest-prime-divisor]], [[tech.lift-from-a-quotient]].

**Where else.** That every subgroup of index $p$ in a $p$-group is normal is part of [[grp.pgroups.maximal-subgroups]]. Counting the normal subgroups of a given order modulo $p$ is [[grp.pgroups.counting-normal-subgroups]]: here $p + 1 \equiv 1 \pmod p$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** Let $G$ be a non-abelian group of order $p^3$. Prove that every subgroup of $G$ of order $p^2$ contains $Z(G)$. Then give a second proof by a different idea.

<details>
<summary>Solution</summary>

*The centre has order $p$.* $Z(G) \ne 1$ by [[grp.pgroups.centre-nontrivial]], $Z(G) \ne G$ because $G$ is not abelian, and $[G : Z(G)] \ne p$ by [[grp.pgroups.centre-index-at-least-p-squared]]. So $|Z(G)| = p$.

*First proof.* Let $H \le G$ with $|H| = p^2$. Its index is $p$, the smallest prime dividing $|G|$, so $H$ is normal ([[grp.actions.smallest-prime-index]]). By [[grp.pgroups.normal-meets-centre]], $H \cap Z(G) \ne 1$. It is a subgroup of $Z(G)$, which has prime order, so $H \cap Z(G) = Z(G)$, that is $Z(G) \le H$.

*Second proof, which does not use that $H$ is normal.* $H$ is abelian, having order $p^2$ ([[grp.pgroups.order-p-squared]]). Suppose $Z(G) \not\le H$. Then $H \cap Z(G)$ is a proper subgroup of $Z(G)$, so it is trivial. The set $HZ(G)$ is a subgroup, because $Z(G)$ is central and so $H Z(G) = Z(G) H$ ([[grp.cosets.product-is-subgroup]]), and by [[grp.cosets.product-formula]] it has order $p^2 \cdot p / 1 = p^3$, so $HZ(G) = G$. Two elements $h z$ and $h' z'$ of $G$ (with $h, h' \in H$ and $z, z' \in Z(G)$) commute, since $h$ and $h'$ commute and $z, z'$ commute with everything. So $G$ is abelian, a contradiction. $\blacksquare$

**Techniques.** [[tech.use-the-smallest-prime-divisor]] in the first proof. The second proof uses none from the registry: it builds $G$ as a product of commuting pieces and derives a contradiction.

**Where else.** The fact that $|Z(G)| = p$ and $G/Z(G) \cong C_p \times C_p$ for non-abelian $G$ of order $p^3$ is the starting point of [[grp.pgroups.non-abelian-order-p-cubed-shape]]. The first proof's chain (index $p$ gives normal, normal gives meets the centre) is used again in Exercise 4.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.06 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 6.** The lines below, in the right order, form the inductive step of a proof that a normal subgroup $N \ne 1$ of a finite $p$-group $G$ meets $Z(G)$ in more than the identity, assuming the result for all $p$-groups of smaller order. Two lines do not belong. Give the order of the others and name the two that do not belong.

- **A.** By the hypothesis for smaller groups, applied to $\bar G$ and $\bar N$, some coset other than $Z_0$ lies in $\bar N \cap Z(\bar G)$; write it $x Z_0$ with $x \in N$, so that $x \ne e$.
- **B.** Choose $z \in Z(G)$ of order $p$ and put $Z_0 = \langle z \rangle$. If $z \in N$ we are done, so suppose $z \notin N$; then $N \cap Z_0 = 1$.
- **C.** So $c$ lies in $N \cap Z_0$, which is trivial; hence $x$ commutes with every $g \in G$, and $x$ is a non-identity element of $N \cap Z(G)$.
- **D.** For $g \in G$ put $c = x^{-1} g^{-1} x g$. Then $c \in N$ because $N$ is normal, and $c \in Z_0$ because $x Z_0$ is central in $\bar G$.
- **E.** The image $\bar N = N Z_0 / Z_0$ is a normal subgroup of $\bar G = G/Z_0$, and it is not trivial, because $N \ne 1$ and $N \cap Z_0 = 1$.
- **F.** Since $\bar G / \bar N$ is cyclic, $G$ is abelian, and every element of $N$ is central.
- **G.** Since every subgroup of $G$ meets $Z_0$, the subgroup $N$ meets $Z_0$.

<details>
<summary>Solution</summary>

**Answer.** B, E, A, D, C. Lines F and G do not belong.

B must come first: it introduces $z$ and $Z_0$ and the case assumption $N \cap Z_0 = 1$. E uses $Z_0$ and $N \cap Z_0 = 1$, and defines $\bar G$ and $\bar N$. A uses $\bar G$ and $\bar N$ and defines $x$. D uses $x$ and defines $c$. C uses $c$ and concludes.

Line F does not follow: nothing in the argument makes $\bar G / \bar N$ cyclic, and a cyclic quotient by a subgroup that is not central does not make a group abelian ($D_4 / \langle r \rangle$ is cyclic and $D_4$ is not abelian). Line G is false: in $D_4$ the subgroup $\langle s \rangle$ misses $Z_0 = \langle r^2 \rangle$. It also contradicts the case assumption of line B.

**Techniques.** [[tech.induct-through-the-centre]].

**Where else.** The same inductive step, with "has a normal subgroup of order $p^k$" in place of "meets the centre", proves [[grp.pgroups.subgroups-of-every-order]]. The pattern of a commutator caught in two subgroups that meet only in the identity is the proof of [[grp.products.internal-direct-product]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** Let $D_8 = \langle r, s \rangle$ with $r$ of order $8$, $s$ of order $2$ and $s r s^{-1} = r^{-1}$. Its normal subgroups of order $4$ or $8$ are $\langle r^2 \rangle$, $\langle r \rangle$, $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$. For each such $N$, find $C_{D_8}(N)$, find the order of the group of automorphisms of $N$ induced by conjugation by elements of $D_8$, and decide whether every automorphism of $N$ is induced in this way.

<details>
<summary>Solution</summary>

**Answer.**

- $N = \langle r^2 \rangle \cong C_4$: $C(N) = \langle r \rangle$; induced group of order $2$; all of $\mathrm{Aut}(N)$, which has order $2$.
- $N = \langle r \rangle \cong C_8$: $C(N) = \langle r \rangle$; induced group of order $2$, consisting of the identity and inversion; not all of $\mathrm{Aut}(N)$, which has order $4$.
- $N = \langle r^2, s \rangle$ and $N = \langle r^2, rs \rangle$, each isomorphic to $D_4$: $C(N) = \langle r^4 \rangle$; induced group of order $8$; all of $\mathrm{Aut}(N)$, which has order $8$.

Conjugation gives a homomorphism from $D_8$ to $\mathrm{Aut}(N)$ with kernel $C(N)$, so the induced group has order $[D_8 : C(N)]$ ([[grp.homs.n-over-c]]).

*Centralisers.* A rotation $r^k$ commutes with every rotation. A reflection $r^k s$ commutes with $r^j$ exactly when $r^{k-j} s = r^{k+j} s$, that is $r^{2j} = e$, that is $j \in \lbrace 0, 4 \rbrace$. So $C(r^2) = C(r) = \langle r \rangle$, giving the first two centralisers. For $\langle r^2, s \rangle$: an element commuting with $r^2$ lies in $\langle r \rangle$, and $r^k$ commutes with $s$ exactly when $r^k = r^{-k}$, that is $k \in \lbrace 0, 4 \rbrace$; so $C = \langle r^4 \rangle$. For $\langle r^2, rs \rangle$: $r^k$ commutes with $rs$ exactly when $r^{k+1} s = r^{1-k} s$, again $k \in \lbrace 0, 4 \rbrace$.

*Automorphism groups.* $|\mathrm{Aut}(C_4)| = 2$ and $|\mathrm{Aut}(C_8)| = 4$, the numbers of units modulo $4$ and $8$ ([[grp.homs.aut-of-cyclic]]). The induced automorphisms of $\langle r \rangle$ are $r \mapsto r$ (by rotations) and $r \mapsto r^{-1}$ (by reflections); the automorphisms $r \mapsto r^3$ and $r \mapsto r^5$ are not induced. For $N = \langle r^2, s \rangle$: an automorphism is determined by the images of $r^2$ and $s$. The image of $r^2$ must have order $4$, so it is $r^2$ or $r^6$. The image of $s$ must have order $2$ and lie outside the subgroup $\langle r^2 \rangle$, or the image of $N$ would lie in $\langle r^2 \rangle$; so it is one of $s, r^2 s, r^4 s, r^6 s$. That allows at most $2 \cdot 4 = 8$ automorphisms. Conjugation already induces $8$ distinct ones, so $|\mathrm{Aut}(N)| = 8$ and all are induced. The same count works for $\langle r^2, rs \rangle$.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.pin-down-a-map-by-generator-images]].

**Where else.** $\mathrm{Aut}(D_4) \cong D_4$ is part of [[grp.pgroups.aut-of-small-p-groups]], where the same count is made. The bound $[G : C_G(N)] \le p$ for $|N| = p^2$ is visible in the first line: index $2$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.08 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 8.** Let $G$ be a non-trivial finite $p$-group and let $\Omega = \lbrace z \in Z(G) : z^p = e \rbrace$.

(a) Show that $\Omega$ is a subgroup of order $p^r$ for some $r \ge 1$.
(b) Show that $G$ has exactly $(p^r - 1)/(p - 1)$ minimal normal subgroups.
(c) How many minimal normal subgroups do $C_p^n$ and $C_{p^2} \times C_p$ have?

<details>
<summary>Solution</summary>

(a) $e \in \Omega$. For $y, z \in \Omega$, $(y z^{-1})^p = y^p (z^p)^{-1} = e$ because $y$ and $z$ commute, and $y z^{-1} \in Z(G)$; so $\Omega$ is a subgroup. Its order is a power of $p$ by Lagrange's theorem. $Z(G) \ne 1$ ([[grp.pgroups.centre-nontrivial]]), and a non-identity element $w$ of $Z(G)$ of order $p^k$ gives $w^{p^{k-1}} \in \Omega$ of order $p$; so $r \ge 1$.

(b) By [[grp.pgroups.minimal-normal-order-p]], the minimal normal subgroups are the subgroups of order $p$ of $Z(G)$. Such a subgroup consists of $e$ and $p - 1$ elements of order $p$, all in $\Omega$. Conversely, each of the $p^r - 1$ non-identity elements of $\Omega$ has order $p$ and lies in exactly one subgroup of order $p$, the one it generates: if it lay in two, they would share a non-identity element, and a group of prime order is generated by any non-identity element, so they would be equal. So the $p^r - 1$ elements fall into groups of $p - 1$, one group for each subgroup of order $p$, and there are $(p^r - 1)/(p - 1)$ subgroups.

In the language of linear algebra: $\Omega$ is abelian with every non-identity element of order $p$, so it is a vector space of dimension $r$ over $\mathbb{F}_p$, and the subgroups of order $p$ are its lines through the origin.

(c) For $C_p^n$, the centre is the whole group and $\Omega = C_p^n$: there are $(p^n - 1)/(p - 1) = 1 + p + \dots + p^{n-1}$. For $C_{p^2} \times C_p$, written additively, $\Omega$ consists of the pairs $(i, j)$ with $p i \equiv 0 \pmod{p^2}$, that is $i$ a multiple of $p$: $p \cdot p = p^2$ elements, so $r = 2$ and there are $p + 1$.

**Techniques.** [[tech.count-elements-by-order]], [[tech.do-linear-algebra-over-fp]].

**Where else.** Counting subgroups of order $p$ by their non-identity elements is how [[grp.pgroups.elementary-abelian-subgroup-count]] starts, and $\Omega$ is the subgroup $\Omega_1(A)$ of [[grp.pgroups.omega-and-p-th-powers]] for the abelian group $A = Z(G)$. The case $r = 1$ is statement 3 of [[grp.pgroups.minimal-normal-order-p]] read backwards; see Exercise 13(b).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** The following argument claims to prove that every non-trivial subgroup $H$ of a finite $p$-group $G$ meets $Z(G)$ in more than the identity. Exactly one step is wrong. Which, and why? Is the claim true?

> (1) Let $G$ act on the set $H$ by conjugation, $g \cdot h = g h g^{-1}$.
> (2) The orbit of $h$ is its conjugacy class in $G$, whose size is a power of $p$.
> (3) An element $h \in H$ is a fixed point exactly when it commutes with every element of $G$, that is when $h \in H \cap Z(G)$.
> (4) By the fixed-point congruence, $|H \cap Z(G)| \equiv |H| \pmod p$, and $|H|$ is divisible by $p$ because $H$ is a non-trivial subgroup of a $p$-group.
> (5) $H \cap Z(G)$ contains $e$, so it has at least one element, and hence at least $p$ elements.

<details>
<summary>Solution</summary>

**Answer.** Step (1). Conjugation by $g$ sends $H$ into $H$ only if $g H g^{-1} \subseteq H$; for an arbitrary subgroup this fails, so the rule does not define an action on the set $H$. Every later step is correct once there is an action. The claim is false: in $D_4$, the subgroup $\langle s \rangle$ meets the centre $\langle r^2 \rangle$ only in $e$, and $r s r^{-1} = r^2 s \notin \langle s \rangle$ shows exactly where (1) breaks.

With "$H$ normal" added to the hypotheses, the argument is the fixed-point form of Proof A of [[grp.pgroups.normal-meets-centre]].

**Techniques.** None from the registry. Each step is tested against its stated warrant, and the one that uses an unstated hypothesis is found.

**Where else.** [[grp.pgroups.false-every-subgroup-meets-centre]] is this claim with its witness. The same unstated use of normality, letting $G$ act by conjugation on something that is only a subgroup, is the flaw to look for whenever an argument uses [[tech.act-by-conjugation-on-subgroups]] or acts on a subgroup's elements.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.10 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 10.** (a) Find a group $G$ of order $16$ and a normal subgroup $N \cong C_2 \times C_2$ that is not contained in $Z(G)$.
(b) Find a group $G$ of order $16$ and a normal subgroup $N \cong C_4$ that is not contained in $Z(G)$.
(c) In each of your examples, find $[G : C_G(N)]$.
(d) Show that no group of order $16$ has a normal subgroup $N$ of order $4$ with $|C_G(N)| = 4$.

<details>
<summary>Solution</summary>

**Answer.** (a) $G = C_2 \times D_4$ and $N = 1 \times \langle s, r^2 \rangle$. (b) $G = D_8$ and $N = \langle r^2 \rangle$. (c) $2$ in both. (d) Such an $N$ would have centraliser of index $4$.

(a) $\langle s, r^2 \rangle = \lbrace e, r^2, s, r^2 s \rbrace$ has index $2$ in $D_4$, so it is normal there, and $1 \times \langle s, r^2 \rangle$ is normal in $C_2 \times D_4$ because conjugation acts coordinate by coordinate. Its three non-identity elements have order $2$ and commute, so $N \cong C_2 \times C_2$. It is not central, because $s$ does not commute with $r$. Its centraliser is $C_2 \times C_{D_4}(\langle s, r^2 \rangle) = C_2 \times \langle s, r^2 \rangle$, of order $8$ and index $2$.

(b) In $D_8$ (notation of Exercise 7), $\langle r^2 \rangle$ is cyclic of order $4$ and normal. It is not central, since $s r^2 s^{-1} = r^{-2} \ne r^2$. Its centraliser is $\langle r \rangle$, of index $2$.

(d) By [[grp.pgroups.normal-of-order-p-squared]], with $p = 2$, $[G : C_G(N)] \le 2$, so $|C_G(N)| \ge 8$.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The centraliser of a normal subgroup of order $p^2$ is the subgroup used in [[grp.pgroups.order-p-fourth-abelian-subgroup]] to find an abelian subgroup of order $p^3$. The fourteen groups of order $16$ are listed in [[grp.pgroups.order-16-list]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $G$ be a group of order $p^n$ with $n \ge 2$.

(a) Show that $G$ has an abelian normal subgroup of order $p^2$.
(b) Show that every maximal normal abelian subgroup of $G$ has order at least $p^2$.

<details>
<summary>Solution</summary>

(a) By [[grp.pgroups.centre-nontrivial]], $Z(G)$ contains an element $z$ of order $p$ (a suitable power of any non-identity element of $Z(G)$). Put $Z_0 = \langle z \rangle$; it is central, hence normal. The quotient $\bar G = G/Z_0$ has order $p^{n-1} \ge p$, so it is a non-trivial $p$-group, and its centre contains an element $\bar y$ of order $p$ for the same reason. The subgroup $\langle \bar y \rangle$ is central in $\bar G$, hence normal. By [[grp.homs.correspondence]], its preimage $N = \lbrace g \in G : g Z_0 \in \langle \bar y \rangle \rbrace$ is a normal subgroup of $G$ containing $Z_0$, with $N / Z_0 = \langle \bar y \rangle$; so $|N| = p \cdot p = p^2$. A group of order $p^2$ is abelian ([[grp.pgroups.order-p-squared]]).

(b) Let $A$ be a maximal normal abelian subgroup. By [[grp.pgroups.maximal-normal-abelian-self-centralising]], $G/A$ is isomorphic to a subgroup of $\mathrm{Aut}(A)$. If $|A| = 1$, then $\mathrm{Aut}(A)$ is trivial; if $|A| = p$, then $|\mathrm{Aut}(A)| = p - 1$ ([[grp.homs.aut-of-cyclic]]). In either case $|G/A|$ is a power of $p$ dividing $1$ or $p - 1$, so it is $1$, and $G = A$ has order at most $p$, contradicting $n \ge 2$. So $|A| \ge p^2$. $\blacksquare$

Note that (b) does not follow from (a) by containment: a maximal normal abelian subgroup need not contain the subgroup built in (a).

**Techniques.** [[tech.lift-from-a-quotient]] in (a); [[tech.act-on-normal-subgroup-by-automorphisms]] in (b).

**Where else.** Repeating the construction of (a) one step at a time gives normal subgroups of every order, [[grp.pgroups.subgroups-of-every-order]]. The argument of (b), with the $p$-part of $|\mathrm{Aut}(A)|$ in place of $1$ or $p - 1$, is Exercises 12 and 18 and in general [[grp.pgroups.normal-abelian-subgroup-bound]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.12 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 12.** Let $G$ be a finite $p$-group with a normal subgroup $A$ of order $p^2$ such that $C_G(A) = A$. What is the largest possible order of $G$? For every prime $p$, give a group attaining it.

<details>
<summary>Solution</summary>

**Answer.** $p^3$. It is attained for every $p$ by $H_p$ (the group of Exercise 4) with $A = \lbrace (0, b, c) : b, c \in \mathbb{F}_p \rbrace$; for $p = 2$, $H_2 \cong D_4$ and $A$ is one of its two Klein four-subgroups; $\langle r \rangle$ in $D_4$ also works.

*The bound.* Conjugation gives a homomorphism $G \to \mathrm{Aut}(A)$ with kernel $C_G(A) = A$, so $G/A$ embeds in $\mathrm{Aut}(A)$ ([[grp.homs.n-over-c]]). $G/A$ is a $p$-group, so its order divides the highest power of $p$ dividing $|\mathrm{Aut}(A)|$. $A$ has order $p^2$, so it is $C_{p^2}$ or $C_p \times C_p$, with automorphism groups of orders $p(p - 1)$ and $p (p - 1)^2 (p + 1)$, as computed in Proof A of [[grp.pgroups.normal-of-order-p-squared]]. In both cases that highest power is $p$. So $|G/A| \le p$ and $|G| \le p^3$.

*Attained.* In $H_p$, the set $A$ is closed under multiplication, $(0, b, c)(0, b', c') = (0, b + b', c + c')$, so it is an abelian subgroup of order $p^2$. It has index $p$, and it is normal because conjugation changes only the third entry. An element $(a', b', c')$ commutes with $(0, b, c)$ exactly when $a' b = 0 \cdot b' = 0$; for this to hold for all $b$ we need $a' = 0$. So $C_{H_p}(A) = A$, and $|H_p| = p^3$.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.take-a-self-centralising-normal-subgroup]].

**Where else.** The same bound with $|A| = p^3$ is Exercise 18, and the general bound is [[grp.pgroups.normal-abelian-subgroup-bound]]. That a $p$-subgroup of $\mathrm{Aut}(C_p \times C_p) \cong GL_2(\mathbb{F}_p)$ has order at most $p$ is the case $n = 2$ of [[grp.sylow.sylow-of-gl]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.13 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 13.** True or false? Give a proof or a witness for each.

(a) In a finite $p$-group with cyclic centre, any two non-trivial normal subgroups have non-trivial intersection.
(b) If a non-trivial finite $p$-group has exactly one minimal normal subgroup, its centre is cyclic.
(c) If all the non-trivial normal subgroups of a finite group contain one common non-trivial subgroup, the group has non-trivial centre.
(d) Let $G$ be a finite group and $q$ the smallest prime dividing $|G|$. Then every normal subgroup of $G$ of order $q$ is central.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False. (d) True.

(a) By statement 3 of [[grp.pgroups.minimal-normal-order-p]], both subgroups contain the unique minimal normal subgroup, which is not trivial.

(b) By statement 1 of [[grp.pgroups.minimal-normal-order-p]], $Z(G)$ has exactly one subgroup of order $p$. $Z(G)$ is a non-trivial finite abelian $p$-group, so it is isomorphic to $C_{p^{a_1}} \times \dots \times C_{p^{a_t}}$ with $t \ge 1$ and every $a_i \ge 1$ ([[grp.abelian.finite-structure]]). If $t \ge 2$, the first two factors each contain a subgroup of order $p$, and these two subgroups of the product are different, since they meet only in the identity. So $t = 1$ and $Z(G)$ is cyclic.

(c) $S_4$: its normal subgroups are $1$, $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, $A_4$ and $S_4$, so every non-trivial one contains $V_4$; but $Z(S_4) = 1$. No $p$-group can be a witness, since a non-trivial $p$-group has non-trivial centre whatever its normal subgroups are.

(d) Let $N$ be normal of order $q$. Conjugation embeds $G/C_G(N)$ in $\mathrm{Aut}(N)$, which has order $q - 1$ ([[grp.homs.n-over-c]], [[grp.homs.aut-of-cyclic]]). So $|G/C_G(N)|$ divides both $|G|$ and $q - 1$. Every prime factor of $q - 1$ is smaller than $q$, so does not divide $|G|$. Hence $|G/C_G(N)| = 1$, and $N$ is central.

**Techniques.** [[tech.search-the-small-groups-first]] in (c); [[tech.use-the-smallest-prime-divisor]] and [[tech.act-on-normal-subgroup-by-automorphisms]] in (d).

**Where else.** Part (b) is the abelian case of [[grp.pgroups.abelian-unique-subgroup-of-order-p]], applied to the centre. Part (d) is the companion of [[grp.actions.smallest-prime-index]], with $\mathrm{Aut}(C_q)$, of order $q - 1$, in the place of $S_q$; the same arithmetic on $q - 1$ recurs wherever the smallest prime divisor is used, as in [[grp.sylow.order-pq]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** For a normal subgroup $N$ of a group $G$, let $[N, G]$ be the subgroup generated by all the commutators $[n, g] = n^{-1} g^{-1} n g$ with $n \in N$ and $g \in G$. Prove that if $G$ is a finite $p$-group and $N \ne 1$ is normal in $G$, then $[N, G]$ is a subgroup of $N$ different from $N$.

<details>
<summary>Solution</summary>

*$[N, G] \le N$.* Each generator $n^{-1} (g^{-1} n g)$ is a product of two elements of $N$, because $N$ is normal.

*$[N, G] \ne N$.* We prove this by strong induction on $|N|$, for all finite $p$-groups $G$ and all normal subgroups $N \ne 1$ at once. Let $Z_0 = N \cap Z(G)$. By [[grp.pgroups.normal-meets-centre]], $Z_0 \ne 1$. It is central, so it is normal in $G$.

If $Z_0 = N$, then every element of $N$ is central, every $[n, g] = e$, and $[N, G] = 1 \ne N$.

Otherwise let $\pi : G \to G / Z_0$ be the quotient map, $\bar G = \pi(G)$ and $\bar N = \pi(N) = N / Z_0$. Then $\bar N$ is a normal subgroup of $\bar G$ ([[grp.homs.correspondence]]), it is not trivial because $Z_0 \ne N$, and $|\bar N| < |N|$ because $Z_0 \ne 1$. By the induction hypothesis, $[\bar N, \bar G] \ne \bar N$. Now $\pi$ is a homomorphism, so $\pi([n, g]) = [\pi(n), \pi(g)]$, and the image under $\pi$ of the subgroup generated by a set is the subgroup generated by the image of the set. So $\pi([N, G]) = [\bar N, \bar G]$. If $[N, G]$ were equal to $N$, applying $\pi$ would give $[\bar N, \bar G] = \bar N$, which is false. So $[N, G] \ne N$. $\blacksquare$

*Packaging.* Strong induction on $|N|$, with the main theorem supplying the central subgroup to divide by.

**Techniques.** [[tech.find-a-central-element-in-a-normal-subgroup]], [[tech.work-in-a-quotient]].

**Where else.** Applying the result repeatedly gives $N > [N, G] > [[N, G], G] > \dots$, which must reach $1$; with $N = G$ this is the lower central series reaching $1$, that is [[grp.nilpotent.p-groups-nilpotent]]. The commutator subgroup $[N, G]$ is the language of [[tech.translate-into-commutator-language]]: $N$ is central exactly when $[N, G] = 1$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.15 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 15.** Let $G$ be a non-trivial finite $p$-group whose centre is cyclic, and let $\Omega$ be the subgroup of order $p$ of $Z(G)$.

(a) Show that for a subgroup $H$ of $G$ the following are equivalent: $H$ contains a normal subgroup of $G$ other than $1$; $\Omega \le H$; $H \cap \Omega \ne 1$.
(b) Deduce that $G$ acts faithfully on the set of left cosets of $H$, by $g \cdot xH = gxH$, exactly when $H \cap \Omega = 1$.
(c) Show that $Q_8$ has no faithful action on a set with fewer than $8$ elements, while $D_4$, which also has cyclic centre, has a faithful action on $4$ points.

<details>
<summary>Solution</summary>

(a) If $H$ contains a normal subgroup $N \ne 1$, then $\Omega \le N \le H$ by statement 3 of [[grp.pgroups.minimal-normal-order-p]]. If $\Omega \le H$ then $H \cap \Omega = \Omega \ne 1$. If $H \cap \Omega \ne 1$, it is a non-trivial subgroup of the group $\Omega$ of prime order, so it is $\Omega$; then $\Omega \le H$, and $\Omega$ is a normal subgroup of $G$ (it is central) other than $1$.

(b) The kernel of the action on the left cosets of $H$ is $\bigcap_{g \in G} g H g^{-1}$, the largest normal subgroup of $G$ contained in $H$ ([[grp.actions.coset-action]]). The action is faithful exactly when this kernel is $1$, that is when $H$ contains no normal subgroup other than $1$, which by (a) means $H \cap \Omega = 1$.

(c) In $Q_8$ the centre is $\lbrace \pm 1 \rbrace$, cyclic, and $\Omega = \lbrace \pm 1 \rbrace$. Every non-trivial subgroup of $Q_8$ contains $-1$: it contains an element of order $2$ (a suitable power of any non-identity element), and $-1$ is the only element of order $2$. Now let $Q_8$ act faithfully on a finite set $X$. The kernel of the action is the intersection of the stabilisers $G_x$ for $x \in X$. If every stabiliser were non-trivial, each would contain $-1$, so $-1$ would be in the kernel, and the action would not be faithful. So some $G_x = 1$, and by [[grp.actions.orbit-stabiliser]] the orbit of $x$ has $8$ elements; hence $|X| \ge 8$. On the other side, $D_4$ acts on the four corners of a square, and only the identity fixes all four corners. Its centre $\langle r^2 \rangle$ is cyclic, so $\Omega = \langle r^2 \rangle$. The stabiliser of a corner has order $8/4 = 2$ by [[grp.actions.orbit-stabiliser]]; it consists of the identity and the reflection in the diagonal through that corner, and it misses $\Omega$ because the half turn $r^2$ fixes no corner, as (b) requires.

**Techniques.** [[tech.act-on-cosets]].

**Where else.** The same argument shows that the generalised quaternion groups have no faithful action on fewer points than their order; see [[grp.pgroups.generalised-quaternion-properties]] and [[grp.pgroups.unique-subgroup-of-order-p]]. The kernel of an action on cosets is used in the same way in [[grp.actions.n-factorial]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.16 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 16.** Call an abelian subgroup *maximal abelian* if no abelian subgroup contains it strictly.

(a) Show that in a non-abelian group of order $8$ every maximal abelian subgroup is normal.
(b) Find a group of order $16$, not isomorphic to $D_8$, with a maximal abelian subgroup that is not normal.
(c) Show that no group of order $16$ whose centre has order $4$ has such a subgroup.

<details>
<summary>Solution</summary>

**Answer.** (b) The generalised quaternion group $Q_{16}$, with the subgroup generated by an element of order $4$ outside the cyclic subgroup of order $8$.

*A fact used in (a) and (c).* In any group $G$, a maximal abelian subgroup $A$ contains $Z(G)$: the set $A Z(G)$ is a subgroup, it is abelian because $A$ is abelian and $Z(G)$ is central, and it contains $A$, so it equals $A$. Moreover, if $G$ is not abelian, $Z(G)$ itself is not maximal abelian: for $x \notin Z(G)$, the subgroup $Z(G) \langle x \rangle$ is abelian and contains $Z(G)$ strictly. So in a non-abelian group, $Z(G) < A < G$.

(a) Let $|G| = 8$, $G$ not abelian. Then $|Z(G)| = 2$, by [[grp.pgroups.centre-nontrivial]] and [[grp.pgroups.centre-index-at-least-p-squared]]. By the fact, $2 < |A| < 8$, so $|A| = 4$ and $A$ has index $2$, hence is normal ([[grp.cosets.index-two-normal]]).

(c) Let $|G| = 16$ with $|Z(G)| = 4$. Then $G$ is not abelian, and by the fact $4 < |A| < 16$, so $|A| = 8$, of index $2$, and $A$ is normal.

(b) Let $Q_{16}$ be generated by $x$ of order $8$ and $y$ with $y^2 = x^4$ and $y x y^{-1} = x^{-1}$. Its elements are $x^k$ and $x^k y$ for $0 \le k \le 7$. It is not isomorphic to $D_8$: $(x^k y)^2 = x^k (y x^k y^{-1}) y^2 = x^k x^{-k} x^4 = x^4$, so the only element of order $2$ is $x^4$, while $D_8$ has nine. Let $A = \langle y \rangle = \lbrace e, y, x^4, x^4 y \rbrace$, cyclic of order $4$. An element $x^k$ commutes with $y$ only if $x^k = y x^k y^{-1} = x^{-k}$, that is $k \in \lbrace 0, 4 \rbrace$. An element $x^k y$ commutes with $y$ exactly when $x^k$ does, because $y$ commutes with $y$. So $C(y) = \lbrace e, x^4, y, x^4 y \rbrace = A$. Any abelian subgroup containing $A$ lies in $C(y) = A$, so $A$ is maximal abelian. It is not normal: from $y x y^{-1} = x^{-1}$ we get $y x^{-1} = x y$, so $x y x^{-1} = x \cdot x y = x^2 y$, which is not in $A$.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** A group of order $16$ has centre of order $2$, $4$ or $16$ (order $8$ would leave a cyclic quotient by the centre, forcing the group to be abelian), and in an abelian group every subgroup is normal; so by (c) a witness of order $16$ has centre of order $2$. $D_8$ ([[grp.pgroups.eg-self-centralising-not-normal-in-d8]]) and $Q_{16}$ are two such witnesses; the $2$-groups of maximal class are described in [[grp.pgroups.two-groups-of-maximal-class-data]]. Maximal abelian subgroups that are also normal are exactly the self-centralising normal subgroups, by [[grp.pgroups.maximal-normal-abelian-self-centralising]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.17 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 17.** For a finite $p$-group $G$ and a normal subgroup $N$, let $k_G(N)$ be the number of conjugacy classes of $G$ that lie inside $N$.

(a) Compute $k_G(N)$ for every normal subgroup $N$ of $H_3$ (the group of the pair) and of $D_4$.
(b) For odd $p$, guess a congruence satisfied by $k_G(N)$, test it on $H_5$, and prove it.
(c) Find an upper bound for $k_G(N)$ in terms of $p$, $|N|$ and $|N \cap Z(G)|$. When is it attained?
(d) What do (b) and (c) say when $N = G$?

<details>
<summary>Solution</summary>

(a) In $H_p$ the classes are the $p$ singletons of the centre and, for each $(a, b) \ne (0, 0)$, the set $\lbrace (a, b, c) : c \in \mathbb{F}_p \rbrace$ of size $p$ (from the conjugation formula in the pair). For $H_3$:

- $N = 1$: $k = 1$.
- $N = Z$: $k = 3$.
- each of the four $K_\ell$ of order $9$: the $3$ central singletons and $6/3 = 2$ classes of size $3$, so $k = 5$.
- $N = H_3$: $3 + 24/3 = 11$.

For $D_4$: $N = 1$ gives $1$; $\langle r^2 \rangle$ gives $2$; each subgroup of order $4$ gives $3$ (for example $\lbrace e \rbrace, \lbrace r^2 \rbrace, \lbrace r, r^3 \rbrace$); $D_4$ gives $5$.

(b) *Guess.* For $H_3$ every value is odd, so try $k_G(N) \equiv 1 \pmod{p - 1}$. *Test.* For $H_5$: $1$, $5$, $5 + 20/5 = 9$ for each of the six subgroups of order $25$, and $5 + 120/5 = 29$; all are $1$ modulo $4$. *Proof.* $N$ is a union of classes of $G$ (it is normal), so $|N| = \sum |K|$ over the $k_G(N)$ classes $K$ inside $N$. Each $|K|$ is a power of $p$ ([[grp.pgroups.class-sizes-powers-of-p]]), and $p^a \equiv 1^a = 1 \pmod{p - 1}$. So $|N| \equiv k_G(N) \pmod{p - 1}$, and $|N|$ is a power of $p$, so $|N| \equiv 1$. Hence $k_G(N) \equiv 1 \pmod{p - 1}$. For $p = 2$ this says nothing, and $D_4$ shows both parities.

(c) The classes inside $N$ are the $|N \cap Z(G)|$ singletons of central elements, and the others, each of size at least $p$, which together have $|N| - |N \cap Z(G)|$ elements. So there are at most $(|N| - |N \cap Z(G)|)/p$ of the others, and

$$k_G(N) \le |N \cap Z(G)| + \frac{|N| - |N \cap Z(G)|}{p} ,$$

with equality exactly when every non-central class inside $N$ has size $p$. In $H_p$ this happens for every normal subgroup, since all non-central classes have size $p$; it happens in $D_4$ too, where they have size $2$.

(d) With $N = G$: the number of conjugacy classes $k(G)$ satisfies $k(G) \equiv 1 \pmod{p - 1}$ and $k(G) \le |Z(G)| + (|G| - |Z(G)|)/p$. These are the statements of [[grp.pgroups.class-number-congruence]]; the general case is the same count, made inside $N$.

*What else a reader might find.* Reading the same sum modulo $p$ instead gives the main theorem back: $|N| \equiv |N \cap Z(G)| \pmod p$. A lower bound comes from the largest class size: if every class of $G$ has size at most $p^m$, then $k_G(N) \ge |N \cap Z(G)| + (|N| - |N \cap Z(G)|)/p^m$.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.build-normal-subgroups-from-classes]].

**Where else.** With $N = G$, the bound of (c) is attained exactly when every non-central class has size $p$, which is what [[grp.pgroups.extraspecial-classes]] shows for extraspecial groups; the congruence modulo $p - 1$ for $N = G$ is [[grp.pgroups.class-number-congruence]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.normal-meets-centre.18 form=compute marking=rule level=4 check=attacked,script -->
**Exercise 18.** A finite $p$-group $G$ has a maximal normal abelian subgroup of order $p^3$. What is the largest possible order of $G$? For every prime $p$, give a group attaining it.

<details>
<summary>Solution</summary>

**Answer.** $p^6$. It is attained for every $p$ by the group of upper unitriangular $4 \times 4$ matrices over $\mathbb{F}_p$, with $A$ the matrices whose only non-zero entries off the diagonal are in the last column.

*The bound.* Let $A$ be the maximal normal abelian subgroup, of order $p^3$. By [[grp.pgroups.maximal-normal-abelian-self-centralising]], $G/A$ is isomorphic to a subgroup of $\mathrm{Aut}(A)$. It is a $p$-group, so its order divides the highest power of $p$ dividing $|\mathrm{Aut}(A)|$. An abelian group of order $p^3$ is isomorphic to one of $C_{p^3}$, $C_{p^2} \times C_p$ and $C_p \times C_p \times C_p$ ([[grp.abelian.finite-structure]]). We find the highest power of $p$ dividing the order of each automorphism group.

- $|\mathrm{Aut}(C_{p^3})| = p^3 - p^2 = p^2 (p - 1)$, the number of units modulo $p^3$ ([[grp.homs.aut-of-cyclic]]). Its $p$-part is $p^2$.
- $C_p^3$ is a vector space of dimension $3$ over $\mathbb{F}_p$, and its automorphisms are the invertible linear maps. Counting ordered bases ([[grp.linear.order-of-gl]]) there are $(p^3 - 1)(p^3 - p)(p^3 - p^2) = p^3 (p^3 - 1)(p^2 - 1)(p - 1)$ of them. None of $p^3 - 1$, $p^2 - 1$, $p - 1$ is divisible by $p$, so the $p$-part is $p^3$.
- $C_{p^2} \times C_p$, written additively with generators $u = (1, 0)$ of order $p^2$ and $v = (0, 1)$ of order $p$. An automorphism is determined by the images $u', v'$ of $u$ and $v$. Here $u'$ must have order $p^2$ and $v'$ order $p$, and $v' \notin \langle u' \rangle$, or the image would lie in $\langle u' \rangle$. Conversely, for any such $u', v'$ the rule $(i, j) \mapsto i u' + j v'$ is well defined (as $p^2 u' = 0$ and $p v' = 0$), it is a homomorphism, and its image $\langle u', v' \rangle$ strictly contains $\langle u' \rangle$, so has order $p^3$: it is an automorphism. The elements of order dividing $p$ are the $(i, j)$ with $i$ a multiple of $p$, so there are $p^2$ of them, and $p^3 - p^2$ elements of order $p^2$. Given $u'$, there are $p^2 - 1$ elements of order $p$, of which $p - 1$ lie in $\langle u' \rangle$, leaving $p^2 - p$ choices for $v'$. So $|\mathrm{Aut}(C_{p^2} \times C_p)| = (p^3 - p^2)(p^2 - p) = p^3 (p - 1)^2$, with $p$-part $p^3$.

In every case $|G/A| \le p^3$, so $|G| \le p^3 \cdot p^3 = p^6$.

*Attained.* Let $G$ be the group of $4 \times 4$ matrices over $\mathbb{F}_p$ with ones on the diagonal and zeros below it. Write such a matrix in blocks as $(u, v)$, where $u$ is its upper left $3 \times 3$ block, itself upper triangular with ones on the diagonal, and $v \in \mathbb{F}_p^3$ is the column above the last diagonal entry. Multiplying blocks gives

$$(u, v)(u', v') = (u u',\ u v' + v) .$$

There are $p^3$ choices for $u$ (its three entries above the diagonal) and $p^3$ for $v$, so $|G| = p^6$ and $G$ is a $p$-group. Let $A = \lbrace (I, v) : v \in \mathbb{F}_p^3 \rbrace$, where $I$ is the identity matrix. By the product rule, $(u, v) \mapsto u$ is a homomorphism with kernel $A$, so $A$ is normal, and $(I, v)(I, v') = (I, v + v')$, so $A$ is abelian of order $p^3$. For $(u, w) \in G$ and $(I, v) \in A$, the product rule gives $(u, w)(I, v) = (u, u v + w)$ and $(I, v)(u, w) = (u, w + v)$, which are equal exactly when $u v = v$. If $(u, w)$ commutes with every element of $A$, then $u v = v$ for every $v$; taking for $v$ the three standard basis vectors shows that each column of $u$ is the corresponding column of $I$, so $u = I$. Hence $C_G(A) = A$, and by the converse in [[grp.pgroups.maximal-normal-abelian-self-centralising]], $A$ is a maximal normal abelian subgroup of $G$. So the order $p^6$ is attained, for every prime $p$. $\blacksquare$

**Techniques.** [[tech.take-a-self-centralising-normal-subgroup]], [[tech.do-linear-algebra-over-fp]], [[tech.pin-down-a-map-by-generator-images]], [[tech.count-by-successive-choices]].

**Where else.** For $|A| = p^a$ the same method gives $|G| \le p^{a(a+1)/2}$, which is [[grp.pgroups.normal-abelian-subgroup-bound]]; the case $a = 2$ is Exercise 12. Counting automorphisms by the images of generators is the method of [[grp.pgroups.aut-of-small-p-groups]].

</details>

## Techniques in this lesson

**[[tech.build-normal-subgroups-from-classes]]: a normal subgroup is a union of conjugacy classes.** Used in Proof A of the main theorem (the classes inside $N$, counted), in the example of $D_8$ (which unions of classes can be subgroups of order $4$) and in Exercise 17. Where else: [[grp.permutations.a5-simple]]; [[grp.permutations.normal-subgroups-of-sn]]; [[grp.zoo.a4]].

**[[tech.act-by-conjugation-on-elements]] and [[tech.count-fixed-points-mod-p]]: let $G$ act on $N$ by conjugation and count fixed points modulo $p$.** The fixed-point form of Proof A. Where else: [[grp.pgroups.centre-nontrivial]]; [[grp.actions.cauchy]]; [[grp.sylow.counting]].

**[[tech.interpret-the-fixed-points]]: say what a fixed point means.** In the fixed-point form of Proof A, an element of $N$ fixed under conjugation by all of $G$ is an element of $N \cap Z(G)$. Where else: [[grp.sylow.conjugacy]]; [[grp.pgroups.normalisers-grow]].

**[[tech.induct-through-the-centre]]: quotient by a central subgroup of order $p$ and induct.** Proof B of the main theorem, and Exercise 6, which orders its lines. Where else: [[grp.pgroups.subgroups-of-every-order]]; [[grp.pgroups.order-p-squared]].

**[[tech.work-in-a-quotient]] and [[tech.lift-from-a-quotient]].** In Proof B of the main theorem and Proof B on normal subgroups of order $p^2$, a fact is proved in $G/Z_0$ and brought back to $G$ (in Proof B of the main theorem, that $xZ_0$ is central in $G/Z_0$; in Proof B on order $p^2$, that $N/Z_0$, being normal of order $p$, is central in $G/Z_0$, so the class of $y$ lies in $yZ_0$). The proof on maximal normal abelian subgroups works in $G/A$ and adjoins a lift of a central element. Exercise 14 works in $G/(N \cap Z(G))$. Exercise 4 lifts subgroups from $H_p / Z(H_p)$, and Exercise 11(a) from $G/\langle z \rangle$, where $z$ is central of order $p$. Where else: [[grp.cosets.quotient-by-centre-cyclic]]; [[grp.pgroups.subgroups-of-every-order]]; [[grp.sylow.existence]].

**[[tech.translate-into-commutator-language]]: restate centrality with commutators.** Proof B of the main theorem turns "$xZ_0$ is central in $G/Z_0$" into "$[x, g] \in Z_0$ for all $g$" and "$x$ is central" into "$[x, g] = e$". Where else: [[grp.solvable.derived-subgroup]]; [[grp.nilpotent.central-series]].

**[[tech.act-on-normal-subgroup-by-automorphisms]]: the $N/C$ habit.** Proof B of the corollary, Proof A on normal subgroups of order $p^2$, statement 2 of the theorem on maximal normal abelian subgroups, and Exercises 7, 11(b), 12 and 13(d). Where else: [[grp.homs.inner-automorphisms]]; [[grp.sylow.order-pq]]; [[grp.extensions.burnside-normal-complement]].

**[[tech.count-by-successive-choices]] and [[tech.pin-down-a-map-by-generator-images]].** Counting $\mathrm{Aut}(C_p \times C_p)$ in Proof A on normal subgroups of order $p^2$; $\mathrm{Aut}(D_4)$ in Exercise 7; $\mathrm{Aut}(C_{p^2} \times C_p)$ in Exercise 18. Where else: [[grp.pgroups.aut-of-small-p-groups]]; [[grp.linear.order-of-gl]].

**[[tech.choose-an-extremal-object]] and [[tech.take-a-self-centralising-normal-subgroup]].** The theorem on maximal normal abelian subgroups chooses $A$ maximal and shows that otherwise a larger one could be built; Exercises 12 and 18 then bound $|G|$ by the $p$-part of $|\mathrm{Aut}(A)|$. Where else: [[grp.pgroups.normal-abelian-subgroup-bound]]; [[grp.nilpotent.fitting-self-centralising]]; [[grp.pgroups.order-p-cubed]].

**[[tech.find-a-central-element-in-a-normal-subgroup]] (proposed in this cluster's `proposals.yaml`).** Apply the main theorem to a non-trivial normal subgroup of $G$, or of a quotient $G/A$, to get an element of order $p$ that is central (or central modulo $A$) inside it, then divide by it or adjoin it. Used in the proof on minimal normal subgroups, in Proof B on normal subgroups of order $p^2$ (through the corollary in $G/Z_0$), in the proof on maximal normal abelian subgroups and in Exercise 14. Where else: [[grp.pgroups.normal-subgroups-around-a-normal-subgroup.proof-central-element-inside-n]].

**[[tech.use-the-smallest-prime-divisor]].** Exercise 4 and the first proof of Exercise 5 (a subgroup of index $p$ is normal); Exercise 13(d) (a normal subgroup of order the smallest prime is central). Where else: [[grp.actions.smallest-prime-index]]; [[grp.sylow.order-pq]].

**[[tech.count-elements-by-order]] and [[tech.do-linear-algebra-over-fp]].** Exercise 8 counts subgroups of order $p$ by their non-identity elements, and sees them as lines in a vector space over $\mathbb{F}_p$. Exercise 18 sees $C_p^3$ as a vector space of dimension $3$ over $\mathbb{F}_p$ and counts its automorphisms as invertible linear maps. Where else: [[grp.pgroups.elementary-abelian-subgroup-count]]; [[grp.foundations.totient-sum]].

**[[tech.act-on-cosets]].** Exercise 15 reads faithfulness of the action on cosets as triviality of the core. Where else: [[grp.actions.n-factorial]]; [[grp.actions.coset-action]].

**[[tech.search-the-small-groups-first]].** Exercises 10, 13(c) and 16 are settled by $D_4$, $D_8$, $C_2 \times D_4$, $Q_{16}$ and $S_4$. Where else: [[grp.zoo.counterexamples]].

**[[tech.tabulate-and-guess]].** Exercise 17. Where else: [[grp.pgroups.counting-subgroups]].

Exercises 1, 2, 3, 9 and the second proof of Exercise 5 use no technique from the registry; each says what it uses instead.

## Connections

- **What the main theorem generalises.** With $N = G$ it is [[grp.pgroups.centre-nontrivial]]. Proof A is the class-equation proof of that theorem ([[grp.pgroups.centre-nontrivial.proof-class-equation]]) carried out inside $N$; Proof B shows that the general case follows from the case $N = G$ applied to quotients.
- **What it uses.** Proof A uses that a normal subgroup is a union of classes and that class sizes are powers of $p$ ([[grp.pgroups.class-sizes-powers-of-p]]). Proof B uses [[grp.pgroups.centre-nontrivial]] and quotients. The corollary's Proof B uses only the $N/C$ theorem ([[grp.homs.n-over-c]]) and the order of $\mathrm{Aut}(C_p)$, and in that form it is the same idea as [[grp.actions.smallest-prime-index]]: in both, a homomorphism out of $G$ has a target too small, in the relevant primes, for a non-trivial image.
- **What uses it.** The next lesson builds normal subgroups of every order, through a given normal subgroup, by choosing the central element of order $p$ inside it ([[grp.pgroups.normal-subgroups-around-a-normal-subgroup]]). The centraliser bound for normal subgroups of order $p^2$ gives an abelian subgroup of order $p^3$ in every group of order $p^4$ ([[grp.pgroups.order-p-fourth-abelian-subgroup]]). Self-centralising normal abelian subgroups bound $|G|$ in terms of $|A|$ ([[grp.pgroups.normal-abelian-subgroup-bound]]).
- **What it is the same idea as.** The theorem on maximal normal abelian subgroups and [[grp.nilpotent.fitting-self-centralising]] both find a normal subgroup that contains its own centraliser, so that the quotient acts faithfully on it. Proof B of the main theorem works in every finite nilpotent group, where every non-trivial normal subgroup also meets the centre.
- **What it is easily confused with.** Every subgroup meets the centre (false without normality); every normal subgroup contains the centre (false once $|Z(G)| > p$); every normal subgroup of order $p^2$ is central (false); the same holds in every finite group with a centre (false). Each is a false statement above with a witness, and each witness is the smallest or close to it.

## Check record

**Attack, round 1 (2026-12-05).** A second agent, given only the text, read the whole lesson: all 43 units, the front matter, the Techniques section, the Connections and this record. It re-derived every theorem, proof and solution and found no false step in any of them. Its own brute-force scripts confirmed every concrete claim it recomputed: the classes, normal subgroups and centralisers of $D_4$, $H_3$, $Q_8$ and $D_8$; the maximal normal abelian subgroups of $D_4$ and $D_8$; the orders of the automorphism groups of $C_4$, $C_8$, $C_{27}$, $V_4$, $C_3^2$, $C_2^3$, $C_3^3$, $C_9 \times C_3$, $C_4 \times C_2$ and $D_4$; the witnesses $C_2 \times D_4$, $C_3 \times H_3$, $S_3 \times C_2$, $A_4$, $SL_2(\mathbb{F}_3)$, $S_4$ and $Q_{16}$ (against $D_8$); the class counts $k_G(N)$ in $H_5$, $H_3$ and $D_4$; Exercise 12 in $H_p$ for $p = 2, 3, 5$; the class sizes of $D_4 \times H_3$; and the order $p^6$ in Exercise 18 for $p = 2, 3$. All 43 units are now marked `attacked`. It raised seven objections; all are fixed or answered, none is open and no unit is disputed.

1. [[grp.pgroups.false-normal-meets-centre-in-general]] (error, notation): "where the argument fails" wrote the class inside $A_3 \times 1$ as $\lbrace (c, 1), (c^2, 1) \rbrace$, with $1$ the identity of $C_2$, and then called $(e, 1)$ the central element of order $2$, with $1$ a generator. Fixed: $C_2 = \lbrace e, t \rbrace$ is named in the witness; the class is $\lbrace (c, e), (c^2, e) \rbrace$, the centre is $\lbrace (e, e), (e, t) \rbrace$ and the central element is $(e, t)$.
2. `x.grp.pgroups.normal-meets-centre.18` (gap, ill-posed for `marking=rule`): "find an upper bound for $|G|$" has no unique answer, and the solution said the bound $p^6$ was not claimed to be attained, though it is attained for every $p$. Fixed: the exercise now asks for the largest possible order, the answer is $p^6$, and the solution proves that the group of upper unitriangular $4 \times 4$ matrices over $\mathbb{F}_p$, with $A$ its last column, attains it ($A$ is normal and abelian of order $p^3$ with $C_G(A) = A$, so it is maximal normal abelian by the converse in [[grp.pgroups.maximal-normal-abelian-self-centralising]]). The script builds this group for $p = 2, 3$ and asserts the order $p^6$, that $A$ is a normal elementary abelian subgroup of order $p^3$, that $C_G(A) = A$, and the block product rule's homomorphism onto the upper left block.
3. Front matter `checks.attack` (error): it recorded an attack dated 2026-12-04 with no objections, while this record said the lesson had not been attacked. Fixed: both now record this round.
4. The mark `script` on Exercises 2, 8, 13, 15 and 17 (unclear): the old record said that instances do not earn `script` and marked Exercises 5, 11 and 14 `none` for that reason, while these five exercises, whose parts are partly general proofs that the script tests only on instances, kept `script`. Answered, and the record made explicit. By section 8 of the format, `script` requires that every concrete claim of the unit be asserted; a general statement or proof is not a concrete claim. Each of these five exercises makes concrete claims (witnesses, tables, counts in named groups), and the script asserts every one; their general parts are checked by the attack only, and the Script paragraph below now says part by part what the script verifies. (Round 2, objection 3, made precise how claims about a family of groups indexed by $p$ or $n$ are treated.) Exercises 5, 11 and 14 make no claim about a particular group, only general ones, so they have nothing for the script to assert and are not marked `script`, although the script tests instances of them.
5. [[grp.pgroups.normal-of-order-p-squared.proof-class-inside-a-coset]] (unclear, in the paragraph comparing the two proofs): "Proof B also shows that when $N$ is not central the index is exactly $p$" was misleading, since the theorem already states this and Proof A proves it. Fixed: the extra content of Proof B is now only that $C_G(N)$ is the centraliser of any one element of $N$ outside the centre, with a note that the exact index is part of the theorem and that Proof A gives it too.
6. Front matter `assumes` (nit): eleven results used in solutions, a false statement and a comparison paragraph were not listed. Fixed: [[grp.actions.smallest-prime-index]], [[grp.pgroups.centre-index-at-least-p-squared]], [[grp.cosets.product-is-subgroup]], [[grp.cosets.product-formula]], [[grp.pgroups.subgroups-of-order-p-squared-group]], [[grp.abelian.finite-structure]], [[grp.cosets.index-two-normal]], [[grp.actions.coset-action]], [[grp.linear.order-of-gl]], [[grp.classification.order-up-to-15]] and [[grp.nilpotent.finite-characterisation]] are added, each with the place it is used.
7. Techniques section, the entry on [[tech.work-in-a-quotient]] and [[tech.lift-from-a-quotient]] (nit): it said Exercises 4 and 11 lift subgroups from $G/Z$, but Exercise 11 lifts from $G/\langle z \rangle$ with $z$ central of order $p$, which need not be the whole centre. Fixed: Exercise 4 lifts from $H_p / Z(H_p)$ and Exercise 11(a) from $G / \langle z \rangle$.

**Attack, round 2 (2026-12-05).** A second agent, given only the text, examined the three units changed in round 1 ([[grp.pgroups.false-normal-meets-centre-in-general]], `x.grp.pgroups.normal-meets-centre.18` and [[grp.pgroups.normal-of-order-p-squared.proof-class-inside-a-coset]] with the paragraph comparing the two proofs), the front matter, the entry on [[tech.work-in-a-quotient]] and [[tech.lift-from-a-quotient]] in the Techniques section, and this record. It found no error and no gap, and the round-1 fixes hold. Its own scripts confirmed the witness $S_3 \times C_2$ and that no smaller group is a witness; the group of upper unitriangular $4 \times 4$ matrices over $\mathbb{F}_p$ for $p = 2, 3$ (order $p^6$, the last column $A$ normal and elementary abelian of order $p^3$, $C_G(A) = A$, the block product rule, and for $p = 2$ that no normal abelian subgroup contains $A$ strictly); the automorphism counts of Exercise 18 and their $p$-parts for $p = 2, 3$; the bound $p^{a(a+1)/2}$ of "Where else" for abelian groups of order $p^a$ with $a \le 12$; Proof B on normal subgroups of order $p^2$ on eleven groups ($D_4$, $Q_8$, $D_8$, $Q_{16}$, $C_2 \times D_4$, $C_2 \times Q_8$, $H_3$, $H_5$, $C_3 \times H_3$, the unitriangular $4 \times 4$ matrices over $\mathbb{F}_2$, $D_4 \times C_4$); the class sizes $1, 2, 3, 6$ of $D_4 \times H_3$; and equality in the bound of Exercise 17(c) for every normal subgroup of $D_4$. It raised seven objections, all unclear points or nits; all are fixed, none is open and no unit is disputed. The units changed in this round are [[grp.pgroups.false-normal-meets-centre-in-general]], [[grp.pgroups.normal-of-order-p-squared.proof-class-inside-a-coset]], `x.grp.pgroups.normal-meets-centre.18` and, for objection 5, the *Uses* line of [[grp.pgroups.maximal-normal-abelian-self-centralising.proof-enlarge-by-a-central-element-of-the-quotient]].

1. [[grp.pgroups.false-normal-meets-centre-in-general]] (unclear): "where the argument fails" said the non-central class "has size $2$, which does not divide $|N| = 3$", which is the wrong condition: Proof A needs the prime dividing $|N|$ to divide every non-central class size. Fixed: the class size $2$ is not divisible by $3$, the only prime dividing $|N| = 3$, and read modulo $3$ or modulo $2$ the sum gives only $|N \cap Z(G)| \equiv 1$. For Proof B, "the image of $N$ there is $A_3$, which misses it" now reads that $A_3$ meets the trivial centre of $S_3$ only in the identity. The script now asserts the arithmetic of the sum and that $A_3$ is normal in $S_3$ and meets its centre only in the identity.
2. The Script paragraph, Exercise 17 (unclear): the solution of 17(c) says equality in the bound happens in $D_4$ too, but the script asserted equality only in $H_3$ and $H_5$. Fixed: the script now asserts equality for every normal subgroup of $D_4$, and the Exercise 17 bullet says so.
3. Round-1 item 4 against the Exercise 8 bullet (unclear): Exercise 8(c) gives a formula for every $p$ and $n$, asserted for four instances only, so "the script asserts every one" was not literally true; likewise "in $H_p$" in 17(c), and Exercises 12 and 18. Fixed: the Script paragraph now states the convention for claims about a family of groups indexed by $p$ or $n$ (asserted for the members listed; for the others they rest on the solution's proof), item 4 points to it, and the bullets for Exercises 8, 12, 17 and 18 say which members are asserted and that the general formula rests on the proof.
4. The Techniques entry on [[tech.work-in-a-quotient]] and [[tech.lift-from-a-quotient]] (nit): its parenthesis named the hypothesis used in $G/Z_0$ rather than what is proved there. Fixed: it now says that Proof B of the main theorem proves in $G/Z_0$ that $xZ_0$ is central, and that Proof B on order $p^2$ proves that $N/Z_0$, being normal of order $p$, is central in $G/Z_0$, so that the class of $y$ lies in $yZ_0$; and it adds that the proof on maximal normal abelian subgroups works in $G/A$ and adjoins a lift of a central element.
5. [[grp.pgroups.normal-of-order-p-squared.proof-class-inside-a-coset]] and the front matter (nit): the proof forms $G/Z_0$ but its *Uses* line omitted [[grp.cosets.quotient-group]], which the front matter cites for it; and the reason for [[grp.homs.correspondence]] omitted this proof and Exercises 4, 11(a) and 14. Fixed: the proof cites [[grp.cosets.quotient-group]] where it forms $G/Z_0$ and lists it under *Uses*; the same omission in the *Uses* line of the proof on maximal normal abelian subgroups is mended too. The reasons for [[grp.homs.correspondence]] and [[grp.cosets.quotient-group]] now list the proof and Exercises 4, 11(a) and 14.
6. Front matter `assumes` (nit): some reasons listed only some of the places of use. Fixed after checking every reference to every assumed id: [[grp.actions.orbit-stabiliser]] now adds Exercise 15(c); [[grp.pgroups.order-p-squared]] adds Exercises 2(b), 11(a) and the second proof in Exercise 5; [[grp.homs.n-over-c]] adds Exercises 7, 12 and 13(d); [[grp.homs.aut-of-cyclic]] adds Exercises 7, 11(b), 13(d) and 18; and [[grp.pgroups.class-sizes-powers-of-p]], which the attacker did not name, adds Exercise 17(b).
7. `x.grp.pgroups.normal-meets-centre.18` (nit): the solution sees $C_p^3$ as a vector space over $\mathbb{F}_p$ and counts its automorphisms as invertible linear maps, but neither its Techniques line nor the Techniques entry on [[tech.do-linear-algebra-over-fp]] said so; and the exercise asked "prove that no such $G$ is larger" under `marking=rule`, while Exercise 12, of the same shape, asks for no proof. Fixed: [[tech.do-linear-algebra-over-fp]] is added to the exercise's Techniques line and the entry now names Exercise 18. The proof demand is dropped, so that Exercise 18, like Exercise 12, is a `compute` exercise whose rule-marked answer is the order and a group attaining it, as section 5 of the format describes; the solution still proves the bound.

**Script.** `checks/normal_meets_centre.py` builds every group it uses from an explicit multiplication rule ($D_4$, $D_5$, $D_8$, $Q_8$, $Q_{16}$, $H_2$, $H_3$, $H_5$, $C_2 \times D_4$, $C_2 \times Q_8$, $C_3 \times H_3$, $S_3$, $S_3 \times C_2$, the dihedral and dicyclic groups of order $12$, $S_4$, $A_4$, $SL_2(\mathbb{F}_3)$, the upper unitriangular $4 \times 4$ matrices over $\mathbb{F}_2$ and $\mathbb{F}_3$, small abelian groups and two finite wreath products) and finds subgroups, normal subgroups, centres, centralisers and classes by brute force. A claim about a family of groups indexed by a prime $p$ or an integer $n$ ($H_p$, $C_p^n$, $C_{p^2} \times C_p$, the unitriangular $4 \times 4$ matrices over $\mathbb{F}_p$) counts as a concrete claim for the members of the family that the bullets below list, and the script asserts it for those; for the other members it rests on the solution's proof. The mark `script` on Exercises 4, 8, 12, 17 and 18 means this. It asserts:

- for the pair: the five classes and the normal subgroups of $D_4$; the centre, class equation, conjugation formula, squares and exponent of $H_3$, its thirteen subgroups of order $3$ (one normal) and that its subgroups of order $9$ are exactly the four $K_\ell$;
- for the examples: the classes and subgroups of $Q_8$; the classes, centre and normal subgroups of $D_8$; the three maximal normal abelian subgroups of $D_4$, their centralisers, the conjugation actions on them and the orders of $\mathrm{Aut}(C_4)$ and $\mathrm{Aut}(V_4)$; the centraliser, non-normality and maximality of $\langle s, r^4 \rangle$ in $D_8$;
- for the false statements: every finite witness, with the facts the "where it fails" paragraphs use (the class of $s$ in $D_4$; the centre of $S_3 \times C_2$ and the class sizes inside $A_3 \times \lbrace e \rbrace$; the arithmetic of the sum $3 = 1 + 2$ modulo $3$ and $2$, and that $A_3$ meets the trivial centre of $S_3$ only in the identity; the centres of $S_3$ and $D_5$; that the normal subgroup of order $8$ of $SL_2(\mathbb{F}_3)$ has one involution and six elements of order $4$, and that the quotient by the centre has order $12$ and trivial centre; that none of the five groups of order $8$, nor $H_3$, is a witness to the comparability statement). For the infinite witness it asserts only the finite analogues described in that unit, so that unit is not marked `script`;
- for the exercises, part by part:
  - Exercise 1: the centre and the three minimal normal subgroups of $C_2 \times D_4$.
  - Exercise 2: the witnesses for (a) and (d). Parts (b) and (c) are general proofs, tested on $D_4$, $Q_8$, $D_8$, $H_3$ and $C_2 \times D_4$.
  - Exercise 4: the answer for $p = 2, 3, 5$, including that the subgroups of order $p^2$ are exactly the $K_\ell$ and that $(a, b, c) \mapsto (a, b)$ is a homomorphism with kernel $Z$. The formula $p + 4$ for other primes rests on the solution's proof.
  - Exercise 7: every centraliser, the orders of $\mathrm{Aut}(C_4)$, $\mathrm{Aut}(C_8)$ and $\mathrm{Aut}(D_4)$, and the induced groups.
  - Exercise 8: (a) and (b) are general proofs, tested on seven groups (the order of $\Omega$ and the number of minimal normal subgroups); (c) is asserted for $C_2^3$, $C_3^2$, $C_4 \times C_2$ and $C_9 \times C_3$; the formulas for general $p$ and $n$ rest on the solution's proof.
  - Exercise 9: that conjugation does not map $\langle s \rangle$ into itself in $D_4$.
  - Exercise 10: both examples and their centralisers; (d) is a general proof, tested on five groups of order $16$.
  - Exercise 12: the witnesses in $H_p$ for $p = 2, 3, 5$ and in $D_4$, the automorphism counts for $C_4$, $C_9$, $V_4$ and $C_3^2$, and the arithmetic of the $p$-parts for every prime below $50$. The answer $p^3$ and the witness $H_p$ for other primes rest on the solution's proof.
  - Exercise 13: the witness $S_4$ for (c). Parts (a) and (b) are general proofs and are not tested; (d) is a general proof, tested on $S_3 \times C_2$, the dicyclic and dihedral groups of order $12$, and $SL_2(\mathbb{F}_3)$.
  - Exercise 15: part (c), that every non-trivial subgroup of $Q_8$ contains $-1$ and that only the trivial subgroup has trivial core, and the faithful action of $D_4$ on four corners with stabilisers of order $2$ missing $r^2$. Parts (a) and (b) are general proofs and are not tested.
  - Exercise 16: (a) for the five groups of order $8$; the witness $Q_{16}$ for (b), with the elements of order $2$ in $Q_{16}$ and $D_8$; (c) for the two groups of order $16$ with centre of order $4$ that the script builds ($C_2 \times D_4$ and $C_2 \times Q_8$), while the solution's proof covers all of them.
  - Exercise 17: the table of (a) for $H_3$ and $D_4$, the test on $H_5$ in (b), the congruence and the equality case of the bound for every normal subgroup of $H_3$ and $H_5$, equality in the bound for every normal subgroup of $D_4$, and the bound in $D_8$, $Q_{16}$ and $C_2 \times D_4$. The proofs of (b) and (c) are general, and equality in $H_p$ for other primes rests on the solution's proof.
  - Exercise 18: the automorphism counts by brute force for $p = 2, 3$, the order of $GL_3(\mathbb{F}_p)$ for $p = 2, 3$, the $p$-parts for primes up to $13$, and the witness of order $p^6$ for $p = 2, 3$. The answer $p^6$ and the witness for other primes rest on the solution's proof.

It also tests instances of Exercises 5, 11 and 14 in several groups. Those exercises make only general claims, so they are not marked `script`. The theorems and proofs are general and are not marked `script`; every unit not marked `script` has been checked by the attacker's re-derivation only. Claims made in proofs and comparison paragraphs (for example the class sizes of $D_4 \times H_3$) are not asserted by the script; the attacker recomputed that one.
