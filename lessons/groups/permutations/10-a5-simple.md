---
id: lesson.grp.permutations.a5-simple
title: "A_5 is simple"
cluster: grp.permutations
state: draft
assumes:
  - id: grp.homs.simple-group
    reason: The main theorem says that A_5 satisfies this definition; every proof ends by comparing a normal subgroup with the trivial subgroup and with A_5.
  - id: grp.permutations.classes-of-a5
    reason: The class sizes 1, 15, 20, 12, 12 of A_5 are the input to Proof A, to the pair and to the table of sums; Exercise 18 uses that the 5-cycles form two classes. Proofs B and C do not use this theorem.
  - id: grp.permutations.eg-class-splitting-a4
    reason: The class sizes 1, 3, 4, 4 of A_4, with a 3-cycle and its inverse in different classes, are used in the pair, in the example on where the proofs stop for A_4, and in Exercises 3 and 6.
  - id: grp.permutations.normal-iff-union-of-classes
    reason: Proof A starts from the fact that a normal subgroup is a union of conjugacy classes; so do the false statement on S_5 and Exercises 2, 5 and 17.
  - id: grp.permutations.an-generated-by-3-cycles
    reason: The proof that a normal subgroup containing a 3-cycle is everything ends with the fact that the 3-cycles generate A_n.
  - id: grp.permutations.three-cycles-conjugate-in-an
    reason: The same proof uses that for n at least 5 any two 3-cycles are conjugate by an even permutation.
  - id: grp.permutations.smaller-generating-sets-of-an
    reason: Exercise 10 uses that the 3-cycles (1 2 3), (1 2 4), (1 2 5) generate A_5.
  - id: grp.permutations.conjugation-relabels
    reason: Every conjugate in the lesson is computed by applying the conjugator to the entries of each cycle; Proof B, the census of Klein four-groups and Exercises 1, 6, 10, 12 and 16 depend on it.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: The classes of S_5 are its seven cycle types; used in the example on S_5, the false statement on S_5 and Exercise 2.
  - id: grp.permutations.order-from-cycle-type
    reason: The census reads the order of each element of A_5 from its cycle type.
  - id: grp.permutations.eg-alternating-a5-by-type
    reason: The counts 1, 15, 20, 24 of the elements of A_5 by cycle type are used in the census and in Proof C.
  - id: grp.permutations.sign-of-a-cycle
    reason: Which cycle types are even (so which elements lie in A_5, and that every 3-cycle is even) is read from the sign of a cycle.
  - id: grp.permutations.alternating-group
    reason: A_5 is the group of even permutations of five points, of order 60 and index 2 in S_5.
  - id: grp.permutations.klein-four-in-s4
    reason: The census uses that the identity and the three double transpositions on four points form a subgroup.
  - id: grp.permutations.centraliser-of-n-cycle
    reason: Exercise 12 uses that only the powers of a 5-cycle commute with it in S_5.
  - id: grp.permutations.centre-of-sn
    reason: Exercise 15 uses that the centre of S_5 is trivial, and Exercise 13 that the centre of S_4 is.
  - id: grp.permutations.subgroup-half-even
    reason: Exercise 15 uses that a subgroup of S_5 lies in A_5 or has exactly half of its elements even.
  - id: grp.cosets.lagrange
    reason: The order of a subgroup divides 60; used in all three proofs of the main theorem and in most solutions.
  - id: grp.cosets.normal-subgroup
    reason: The definition of a normal subgroup, in the form "g x g^-1 lies in N for all g in G and x in N", is used in Proofs B and C and throughout the exercises.
  - id: grp.cosets.quotient-group
    reason: The first proof of the lemma on orders works in the quotient group G/N, whose order is the index of N.
  - id: grp.cosets.order-in-quotient
    reason: The first proof of the lemma uses that the order of the coset xN divides the order of x and divides the index of N.
  - id: grp.cosets.product-is-subgroup
    reason: The second proof of the lemma uses that HN is a subgroup when HN = NH, in particular when N is normal.
  - id: grp.cosets.product-formula
    reason: The second proof of the lemma uses |HN| = |H||N| / |H cap N|.
  - id: grp.cosets.index-multiplicative
    reason: The second proof of the lemma uses [G:N] = [G:HN][HN:N].
  - id: grp.cosets.prime-order-cyclic
    reason: The census uses that every non-identity element of a group of prime order generates it.
  - id: grp.cosets.centre
    reason: Exercises 8 and 9 use that the centre is a normal subgroup and that a group equal to its centre is abelian; Proof C and Exercises 13 and 15 exclude a normal subgroup of order 2 because its non-identity element would be central.
  - id: grp.cosets.index-two-normal
    reason: A subgroup of order 30 in A_5 would have index 2 and so be normal; used in the false statement on order 30 and in Exercises 7, 11, 12 and 16.
  - id: grp.cosets.normaliser
    reason: Exercise 12 finds the normalisers in A_5 of subgroups of orders 3, 4 and 5.
  - id: grp.cosets.conjugation-preserves-structure
    reason: Conjugation preserves orders and products; used for the conjugates of commutators in Exercises 9 and 18.
  - id: grp.foundations.order-of-element
    reason: Orders of elements are used throughout; the lemma is a statement about the order of an element.
  - id: grp.foundations.exponent-two-abelian
    reason: The census and Exercise 12 use that a group all of whose non-identity elements have order 2 is abelian.
  - id: grp.foundations.order-of-power
    reason: Exercise 8 uses that in a cyclic group of order n = ab generated by x the power x^a has order b.
  - id: grp.permutations.normal-subgroups-of-s4
    reason: Exercise 13 compares what the counting leaves with the known normal subgroups of S_4 and of A_4; the false statement on S_5 recalls that the same arithmetic had to be followed by a subgroup test for S_4.
  - id: grp.homs.kernel-normal
    reason: Exercises 3 and 7 use that the kernel of a homomorphism is a normal subgroup.
  - id: grp.homs.injective-iff-trivial-kernel
    reason: Exercises 3 and 7 use that a homomorphism with trivial kernel is injective.
  - id: grp.products.direct-product
    reason: Part (d) of Exercise 3 uses the direct product of A_5 with itself; nothing on the default route depends on it.
techniques: [tech.build-normal-subgroups-from-classes, tech.commutate-to-shrink-support, tech.catch-one-generator-and-conjugate, tech.squeeze-by-coprime-divisibility, tech.work-in-a-quotient, tech.catch-elements-of-coprime-order, tech.count-elements-by-order, tech.conjugate-by-relabelling, tech.list-the-possible-kernels, tech.combine-all-conjugates, tech.reach-a-known-generating-set, tech.intersect-two-normal-subgroups, tech.transport-structure-along-an-isomorphism, tech.ask-what-the-proof-used]
connections:
  - from: grp.permutations.a5-simple
    rel: uses
    to: grp.homs.simple-group
    reason: The statement is that the only normal subgroups of A_5 are the trivial subgroup and A_5, and that A_5 is not trivial.
  - from: grp.permutations.a5-simple
    rel: contrasts-with
    to: grp.permutations.a4-not-simple
    reason: For A_4 the class sizes 1 and 3 add up to 4, a divisor of 12, and those two classes form the normal subgroup V; for A_5 no sum of class sizes containing the 1 is a divisor of 60 other than 1 and 60.
  - from: grp.permutations.an-simple
    rel: generalises
    to: grp.permutations.a5-simple
    reason: A_n is simple for every n at least 5; the case n = 5 proved here is the base of the proofs by induction.
  - from: grp.permutations.a5-simple
    rel: illuminates
    to: grp.sylow.simple-of-order-60
    reason: Proof C uses only the numbers of elements of orders 2, 3 and 5 and the trivial centre, which is the kind of information the Sylow theorems give about an unknown group of order 60.
  - from: grp.permutations.a5-simple
    rel: illuminates
    to: grp.sylow.no-simple-below-60
    reason: A_5 is a simple group of order 60 that is not abelian, so 60 is attained as the order of such a group; that no smaller order is attained is the other statement.
  - from: grp.permutations.a5-simple
    rel: same-idea-as
    to: grp.linear.psl-simple
    reason: Proof B and the standard proof for the projective special linear groups have the same two steps, a commutator that turns an arbitrary non-identity element of a normal subgroup into an element of one generating conjugacy class (a 3-cycle, a transvection), and then the whole class by normality.
  - from: grp.permutations.orders-in-a-quotient
    rel: uses
    to: grp.cosets.order-in-quotient
    reason: The order of the coset xN divides the order of x and the index of N, which are coprime.
  - from: grp.permutations.orders-in-a-quotient
    rel: illuminates
    to: grp.sylow.normal-iff-unique
    reason: A normal Sylow p-subgroup has index prime to p, so by the lemma it contains every element of p-power order and hence every Sylow p-subgroup.
  - from: grp.permutations.normal-subgroup-containing-a-3-cycle
    rel: uses
    to: grp.permutations.three-cycles-conjugate-in-an
    reason: One 3-cycle in a normal subgroup of A_n gives all of them because any two are conjugate by an even permutation when n is at least 5.
checks:
  scripts: [checks/a5_simple.py]
  attack: {date: 2026-12-10, objections: 3, open: 0, note: "first mathematical attack with SageMath"}
---

# $A_5$ is simple

Throughout, $A_5$ is the group of the $60$ even permutations of the points $1, 2, 3, 4, 5$ ([[grp.permutations.alternating-group]]), and $e$ is the identity. Permutations compose from right to left. A *double transposition* is a product of two disjoint transpositions, such as $(1\,2)(3\,4)$. The elements of $A_5$ are the identity, the $15$ double transpositions, the $20$ three-cycles and the $24$ five-cycles ([[grp.permutations.eg-alternating-a5-by-type]]). A group is *simple* if it is not trivial and its only normal subgroups are $\lbrace e \rbrace$ and itself ([[grp.homs.simple-group]]).

## Two cases first

<!-- unit: kind=pair id=grp.permutations.pair-a5-class-sums-in-a4-and-a5 check=attacked,script -->
**Fitting classes together into a normal subgroup, in $A_4$ and in $A_5$.**

A normal subgroup contains, with each of its elements, every conjugate of that element. So it is made of whole conjugacy classes, one of which is the class $\lbrace e \rbrace$, and its order divides the order of the group ([[grp.permutations.normal-iff-union-of-classes]]).

*Case 1: $A_4$.* The $12$ elements of $A_4$ form four classes ([[grp.permutations.eg-class-splitting-a4]]): the identity alone; the three double transpositions; and two classes of four $3$-cycles each. The sizes are $1, 3, 4, 4$. A union of classes that contains the identity has one of the sizes

$$1, \qquad 1 + 3 = 4, \qquad 1 + 4 = 5, \qquad 1 + 3 + 4 = 8, \qquad 1 + 4 + 4 = 9, \qquad 1 + 3 + 4 + 4 = 12 .$$

Of these, $1$, $4$ and $12$ divide $12$. The total $4$ belongs to the set

$$V = \lbrace e,\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3) \rbrace ,$$

and $V$ is closed under products, because the product of two different double transpositions on four points is the third ([[grp.permutations.klein-four-in-s4]]). So the classes of sizes $1$ and $3$ fit together into a normal subgroup of order $4$.

*Case 2: $A_5$.* The $60$ elements of $A_5$ form five classes ([[grp.permutations.classes-of-a5]]): the identity; the $15$ double transpositions; the $20$ three-cycles; and two classes of $12$ five-cycles each. The sizes are $1, 15, 20, 12, 12$.

**Prompt.** For $A_5$, write down every total that can be made by adding to $1$ some of the numbers $15, 20, 12, 12$. Which of the totals divide $60$? What does the answer say about the normal subgroups of $A_5$, and how does it differ from what happened in $A_4$?

<details>
<summary>What the two cases share, and where they part</summary>

The totals are

$$1,\ 13,\ 16,\ 21,\ 25,\ 28,\ 33,\ 36,\ 40,\ 45,\ 48,\ 60 ,$$

and the divisors of $60$ are $1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60$. Only $1$ and $60$ are in both lists.

In both groups the method is the same: a normal subgroup is a union of classes containing $\lbrace e \rbrace$ whose size divides the order of the group, so the list of class sizes gives a short list of candidates. In $A_4$ the list of candidates is $1, 4, 12$, and the middle candidate is a subgroup. In $A_5$ the list is $1, 60$: there is no room for a normal subgroup strictly between $\lbrace e \rbrace$ and $A_5$. The arithmetic gives candidates only. That a candidate is a subgroup has to be checked separately, as it was for $V$; when there is no candidate, there is nothing to check.

</details>

## Statements

<!-- unit: kind=theorem id=grp.permutations.a5-simple check=attacked,script -->
**Theorem ($A_5$ is simple).** The only normal subgroups of $A_5$ are $\lbrace e \rbrace$ and $A_5$. Since $A_5$ has $60$ elements, it is not trivial, so $A_5$ is a simple group.

<!-- unit: kind=theorem id=grp.permutations.normal-subgroup-containing-a-3-cycle check=attacked -->
**Lemma (a normal subgroup containing a $3$-cycle).** Let $n \ge 5$ and let $N$ be a normal subgroup of $A_n$. If $N$ contains a $3$-cycle, then $N = A_n$.

The hypothesis $n \ge 5$ is what the proof below needs. The conclusion also holds for $n = 3$, because a $3$-cycle generates $A_3$, and for $n = 4$, by another argument (Exercise 3(c)); for $n \le 2$ there are no $3$-cycles.

<!-- unit: kind=theorem id=grp.permutations.orders-in-a-quotient check=attacked -->
**Lemma (elements of order coprime to the index).** Let $N$ be a normal subgroup of a group $G$ with finite index $d = [G:N]$, and let $x \in G$ have finite order $k$. If $\gcd(k, d) = 1$, then $x \in N$.

Consequently, if $p$ is a prime that does not divide $d$, then $N$ contains every element of $G$ whose order is a power of $p$. If moreover $G$ is finite, then $N$ contains every subgroup of $G$ whose order is a power of $p$, and $|N|$ is divisible by the highest power of $p$ that divides $|G|$.

Only the index of $N$ and the order of $x$ need to be finite. Normality cannot be dropped: the subgroup $H = \lbrace e, (1\,2) \rbrace$ of $S_3$ has index $3$, the element $(1\,3)$ has order $2$, which is coprime to $3$, and $(1\,3) \notin H$.

<!-- unit: kind=theorem id=grp.permutations.a5-census check=attacked,script -->
**Proposition (the census of $A_5$).**

1. $A_5$ has $1$ element of order $1$, $15$ of order $2$ (the double transpositions), $20$ of order $3$ (the $3$-cycles) and $24$ of order $5$ (the $5$-cycles), and no element of any other order.
2. $A_5$ has exactly $6$ subgroups of order $5$. Each contains $4$ of the $24$ five-cycles, and each five-cycle lies in exactly one of them.
3. $A_5$ has exactly $10$ subgroups of order $3$, one for each set of three points $\lbrace a, b, c \rbrace$: the subgroup $\lbrace e, (a\,b\,c), (a\,c\,b) \rbrace$. Each $3$-cycle lies in exactly one of them.
4. $A_5$ has exactly $5$ subgroups of order $4$, one for each point $i$: the subgroup $V_i$ consisting of $e$ and the three double transpositions that fix $i$. Each $V_i$ is a Klein four-group, and each double transposition lies in exactly one of them. No subgroup of order $4$ is cyclic.
5. Any two different subgroups among these $6 + 10 + 5 = 21$ have only the identity in common, and every element of $A_5$ lies in at least one of them: $1 + 6 \cdot 4 + 10 \cdot 2 + 5 \cdot 3 = 60$.

## Proofs

<!-- unit: kind=proof id=grp.permutations.normal-subgroup-containing-a-3-cycle.proof-conjugate-then-generate of=grp.permutations.normal-subgroup-containing-a-3-cycle check=attacked -->
**Proof of the lemma on $3$-cycles.**

*Idea.* One $3$-cycle in a normal subgroup brings all of its conjugates with it. For $n \ge 5$ those are all the $3$-cycles, and the $3$-cycles generate $A_n$.

Let $x$ be a $3$-cycle in $N$, and let $y$ be any $3$-cycle in $S_n$. Since $n \ge 5$, there is an even permutation $g$ with $g x g^{-1} = y$ ([[grp.permutations.three-cycles-conjugate-in-an]]). Because $g \in A_n$ and $N$ is normal in $A_n$, the conjugate $g x g^{-1}$ lies in $N$ ([[grp.cosets.normal-subgroup]]). So $y \in N$: every $3$-cycle lies in $N$.

$N$ is a subgroup, so it contains every product of $3$-cycles. Every element of $A_n$ is a product of $3$-cycles ([[grp.permutations.an-generated-by-3-cycles]]). Hence $A_n \subseteq N$, and so $N = A_n$. $\blacksquare$

*Uses.* [[grp.permutations.three-cycles-conjugate-in-an]], [[grp.permutations.an-generated-by-3-cycles]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct.

*Where $n \ge 5$ is used.* Only in the first step. The even conjugator of [[grp.permutations.three-cycles-conjugate-in-an]] is found by taking any conjugator and, if it is odd, multiplying it by a transposition of two points that the $3$-cycle fixes; that needs two points outside the $3$-cycle, so five points in all. In $A_4$ the eight $3$-cycles form two classes, and the step fails as stated, although the conclusion of the lemma is still true there (Exercise 3(c)).

<!-- unit: kind=proof id=grp.permutations.orders-in-a-quotient.proof-the-order-of-the-image-divides-both of=grp.permutations.orders-in-a-quotient check=attacked -->
**Proof A of the lemma on orders: look at the coset $xN$ in $G/N$.**

*Idea.* The order of the coset $xN$, as an element of the quotient group, divides the order of $x$ and also divides the order of the quotient group. Two coprime numbers have only $1$ as a common divisor.

Since $N$ is normal, the cosets of $N$ form the quotient group $G/N$, which has $d = [G:N]$ elements ([[grp.cosets.quotient-group]]). Let $t$ be the order of the element $xN$ of $G/N$.

- $t$ divides $k$. Indeed $(xN)^k = x^k N = eN = N$, the identity of $G/N$, and an element raised to a power is the identity only if its order divides that power ([[grp.foundations.order-of-element]]; this is part 2 of [[grp.cosets.order-in-quotient]]).
- $t$ divides $d$, because the order of an element of a finite group divides the order of the group ([[grp.cosets.lagrange]]; this is part 3 of [[grp.cosets.order-in-quotient]]).

So $t$ is a common divisor of $k$ and $d$. Since $\gcd(k, d) = 1$, $t = 1$. That means $xN$ is the identity of $G/N$, that is $xN = N$, that is $x \in N$.

*The consequences.* Let $p$ be a prime not dividing $d$. If the order of $x$ is a power $p^a$ of $p$, then $\gcd(p^a, d) = 1$, because the only prime dividing $p^a$ is $p$. So $x \in N$ by what has been proved. Now let $G$ be finite and let $P$ be a subgroup of $G$ of order $p^b$. The order of each element of $P$ divides $p^b$ ([[grp.cosets.lagrange]]), so it is a power of $p$, and the element lies in $N$; hence $P \subseteq N$. Finally write $|G| = p^c m$ with $p$ not dividing $m$. From $|G| = |N| \cdot d$ ([[grp.cosets.lagrange]]) and the fact that $p$ does not divide $d$, the whole of $p^c$ divides $|N|$. $\blacksquare$

*Uses.* [[grp.cosets.quotient-group]], [[grp.cosets.order-in-quotient]], [[grp.cosets.lagrange]], [[grp.foundations.order-of-element]].
*Packaging.* Direct. The move is [[tech.work-in-a-quotient]] followed by [[tech.squeeze-by-coprime-divisibility]].

<!-- unit: kind=proof id=grp.permutations.orders-in-a-quotient.proof-count-the-cosets-inside-the-product of=grp.permutations.orders-in-a-quotient check=attacked -->
**Proof B of the lemma on orders, for finite $G$: count the cosets of $N$ inside $\langle x \rangle N$.**

*Idea.* The subgroup $\langle x \rangle N$ is made of some of the cosets of $N$. Their number divides the order of $x$, by the product formula, and divides the index of $N$, by the tower law.

Let $G$ be finite and let $H = \langle x \rangle$, a subgroup of order $k$. Since $N$ is normal, $hN = Nh$ for every $h \in H$, so $HN = NH$, and therefore $HN$ is a subgroup of $G$ ([[grp.cosets.product-is-subgroup]]). It contains $N$. Let $t = [HN : N]$.

- $t$ divides $k$. By the product formula ([[grp.cosets.product-formula]]), $|HN| = |H| \cdot |N| / |H \cap N|$, so $t = |HN| / |N| = k / |H \cap N|$, and $t \cdot |H \cap N| = k$.
- $t$ divides $d$. By the tower law for $N \le HN \le G$ ([[grp.cosets.index-multiplicative]]), $d = [G:N] = [G:HN] \cdot [HN:N] = [G:HN] \cdot t$.

Since $\gcd(k, d) = 1$, $t = 1$. So $HN = N$, and $x \in H \subseteq HN = N$. $\blacksquare$

*Uses.* [[grp.cosets.product-is-subgroup]], [[grp.cosets.product-formula]], [[grp.cosets.index-multiplicative]].
*Packaging.* Direct. The move is [[tech.squeeze-by-coprime-divisibility]].

**Comparing the two proofs of the lemma.** They are one idea in two packagings. The number $t$ is the same in both: the cosets of $N$ inside $\langle x \rangle N$ are the powers of $xN$, so $[\langle x \rangle N : N]$ is the order of $xN$ in $G/N$. Proof A is shorter and needs only the index of $N$ and the order of $x$ to be finite. Proof B needs $G$ finite, because it uses the product formula for orders, but it never forms the quotient group, and it shows what normality was used for: only to make $\langle x \rangle N$ a subgroup. So Proof B gives a slightly more general statement: if $N$ is any subgroup of a finite group $G$, and $\langle x \rangle N = N \langle x \rangle$, and the order of $x$ is coprime to $[G:N]$, then $x \in N$. In the witness with $S_3$ under the statement, $\langle (1\,3) \rangle H$ has four elements and is not a subgroup.

<!-- unit: kind=proof id=grp.permutations.a5-census.proof-count-by-cycle-type-and-share-out of=grp.permutations.a5-census check=attacked,script -->
**Proof of the census.**

*Idea.* Count the elements by cycle type. Then share the elements of each order out among the subgroups that can contain them: a subgroup of prime order $p$ uses up $p - 1$ elements of order $p$, and two different ones overlap only in $e$.

*Part 1.* The even cycle types on five points are $1^5$, $2^2 1$, $3\,1^2$ and $5$, with $1$, $15$, $20$ and $24$ elements ([[grp.permutations.eg-alternating-a5-by-type]]). The order of a permutation is the least common multiple of its cycle lengths ([[grp.permutations.order-from-cycle-type]]), which gives the orders $1$, $2$, $3$ and $5$.

*Parts 2 and 3.* Let $p$ be $3$ or $5$. A subgroup $P$ of order $p$ is cyclic, and each of its $p - 1$ elements other than $e$ generates it and so has order $p$ ([[grp.cosets.prime-order-cyclic]]). Conversely, an element $x$ of order $p$ lies in the subgroup $\langle x \rangle$ of order $p$, and in no other subgroup of order $p$: if $x \in P$ with $|P| = p$, then $\langle x \rangle \subseteq P$ and both have $p$ elements, so $P = \langle x \rangle$. Hence the elements of order $p$ are shared out among the subgroups of order $p$, with $p - 1$ in each and none in two. For $p = 5$ that gives $24 / 4 = 6$ subgroups, and for $p = 3$ it gives $20 / 2 = 10$. The subgroup generated by the $3$-cycle $(a\,b\,c)$ is $\lbrace e, (a\,b\,c), (a\,c\,b) \rbrace$, and its two $3$-cycles are the only $3$-cycles that move exactly the points $a, b, c$; so the ten subgroups of order $3$ correspond to the ten sets of three points.

*Part 4.* Fix a point $i$. The double transpositions fixing $i$ are the three double transpositions on the other four points. With $e$ they form a subgroup $V_i$, by [[grp.permutations.klein-four-in-s4]] applied to those four points; it has order $4$ and each of its elements other than $e$ has order $2$, so it is a Klein four-group and is not cyclic. A double transposition moves four points and fixes exactly one, so it lies in exactly one $V_i$, the one for the point it fixes.

It remains to show that every subgroup $Q$ of order $4$ is one of the $V_i$. The order of each element of $Q$ divides $4$ ([[grp.cosets.lagrange]]), and $A_5$ has no element of order $4$ by part 1; so $Q$ is not cyclic, and its three elements other than $e$ are double transpositions. Let $s \in Q$ be one of them, fixing the point $i$ only, and let $u$ be any element of $Q$. Every element of $Q$ other than $e$ has order $2$, and such a group is abelian ([[grp.foundations.exponent-two-abelian]]). So $u s u^{-1} = s$. By [[grp.permutations.conjugation-relabels]], $u s u^{-1}$ is the double transposition obtained by applying $u$ to every entry of $s$, and it fixes the point $u(i)$ only. Since it equals $s$, $u(i) = i$. So every element of $Q$ fixes $i$, which means $Q \subseteq V_i$; both have $4$ elements, so $Q = V_i$.

*Part 5.* Two different subgroups of the same prime order meet in a proper subgroup of each, which is $\lbrace e \rbrace$ ([[grp.cosets.prime-order-cyclic]]). Two of the subgroups with different orders have coprime orders ($3$ and $4$, or $3$ and $5$, or $4$ and $5$), and two subgroups of coprime orders meet in $\lbrace e \rbrace$, because the order of their intersection divides both orders ([[grp.cosets.lagrange]]). Two different subgroups $V_i$ and $V_j$ meet in $\lbrace e \rbrace$ because an element of $V_i$ other than $e$ fixes the point $i$ only. Every element of $A_5$ other than $e$ has order $2$, $3$ or $5$ by part 1, and lies in some $V_i$, in a subgroup of order $3$ or in a subgroup of order $5$ accordingly. The count $1 + 24 + 20 + 15 = 60$ confirms that nothing is left over. $\blacksquare$

*Uses.* [[grp.permutations.eg-alternating-a5-by-type]], [[grp.permutations.order-from-cycle-type]], [[grp.cosets.prime-order-cyclic]], [[grp.permutations.klein-four-in-s4]], [[grp.permutations.conjugation-relabels]], [[grp.foundations.exponent-two-abelian]], [[grp.cosets.lagrange]].
*Packaging.* Direct: a count, then a sharing out. The move is [[tech.count-elements-by-order]].

<!-- unit: kind=proof id=grp.permutations.a5-simple.proof-add-up-class-sizes of=grp.permutations.a5-simple check=attacked,script -->
**Proof A that $A_5$ is simple: add up class sizes.**

*Idea.* A normal subgroup is a union of conjugacy classes that includes $\lbrace e \rbrace$, and its order divides $60$. No sum of $1$ with some of $15, 20, 12, 12$ divides $60$, except $1$ and $60$.

Let $N$ be a normal subgroup of $A_5$. By [[grp.permutations.normal-iff-union-of-classes]], $N$ is a union of conjugacy classes of $A_5$, and one of them is $\lbrace e \rbrace$ because $e \in N$. The classes of $A_5$ have sizes $1, 15, 20, 12, 12$ ([[grp.permutations.classes-of-a5]]). So

$$|N| = 1 + (\text{a sum of some of the numbers } 15,\ 20,\ 12,\ 12) .$$

The sixteen ways of choosing which of the four numbers to include give the totals

$$1,\ 13,\ 16,\ 21,\ 25,\ 28,\ 33,\ 36,\ 40,\ 45,\ 48,\ 60$$

(the table is in [[grp.permutations.eg-a5-table-of-class-sums]]). By Lagrange's theorem ([[grp.cosets.lagrange]]), $|N|$ divides $60$, so $|N|$ is one of $1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60$. The only numbers in both lists are $1$ and $60$. If $|N| = 1$ then $N = \lbrace e \rbrace$, and if $|N| = 60$ then $N = A_5$. $\blacksquare$

*Uses.* [[grp.permutations.normal-iff-union-of-classes]], [[grp.permutations.classes-of-a5]], [[grp.cosets.lagrange]].
*Packaging.* Direct: a finite list of candidates, all but two excluded by arithmetic. The move is [[tech.build-normal-subgroups-from-classes]].

<!-- unit: kind=proof id=grp.permutations.a5-simple.proof-force-a-3-cycle of=grp.permutations.a5-simple check=attacked,script -->
**Proof B that $A_5$ is simple: force a $3$-cycle.**

*Idea.* Start from any element $x \ne e$ of a normal subgroup $N$. For a well-chosen $3$-cycle $g$, the element $g x g^{-1} x^{-1}$ lies in $N$ and is a $3$-cycle. Then the lemma on $3$-cycles finishes.

Let $N \ne \lbrace e \rbrace$ be a normal subgroup of $A_5$, and choose $x \in N$ with $x \ne e$. For any $g \in A_5$, the element

$$w = (g x g^{-1})\, x^{-1}$$

lies in $N$: the first factor is in $N$ because $N$ is normal in $A_5$ and $g \in A_5$, the second because $N$ is a subgroup. Every $3$-cycle is even ([[grp.permutations.sign-of-a-cycle]]), so $g$ may be any $3$-cycle. The element $x$ is a $3$-cycle, a double transposition or a $5$-cycle, since these are the cycle types of the elements of $A_5$ other than $e$.

*Case 1: $x$ is a $3$-cycle.* Then $N$ contains a $3$-cycle already.

*Case 2: $x$ is a double transposition.* Write $x = (a\,b)(c\,d)$, and let $f$ be the fifth point. Take $g = (a\,b\,f)$. Conjugating by $g$ applies $g$ to every entry ([[grp.permutations.conjugation-relabels]]): $g$ sends $a \mapsto b$, $b \mapsto f$ and fixes $c$ and $d$, so

$$g x g^{-1} = (b\,f)(c\,d) .$$

Since $x^{-1} = x$, and $(c\,d)$ commutes with $(a\,b)$ and has square $e$,

$$w = (b\,f)(c\,d)\,(a\,b)(c\,d) = (b\,f)(a\,b) .$$

Reading from the right: $a \mapsto b \mapsto f$; $f \mapsto f \mapsto b$; $b \mapsto a \mapsto a$. So $w = (a\,f\,b)$, a $3$-cycle in $N$.

*Case 3: $x$ is a $5$-cycle.* Write $x = (a\,b\,c\,d\,f)$ and take $g = (a\,b\,c)$. Applying $g$ to every entry of $x$,

$$g x g^{-1} = (b\,c\,a\,d\,f) .$$

Now compute $w = (g x g^{-1}) x^{-1}$ point by point. The permutation $x^{-1}$ sends $a \mapsto f$, $b \mapsto a$, $c \mapsto b$, $d \mapsto c$, $f \mapsto d$, and $g x g^{-1}$ sends $b \mapsto c$, $c \mapsto a$, $a \mapsto d$, $d \mapsto f$, $f \mapsto b$. So the product, with $x^{-1}$ applied first, sends

$$a \mapsto f \mapsto b, \qquad b \mapsto a \mapsto d, \qquad d \mapsto c \mapsto a, \qquad c \mapsto b \mapsto c, \qquad f \mapsto d \mapsto f .$$

So $w = (a\,b\,d)$, a $3$-cycle in $N$.

In every case $N$ contains a $3$-cycle. By [[grp.permutations.normal-subgroup-containing-a-3-cycle]] with $n = 5$, $N = A_5$. So the only normal subgroups of $A_5$ are $\lbrace e \rbrace$ and $A_5$. $\blacksquare$

*Uses.* [[grp.permutations.normal-subgroup-containing-a-3-cycle]], [[grp.permutations.conjugation-relabels]], [[grp.permutations.sign-of-a-cycle]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct, by cases on the cycle type of one element. The moves are [[tech.commutate-to-shrink-support]] (the element $g x g^{-1} x^{-1}$ moves three points, where $x$ moved four or five) and then [[tech.catch-one-generator-and-conjugate]].

<!-- unit: kind=proof id=grp.permutations.a5-simple.proof-orders-in-the-quotient of=grp.permutations.a5-simple check=attacked,script -->
**Proof C that $A_5$ is simple: count elements of orders $5$, $3$ and $2$.**

*Idea.* For each prime $p$, a normal subgroup $N$ either has index divisible by $p$ or contains every element of order $p$. There are $24$, $20$ and $15$ elements of orders $5$, $3$ and $2$, too many to fit into a small subgroup, and the index cannot be divisible by too much.

Let $N$ be a normal subgroup of $A_5$, let $m = |N|$ and let $d = 60 / m$ be its index. By [[grp.permutations.orders-in-a-quotient]] and part 1 of [[grp.permutations.a5-census]]:

- if $5$ does not divide $d$, then $N$ contains all $24$ elements of order $5$;
- if $3$ does not divide $d$, then $N$ contains all $20$ elements of order $3$;
- if $2$ does not divide $d$, then $N$ contains all $15$ elements of order $2$.

*Case 1: $5$ does not divide $d$.* Then $N$ contains $e$ and $24$ elements of order $5$, so $m \ge 25$. The divisors of $60$ that are at least $25$ are $30$ and $60$, so $d$ is $2$ or $1$. In either case $3$ does not divide $d$, so $N$ also contains the $20$ elements of order $3$, and $m \ge 1 + 24 + 20 = 45$. Hence $m = 60$ and $N = A_5$.

*Case 2: $5$ divides $d$ and $3$ does not divide $d$.* Since $5$ divides $d$ and $m \cdot d = 60$, $m$ divides $12$. But $N$ contains $e$ and the $20$ elements of order $3$, so $m \ge 21$. This case does not occur.

*Case 3: $5$ and $3$ both divide $d$.* Then $15$ divides $d$, so $m$ divides $4$: $m$ is $1$, $2$ or $4$.

If $m = 4$, then $d = 15$ is odd, so $N$ contains all $15$ elements of order $2$, and $m \ge 16$. That is impossible.

If $m = 2$, write $N = \lbrace e, z \rbrace$ with $z \ne e$. For every $g \in A_5$ the conjugate $g z g^{-1}$ lies in $N$ and is not $e$, so $g z g^{-1} = z$: the element $z$ commutes with every element of $A_5$. That is impossible, by the following argument. Since $z \ne e$, there is a point $a$ with $z(a) = b \ne a$. Choose two points $u, v$ different from $a$ and $b$ and from each other, which is possible because there are five points, and let $g = (b\,u\,v)$, an element of $A_5$ that fixes $a$. Then $g^{-1}(a) = a$, so

$$(g z g^{-1})(a) = g(z(a)) = g(b) = u \ne b = z(a) ,$$

and $g z g^{-1} \ne z$.

So $m = 1$ in Case 3, and $N = \lbrace e \rbrace$. The three cases cover all possibilities, and in each $N$ is $\lbrace e \rbrace$ or $A_5$. $\blacksquare$

*Uses.* [[grp.permutations.orders-in-a-quotient]], part 1 of [[grp.permutations.a5-census]], [[grp.cosets.lagrange]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct, by cases on which of the primes $3$ and $5$ divide the index. The move is [[tech.catch-elements-of-coprime-order]], with the counts supplied by [[tech.count-elements-by-order]].

**Comparing the three proofs.** These are three different ideas.

- *What each uses.* Proof A uses the complete list of class sizes of $A_5$, including the fact that the $24$ five-cycles split into two classes of $12$, which is the delicate part of [[grp.permutations.classes-of-a5]]. (The arithmetic gives the same verdict if the $24$ five-cycles are counted as one block, as justified in [[grp.permutations.eg-a5-table-of-class-sums]]: the totals are then $1, 16, 21, 25, 36, 40, 45, 60$, and again only $1$ and $60$ divide $60$. So the verdict does not depend on whether the five-cycles form one class or two classes of equal size. The proof still needs that the $15$ double transpositions form a single class of $A_5$ and that the $20$ three-cycles do.) Proof B uses no class sizes at all: it needs how to conjugate by relabelling, that the $3$-cycles are conjugate in $A_5$, and that they generate. Proof C uses only how many elements have each order, and that no element other than $e$ commutes with everything; it never asks which elements are conjugate.
- *What each shows that the others hide.* Proof A shows that simplicity of $A_5$ can be read off from five numbers. Proof B is constructive: from any $x \ne e$ it produces a $3$-cycle. If $x$ is already a $3$-cycle it uses $x$ itself, and otherwise it uses the product of a conjugate of $x$ and $x^{-1}$, and so shows how the whole group is rebuilt from any one of its elements (Exercise 9). Proof C shows how little of $A_5$ is used: any group of order $60$ with $24$ elements of order $5$, $20$ of order $3$, $15$ of order $2$ and trivial centre is simple by the same argument (Exercise 19).
- *Which generalises.* Proof B is the one that extends to $A_n$ for every $n \ge 5$: for larger $n$ there are more cycle types to treat, and the same commutator handles them ([[grp.permutations.an-simple]]). Proof A works for each $n$ separately as long as the class sizes are known and the arithmetic happens to leave no candidate, as it does for $n = 6$ and $n = 7$ (Exercise 17); it gives no reason why it should keep working. Proof C is the model for arguments about groups of a given order that are not given as permutation groups ([[grp.sylow.simple-of-order-60]]); for $A_6$ the counting alone no longer finishes (Exercise 17).

A fourth proof, which sees a non-trivial normal subgroup of $A_5$ as a group that must move every point to every other, is [[grp.permutations.a5-simple.proof-a-normal-subgroup-is-transitive]], in a later lesson.

## Examples and false neighbours

<!-- unit: kind=example id=grp.permutations.eg-a5-table-of-class-sums check=attacked,script -->
**Example (the table of sums for $A_5$).** The classes of $A_5$ other than $\lbrace e \rbrace$ have sizes $15$ (double transpositions), $20$ (three-cycles), $12$ and $12$ (five-cycles). Each row gives a choice of classes to add to $\lbrace e \rbrace$ and the resulting total. A row with a single $12$ stands for two choices, one for each class of five-cycles.

| Classes added to the identity | Total | Divides $60$? |
|---|---|---|
| none | $1$ | yes |
| $12$ | $13$ | no |
| $15$ | $16$ | no |
| $20$ | $21$ | no |
| $12 + 12$ | $25$ | no |
| $15 + 12$ | $28$ | no |
| $20 + 12$ | $33$ | no |
| $15 + 20$ | $36$ | no |
| $15 + 12 + 12$ | $40$ | no |
| $20 + 12 + 12$ | $45$ | no |
| $15 + 20 + 12$ | $48$ | no |
| $15 + 20 + 12 + 12$ | $60$ | yes |

The sixteen choices give twelve different totals, and only the first and the last divide $60$.

*A remark on the two classes of five-cycles.* The rows with a single $12$ could have been left out for another reason. If $x$ is a five-cycle, then $x$ and $x^2$ lie in different classes of $A_5$ ([[grp.permutations.classes-of-a5]]), and a subgroup that contains $x$ contains $x^2$. So a normal subgroup contains both classes of five-cycles or neither. With the five-cycles treated as one block of $24$, the totals are $1, 16, 21, 25, 36, 40, 45, 60$, and again only $1$ and $60$ divide $60$.

<!-- unit: kind=example id=grp.permutations.eg-a5-three-cycle-from-a-double-transposition check=attacked,script -->
**Example (a $3$-cycle from $(1\,2)(3\,4)$).** Let $x = (1\,2)(3\,4)$ and $g = (1\,2\,5)$. Applying $g$ to the entries of $x$ gives

$$g x g^{-1} = (2\,5)(3\,4) .$$

The two double transpositions $x$ and $g x g^{-1}$ share the transposition $(3\,4)$, which cancels in their product:

$$x \cdot g x g^{-1} = (1\,2)(3\,4)(2\,5)(3\,4) = (1\,2)(2\,5) = (1\,2\,5), \qquad g x g^{-1} \cdot x = (2\,5)(1\,2) = (1\,5\,2) .$$

Either product is a $3$-cycle, and both lie in every normal subgroup of $A_5$ that contains $x$. The second product is the element $g x g^{-1} x^{-1}$ of Proof B, because $x^{-1} = x$. The fifth point is essential: $g$ had to move a point of $x$ to the point that $x$ fixes.

<!-- unit: kind=example id=grp.permutations.eg-a5-three-cycle-from-a-5-cycle check=attacked,script -->
**Example (a $3$-cycle from $(1\,2\,3\,4\,5)$).** Let $x = (1\,2\,3\,4\,5)$ and $g = (1\,2\,3)$. Applying $g$ to the entries of $x$,

$$g x g^{-1} = (2\,3\,1\,4\,5) = (1\,4\,5\,2\,3), \qquad x^{-1} = (1\,5\,4\,3\,2) .$$

Multiply, applying $x^{-1}$ first:

$$1 \mapsto 5 \mapsto 2, \qquad 2 \mapsto 1 \mapsto 4, \qquad 4 \mapsto 3 \mapsto 1, \qquad 3 \mapsto 2 \mapsto 3, \qquad 5 \mapsto 4 \mapsto 5 .$$

So $g x g^{-1} x^{-1} = (1\,2\,4)$.

*Why the answer moves so few points.* Group the same product the other way: $g x g^{-1} x^{-1} = g \cdot (x g^{-1} x^{-1})$. The second factor is a conjugate of $g^{-1} = (1\,3\,2)$; applying $x$ to its entries gives $x g^{-1} x^{-1} = (2\,4\,3)$. So the product is $(1\,2\,3)(2\,4\,3)$, a product of two $3$-cycles, which can move at most the points $1, 2, 3, 4$ whatever $x$ does to the rest. Here it moves three of them. Reading the product as $(g x g^{-1}) x^{-1}$ shows that it lies in every normal subgroup containing $x$; reading it as $g (x g^{-1} x^{-1})$ shows that it moves few points. This double reading is stated in general in [[grp.permutations.commutator-shrinks-support]].

<!-- unit: kind=example id=grp.permutations.eg-a5-census-of-subgroups check=attacked,script -->
**Example (the $21$ subgroups of the census, written out).**

*Order $5$.* Let $P = \langle x \rangle$ be a subgroup of order $5$. The four powers $x, x^2, x^3, x^4$ are five-cycles, and they send the point $1$ to four different points: if $x^j(1) = x^k(1)$ with $1 \le k < j \le 4$, then the five-cycle $x^{j-k}$ would fix $1$. So exactly one element of $P$ sends $1$ to $2$. The five-cycles sending $1$ to $2$ are $(1\,2\,a\,b\,c)$ with $a, b, c$ the points $3, 4, 5$ in some order, six in all. So the six subgroups of order $5$ are generated by

$$(1\,2\,3\,4\,5),\quad (1\,2\,3\,5\,4),\quad (1\,2\,4\,3\,5),\quad (1\,2\,4\,5\,3),\quad (1\,2\,5\,3\,4),\quad (1\,2\,5\,4\,3) .$$

*Order $3$.* One subgroup $\lbrace e, (a\,b\,c), (a\,c\,b) \rbrace$ for each of the ten sets of three points, for instance $\langle (1\,2\,3) \rangle$ and $\langle (3\,4\,5) \rangle$.

*Order $4$.* One for each point, named by the point its elements fix:

$$\begin{aligned}
V_1 &= \lbrace e,\ (2\,3)(4\,5),\ (2\,4)(3\,5),\ (2\,5)(3\,4) \rbrace, &\quad V_2 &= \lbrace e,\ (1\,3)(4\,5),\ (1\,4)(3\,5),\ (1\,5)(3\,4) \rbrace, \\
V_3 &= \lbrace e,\ (1\,2)(4\,5),\ (1\,4)(2\,5),\ (1\,5)(2\,4) \rbrace, &\quad V_4 &= \lbrace e,\ (1\,2)(3\,5),\ (1\,3)(2\,5),\ (1\,5)(2\,3) \rbrace, \\
V_5 &= \lbrace e,\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3) \rbrace . &&
\end{aligned}$$

None of these $21$ subgroups is normal in $A_5$, by the theorem. For the $V_i$ this can be seen directly: by [[grp.permutations.conjugation-relabels]], conjugating a double transposition that fixes $i$ by $g$ gives a double transposition that fixes $g(i)$, so $g V_i g^{-1} = V_{g(i)}$, and some $g \in A_5$ moves $i$.

<!-- unit: kind=example id=grp.permutations.eg-a5-where-the-proofs-stop-for-a4 check=attacked,script -->
**Example (where each proof stops for $A_4$).** $A_4$ is not simple ([[grp.permutations.a4-not-simple]]), so each of the three proofs must break when the five points are replaced by four. Here is the place in each.

*Proof A.* The class sizes are $1, 3, 4, 4$, and the total $1 + 3 = 4$ divides $12$. The arithmetic leaves a candidate, and the candidate $V$ is a subgroup.

*Proof B.* Case 1 survives: a normal subgroup $N$ of $A_4$ containing a $3$-cycle is $A_4$ (Exercise 3(c)). Case 3 does not arise, since there are no five-cycles. Case 2 fails. For $x = (a\,b)(c\,d)$ the proof takes $g = (a\,b\,f)$ with $f$ the fifth point, and there is no fifth point. No other choice of $g$ helps: every conjugate of $x$ by an element of $A_4$ is one of the three double transpositions, and products of these stay inside $V$. For example, with $g = (1\,2\,3)$ and $x = (1\,2)(3\,4)$, $g x g^{-1} = (2\,3)(1\,4)$ and $g x g^{-1} x^{-1} = (1\,3)(2\,4)$.

*Proof C.* $A_4$ has $3$ elements of order $2$ and $8$ of order $3$. Let $N$ be normal of order $m$ and index $d = 12 / m$. If $3$ does not divide $d$, then $N$ contains the eight elements of order $3$, so $m \ge 9$ and $m = 12$. If $3$ divides $d$, then $m$ divides $4$. The value $m = 2$ is excluded as in Proof C: the argument given there for a central element needs only two points besides $a$ and $b$, and four points supply them. For $m = 4$ the index is $3$, which is odd, so $N$ contains the three elements of order $2$; that requires $m \ge 4$, which is no contradiction. Three involutions and the identity fit exactly, and they are $V$. In $A_5$ the corresponding count was $15 + 1 > 4$.

<!-- unit: kind=example id=grp.permutations.eg-a5-s5-is-not-simple check=attacked,script -->
**Non-example ($S_5$ is not simple, and where the argument of Proof B leads there).** $A_5$ is a normal subgroup of $S_5$ of index $2$ ([[grp.permutations.alternating-group]]), so $S_5$ is not simple. Run the argument of Proof B inside $S_5$ to see what it does give.

Let $N \ne \lbrace e \rbrace$ be a normal subgroup of $S_5$ and let $x \in N$, $x \ne e$.

- If $x$ is even, the element $w = g x g^{-1} x^{-1}$ of Proof B, or $x$ itself, is a $3$-cycle in $N$. (Proof B used only that $g x g^{-1} \in N$, which holds here because $N$ is normal in $S_5$.)
- If $x$ is odd, its cycle type is $2\,1^3$, $4\,1$ or $3\,2$. If $x$ is a $4$-cycle, then $x^2$ is a double transposition in $N$, and the previous case applies to $x^2$. If $x = (a\,b\,c)(d\,f)$, then $x^2 = (a\,c\,b)$ is a $3$-cycle in $N$. If $x = (a\,b)$, choose a third point $c$; conjugating $x$ by $(a\,c)$ gives $(c\,b)$, which lies in $N$, and $(a\,b)(b\,c) = (a\,b\,c)$ is a $3$-cycle in $N$.

So $N$ contains a $3$-cycle. All $3$-cycles are conjugate in $S_5$ ([[grp.permutations.conjugacy-is-cycle-type]]), so $N$ contains them all, and they generate $A_5$ ([[grp.permutations.an-generated-by-3-cycles]]). Hence $A_5 \subseteq N$, and $|N|$ is a multiple of $60$ dividing $120$: $N = A_5$ or $N = S_5$. The argument ends at $A_5$, not at $S_5$, because everything it constructs is a product of $3$-cycles. The normal subgroups of $S_5$ are therefore $\lbrace e \rbrace$, $A_5$ and $S_5$; Exercise 15 reaches the same list another way.

<!-- unit: kind=false-statement id=grp.permutations.false-simple-means-no-proper-subgroups check=attacked,script -->
**False: "a simple group has no subgroups other than itself and the trivial subgroup."**

*Why it is tempting.* The word suggests a group with no parts. For abelian groups the statement is true: an abelian simple group has prime order ([[grp.homs.simple-abelian]]), and a group of prime order has no other subgroups.

*Witness.* $A_5$ is simple and has subgroups of orders $2, 3, 4, 5, 6, 10$ and $12$:

$$\begin{aligned}
&\langle (1\,2)(3\,4) \rangle, \qquad \langle (1\,2\,3) \rangle, \qquad V_5, \qquad \langle (1\,2\,3\,4\,5) \rangle, \\
&\langle (1\,2\,3),\ (1\,2)(4\,5) \rangle \text{ of order } 6, \qquad \langle (1\,2\,3\,4\,5),\ (2\,5)(3\,4) \rangle \text{ of order } 10, \\
&\text{the even permutations fixing the point } 5, \text{ of order } 12 .
\end{aligned}$$

*Where the argument fails.* Simplicity restricts the *normal* subgroups only. A subgroup $H$ is normal when $g H g^{-1} = H$ for every $g$, and none of the subgroups above passes that test. For instance, conjugating $(1\,2\,3)$ by $(1\,2)(3\,4)$ gives $(2\,1\,4) = (1\,4\,2)$, which is not in $\langle (1\,2\,3) \rangle$. The same false statement, with $A_5$ again as the witness, is [[grp.homs.false-simple-has-no-subgroups]].

<!-- unit: kind=false-statement id=grp.permutations.false-a5-has-a-subgroup-of-order-30 check=attacked,script -->
**False: "$A_5$ has a subgroup of each order dividing $60$."**

*Why it is tempting.* Subgroups of orders $1, 2, 3, 4, 5, 6, 10, 12$ and $60$ have just been listed, and Lagrange's theorem says that the order of a subgroup divides $60$; it is natural to read it backwards.

*Witness.* There is no subgroup of order $30$. Such a subgroup would have index $2$, so it would be normal ([[grp.cosets.index-two-normal]]), and $A_5$ has no normal subgroup of order $30$ because it is simple.

*Where the argument fails.* Lagrange's theorem goes in one direction only: the order of a subgroup divides the order of the group, and nothing says that every divisor occurs. $A_4$, with no subgroup of order $6$, is the smallest group in which a divisor is missed ([[grp.permutations.a4-no-subgroup-of-order-6]]). In $A_5$ the divisors $15$ and $20$ are missed as well; that needs other tools and is proved in [[grp.permutations.subgroups-of-a5]]. The check script lists all $59$ subgroups of $A_5$ and finds exactly the orders $1, 2, 3, 4, 5, 6, 10, 12, 60$.

<!-- unit: kind=false-statement id=grp.permutations.false-normal-subgroup-contains-all-elements-of-order-p check=attacked,script -->
**False: "if a prime $p$ divides the order of a normal subgroup $N$ of a finite group, then $N$ contains every element of order $p$" (the lemma on orders with the wrong divisibility condition).**

*Why it is tempting.* Proof C used the lemma in the form "$N$ contains all $24$ elements of order $5$", and in that proof $5$ did divide $|N|$. It is easy to remember the condition as one on $|N|$.

*Witness.* In the Klein four-group $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, which is abelian, the subgroup $N = \lbrace e, (1\,2)(3\,4) \rbrace$ is normal and has order $2$. The prime $2$ divides $|N|$, and $N$ misses the two other elements of order $2$.

*Where the argument fails.* The condition in [[grp.permutations.orders-in-a-quotient]] is that $p$ does not divide the *index* $[G:N]$. Here the index is $2$. In Proof A of the lemma, the order of the coset $(1\,3)(2\,4)N$ divides $2$ (the order of the element) and divides $2$ (the index), and nothing forces it to be $1$; in fact it is $2$. When $p$ divides $|G|$ exactly once, as $5$ divides $60$, the two conditions "$p$ divides $|N|$" and "$p$ does not divide $[G:N]$" agree, which is why the slip is not visible in Proof C.

<!-- unit: kind=false-statement id=grp.permutations.false-coprime-order-lies-in-any-subgroup check=attacked,script -->
**False: "if $H$ is a subgroup of index $d$ in a finite group $G$ and the order of $x$ is coprime to $d$, then $x \in H$" (the hypothesis that the subgroup is normal, dropped).**

*Why it is tempting.* The statement of the lemma mentions only an index and an order, and Lagrange's theorem needs no normality.

*Witness.* $G = S_3$, $H = \lbrace e, (1\,2) \rbrace$ of index $3$, and $x = (1\,3)$ of order $2$. No smaller group will do: a group of order less than $6$ is abelian, and all its subgroups are normal.

*Where the argument fails.* Proof A of the lemma begins by forming the quotient group $G/N$, and the cosets of $H$ do not form a group when $H$ is not normal. Proof B begins by saying that $\langle x \rangle H$ is a subgroup; here $\langle x \rangle H = \lbrace e, (1\,2), (1\,3), (1\,3)(1\,2) \rbrace$ has four elements, and $4$ does not divide $6$.

<!-- unit: kind=false-statement id=grp.permutations.false-class-arithmetic-proves-s5 check=attacked,script -->
**False: "the arithmetic of class sizes alone shows that the normal subgroups of $S_5$ are $\lbrace e \rbrace$, $A_5$ and $S_5$."**

*Why it is tempting.* The arithmetic alone settled $A_5$, and for $S_4$ the totals that divide $24$ are $1, 4, 12, 24$, each the order of a normal subgroup ([[grp.permutations.normal-subgroups-of-s4]]).

*Witness.* The classes of $S_5$ are its cycle types ([[grp.permutations.conjugacy-is-cycle-type]]), of sizes $1$ (identity), $10$ (transpositions), $15$ (double transpositions), $20$ (three-cycles), $20$ (type $3\,2$), $30$ (four-cycles) and $24$ (five-cycles). The total

$$1 + 15 + 24 = 40$$

divides $120$. So does $1 + 15 + 20 + 24 = 60$ with the class of type $3\,2$ in place of the three-cycles. Neither set is a subgroup. The first contains $(1\,2)(3\,4)$ and $(1\,2)(3\,5)$ but not their product $(3\,4)(3\,5) = (3\,5\,4)$. The second contains $(1\,2\,3)(4\,5)$ but not its square $(1\,3\,2)$.

*Where the argument fails.* [[grp.permutations.normal-iff-union-of-classes]] says that a normal subgroup is a union of classes of a size dividing the order. The converse needs the union to be closed under products, which the arithmetic cannot see ([[grp.permutations.false-union-of-classes-of-right-size-is-a-subgroup]]). For $A_5$ this did not matter, because the arithmetic left no candidate to test. Exercise 2 lists all the totals for $S_5$.

## Exercises

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Compute, writing each answer in cycle notation.

(a) For $x = (1\,3)(2\,5)$ and $g = (1\,3\,4)$: the conjugate $g x g^{-1}$, and the product $x \cdot (g x g^{-1})$.
(b) For $x = (1\,3\,5\,2\,4)$ and $g = (1\,3\,5)$: the conjugate $g x g^{-1}$, and the product $(g x g^{-1}) \cdot x^{-1}$.

<details>
<summary>Solution</summary>

**Answer.** (a) $g x g^{-1} = (3\,4)(2\,5)$ and $x \cdot g x g^{-1} = (1\,3\,4)$. (b) $g x g^{-1} = (1\,2\,4\,3\,5)$ and $g x g^{-1} x^{-1} = (1\,3\,2)$.

(a) Conjugating by $g$ applies $g$ to each entry ([[grp.permutations.conjugation-relabels]]). Here $g$ sends $1 \mapsto 3$, $3 \mapsto 4$, $4 \mapsto 1$ and fixes $2$ and $5$, so $(1\,3)(2\,5)$ becomes $(3\,4)(2\,5)$. Then

$$x \cdot g x g^{-1} = (1\,3)(2\,5)(3\,4)(2\,5) = (1\,3)(3\,4),$$

because $(2\,5)$ commutes with $(3\,4)$ and its square is $e$. Reading $(1\,3)(3\,4)$ from the right: $4 \mapsto 3 \mapsto 1$, $1 \mapsto 1 \mapsto 3$, $3 \mapsto 4 \mapsto 4$. So the product is $(1\,3\,4)$.

(b) Applying $g$ to the entries of $(1\,3\,5\,2\,4)$ gives $(3\,5\,1\,2\,4) = (1\,2\,4\,3\,5)$. The inverse of $x$ is $x$ read backwards: $x^{-1} = (4\,2\,5\,3\,1) = (1\,4\,2\,5\,3)$. Apply $x^{-1}$ first, then $g x g^{-1}$:

$$1 \mapsto 4 \mapsto 3, \qquad 3 \mapsto 1 \mapsto 2, \qquad 2 \mapsto 5 \mapsto 1, \qquad 4 \mapsto 2 \mapsto 4, \qquad 5 \mapsto 3 \mapsto 5 .$$

So the product is $(1\,3\,2)$.

In both parts the answer is a $3$-cycle built from $x$ and one conjugate of $x$. They are the two computations of Proof B with $(a, b, c, d, f) = (1, 3, 2, 5, 4)$ in (a) and $(a, b, c, d, f) = (1, 3, 5, 2, 4)$ in (b); the formulas there give $(a\,b\,f) = (1\,3\,4)$ for the product in the order used in (a), and $(a\,b\,d) = (1\,3\,2)$ in (b).

**Techniques.** [[tech.conjugate-by-relabelling]].

**Where else.** The same two products are the cases of [[grp.permutations.a5-simple.proof-force-a-3-cycle]]; with more cycle types they are the computations of [[grp.permutations.an-simple]]. Conjugating without multiplying out is used throughout [[grp.permutations.conjugacy-is-cycle-type]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** The conjugacy classes of $S_5$ are its cycle types. Their sizes are: identity $1$; transpositions $10$; double transpositions $15$; three-cycles $20$; type $3\,2$ (a three-cycle times a disjoint transposition) $20$; four-cycles $30$; five-cycles $24$.

(a) List every union of classes that contains the identity and whose number of elements divides $120$.
(b) Which of the unions in (a) are subgroups of $S_5$?

<details>
<summary>Solution</summary>

**Answer.** (a) Five unions: the identity alone ($1$); identity, double transpositions and five-cycles ($40$); identity, double transpositions, three-cycles and five-cycles ($60$); identity, double transpositions, type $3\,2$ and five-cycles ($60$); everything ($120$). (b) Three of them: the first (the trivial subgroup), the third ($A_5$) and the last ($S_5$).

(a) A union containing the identity has $1 + s$ elements, where $s$ is a sum of some of $10, 15, 20, 20, 30, 24$. The divisors of $120$ are $1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120$, so $s$ must be one of

$$0,\ 1,\ 2,\ 3,\ 4,\ 5,\ 7,\ 9,\ 11,\ 14,\ 19,\ 23,\ 29,\ 39,\ 59,\ 119 .$$

- $s = 0$: the empty sum.
- A sum of one number is $10, 15, 20, 24$ or $30$. A sum of two is at least $10 + 15 = 25$; the sums of two are $25, 30, 34, 35, 39, 40, 44, 45, 50, 54$. A sum of three is at least $10 + 15 + 20 = 45$. So none of $1, 2, 3, 4, 5, 7, 9, 11, 14, 19, 23, 29$ occurs, and $39$ occurs only as $15 + 24$.
- $s = 59$: no sum of two reaches it (the largest is $54$), and a sum of four is at least $10 + 15 + 20 + 20 = 65$. The sums of three numbers are $45, 49, 50, 54, 55, 55, 59, 60, 64, 64, 65, 69, 70, 74$, with $59 = 15 + 20 + 24$ only; the $20$ may be either of the two classes of size $20$. (In full: $10 + 15 + 20 = 45$ twice over, once for each class of size $20$, $10 + 15 + 24 = 49$, $10 + 20 + 20 = 50$, $10 + 20 + 24 = 54$ twice, $10 + 15 + 30 = 55$, $15 + 20 + 20 = 55$, $15 + 20 + 24 = 59$ twice, $10 + 20 + 30 = 60$ twice, $10 + 24 + 30 = 64$, $20 + 20 + 24 = 64$, $15 + 20 + 30 = 65$ twice, $15 + 24 + 30 = 69$, $20 + 20 + 30 = 70$, $20 + 24 + 30 = 74$ twice. That is $\binom{6}{3} = 20$ sums of three.)
- $s = 119$ is the sum of all six numbers.

That gives the five unions of the answer.

(b) The trivial subgroup and $S_5$ are subgroups. The union of the identity, the double transpositions, the three-cycles and the five-cycles is the set of even permutations, $A_5$. The union with $40$ elements contains $(1\,2)(3\,4)$ and $(1\,2)(3\,5)$ and not their product $(3\,4)(3\,5) = (3\,5\,4)$. The other union with $60$ elements contains $(1\,2\,3)(4\,5)$ and not its square $(1\,3\,2)$.

So the arithmetic leaves five candidates, and two of them are not subgroups. The normal subgroups of $S_5$ are $\lbrace e \rbrace$, $A_5$ and $S_5$, since every normal subgroup is one of the candidates ([[grp.permutations.normal-iff-union-of-classes]]) and each of these three is normal.

**Techniques.** [[tech.build-normal-subgroups-from-classes]].

**Where else.** [[grp.permutations.normal-subgroups-of-s4]], where every candidate turns out to be a subgroup; [[grp.permutations.a5-simple.proof-add-up-class-sizes]], where there is no candidate; [[grp.permutations.normal-subgroups-of-sn]] for all $n \ge 5$, by another method.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.03 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 3.** True or false? Give a proof or a witness for each.

(a) Every subgroup of $A_5$ with more than one element is a simple group.
(b) If $f$ is a homomorphism from $A_5$ to some group and $f$ is not injective, then $f(x) = e$ for every $x \in A_5$.
(c) A normal subgroup of $A_4$ that contains a $3$-cycle is $A_4$.
(d) The direct product $A_5 \times A_5$ is a simple group.
(e) $A_5$ is the union of its subgroups of orders $3$, $4$ and $5$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True. (d) False. (e) True.

(a) The subgroup $V_5 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ is abelian, so its subgroup $\lbrace e, (1\,2)(3\,4) \rbrace$ is normal in it; that is a normal subgroup of $V_5$ other than $\lbrace e \rbrace$ and $V_5$. So $V_5$ is not simple. Simplicity of a group says nothing about its subgroups.

(b) The kernel of $f$ is a normal subgroup of $A_5$ ([[grp.homs.kernel-normal]]), so it is $\lbrace e \rbrace$ or $A_5$ by [[grp.permutations.a5-simple]]. If it were $\lbrace e \rbrace$, $f$ would be injective ([[grp.homs.injective-iff-trivial-kernel]]). So the kernel is $A_5$, which says that $f(x) = e$ for every $x$.

(c) Let $N$ be normal in $A_4$ and contain the $3$-cycle $x$. Then $N$ contains the class of $x$ in $A_4$, which has four elements. It also contains $x^2 = x^{-1}$, which lies in the other class of $3$-cycles, since that class consists of the inverses of the first ([[grp.permutations.eg-class-splitting-a4]]); so $N$ contains that class too. With $e$ that makes at least $9$ elements, and $|N|$ divides $12$, so $|N| = 12$.

(d) The set $A_5 \times \lbrace e \rbrace$ is the kernel of the homomorphism $(x, y) \mapsto y$ from $A_5 \times A_5$ to $A_5$, so it is a normal subgroup; it has $60$ elements, and the group has $3600$. So $A_5 \times A_5$ is not simple.

(e) Every element of $A_5$ other than $e$ has order $2$, $3$ or $5$. An element of order $3$ or $5$ lies in the subgroup it generates. An element of order $2$ is a double transposition; if it fixes the point $i$, it lies in the subgroup $V_i$ of order $4$. This is part 5 of [[grp.permutations.a5-census]].

**Techniques.** [[tech.list-the-possible-kernels]] for (b). The other parts use none from the registry: (a) and (d) are settled by witnesses, (c) by counting two classes, (e) by the census.

**Where else.** Part (b) is one half of [[grp.homs.homs-from-simple]]. Part (c) is the lemma [[grp.permutations.normal-subgroup-containing-a-3-cycle]] for $n = 4$, where its proof does not apply. Part (d) is an instance of the fact that each factor of a direct product is a normal subgroup ([[grp.products.direct-product]]); a group built from simple pieces is described by a composition series ([[grp.series.composition-series]]).

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.04 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 4.** One step is missing from this argument. Supply it, with its reasons.

> Let $N$ be a normal subgroup of $A_5$ that contains the double transposition $x = (a\,b)(c\,d)$, and let $f$ be the fifth point. Put $g = (a\,b\,f)$ and $y = g x g^{-1}$.
> $\underline{\qquad\qquad\qquad}$
> Now $y = (b\,f)(c\,d)$, so $x y = (a\,b)(c\,d)(b\,f)(c\,d) = (a\,b)(b\,f) = (a\,b\,f)$. Hence $N$ contains a $3$-cycle.

<details>
<summary>Solution</summary>

**Answer.** The missing step: *$g$ is a $3$-cycle, so it is even and lies in $A_5$; since $N$ is normal in $A_5$, $y = g x g^{-1}$ lies in $N$; and since $N$ is a subgroup containing $x$ and $y$, the product $x y$ lies in $N$.*

Without this step the last line computes an element and gives no reason why it belongs to $N$. Three facts are needed, and each has its own reason:

1. $g \in A_5$, because a $3$-cycle is an even permutation ([[grp.permutations.sign-of-a-cycle]]). Normality of $N$ in $A_5$ says nothing about conjugates by odd permutations.
2. $y \in N$, by the definition of a normal subgroup ([[grp.cosets.normal-subgroup]]).
3. $x y \in N$, because a subgroup is closed under products.

The computation in the last line is right: $(c\,d)$ commutes with $(b\,f)$ and squares to $e$, and $(a\,b)(b\,f)$ sends $f \mapsto b \mapsto a$, $a \mapsto a \mapsto b$, $b \mapsto f \mapsto f$.

**Techniques.** [[tech.commutate-to-shrink-support]].

**Where else.** The same membership step, "a conjugate of $x$ times a power of $x$ stays in the normal subgroup", opens [[grp.permutations.commutator-shrinks-support]] and the proofs of [[grp.permutations.an-simple]]; with transvections in place of $3$-cycles it opens [[grp.linear.psl-simple]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.05 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 5.** Six of the lines below, in the right order, prove that the only normal subgroups of $A_5$ are $\lbrace e \rbrace$ and $A_5$. Two lines do not belong. Give the order and name the two lines that do not belong.

- **A.** The numbers of that form are $1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48$ and $60$.
- **B.** Every subgroup of $A_5$ is a union of conjugacy classes of $A_5$.
- **C.** Let $N$ be a normal subgroup of $A_5$.
- **D.** Hence $|N|$ is $1$ or $60$, that is, $N = \lbrace e \rbrace$ or $N = A_5$.
- **E.** One of the classes that make up $N$ is $\lbrace e \rbrace$, because $e \in N$; the other classes of $A_5$ have sizes $15, 20, 12, 12$; so $|N|$ is $1$ plus a sum of some of the numbers $15, 20, 12, 12$.
- **F.** Of the numbers in that list, only $1$ and $60$ divide $60$; and $|N|$ divides $60$, by Lagrange's theorem.
- **G.** The five class sizes add up to $60$, so $N$ contains every class.
- **H.** Because $N$ is normal, it contains every conjugate of each of its elements; so $N$ is a union of conjugacy classes of $A_5$.

<details>
<summary>Solution</summary>

**Answer.** C, H, E, A, F, D. Lines B and G do not belong.

C introduces $N$. H is the first deduction from normality, and E refers to "the classes that make up $N$", so it follows H. A lists "the numbers of that form", the form given in E. F speaks of "that list", the list in A. D draws the conclusion from F.

Line B is false: the subgroup $\langle (1\,2\,3) \rangle$ has three elements, and the class of $(1\,2\,3)$ has twenty. Being a union of classes is what distinguishes the normal subgroups, and line H states it for $N$ with the reason. Line G is a wrong inference: that the class sizes add up to $60$ is true of every group of order $60$ and says nothing about which classes lie in $N$.

**Techniques.** [[tech.build-normal-subgroups-from-classes]].

**Where else.** The same six-line shape, with other numbers, is [[grp.permutations.normal-subgroups-of-s4.proof-add-up-class-sizes]] and [[grp.permutations.a4-no-subgroup-of-order-6.proof-add-up-class-sizes]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.06 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 6.** The following argument claims to prove that $A_4$ is simple. Exactly one step is wrong. Which, and why?

> Let $N \ne \lbrace e \rbrace$ be a normal subgroup of $A_4$, and let $x \in N$ with $x \ne e$.
> (1) $x$ is a $3$-cycle or a double transposition, since these are the cycle types of the elements of $A_4$ other than $e$.
> (2) Suppose $x = (a\,b)(c\,d)$. The $3$-cycle $g = (a\,b\,c)$ lies in $A_4$, so $g x g^{-1} \in N$.
> (3) Applying $g$ to the entries of $x$: $g x g^{-1} = (b\,c)(a\,d)$.
> (4) Hence $x \cdot g x g^{-1} = (a\,b)(c\,d)(b\,c)(a\,d) = (a\,c\,b)$, a $3$-cycle in $N$.
> (5) So in either case $N$ contains a $3$-cycle $y$. Then $N$ contains $y^{-1} = y^2$. The $3$-cycles $y$ and $y^{-1}$ lie in the two different classes of $3$-cycles of $A_4$, each of four elements, and $N$ contains both classes, so all eight $3$-cycles.
> (6) The $3$-cycles generate $A_4$, so $N = A_4$.

<details>
<summary>Solution</summary>

**Answer.** Step (4). The product is $(a\,c)(b\,d)$, a double transposition, and not a $3$-cycle.

Compute $(a\,b)(c\,d)(b\,c)(a\,d)$ from the right: $a \mapsto d \mapsto c$; $c \mapsto b \mapsto a$; $b \mapsto c \mapsto d$; $d \mapsto a \mapsto b$. So the product is $(a\,c)(b\,d)$. It could not have been a $3$-cycle: $x$ and $g x g^{-1}$ both lie in $V = \lbrace e, (a\,b)(c\,d), (a\,c)(b\,d), (a\,d)(b\,c) \rbrace$, which is a subgroup, so their product lies in $V$.

Every other step is correct. Steps (1), (2) and (3) are true as stated. Step (5) is a correct deduction from the existence of a $3$-cycle in $N$: the classes of $3$-cycles in $A_4$ are two sets of four, and the inverse of an element of one lies in the other ([[grp.permutations.eg-class-splitting-a4]]). Step (6) is [[grp.permutations.an-generated-by-3-cycles]]. So the argument does prove that a normal subgroup of $A_4$ containing a $3$-cycle is $A_4$. What it cannot do is produce a $3$-cycle from a double transposition, and the claim itself is false: $V$ is a normal subgroup of $A_4$.

In $A_5$ the corresponding step takes $g = (a\,b\,f)$ with $f$ a fifth point, and then $x \cdot g x g^{-1} = (a\,b\,f)$.

**Techniques.** None from the registry. Each step is recomputed or checked against the statement it cites.

**Where else.** The point at which four points are too few is the subject of [[grp.permutations.eg-a5-where-the-proofs-stop-for-a4]] and of [[grp.permutations.false-a4-is-simple]]. A proof of simplicity that never uses $n \ge 5$ must contain a wrong step, since $A_4$ is not simple ([[grp.permutations.a4-not-simple]]).

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.07 form=prove marking=judged level=2 check=attacked -->
**Exercise 7.** (a) Prove that $A_5$ has no subgroup of order $30$.
(b) Let $H$ be a group with fewer than $60$ elements. Prove that every homomorphism from $A_5$ to $H$ sends every element to the identity.

<details>
<summary>Solution</summary>

(a) Suppose $K \le A_5$ had order $30$. Its index is $60 / 30 = 2$, and a subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]). So $K$ would be a normal subgroup of $A_5$ other than $\lbrace e \rbrace$ and $A_5$, contradicting [[grp.permutations.a5-simple]]. $\blacksquare$

(b) Let $f : A_5 \to H$ be a homomorphism and let $K$ be its kernel. $K$ is a normal subgroup of $A_5$ ([[grp.homs.kernel-normal]]), so $K = \lbrace e \rbrace$ or $K = A_5$. If $K = \lbrace e \rbrace$, then $f$ is injective ([[grp.homs.injective-iff-trivial-kernel]]), so the $60$ elements of $A_5$ have $60$ different images in $H$; that is impossible, because $H$ has fewer than $60$ elements. So $K = A_5$: every element is sent to the identity. $\blacksquare$

**Techniques.** [[tech.list-the-possible-kernels]] for (b). Part (a) applies the theorem directly.

**Where else.** Part (a) is a case of [[grp.permutations.an-has-no-subgroup-of-index-two]], proved there without simplicity. Part (b), applied to the homomorphism that a subgroup of index $m$ gives into $S_m$, is how [[grp.permutations.small-index-in-an]] shows that $A_5$ has no subgroup of index $2$, $3$ or $4$. The general statement about simple groups is [[grp.homs.homs-from-simple]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** Let $G$ be a simple group in which some element other than $e$ commutes with every element of $G$. Prove that $G$ is finite and that its order is a prime.

<details>
<summary>Solution</summary>

The centre $Z(G)$ is a normal subgroup of $G$ ([[grp.cosets.centre]]). By hypothesis it contains an element other than $e$, so $Z(G) \ne \lbrace e \rbrace$, and since $G$ is simple, $Z(G) = G$. So $G$ is abelian.

In an abelian group every subgroup is normal, because $g h g^{-1} = h$. So $G$, being simple, has no subgroups other than $\lbrace e \rbrace$ and $G$.

Choose $x \in G$ with $x \ne e$; a simple group is not trivial, so there is one. The subgroup $\langle x \rangle$ is not $\lbrace e \rbrace$, so $\langle x \rangle = G$.

*$x$ has finite order.* Suppose not. The subgroup $\langle x^2 \rangle$ is not $\lbrace e \rbrace$, because $x^2 \ne e$. It is not $G$ either: if $x \in \langle x^2 \rangle$, then $x = x^{2k}$ for some integer $k$, so $x^{2k - 1} = e$ with $2k - 1 \ne 0$, and $x$ would have finite order. That contradicts the last paragraph. So $x$ has finite order $n$, and $|G| = n > 1$.

*$n$ is prime.* Suppose $n = ab$ with $1 < a < n$ and $1 < b < n$. The element $x^a$ has order $n / \gcd(n, a) = b$ ([[grp.foundations.order-of-power]]), so $\langle x^a \rangle$ is a subgroup of order $b$, neither $\lbrace e \rbrace$ nor $G$. That is again a contradiction. So $n$ has no such factorisation, and $n$ is prime. $\blacksquare$

**Techniques.** None from the registry. The definition of a simple group is applied to three normal subgroups in turn: the centre, $\langle x^2 \rangle$ and $\langle x^a \rangle$.

**Where else.** This is [[grp.homs.simple-abelian]] reached from a weaker hypothesis. Read the other way, it says that a simple group whose order is not a prime has trivial centre; for $A_5$ that is checked directly in Proof C and again in Exercise 9. The subgroups of a cyclic group are listed in [[grp.foundations.subgroups-of-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.09 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 9.** Let $S$ be a subset of $A_5$ that contains an element other than $e$ and satisfies $g s g^{-1} \in S$ for all $g \in A_5$ and $s \in S$.

(a) Prove that $S$ generates $A_5$.
(b) Deduce that $A_5$ is generated by its $15$ elements of order $2$; that it is generated by its $24$ elements of order $5$; and that it is generated by the commutators $a b a^{-1} b^{-1}$ of its elements.
(c) Deduce that for each $x \ne e$ in $A_5$, the only normal subgroup of $A_5$ containing $x$ is $A_5$, and that the centre of $A_5$ is $\lbrace e \rbrace$.

<details>
<summary>Solution</summary>

(a) Let $K = \langle S \rangle$. Every element of $K$ is a product $s_1^{\epsilon_1} s_2^{\epsilon_2} \cdots s_r^{\epsilon_r}$ with each $s_i \in S$ and each $\epsilon_i = \pm 1$. For $g \in A_5$, conjugation by $g$ respects products and inverses ([[grp.cosets.conjugation-preserves-structure]]), so

$$g \bigl( s_1^{\epsilon_1} \cdots s_r^{\epsilon_r} \bigr) g^{-1} = (g s_1 g^{-1})^{\epsilon_1} \cdots (g s_r g^{-1})^{\epsilon_r} ,$$

and each $g s_i g^{-1}$ lies in $S$ by hypothesis. So the conjugate lies in $K$, and $K$ is normal in $A_5$. Since $S$ contains an element other than $e$, $K \ne \lbrace e \rbrace$. By [[grp.permutations.a5-simple]], $K = A_5$. $\blacksquare$

(b) Conjugation preserves the order of an element ([[grp.cosets.conjugation-preserves-structure]]), so the set of elements of order $2$ and the set of elements of order $5$ each satisfy the hypothesis, and neither contains $e$. For commutators, with $g, a, b \in A_5$,

$$g (a b a^{-1} b^{-1}) g^{-1} = (g a g^{-1})(g b g^{-1})(g a g^{-1})^{-1}(g b g^{-1})^{-1} ,$$

which is again a commutator of two elements of $A_5$. Some commutator is not $e$, because $A_5$ is not abelian: $(1\,2\,3)(3\,4\,5) = (1\,2\,3\,4\,5)$, while $(3\,4\,5)(1\,2\,3) = (1\,2\,4\,5\,3)$. So (a) applies to each of the three sets. $\blacksquare$

(c) A normal subgroup containing $x \ne e$ is not $\lbrace e \rbrace$, so it is $A_5$ by the theorem. The centre of $A_5$ is a normal subgroup ([[grp.cosets.centre]]), and it is not $A_5$ because $A_5$ is not abelian; so it is $\lbrace e \rbrace$. $\blacksquare$

**Techniques.** [[tech.combine-all-conjugates]]: the subgroup generated by a set that is closed under conjugation is normal.

**Where else.** The subgroup generated by all conjugates of a set is its normal closure ([[grp.cosets.normal-closure]]); in a simple group the normal closure of any element other than $e$ is the whole group. That $A_5$ is generated by its commutators says that it equals its own derived subgroup ([[grp.solvable.derived-subgroup]]), which is why $A_5$ and $S_5$ are not solvable ([[grp.solvable.sn-not-solvable]]). For $n \ge 5$ the same argument shows that $A_n$ is generated by any one of its conjugacy classes other than $\lbrace e \rbrace$ ([[grp.permutations.an-simple]]).

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.10 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 10.** Which subgroup of $S_5$ do $(1\,2\,3)$ and $(3\,4\,5)$ generate? Give its order.

<details>
<summary>Solution</summary>

**Answer.** $A_5$, of order $60$.

Let $K = \langle p, q \rangle$ with $p = (1\,2\,3)$ and $q = (3\,4\,5)$. Both are even, so $K \le A_5$.

Conjugating $p$ by $q$ applies $q$ to the entries of $p$, and $q$ sends $3 \mapsto 4$ and fixes $1$ and $2$: $q p q^{-1} = (1\,2\,4)$. Likewise $q^{-1}$ sends $3 \mapsto 5$, so $q^{-1} p q = (1\,2\,5)$. Hence $K$ contains

$$(1\,2\,3), \qquad (1\,2\,4), \qquad (1\,2\,5) .$$

These three $3$-cycles generate $A_5$, by part 1 of [[grp.permutations.smaller-generating-sets-of-an]]. So $A_5 \le K$, and $K = A_5$.

A second route: $p q = (1\,2\,3)(3\,4\,5) = (1\,2\,3\,4\,5)$ has order $5$ and $p$ has order $3$, so $15$ divides $|K|$ ([[grp.cosets.lagrange]]), and $|K|$ is $15$, $30$ or $60$. Order $30$ is excluded by Exercise 7. Excluding order $15$ needs a further argument, which the first route avoids.

**Techniques.** [[tech.reach-a-known-generating-set]], with [[tech.conjugate-by-relabelling]] to produce the new generators.

**Where else.** The same move shows that $(1\,2)$ and $(1\,2\,\dots\,n)$ generate $S_n$ ([[grp.permutations.generators-of-sn]]). Two $3$-cycles that share one point always generate the alternating group on their five points; chains of such $3$-cycles generate larger alternating groups.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.11 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 11.** Find elements $a$ and $b$ of $A_5$ such that $a$ has order $2$, $b$ has order $3$ and $ab$ has order $5$. Then show that any two elements of $A_5$ with these three properties generate $A_5$.

<details>
<summary>Solution</summary>

**Answer.** One choice: $a = (1\,2)(3\,4)$ and $b = (1\,3\,5)$, with $ab = (1\,4\,3\,5\,2)$.

*The example.* Apply $b$ first, then $a$: $1 \mapsto 3 \mapsto 4$; $4 \mapsto 4 \mapsto 3$; $3 \mapsto 5 \mapsto 5$; $5 \mapsto 1 \mapsto 2$; $2 \mapsto 2 \mapsto 1$. So $ab = (1\,4\,3\,5\,2)$, a five-cycle.

*Any such pair generates.* Let $K = \langle a, b \rangle$. It contains $a$, $b$ and $ab$, of orders $2$, $3$ and $5$. The order of an element divides the order of a subgroup containing it ([[grp.cosets.lagrange]]), so $2$, $3$ and $5$ all divide $|K|$, and therefore $30$ divides $|K|$. Also $|K|$ divides $60$. So $|K|$ is $30$ or $60$. A subgroup of order $30$ would have index $2$ and be normal ([[grp.cosets.index-two-normal]]), which [[grp.permutations.a5-simple]] forbids. So $|K| = 60$ and $K = A_5$.

The condition on $ab$ matters. The elements $(1\,2)(3\,4)$ and $(1\,2\,3)$ have orders $2$ and $3$, and they generate the twelve even permutations fixing $5$; their product $(1\,2)(3\,4)(1\,2\,3) = (2\,4\,3)$ has order $3$.

**Techniques.** None from the registry. Lagrange's theorem is applied to three elements at once, and one remaining order is excluded by the theorem of the lesson.

**Where else.** Three elements of orders $2, 3, 5$ with $a \cdot b = ab$ are the generators of the rotation group of the icosahedron: a half turn about an edge, a third of a turn about a face and a fifth of a turn about a vertex ([[grp.linear.finite-subgroups-of-so3]]). The group defined abstractly by the relations $a^2 = b^3 = (ab)^5 = e$ is a group of order $60$ isomorphic to $A_5$; presentations are the subject of [[grp.free.presentation]]. The data sheet of the group is [[grp.zoo.a5]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.12 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 12.** The *normaliser* in $A_5$ of a subgroup $H$ is the set of $g \in A_5$ with $g H g^{-1} = H$; it is a subgroup containing $H$.

(a) Find the normaliser in $A_5$ of $\langle (1\,2\,3) \rangle$: list its elements.
(b) Find the normaliser in $A_5$ of $V_5 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$: describe it and give its order.
(c) Find the normaliser in $A_5$ of $\langle (1\,2\,3\,4\,5) \rangle$: give its order and list its elements of order $2$.
(d) How many subgroups of order $6$ does $A_5$ have? How many of order $10$?

<details>
<summary>Solution</summary>

**Answer.** (a) $\lbrace e, (1\,2\,3), (1\,3\,2), (1\,2)(4\,5), (1\,3)(4\,5), (2\,3)(4\,5) \rbrace$, of order $6$. (b) The even permutations that fix the point $5$, a copy of $A_4$, of order $12$. (c) Order $10$; its elements of order $2$ are $(2\,5)(3\,4)$, $(1\,3)(4\,5)$, $(1\,5)(2\,4)$, $(1\,2)(3\,5)$, $(1\,4)(2\,3)$. (d) Ten of order $6$ and six of order $10$.

Throughout, conjugates are computed by applying the conjugator to the entries ([[grp.permutations.conjugation-relabels]]).

(a) Let $H = \langle (1\,2\,3) \rangle = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$. For $g \in A_5$, $g (1\,2\,3) g^{-1} = (g(1)\,g(2)\,g(3))$, a $3$-cycle moving exactly the points $g(1), g(2), g(3)$. The conjugate $g H g^{-1}$ is the subgroup generated by that $3$-cycle. It equals $H$ exactly when the $3$-cycle moves the points $1, 2, 3$, that is, when $g$ maps the set $\lbrace 1, 2, 3 \rbrace$ to itself. Such a $g$ also maps $\lbrace 4, 5 \rbrace$ to itself. So $g$ is a permutation of $\lbrace 1, 2, 3 \rbrace$ times a permutation of $\lbrace 4, 5 \rbrace$: there are $6 \times 2 = 12$ of these in $S_5$, and the even ones are the three even permutations of $\lbrace 1, 2, 3 \rbrace$, and the three transpositions of $\lbrace 1, 2, 3 \rbrace$ each multiplied by $(4\,5)$. That is the list in the answer.

(b) Conjugating a double transposition that fixes the point $i$ by $g$ gives a double transposition that fixes $g(i)$. So $g V_5 g^{-1} = V_{g(5)}$, and this equals $V_5$ exactly when $g(5) = 5$. The even permutations fixing $5$ are the even permutations of $\lbrace 1, 2, 3, 4 \rbrace$, twelve in number.

(c) Let $x = (1\,2\,3\,4\,5)$ and $P = \langle x \rangle$. For $g \in S_5$, $g P g^{-1}$ is the subgroup generated by $g x g^{-1}$; it has order $5$, and it equals $P$ exactly when $g x g^{-1} \in P$, that is, when $g x g^{-1} = x^k$ for some $k \in \lbrace 1, 2, 3, 4 \rbrace$.

Fix $k$. The power $x^k$ is a five-cycle, so some $g_k \in S_5$ has $g_k x g_k^{-1} = x^k$ ([[grp.permutations.conjugacy-is-cycle-type]]). For $g \in S_5$, $g x g^{-1} = g_k x g_k^{-1}$ exactly when $g_k^{-1} g$ commutes with $x$, that is, when $g_k^{-1} g \in \langle x \rangle$, because only the powers of a five-cycle commute with it in $S_5$ ([[grp.permutations.centraliser-of-n-cycle]]). So the permutations $g$ with $g x g^{-1} = x^k$ are the five elements $g_k x^j$, and since $x$ is even they all have the parity of $g_k$.

A conjugator $g_k$ is found by writing $x^k$ under $x$, both starting at $1$, and reading down:

| $k$ | $x^k$ | $g_k$ | parity |
|---|---|---|---|
| $1$ | $(1\,2\,3\,4\,5)$ | $e$ | even |
| $2$ | $(1\,3\,5\,2\,4)$ | $(2\,3\,5\,4)$ | odd |
| $3$ | $(1\,4\,2\,5\,3)$ | $(2\,4\,5\,3)$ | odd |
| $4$ | $(1\,5\,4\,3\,2)$ | $(2\,5)(3\,4)$ | even |

So the normaliser of $P$ in $A_5$ consists of the five powers of $x$ and the five elements $(2\,5)(3\,4)\,x^j$, ten in all. (This agrees with [[grp.permutations.classes-of-a5]]: $x$ is conjugate in $A_5$ to $x^4$ and not to $x^2$ or $x^3$.) The five elements $t x^j$, with $t = (2\,5)(3\,4)$, are even and are not powers of $x$; each satisfies $(t x^j)^2 = t x^j t x^j = x^{-j} x^j = e$, because $t x t^{-1} = x^{-1}$ and $t = t^{-1}$. So they are five double transpositions, one fixing each point: the one fixing the point $i$ exchanges the two neighbours of $i$ in the cycle $x$ and exchanges the two remaining points. That gives the list in the answer.

(d) *Order $6$.* Let $K$ be a subgroup of order $6$. The orders of its elements divide $6$, and $A_5$ has no element of order $6$, so they are $1$, $2$ or $3$. If all five elements other than $e$ had order $2$, $K$ would be abelian ([[grp.foundations.exponent-two-abelian]]), so $K$ would contain five double transpositions commuting with one another. But two double transpositions that commute fix the same point (as in the proof of part 4 of [[grp.permutations.a5-census]]), and only three double transpositions fix a given point. So $K$ contains an element of order $3$. The subgroup $H$ it generates has index $2$ in $K$, so it is normal in $K$ ([[grp.cosets.index-two-normal]]): every element of $K$ normalises $H$. So $K$ lies in the normaliser of $H$ in $A_5$, which has order $6$ by (a), applied with the three points moved by $H$ in place of $1, 2, 3$. Hence $K$ is that normaliser. Conversely each of the ten subgroups of order $3$ has a normaliser of order $6$, and different subgroups of order $3$ have different normalisers, since the normaliser found in (a) contains only two elements of order $3$. So there are exactly ten subgroups of order $6$.

*Order $10$.* Let $K$ be a subgroup of order $10$. Its elements have orders $1$, $2$ or $5$ ($A_5$ has no element of order $10$). As before, nine commuting double transpositions are impossible, so $K$ contains an element of order $5$, generating a subgroup $P$ of index $2$ in $K$; $P$ is normal in $K$, so $K$ lies in the normaliser of $P$, of order $10$ by (c). (Part (c) treats $P = \langle (1\,2\,3\,4\,5) \rangle$; any five-cycle can be written $(a_1\,a_2\,a_3\,a_4\,a_5)$, and the argument of (c) applies with the points renamed.) The normaliser found in (c) contains only four elements of order $5$, so different subgroups of order $5$ have different normalisers. There are six subgroups of order $5$, so exactly six subgroups of order $10$.

**Techniques.** [[tech.conjugate-by-relabelling]], for every normaliser.

**Where else.** The number of conjugates of a subgroup is the index of its normaliser ([[grp.actions.number-of-conjugates]]): here $60 / 6 = 10$, $60 / 12 = 5$ and $60 / 10 = 6$, the numbers of subgroups of orders $3$, $4$ and $5$ in the census, so the subgroups of each of these orders are all conjugate. In the language of [[grp.sylow.counting]] these are the numbers of Sylow subgroups of $A_5$. The subgroups of order $12$ are treated in Exercise 16 and the full list of subgroups in [[grp.permutations.subgroups-of-a5]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.13 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 13.** $S_4$ has $1$ element of order $1$, $9$ of order $2$, $8$ of order $3$ and $6$ of order $4$. Let $N$ be a normal subgroup of $S_4$, of order $m$.

(a) Use the element counts and the bound in [[grp.permutations.orders-in-a-quotient]] to decide which divisors $m$ of $24$ survive this test for the order of a normal subgroup.
(b) Which of the values of $m$ that survive (a) are orders of normal subgroups of $S_4$?
(c) Do the same for $A_4$, which has $1$ element of order $1$, $3$ of order $2$ and $8$ of order $3$.

<details>
<summary>Solution</summary>

**Answer.** (a) The values $m = 3, 6, 8$ are excluded; $m = 1, 2, 4, 12, 24$ survive. (b) $1, 4, 12, 24$; there is no normal subgroup of order $2$. (c) $m = 3$ and $m = 6$ are excluded; $1, 2, 4, 12$ survive; the orders of normal subgroups are $1, 4, 12$.

The tool is [[grp.permutations.orders-in-a-quotient]]: if a prime $p$ does not divide the index $d = |G| / m$, then $N$ contains every element whose order is a power of $p$.

(a) In $S_4$ the elements whose order is a power of $3$, other than $e$, number $8$; those whose order is a power of $2$, other than $e$, number $9 + 6 = 15$.

| $m$ | $d = 24/m$ | $3$ divides $d$? | $d$ even? | $N$ must contain at least | verdict |
|---|---|---|---|---|---|
| $1$ | $24$ | yes | yes | $1$ | survives |
| $2$ | $12$ | yes | yes | $1$ | survives |
| $3$ | $8$ | no | yes | $1 + 8 = 9$ | excluded |
| $4$ | $6$ | yes | yes | $1$ | survives |
| $6$ | $4$ | no | yes | $1 + 8 = 9$ | excluded |
| $8$ | $3$ | yes | no | $1 + 15 = 16$ | excluded |
| $12$ | $2$ | no | yes | $1 + 8 = 9$ | survives |
| $24$ | $1$ | no | no | $1 + 8 + 15 = 24$ | survives |

(b) Orders $1$ and $24$ belong to $\lbrace e \rbrace$ and $S_4$, order $12$ to $A_4$, order $4$ to $V$ ([[grp.permutations.normal-subgroups-of-s4]]). A normal subgroup $\lbrace e, z \rbrace$ of order $2$ would have $g z g^{-1} = z$ for all $g$, so $z$ would lie in the centre, and the centre of $S_4$ is $\lbrace e \rbrace$ ([[grp.permutations.centre-of-sn]]). So $2$ survives the quotient bound and is excluded by another argument. The given element orders also exclude it directly. The nonidentity element $z$ of a normal subgroup of order $2$ would be central, so its product with an element of order $3$ would have order $6$ by [[grp.foundations.commuting-coprime-orders]]. There is no element of order $6$. The counting also does not say *which* subgroup of order $4$ is normal, or that there is only one normal subgroup of each of the orders $4$ and $12$.

(c) In $A_4$, with $d = 12 / m$: for $m = 3$ ($d = 4$) and $m = 6$ ($d = 2$), $3$ does not divide $d$, so $N$ would contain the $8$ elements of order $3$ and have at least $9$ elements; both are excluded. For $m = 4$ ($d = 3$, odd), $N$ must contain the $3$ elements of order $2$, and $1 + 3 = 4$ fits. For $m = 1, 2$ the index is divisible by $2$ and by $3$, and nothing is required; for $m = 12$ everything is contained. So $1, 2, 4, 12$ survive. The normal subgroups of $A_4$ are $\lbrace e \rbrace$, $V$ and $A_4$ ([[grp.permutations.normal-subgroups-of-s4]]); order $2$ is excluded as in the example [[grp.permutations.eg-a5-where-the-proofs-stop-for-a4]].

A by-product of (c): $A_4$ has no normal subgroup of order $6$, and a subgroup of order $6$ would have index $2$ and be normal; so $A_4$ has no subgroup of order $6$.

**Techniques.** [[tech.catch-elements-of-coprime-order]], with [[tech.count-elements-by-order]].

**Where else.** The same table for $A_5$ is [[grp.permutations.a5-simple.proof-orders-in-the-quotient]], where only $m = 2$ survives besides $1$ and $60$. The by-product is a further proof of [[grp.permutations.a4-no-subgroup-of-order-6]], close to the proof by squares given there: both use that a subgroup of index $2$ must swallow every element of odd order. With the numbers of elements supplied by Sylow's theorems instead of by cycle types, this is the method of [[grp.sylow.order-p2q]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** Let $G$ be a finite group, $N$ a normal subgroup of index $d$, and $H$ a subgroup of $G$ with $\gcd(|H|, d) = 1$.

(a) Prove that $H \le N$.
(b) Deduce that every subgroup of $S_n$ of odd order consists of even permutations.
(c) Suppose also that $\gcd(|N|, d) = 1$. Prove that $N$ is the only subgroup of $G$ of order $|N|$.

<details>
<summary>Solution</summary>

(a) Let $h \in H$. Its order divides $|H|$ ([[grp.cosets.lagrange]]), so it is coprime to $d$. By [[grp.permutations.orders-in-a-quotient]], $h \in N$. So $H \subseteq N$. $\blacksquare$

(b) For $n \ge 2$, $A_n$ is a normal subgroup of $S_n$ of index $2$ ([[grp.permutations.alternating-group]]). If $|H|$ is odd then $\gcd(|H|, 2) = 1$, and (a) gives $H \le A_n$. For $n = 1$ the only permutation is the identity, which is even. $\blacksquare$

(c) Let $K$ be a subgroup with $|K| = |N|$. Then $\gcd(|K|, d) = 1$, so $K \le N$ by (a). Two finite sets of the same size, one inside the other, are equal: $K = N$. $\blacksquare$

**Techniques.** [[tech.catch-elements-of-coprime-order]].

**Where else.** Part (b) is also a consequence of [[grp.permutations.subgroup-half-even]]: a subgroup containing an odd permutation has even order. Part (c) is part 2 of [[grp.homs.normal-hall-characteristic]], proved there by another route. Applied to a normal Sylow $p$-subgroup, (c) is one half of [[grp.sylow.normal-iff-unique]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.15 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 15.** Using that $A_5$ is simple, and without listing conjugacy classes of $S_5$, prove that the normal subgroups of $S_5$ are exactly $\lbrace e \rbrace$, $A_5$ and $S_5$.

<details>
<summary>Solution</summary>

The three subgroups named are normal in $S_5$: the first and the last in any group, and $A_5$ because it has index $2$ ([[grp.permutations.alternating-group]]).

Let $N$ be a normal subgroup of $S_5$, and put $M = N \cap A_5$.

*$M$ is normal in $A_5$.* It is a subgroup, as an intersection of two subgroups. If $g \in A_5$ and $x \in M$, then $g x g^{-1} \in N$ because $N$ is normal in $S_5$, and $g x g^{-1} \in A_5$ because all three factors are in $A_5$.

Since $A_5$ is simple ([[grp.permutations.a5-simple]]), $M = A_5$ or $M = \lbrace e \rbrace$.

*Case $M = A_5$.* Then $A_5 \le N \le S_5$, so $|N|$ is a multiple of $60$ that divides $120$ ([[grp.cosets.lagrange]]): $N = A_5$ or $N = S_5$.

*Case $M = \lbrace e \rbrace$.* By [[grp.permutations.subgroup-half-even]], either $N \le A_5$, and then $N = N \cap A_5 = \lbrace e \rbrace$; or exactly half of the elements of $N$ are even, and then $|N| = 2 |M| = 2$. In the second case write $N = \lbrace e, z \rbrace$. For every $g \in S_5$ the conjugate $g z g^{-1}$ lies in $N$ and is not $e$, so it is $z$. So $z$ is in the centre of $S_5$. But the centre of $S_5$ is $\lbrace e \rbrace$ ([[grp.permutations.centre-of-sn]]). So the second case does not occur, and $N = \lbrace e \rbrace$. $\blacksquare$

**Techniques.** [[tech.intersect-two-normal-subgroups]].

**Where else.** The same proof, word for word with $n$ in place of $5$, gives the normal subgroups of $S_n$ once $A_n$ is known to be simple ([[grp.permutations.normal-subgroups-of-sn.proof-intersect-with-an]]). The example [[grp.permutations.eg-a5-s5-is-not-simple]] reaches the list for $S_5$ by producing a $3$-cycle, and Exercise 2 by arithmetic followed by two checks. The step "a normal subgroup of order $2$ is central" is the same as in Proof C.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.16 form=prove marking=judged level=4 check=attacked,script -->
**Exercise 16.** Let $K$ be a subgroup of $A_5$ of order $12$. Prove that one of the five points is fixed by every element of $K$.

<details>
<summary>Solution</summary>

*Step 1: what $K$ contains.* The order of each element of $K$ divides $12$, so $K$ contains no five-cycle: its elements are $e$, some number $t$ of double transpositions and some number $r$ of $3$-cycles, with $1 + t + r = 12$. The $3$-cycles of $K$ come in pairs $\lbrace y, y^{-1} \rbrace$ with $y \ne y^{-1}$, so $r$ is even, and $t = 11 - r$ is odd. In particular $K$ contains at least one double transposition.

Recall that a double transposition fixes exactly one point.

*Step 2: any two double transpositions in $K$ fix the same point.* Suppose $s, s' \in K$ are double transpositions, $s$ fixing the point $p$ and $s'$ fixing a different point $q$. Then $s$ moves $q$; let $a = s(q)$, which is neither $q$ nor $p$, and let $b, c$ be the remaining two points, so that

$$s = (q\,a)(b\,c) .$$

The double transposition $s'$ fixes $q$, so it moves $p, a, b, c$, and it is one of

$$(p\,a)(b\,c), \qquad (p\,b)(a\,c), \qquad (p\,c)(a\,b) .$$

Multiplying out, with the right-hand factor applied first:

$$(q\,a)(b\,c)\cdot(p\,a)(b\,c) = (p\,q\,a), \qquad (q\,a)(b\,c)\cdot(p\,b)(a\,c) = (p\,c\,q\,a\,b), \qquad (q\,a)(b\,c)\cdot(p\,c)(a\,b) = (p\,b\,q\,a\,c) .$$

(For the second: $p \mapsto b \mapsto c$; $c \mapsto a \mapsto q$; $q \mapsto q \mapsto a$; $a \mapsto c \mapsto b$; $b \mapsto p \mapsto p$. The third is the second with $b$ and $c$ exchanged. For the first, $(b\,c)$ cancels and $(q\,a)(p\,a)$ sends $p \mapsto a \mapsto q$, $q \mapsto q \mapsto a$, $a \mapsto p \mapsto p$.) The product $s s'$ lies in $K$, and $K$ contains no five-cycle. So

$$s' = (p\,a)(b\,c), \qquad s s' = (p\,q\,a) \in K .$$

Let $L$ be the set of even permutations that map the set $\lbrace b, c \rbrace$ to itself. A permutation mapping $\lbrace b, c \rbrace$ to itself is a permutation of $\lbrace b, c \rbrace$ times a permutation of $\lbrace p, q, a \rbrace$; there are $2 \times 6 = 12$ of them, and the even ones are

$$L = \lbrace e,\ (p\,q\,a),\ (p\,a\,q),\ (b\,c)(p\,q),\ (b\,c)(p\,a),\ (b\,c)(q\,a) \rbrace .$$

$L$ is a subgroup of $A_5$, being the intersection of $A_5$ with the subgroup of permutations mapping $\lbrace b, c \rbrace$ to itself. All six of its elements lie in $K$: $e$; $s s' = (p\,q\,a)$ and its inverse $(p\,a\,q)$; $s = (b\,c)(q\,a)$; $s' = (b\,c)(p\,a)$; and $s s' s^{-1}$, which is $s'$ with $s$ applied to its entries, namely $(q\,p)(c\,b) = (b\,c)(p\,q)$. So $L \le K$, and $[K : L] = 12 / 6 = 2$. A subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]), so $h L h^{-1} = L$ for every $h \in K$.

Now let $h \in K$. The element $h (p\,q\,a) h^{-1}$ lies in $L$ and has order $3$, so it is $(p\,q\,a)$ or $(p\,a\,q)$, the only elements of order $3$ in $L$. By [[grp.permutations.conjugation-relabels]] it is the $3$-cycle $(h(p)\,h(q)\,h(a))$. So $h$ maps $\lbrace p, q, a \rbrace$ to itself, hence maps $\lbrace b, c \rbrace$ to itself, and $h$ is even: $h \in L$. This shows $K \subseteq L$, which is impossible because $|K| = 12$ and $|L| = 6$.

So two double transpositions in $K$ never fix different points.

*Step 3: every element of $K$ fixes that point.* By Steps 1 and 2 there is a point $i$ that every double transposition in $K$ fixes, and $K$ contains at least one double transposition, $s$ say. Let $y \in K$ be a $3$-cycle. Then $y s y^{-1}$ is a double transposition in $K$, and it fixes the point $y(i)$ only. By Step 2 it fixes $i$. So $y(i) = i$. The identity fixes $i$ too. So every element of $K$ fixes $i$. $\blacksquare$

*What follows.* The even permutations fixing $i$ number $12$, so $K$ is all of them: $A_5$ has exactly five subgroups of order $12$, the stabilisers of the five points, each a copy of $A_4$. In particular $t = 3$ and $r = 8$.

**Techniques.** [[tech.conjugate-by-relabelling]], used three times: for $s s' s^{-1}$, for $h (p\,q\,a) h^{-1}$ and for $y s y^{-1}$. No technique in the registry records the opening move, which is to sort the elements of $K$ by cycle type and use the parity of their numbers.

**Where else.** With actions available, the same statement is proved in [[grp.permutations.subgroups-of-a5]] from the sizes of the orbits of $K$ on the five points. The subgroup $L$ of Step 2 is one of the ten subgroups of order $6$ of Exercise 12. That a subgroup of index $2$ is normal, and so is preserved by conjugation, is used in the same way in [[grp.permutations.a4-no-subgroup-of-order-6]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.17 form=explore marking=judged level=3 check=attacked -->
**Exercise 17.** $A_6$ has $360$ elements, in seven conjugacy classes: the identity; $45$ double transpositions; $40$ three-cycles; $40$ products of two disjoint three-cycles; $90$ elements of type $4\,2$; and two classes of $72$ five-cycles each. Its elements have orders $1$ ($1$ element), $2$ ($45$), $3$ ($80$), $4$ ($90$) and $5$ ($144$). Take these facts as given.

Try each of the three proofs of this lesson on $A_6$. For each, say whether it shows that $A_6$ is simple as it stands, what has to be added if it does not, and what it suggests about $A_n$ in general.

<details>
<summary>Solution</summary>

*Proof A (class sizes).* A normal subgroup $N \ne \lbrace e \rbrace$ contains a class of at least $40$ elements besides $e$, so $|N| \ge 41$, and $|N|$ divides $360$: $|N|$ is one of $45, 60, 72, 90, 120, 180, 360$. So $|N| - 1$, which must be a sum of some of $45, 40, 40, 90, 72, 72$, is one of $44, 59, 71, 89, 119, 179, 359$.

- A single class size is $40$, $45$, $72$ or $90$: none of the seven values.
- The sums of two class sizes are $80, 85, 112, 117, 130, 135, 144, 162$: none of the seven values.
- The sums of three are $125, 152, 157, 170, 175, 184, 189, 202, 207, 234$: none of the seven values.
- A sum of four is at least $40 + 40 + 45 + 72 = 197$, and a sum of five is at least $359 - 90 = 269$. Neither kind is $179$, and neither is $359$, since leaving out any class leaves less than $359$.
- All six sizes add up to $359$, which gives $N = A_6$.

So Proof A works as it stands: $A_6$ is simple by arithmetic.

*Proof C (orders of elements).* Let $m = |N|$ and $d = 360 / m$, where $360 = 2^3 \cdot 3^2 \cdot 5$.

- If $5$ does not divide $d$: $N$ contains the $144$ elements of order $5$, so $m \ge 145$ and $m$ is $180$ or $360$. If $m = 180$ then $d = 2$, so $N$ also contains the $80$ elements of order $3$, and $m \ge 225$, impossible. So $m = 360$.
- If $5$ divides $d$, then $m$ divides $72$. If $3$ does not divide $d$, $N$ contains the $80$ elements of order $3$ and $m \ge 81 > 72$, impossible. So $3$ divides $d$, and $m$ divides $24$. If $d$ is odd, $N$ contains the $45 + 90 = 135$ elements of order $2$ or $4$, impossible; so $d$ is even, which removes $m = 8$ and $m = 24$.

The counting leaves $m \in \lbrace 1, 2, 3, 4, 6, 12 \rbrace$ besides $360$, and it cannot go further: for these $m$ the index is divisible by $2$, $3$ and $5$, and the lemma says nothing. Something must be added. One fact suffices: every class other than $\lbrace e \rbrace$ has at least $40$ elements, so a normal subgroup other than $\lbrace e \rbrace$ has at least $41$. With that, $m = 1$ or $m = 360$. So Proof C needs one piece of information about conjugacy, the size of the smallest class, where Proof A needs all the class sizes. For $A_5$ it needed none beyond the trivial centre.

*Proof B ($3$-cycles).* The lemma [[grp.permutations.normal-subgroup-containing-a-3-cycle]] holds for $n = 6$, so it is enough to produce a $3$-cycle in $N$ from any $x \ne e$ in $N$. The types of $x$ are now $2^2 1^2$, $3\,1^3$, $5\,1$, $4\,2$ and $3^2$. The first three are handled exactly as in Proof B: the extra fixed point plays no part in Cases 2 and 3. Two types are new.

- Type $4\,2$: for $x = (1\,2\,3\,4)(5\,6)$ and $g = (1\,2\,3)$, $g x g^{-1} = (2\,3\,1\,4)(5\,6)$ and $g x g^{-1} x^{-1} = (1\,2\,4)$, a $3$-cycle.
- Type $3^2$: for $x = (1\,2\,3)(4\,5\,6)$ and $g = (1\,2\,4)$, $g x g^{-1} = (2\,4\,3)(1\,5\,6)$ and $g x g^{-1} x^{-1} = (1\,2\,5\,3\,4)$, a five-cycle in $N$, to which Case 3 then applies.

By relabelling the points, the same computations serve for every element of these two types. So Proof B extends to $A_6$ with two more cases.

*What this suggests.* Proof A depends on an accident of arithmetic that has to be re-examined for each $n$; it does succeed for $A_7$, whose class sizes are $1, 105, 70, 210, 280, 630, 504, 360, 360$ (the check script confirms that no sum containing the $1$ divides $2520$ except $1$ and $2520$), but it gives no reason to expect success for $n = 8$. Proof C thins out as the order acquires more prime factors with higher powers. Proof B needs only that there is room to choose $g$, and the number of cases can be kept bounded by sorting $x$ by the shape of its longest cycles; that is the proof of [[grp.permutations.an-simple]]. A reader might also notice that in every case the element $g x g^{-1} x^{-1}$ moves at most six points whatever $n$ is, because it is a product of the $3$-cycle $g$ and a conjugate of $g^{-1}$; that observation leads to a proof by induction on $n$.

**Techniques.** [[tech.build-normal-subgroups-from-classes]], [[tech.catch-elements-of-coprime-order]], [[tech.commutate-to-shrink-support]], and for the comparison [[tech.ask-what-the-proof-used]].

**Where else.** [[grp.permutations.an-simple]] and [[grp.permutations.commutator-shrinks-support]] for the general proof; [[grp.permutations.classes-of-small-an]] for the class sizes taken as given here; [[grp.classification.simple-up-to-200]] for how arguments like Proof C are organised over many orders.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.18 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 18.** A *commutator* in a group is an element of the form $[a, b] = a b a^{-1} b^{-1}$. Exercise 9 shows that the commutators of elements of $A_5$ generate $A_5$. Is every element of $A_5$ itself a commutator of two elements of $A_5$? Compute some commutators, form a conjecture, and prove or refute it.

<details>
<summary>Solution</summary>

**Conjecture reached, and proved below.** Yes: every element of $A_5$ is a commutator of two elements of $A_5$.

*Some commutators.* Computing from the right:

$$[(1\,2\,3), (3\,4\,5)] = (1\,4\,3), \qquad [(1\,2\,3), (1\,2\,4)] = (1\,2)(3\,4), \qquad [(1\,2)(3\,4), (1\,3\,5)] = (1\,2\,4\,5\,3) .$$

For the second, the product is $(1\,2\,3)(1\,2\,4)(1\,3\,2)(1\,4\,2)$: $1 \mapsto 4 \mapsto 4 \mapsto 1 \mapsto 2$; $2 \mapsto 1 \mapsto 3 \mapsto 3 \mapsto 1$; $3 \mapsto 3 \mapsto 2 \mapsto 4 \mapsto 4$; $4 \mapsto 2 \mapsto 1 \mapsto 2 \mapsto 3$. For the third, the product is $(1\,2)(3\,4) \cdot (1\,3\,5) \cdot (1\,2)(3\,4) \cdot (1\,5\,3)$: $1 \mapsto 5 \mapsto 5 \mapsto 1 \mapsto 2$; $2 \mapsto 2 \mapsto 1 \mapsto 3 \mapsto 4$; $4 \mapsto 4 \mapsto 3 \mapsto 5 \mapsto 5$; $5 \mapsto 3 \mapsto 4 \mapsto 4 \mapsto 3$; $3 \mapsto 1 \mapsto 2 \mapsto 2 \mapsto 1$. The first is computed in the same way.

So a $3$-cycle, a double transposition and a five-cycle all occur, and $e = [e, e]$. Every cycle type in $A_5$ occurs among the commutators, which suggests the conjecture.

*Proof.* Let $C$ be the set of commutators of elements of $A_5$. Let $\sigma$ be any element of $S_5$, even or odd. Conjugation by $\sigma$ respects products and inverses ([[grp.cosets.conjugation-preserves-structure]]), so for $a, b \in A_5$

$$\sigma [a, b] \sigma^{-1} = [\sigma a \sigma^{-1}, \sigma b \sigma^{-1}] ,$$

and $\sigma a \sigma^{-1}$ and $\sigma b \sigma^{-1}$ are again in $A_5$, because $A_5$ is normal in $S_5$. So $C$ is closed under conjugation by every element of $S_5$. Two permutations with the same cycle type are conjugate in $S_5$ ([[grp.permutations.conjugacy-is-cycle-type]]). Hence if $C$ contains one element of a cycle type, it contains all elements of that type. By the three computations, $C$ contains all $3$-cycles, all double transpositions and all five-cycles, and it contains $e$. That is all of $A_5$. $\blacksquare$

*A point that needs care.* The five-cycles form two classes of $A_5$, and one computed five-cycle lies in only one of them. The proof gets both because it conjugates by odd permutations as well: an odd $\sigma$ carries a commutator in one class of five-cycles to a commutator in the other. Conjugating by elements of $A_5$ alone would have required a second computation.

*What else a reader might find.* In $A_4$ the commutators are exactly the four elements of $V$: $A_4 / V$ has order $3$ and is abelian, so every commutator lies in $V$; and $[(1\,2\,3), (1\,2\,4)] = (1\,2)(3\,4)$ is a commutator of elements of $A_4$, whose conjugates by elements of $A_4$ are the three double transpositions and are again commutators. In $S_5$ the commutators are exactly the elements of $A_5$: each is even, and all of $A_5$ arises already from $A_5$. The set of commutators of a group is closed under inverses, since $[a, b]^{-1} = [b, a]$, but in general it is not closed under products, so "generated by commutators" and "consisting of commutators" are different properties; they coincide here. It is known that every element of $A_n$ is a commutator for every $n \ge 5$ (a theorem of Ore).

**Techniques.** [[tech.transport-structure-along-an-isomorphism]]: a statement about one element is carried to all its conjugates by conjugating the whole configuration.

**Where else.** The subgroup generated by the commutators is the derived subgroup ([[grp.solvable.derived-subgroup]]); writing generators as commutators is how [[grp.solvable.sn-not-solvable]] and [[grp.linear.psl-simple]] show that a group equals its derived subgroup. That every $3$-cycle is a commutator of two transpositions is [[grp.permutations.commutators-in-sn]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.a5-simple.19 form=prove marking=judged level=3 check=attacked -->
**Exercise 19.** Let $G$ be a group of order $60$, about which nothing is assumed except what each part states, and let $N$ be a normal subgroup of $G$.

(a) Suppose $G$ has exactly $24$ elements of order $5$. Prove that $|N|$ is $30$ or $60$, or $|N|$ divides $12$.
(b) Suppose in addition that $G$ has exactly $20$ elements of order $3$. Prove that $|N|$ is $1$, $2$, $4$ or $60$.
(c) Suppose in addition that $G$ has exactly $15$ elements of order $2$, and that no element of $G$ other than $e$ commutes with every element of $G$. Prove that $G$ is simple.

<details>
<summary>Solution</summary>

Write $m = |N|$ and $d = 60 / m$ for the index. By [[grp.permutations.orders-in-a-quotient]], if a prime $p$ does not divide $d$, then $N$ contains every element of order $p$.

(a) If $5$ does not divide $d$, then $N$ contains $e$ and the $24$ elements of order $5$, so $m \ge 25$; the divisors of $60$ that are at least $25$ are $30$ and $60$. If $5$ divides $d$, then $m = 60 / d$ divides $60 / 5 = 12$. $\blacksquare$

(b) By (a) there are two cases.

*$m = 30$.* Then $d = 2$, which $3$ does not divide, so $N$ contains the $20$ elements of order $3$ as well as the $24$ of order $5$ and $e$: $m \ge 45$. That contradicts $m = 30$.

*$m$ divides $12$.* If $3$ divides $m$, then $3$ does not divide $d$, because $3$ divides $60 = m d$ only once. Then $N$ contains the $20$ elements of order $3$, and $m \ge 21 > 12$, a contradiction. So $3$ does not divide $m$, and a divisor of $12$ not divisible by $3$ is $1$, $2$ or $4$.

So $m \in \lbrace 1, 2, 4, 60 \rbrace$. $\blacksquare$

(c) By (b), it is enough to exclude $m = 4$ and $m = 2$. If $m = 4$, then $d = 15$ is odd, so $N$ contains the $15$ elements of order $2$, and $m \ge 16$: a contradiction. If $m = 2$, write $N = \lbrace e, z \rbrace$; for each $g \in G$ the conjugate $g z g^{-1}$ lies in $N$ and is not $e$, so it equals $z$, and $z \ne e$ commutes with every element of $G$, against the hypothesis. So $m$ is $1$ or $60$, and $G$, which is not trivial, is simple. $\blacksquare$

**Techniques.** [[tech.catch-elements-of-coprime-order]], with the counts given in the statement.

**Where else.** This is [[grp.permutations.a5-simple.proof-orders-in-the-quotient]] with $A_5$ replaced by the numbers it supplied. In [[grp.sylow.simple-of-order-60]] the count of $24$ elements of order $5$ comes from Sylow's theorems (six subgroups of order $5$), and the conclusion is that such a group is isomorphic to $A_5$. Counting elements of prime order until a normal subgroup has no room is the standard first attack on a group of given order ([[grp.sylow.order-pqr]]).

</details>

## Techniques in this lesson

**[[tech.build-normal-subgroups-from-classes]]: list the class sizes; a normal subgroup is a union of classes containing $\lbrace e \rbrace$, of a size dividing the order.** Used in the pair, in Proof A of the theorem and its table, in the false statement about $S_5$, and in Exercises 2, 5 and 17. Where else: the normal subgroups of $S_4$ and of $A_4$ ([[grp.permutations.normal-subgroups-of-s4]]); one proof that $A_4$ has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]); the data sheets [[grp.zoo.s4]] and [[grp.zoo.a4]]. The arithmetic gives candidates only, and each must be tested for being a subgroup.

**[[tech.commutate-to-shrink-support]]: from $x \ne e$ in a normal subgroup form $g x g^{-1} x^{-1}$, with $g$ chosen so that most of $x$ cancels.** Used in Proof B, in the two examples that produce a $3$-cycle, and in Exercises 4 and 17. Where else: [[grp.permutations.commutator-shrinks-support]] and all three proofs of [[grp.permutations.an-simple]]; with matrices, [[grp.linear.psl-simple]].

**[[tech.catch-one-generator-and-conjugate]]: a normal subgroup that contains one element of a conjugacy class that generates the group is the whole group.** Used in the lemma on $3$-cycles, at the end of Proof B and in the example on $S_5$. Where else: [[grp.permutations.an-simple]], [[grp.permutations.normal-subgroups-of-sn]], and with transvections [[grp.linear.psl-simple]] and [[grp.linear.iwasawa]].

**[[tech.squeeze-by-coprime-divisibility]] and [[tech.work-in-a-quotient]]: a number that divides two coprime numbers is $1$; pass to $G/N$ to find such a number.** Used in the two proofs of the lemma on orders: the order of $xN$, or the index $[\langle x \rangle N : N]$, divides the order of $x$ and the index of $N$. Where else for the squeeze: [[grp.products.crt]], [[grp.sylow.order-pq]], [[grp.foundations.commuting-coprime-orders]]. Where else for the quotient: [[grp.cosets.quotient-by-centre-cyclic]], [[grp.pgroups.order-p-squared]].

**[[tech.catch-elements-of-coprime-order]] (proposed in this cluster's `proposals.yaml`): a normal subgroup whose index is not divisible by $p$ contains every element of $p$-power order; count those elements to bound the subgroup from below.** This is the lemma [[grp.permutations.orders-in-a-quotient]] used as a habit. Used in Proof C and in Exercises 13, 14, 17 and 19. Where else: [[grp.sylow.normal-iff-unique]]; [[grp.homs.normal-hall-characteristic]]; the proof by squares of [[grp.permutations.a4-no-subgroup-of-order-6]] is the case of index $2$.

**[[tech.count-elements-by-order]]: sort the elements of a finite group by their order.** Used in the census, where the elements of order $p$ are shared out among the subgroups of order $p$, and to supply the numbers for Proof C and Exercise 13. Where else: [[grp.foundations.cyclic-by-counting]], [[grp.abelian.finite-structure]], and the element counts of [[grp.sylow.no-simple-below-60]].

**[[tech.conjugate-by-relabelling]]: conjugate a permutation by applying the conjugator to its entries.** Used in every computation of the lesson; tagged in Exercises 1, 10, 12 and 16. Where else: [[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.class-splitting-in-an]], [[grp.permutations.aut-of-sn]].

**[[tech.list-the-possible-kernels]]: the kernel of a homomorphism out of a simple group is trivial or everything.** Used in Exercises 3(b) and 7(b). Where else: [[grp.homs.simple-group]], [[grp.permutations.small-index-in-an]], [[grp.sylow.simple-of-order-60]].

**[[tech.combine-all-conjugates]]: the subgroup generated by a set closed under conjugation is normal.** Used in Exercise 9. Where else: [[grp.cosets.normal-closure]], [[grp.cosets.core]], [[grp.series.minimal-normal-subgroup]].

**[[tech.reach-a-known-generating-set]]: show that a set generates by building from it a set already known to generate.** Used in Exercise 10. Where else: [[grp.permutations.generators-of-sn]], [[grp.permutations.an-generated-by-3-cycles]].

**[[tech.intersect-two-normal-subgroups]] (proposed in this cluster's `proposals.yaml`): intersect with a normal subgroup and count.** Used in Exercise 15. Where else: [[grp.permutations.normal-subgroups-of-sn]], [[grp.permutations.a4-no-subgroup-of-order-6]].

**[[tech.transport-structure-along-an-isomorphism]]: carry a statement across conjugation instead of proving it again.** Used in Exercise 18, where one commutator of each cycle type gives all of them. Where else: [[grp.permutations.sym-depends-only-on-cardinality]], [[grp.cosets.conjugate-subgroup]].

**[[tech.ask-what-the-proof-used]]: reread a proof and mark where each hypothesis is used.** Used in the comparison of the two proofs of the lemma (normality is used only to make $\langle x \rangle N$ a subgroup), in the example on where the proofs stop for $A_4$, and in Exercise 17. Where else: [[grp.actions.orbit-stabiliser]], [[grp.linear.iwasawa]].

Exercises 6, 8 and 11 use none of these techniques, and Exercise 16 uses only relabelling beyond its own idea; each says so in its solution.

## Connections

- **What the theorem uses.** The definition of a simple group ([[grp.homs.simple-group]]) and, according to the proof: the class sizes of $A_5$ ([[grp.permutations.classes-of-a5]]) with [[grp.permutations.normal-iff-union-of-classes]]; or conjugation by relabelling with the facts that the $3$-cycles of $A_5$ are conjugate and generate ([[grp.permutations.three-cycles-conjugate-in-an]], [[grp.permutations.an-generated-by-3-cycles]]); or the numbers of elements of each order with the lemma on orders, which rests on [[grp.cosets.order-in-quotient]].
- **What it contrasts with.** $A_4$ is not simple ([[grp.permutations.a4-not-simple]]): its classes of sizes $1$ and $3$ form the normal subgroup $V$. The example on where the proofs stop for $A_4$ locates the difference in each proof. $S_5$ is not simple either, and its normal subgroups are $\lbrace e \rbrace$, $A_5$, $S_5$.
- **What generalises it.** $A_n$ is simple for every $n \ge 5$ ([[grp.permutations.an-simple]]); the case $n = 5$ proved here is the base of the proofs by induction, and Proof B is the model for the direct proofs. The lemma [[grp.permutations.normal-subgroup-containing-a-3-cycle]] is stated here for all $n \ge 5$ so that it can be used there.
- **What it illuminates.** Proof C shows that the counts of elements of orders $2$, $3$, $5$ and the trivial centre already force simplicity, which is the kind of information Sylow's theorems give about an unknown group of order $60$; that every simple group of order $60$ is isomorphic to $A_5$ is [[grp.sylow.simple-of-order-60]]. $A_5$ shows that $60$ is the order of a simple group that is not abelian; that no smaller order is, is [[grp.sylow.no-simple-below-60]]. The lemma on orders, applied to a normal Sylow $p$-subgroup, shows that it contains every element of $p$-power order ([[grp.sylow.normal-iff-unique]]).
- **What it is the same idea as.** Proof B has the two steps of the standard proof that the projective special linear groups are simple ([[grp.linear.psl-simple]]): shrink an arbitrary element of a normal subgroup to an element of one generating class, then take the whole class.
- **What uses it.** The normal subgroups of $S_5$ (Exercise 15) and of $S_n$ ([[grp.permutations.normal-subgroups-of-sn]]); the absence of subgroups of small index ([[grp.permutations.small-index-in-an]]); the fact that $S_5$ is not solvable ([[grp.solvable.sn-not-solvable]]). The census is used again in [[grp.permutations.subgroups-of-a5]] and in a fourth proof of simplicity, [[grp.permutations.a5-simple.proof-a-normal-subgroup-is-transitive]].
- **What it is easily confused with.** A simple group may have many subgroups; simplicity restricts normal subgroups only. The lemma on orders has its condition on the index of $N$, not on the order of $N$, and needs $N$ normal. Arithmetic of class sizes proves simplicity only when it leaves no candidate. Each of these is a false statement above with a witness.

No connection was looked for outside group theory. The description of $A_5$ as the rotation group of the icosahedron is mentioned in Exercise 11 and belongs to [[grp.linear.finite-subgroups-of-so3]]; this lesson does not use it.

## Check record

**Attack, 10 December 2026.** The mathematical review re-derived the three simplicity arguments and checked the census, normaliser arguments and exercise solutions. [SageMath checks](../../audit/cas/sage/permutations-10.py) recompute class and subgroup sizes, permutations and normalisers, and enumerate all commutators in $A_5$.

- Counting the five-cycles as a single block requires an argument. The comparison now points to the proof that a normal subgroup meeting either class meets both.
- The constructive proof uses a three-cycle directly when the chosen element already has order three. The two-factor commutator construction applies to the other cycle types.
- Exercise 13 now identifies the particular quotient bound whose survivors it asks for. The stated element orders and general group theory also exclude a normal subgroup of order two, since its central involution would give an element of order six.

**Script.** `checks/a5_simple.py` is plain Python and builds $S_5$, $A_5$, $S_4$, $A_4$, $A_6$ and $A_7$ as sets of tuples. For the units marked `script` it asserts every concrete claim:

- the pair: the classes of $A_4$ and of $A_5$, the totals, which totals divide the order, and that $V$ is a subgroup made of two classes;
- the theorem: by listing all $59$ subgroups of $A_5$ and testing each for normality, that the only normal ones have orders $1$ and $60$;
- Proof A and the table of sums: all sixteen rows, the twelve totals, the divisors of $60$, and that a five-cycle and its square lie in different classes;
- Proof B: both products, for all $120$ labellings $a, b, c, d, f$ of the five points;
- Proof C: the three cases for each divisor $m$ of $60$, the centre of $A_5$, and the conjugator $(b\,u\,v)$ for each element other than $e$;
- the census and its example: the numbers of elements of each order, the $6$, $10$ and $5$ subgroups, the five groups $V_i$ as written, the six generators of the subgroups of order $5$, pairwise trivial intersections, and that commuting double transpositions fix the same point;
- the examples: each product and conjugate; for $A_4$ the counting and the fact that conjugates of a double transposition stay in $V$; for $S_5$ the squares of the odd elements and, by testing every union of classes, the normal subgroups;
- the false statements: the seven subgroups of the given orders with the generators given; the list of orders of subgroups of $A_5$; the Klein four-group; the witness in $S_3$; the five candidate unions in $S_5$ and the two products that leave them;
- Exercises 1, 2, 3, 6, 9, 10, 11, 12, 13, 15, 16 and 18: the stated answers (for Exercise 3(d), that $A_5 \times \lbrace e \rbrace$ is closed under conjugation by a generating pair of each factor), and for Exercise 16 each product in Step 2 for all labellings, the group $L$, and that every subgroup of order $12$ fixes a point.

**Instances only, which do not earn the mark `script`.** The lemma on orders is asserted for every normal subgroup of $S_3$, $S_4$, $A_4$ and $A_5$; the lemma on $3$-cycles for $n = 3, 4, 5$; Exercise 14(c) for $S_3$, $S_4$ and $A_4$. For Exercise 17 the script asserts the class sizes of $A_6$ and $A_7$, the sums, the numbers of elements of each order in $A_6$, the list of orders that the counting leaves, every list of sums written in the solution, and the commutators for the two new cycle types; these computations check instances of the argument. For Exercise 7 it asserts only that $A_5$ has no subgroup of order $30$, and for Exercise 19 only the arithmetic. Exercises 4, 5 and 8 have no concrete claims beyond those of the proofs.

**Not checked by the script.** Every proof as an argument; in particular the general statements [[grp.permutations.orders-in-a-quotient]] and [[grp.permutations.normal-subgroup-containing-a-3-cycle]], the reasoning of Exercise 16 (the script confirms its conclusion and each computation, not the logic), the remark in Exercise 18 attributed to Ore, and the remarks under "Where else".
