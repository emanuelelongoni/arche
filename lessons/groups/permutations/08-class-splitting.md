---
id: lesson.grp.permutations.class-splitting
title: "Conjugacy classes of A_n: when a class of S_n splits"
cluster: grp.permutations
state: draft
assumes:
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: The classes of S_n are the cycle types. Part 3, that the permutations carrying x to y form one left coset of C_{S_n}(x), is the starting point of the theorem on the parities of conjugators and so of everything after it.
  - id: grp.permutations.conjugation-relabels
    reason: The proof of the cycle-type criterion checks that the swap of two cycles of equal length commutes with x; the pair, part 4 of the proof on parities of conjugators, the proofs on inverses and on A_5, the example of A_4, the example of which 5-cycles share a class and the example of classes that stay whole build or apply conjugators by applying a permutation to the entries of each cycle; so do Exercises 2, 3(a) and (b), 6 and 7.
  - id: grp.permutations.centraliser-of-permutation
    reason: The orders of centralisers in S_n in the pair and in Exercises 3(b), 4, 6(a), 9 and 12 come from the formula prod i^(m_i) m_i!.
  - id: grp.permutations.centraliser-distinct-cycle-lengths
    reason: The proof of the cycle-type criterion uses parts 1 and 3, that when the cycle lengths are pairwise distinct, fixed points included, the centraliser consists of the products of powers of the cycles, all even when the lengths are odd, and part 2, that the class then has n!/(k_1...k_m) elements; Exercises 6(d), 9 and 10 use part 1.
  - id: grp.permutations.centraliser-of-n-cycle
    reason: Part 1, that the centraliser in S_n of an n-cycle is the cyclic group it generates, is used in part 4 of the proof on parities of conjugators (the S_3 example), in the proof on A_5, in the example of which 5-cycles share a class, in the false statement about 5-cycles and in Exercises 2, 8 and 18; part 2, the same for an (n-1)-cycle with n at least 3, in Exercise 7(d).
  - id: grp.permutations.count-by-cycle-type
    reason: The class sizes in the proofs on A_5 and on A_3, A_4, A_6 and A_7 and in Exercises 1 and 12(a) are the numbers n!/prod i^(m_i) m_i!.
  - id: grp.permutations.number-of-classes-of-sn
    reason: The count of the classes of A_n starts from the bijection between the classes of S_n and the partitions of n.
  - id: grp.permutations.conjugate-to-coprime-powers
    reason: The theorem on inverses, the false statement about 5-cycles and Exercise 13 use that x and its powers coprime to its order have the same cycle type.
  - id: grp.permutations.power-of-a-cycle
    reason: Exercise 13(e) uses that the cube of a 3-cycle is the identity, and part (d) that a power of a cycle coprime to its length is again a cycle of that length.
  - id: grp.permutations.disjoint-permutations-commute
    reason: The cycle-type criterion uses that a cycle of x commutes with x, because it commutes with each of the other cycles, which are disjoint from it; the proof on inverses uses that the inverted cycles commute, and Exercise 20 that a transposition of two new points commutes with x.
  - id: grp.permutations.sign
    reason: Every proof uses that sgn is a homomorphism onto the group with elements 1 and -1, so that parities multiply and a conjugate has the sign of the element conjugated.
  - id: grp.permutations.sign-of-a-cycle
    reason: Cycles of odd length are even and cycles of even length are odd; this decides which centralising elements are odd in the cycle-type criterion, and the signs of the conjugators and of the centraliser in the proof on A_5.
  - id: grp.permutations.sign-formulas
    reason: The count of classes of A_n and the proofs on A_5 and on A_3, A_4, A_6 and A_7 use that a cycle type is even exactly when it has an even number of parts of even length.
  - id: grp.permutations.alternating-group
    reason: A_n is a normal subgroup of index 2 of S_n whose other coset is the set of odd permutations; the definition of an A_n-class and every proof use it.
  - id: grp.permutations.subgroup-half-even
    reason: Proof B of the splitting criterion and Exercise 4 use that C_{S_n}(x) lies in A_n or meets it in a subgroup of index 2.
  - id: grp.permutations.three-cycles-conjugate-in-an
    reason: The example on 3-cycles compares the cycle-type criterion with this earlier theorem, whose proof is the special case of Proof A in which the odd centralising element is a transposition of two fixed points.
  - id: grp.cosets.conjugate
    reason: Conjugacy classes, in S_n and in A_n, are the classes of the equivalence relation of conjugacy in a group.
  - id: grp.cosets.centraliser
    reason: The splitting criterion is stated with the centraliser C_G(x) of an element, a subgroup.
  - id: grp.cosets.class-size-is-index
    reason: "Part 4 of Proof A of the splitting criterion, Proof B and Exercise 4 use that the class of x in a finite group G has [G : C_G(x)] elements."
  - id: grp.cosets.lagrange
    reason: Part 4 of Proof A and Proof B of the splitting criterion turn indices into quotients of orders; the solution of Exercise 16 uses that the order of a subgroup divides the order of the group.
  - id: grp.cosets.normaliser
    reason: The remark after the proof on A_5 and Exercise 18 compute the normaliser of the subgroup generated by a cycle of prime length.
  - id: grp.cosets.index-two-normal
    reason: The solution of Exercise 14 uses that a subgroup of index 2 is normal, so that its cosets multiply like the signs; the solution of Exercise 17 uses it to deduce Exercise 14 from the case of a normal subgroup.
  - id: grp.cosets.normal-union-of-classes
    reason: The solution of Exercise 16 uses that a normal subgroup is a union of conjugacy classes.
  - id: grp.cosets.product-is-subgroup
    reason: The solution of Exercise 17 notes that H C_G(x) is a subgroup when H is normal.
  - id: grp.cosets.index-multiplicative
    reason: "The solution of Exercise 17 shows that the number of pieces divides [G : H] by multiplying indices along H <= H C_G(x) <= G."
  - id: grp.actions.orbit-stabiliser
    reason: The solution of Exercise 17 counts the classes of H inside a class of G as an orbit, with stabiliser H C_G(x).
  - id: grp.foundations.primitive-root-mod-p
    reason: Part (d) of the solution of Exercise 18 uses that the unit group modulo a prime p is cyclic.
  - id: grp.zoo.dn
    reason: The solution of Exercise 15 uses the relation s r s^-1 = r^-1 and that every reflection of D_n is r^j s.
  - id: grp.zoo.q8
    reason: The solution of Exercise 15 uses the conjugacy classes and the multiplication of Q_8.
techniques: [tech.fibres-are-cosets, tech.restrict-the-action-to-a-subgroup, tech.act-by-conjugation-on-elements, tech.compare-sizes-to-force-equality, tech.conjugate-by-relabelling, tech.work-cycle-by-cycle, tech.let-the-group-act, tech.build-normal-subgroups-from-classes, tech.model-a-cycle-as-z-mod-k, tech.tabulate-and-guess]
connections:
  - from: grp.permutations.splitting-by-centraliser
    rel: generalises
    to: grp.permutations.three-cycles-conjugate-in-an
    reason: For n at least 5 a 3-cycle commutes with the odd transposition of two of its fixed points, so by part 1 of the criterion its class in S_n is one class of A_n; the earlier proof is Proof A with that transposition as the odd centralising element.
  - from: grp.permutations.class-splitting-in-an
    rel: uses
    to: grp.permutations.centraliser-distinct-cycle-lengths
    reason: When the parts of the cycle type are odd and pairwise distinct, the centraliser consists of products of powers of the cycles, all even, so the class splits.
  - from: grp.permutations.class-splitting-in-an
    rel: contrasts-with
    to: grp.permutations.conjugacy-is-cycle-type
    reason: In S_n the cycle type decides conjugacy; in A_n it does not, exactly for the types whose parts are odd and pairwise distinct.
  - from: grp.permutations.conjugate-to-inverse-in-an
    rel: contrasts-with
    to: grp.permutations.conjugate-to-coprime-powers
    reason: Every element of S_n is conjugate in S_n to its inverse; in A_7 a 7-cycle is not conjugate in A_7 to its inverse, because every permutation carrying it to its inverse is odd.
  - from: grp.permutations.number-of-classes-of-an
    rel: uses
    to: grp.permutations.number-of-classes-of-sn
    reason: The classes of A_n are counted by grouping them by the class of S_n, that is by the partition of n, that contains them.
  - from: grp.permutations.splitting-by-centraliser
    rel: uses
    to: grp.actions.orbit-stabiliser
    reason: Proof B restricts the conjugation action of S_n on the class of x to A_n and compares the index of C_{A_n}(x) in A_n with the index of C_{S_n}(x) in S_n; Exercise 17 does the same for any normal subgroup and counts the pieces by the orbit-stabiliser theorem.
  - from: grp.permutations.a5-simple
    rel: uses
    to: grp.permutations.classes-of-a5
    reason: Exercise 16 proves that A_5 is simple from its class sizes 1, 15, 20, 12, 12, since a normal subgroup is a union of classes containing the identity and its order divides 60.
checks:
  scripts: [checks/class_splitting.py]
  attack: {date: 2026-12-05, objections: 23, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 re-examined 18 units, the introduction and the assumes reasons"}
---

# Conjugacy classes of $A_n$: when a class of $S_n$ splits

Throughout, $S_n$ is the group of permutations of the set with elements $1, \dots, n$, products are composed right to left, $(\sigma\tau)(i) = \sigma(\tau(i))$, and $A_n$ is the subgroup of even permutations ([[grp.permutations.alternating-group]]). Fixed points are written as cycles of length $1$ when a cycle type is listed: the cycle type of $(1\,2\,3)$ in $S_5$ is $3, 1, 1$. A part repeated $r$ times may be written with exponent $r$: $1^4$ is the type $1, 1, 1, 1$ and $3, 1^4$ is $3, 1, 1, 1, 1$. Two permutations are conjugate in $S_n$ exactly when they have the same cycle type ([[grp.permutations.conjugacy-is-cycle-type]]). This lesson asks when they are conjugate in $A_n$.

## Two cases first

<!-- unit: kind=pair id=grp.permutations.pair-splitting-3-cycles-in-a4-and-a5 check=attacked,script -->
**The two $3$-cycles $(1\,2\,3)$ and $(1\,3\,2)$, seen from inside $A_4$ and from inside $A_5$.**

*Case 1: in $S_4$.* Write $x = (1\,2\,3)$ and $y = (1\,3\,2)$. Writing $y$ under $x$ and reading off where each entry goes gives one permutation carrying $x$ to $y$: $1 \mapsto 1$, $2 \mapsto 3$, $3 \mapsto 2$, $4 \mapsto 4$, that is $(2\,3)$, and $(2\,3)\,x\,(2\,3)^{-1} = (1\,3\,2)$. The permutations of $S_4$ commuting with $x$ are $e$, $x$ and $x^2$: the formula $\prod_i i^{m_i} m_i!$ of [[grp.permutations.centraliser-of-permutation]], where $m_i$ is the number of cycles of length $i$, fixed points counted as cycles of length $1$, gives $3 \cdot 1 = 3$ of them. So the permutations carrying $x$ to $y$ form the coset $(2\,3)\lbrace e, x, x^2 \rbrace$, and they are

$$(2\,3), \qquad (2\,3)(1\,2\,3) = (1\,3), \qquad (2\,3)(1\,3\,2) = (1\,2).$$

All three are odd. So no even permutation carries $x$ to $y$, and $x$ and $y$ are not conjugate in $A_4$. Conjugating $x$ by the four even permutations $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$ gives

$$(1\,2\,3), \qquad (1\,4\,2), \qquad (1\,3\,4), \qquad (2\,4\,3),$$

one $3$-cycle leaving each of the points $4, 3, 2, 1$ unmoved, and these four are the whole class of $x$ in $A_4$, since that class has $12 / 3 = 4$ elements. The other four $3$-cycles are the inverses of these, and they form a second class of $A_4$: since $g x^{-1} g^{-1} = (g x g^{-1})^{-1}$, the inverses of the elements of a class form a class, and this one is disjoint from the first.

*Case 2: in $S_5$.* The same $x = (1\,2\,3)$ now leaves two points unmoved, $4$ and $5$, and the odd permutation $(4\,5)$ commutes with $x$. The permutations of $S_5$ commuting with $x$ number $3 \cdot 1^2 \cdot 2! = 6$; they are $e, x, x^2$ and $(4\,5), x(4\,5), x^2(4\,5)$. The permutations carrying $x$ to $y$ form the coset of this set through $(2\,3)$:

$$(2\,3),\quad (1\,3),\quad (1\,2),\quad (2\,3)(4\,5),\quad (1\,3)(4\,5),\quad (1\,2)(4\,5).$$

Three are odd and three are even. So $x$ and $y$ are conjugate in $A_5$, for instance by $(2\,3)(4\,5)$.

**Prompt.** In both cases the permutations carrying $x$ to $y$ form a coset of the set of permutations commuting with $x$. What decides whether that coset contains an even permutation? What is different about $(1\,2\,3)$ in $S_4$ and in $S_5$?

<details>
<summary>What the two cases share</summary>

In both cases the conjugators form a coset $\sigma C$, where $C$ is the centraliser of $x$ in $S_n$. If every element of $C$ is even, every element of $\sigma C$ has the sign of $\sigma$; if $C$ contains an odd element $c$, then $\sigma$ and $\sigma c$ have opposite signs and one of them is even. In $S_4$ the centraliser of $(1\,2\,3)$ is $\lbrace e, x, x^2 \rbrace$, all even, so the parity of the conjugator is forced and here it is odd. In $S_5$ the spare points $4$ and $5$ give the odd element $(4\,5)$ of the centraliser, which repairs the parity of any conjugator. So whether a class of $S_n$ stays whole in $A_n$ depends on one question about $x$: does some odd permutation commute with it?

</details>

## Statements

<!-- unit: kind=definition id=grp.permutations.conjugate-by-even-or-odd check=attacked -->
**Definition (conjugate by an even or an odd permutation; classes of $S_n$ inside $A_n$).** Let $n \ge 1$ and $x, y \in S_n$.

- $y$ is *conjugate to $x$ by an even permutation* if $y = g x g^{-1}$ for some even $g$, and *by an odd permutation* if $y = g x g^{-1}$ for some odd $g$. Being conjugate by an even permutation is the same as being conjugate by an element of $A_n$.
- For $x \in A_n$, the *$A_n$-class* of $x$ is its conjugacy class in the group $A_n$, the set $\lbrace g x g^{-1} : g \in A_n \rbrace$, and the *$S_n$-class* of $x$ is its conjugacy class in $S_n$.
- $x$ *commutes with an odd permutation* if $t x = x t$ for some odd $t \in S_n$; that is, $C_{S_n}(x) \not\le A_n$.
- Let $K$ be a conjugacy class of $S_n$. Its elements all have the same sign, because $\operatorname{sgn}(g x g^{-1}) = \operatorname{sgn}(g)\operatorname{sgn}(x)\operatorname{sgn}(g)^{-1} = \operatorname{sgn}(x)$ ([[grp.permutations.sign]]). So either $K \subseteq A_n$ or $K$ contains no even permutation; $K \subseteq A_n$ as soon as $K$ contains one even permutation. If $K \subseteq A_n$, the $A_n$-class of each $x \in K$ lies inside $K$, since an element of $A_n$ is an element of $S_n$; so $K$ is a disjoint union of $A_n$-classes. $K$ *splits in $A_n$* if it is the union of more than one $A_n$-class.

<!-- unit: kind=theorem id=grp.permutations.conjugators-of-one-parity check=attacked -->
**Theorem (the parities of the conjugators).** Let $n \ge 2$ and $x \in S_n$.

1. Being conjugate by an even permutation is an equivalence relation on $S_n$. On $A_n$ its classes are the $A_n$-classes.
2. Parities of conjugators multiply: if $y = g x g^{-1}$ and $z = h y h^{-1}$, then $z = (hg) x (hg)^{-1}$ and $\operatorname{sgn}(hg) = \operatorname{sgn}(h)\operatorname{sgn}(g)$. So two conjugations by odd permutations, one after the other, give a conjugation by an even one, and an even one followed or preceded by an odd one gives an odd one. If $y$ is conjugate to $x$ by an odd permutation, then $x$ is conjugate to $y$ by an odd permutation.
3. Let $y = \sigma x \sigma^{-1}$ with $\sigma \in S_n$. If some odd permutation commutes with $x$, then $y$ is conjugate to $x$ both by an even and by an odd permutation. If no odd permutation commutes with $x$, then every permutation carrying $x$ to $y$ has the sign of $\sigma$.
4. $x$ is conjugate to itself by an odd permutation exactly when $x$ commutes with an odd permutation. So the relation "conjugate by an odd permutation" is symmetric, but in general neither reflexive nor transitive: in $S_3$, $(1\,2\,3)$ is carried to $(1\,3\,2)$ by the odd $(2\,3)$ and back by the same $(2\,3)$, but no odd permutation carries $(1\,2\,3)$ to itself.

<!-- unit: kind=theorem id=grp.permutations.at-most-two-classes check=attacked -->
**Theorem (at most two pieces).** Let $n \ge 1$ and let $K$ be a conjugacy class of $S_n$ contained in $A_n$. Then $K$ is the union of at most two $A_n$-classes.

<!-- unit: kind=theorem id=grp.permutations.splitting-by-centraliser check=attacked -->
**Theorem (the splitting criterion).** Let $n \ge 2$, let $x \in A_n$, and let $K$ be the $S_n$-class of $x$, so that $K \subseteq A_n$.

1. If some odd permutation commutes with $x$, then $K$ is a single $A_n$-class: the $A_n$-class of $x$ is its $S_n$-class.
2. If no odd permutation commutes with $x$, then $K$ is the union of exactly two $A_n$-classes, each with $|K|/2$ elements. For any odd $t$, the elements $x$ and $t x t^{-1}$ lie in different ones, and $y \mapsto t y t^{-1}$ carries each of the two onto the other.
3. If one element of $K$ commutes with an odd permutation, every element of $K$ does. So splitting is a property of the class $K$, not of the element chosen in it.
4. In terms of centralisers: in case 1, $|C_{A_n}(x)| = |C_{S_n}(x)|/2$ and the $A_n$-class of $x$ has $|K|$ elements; in case 2, $C_{A_n}(x) = C_{S_n}(x)$ and the $A_n$-class of $x$ has $|K|/2$ elements.

The hypothesis $n \ge 2$ is used only to have an odd permutation; for $n = 1$, $A_1 = S_1$ and nothing splits.

<!-- unit: kind=theorem id=grp.permutations.class-splitting-in-an check=attacked -->
**Theorem (splitting is read off the cycle type).** Let $n \ge 2$ and $x \in A_n$. List the cycle type of $x$ with fixed points as parts equal to $1$, so that the parts add up to $n$. The $S_n$-class of $x$ splits into two $A_n$-classes if and only if the parts are all odd and pairwise distinct. In that case, with parts $k_1, \dots, k_m$, each of the two $A_n$-classes has $n! / (2 k_1 k_2 \cdots k_m)$ elements.

When the class does not split, an odd permutation commuting with $x$ can be written down:

- if $x$ has a cycle $c$ of even length, then $c$ is odd and commutes with $x$;
- if $x$ has two cycles $(a_1\,a_2\,\dots\,a_k)$ and $(b_1\,b_2\,\dots\,b_k)$ of the same odd length $k$ (for $k = 1$, two fixed points $a_1$ and $b_1$), then the product $(a_1\,b_1)(a_2\,b_2)\cdots(a_k\,b_k)$ of $k$ disjoint transpositions is odd and commutes with $x$.

The fixed points count. The type $3, 1, 1$ of a $3$-cycle in $S_5$ has the part $1$ twice, so its class does not split, although every cycle of $(1\,2\,3)$, written with its fixed points, has odd length. For $n = 1$ the type $1$ has distinct odd parts and there is nothing to split; that is why $n \ge 2$ is assumed.

<!-- unit: kind=theorem id=grp.permutations.classes-of-a5 check=attacked,script -->
**Theorem (the classes of $A_5$).** $A_5$ has exactly five conjugacy classes: the identity; the $15$ products of two disjoint transpositions; the $20$ three-cycles; and two classes of $12$ five-cycles each. So

$$60 = 1 + 15 + 20 + 12 + 12 .$$

Let $x = (1\,2\,3\,4\,5)$. Then $x$ is conjugate in $A_5$ to $x^{-1} = x^4$, and not to $x^2$ or $x^3$; the two classes of $5$-cycles are the class of $x$, which contains $x^4$, and the class of $x^2$, which contains $x^3$.

<!-- unit: kind=theorem id=grp.permutations.classes-of-small-an check=attacked,script -->
**Theorem (the classes of $A_3$, $A_4$, $A_6$ and $A_7$).** Listed by cycle type of $S_n$, with the size of each class of $A_n$; a type whose class splits is followed by its two halves.

- $A_3$: type $1,1,1$: $1$; type $3$: $1 + 1$. Three classes: $3 = 1 + 1 + 1$.
- $A_4$: type $1^4$: $1$; type $2,2$: $3$; type $3,1$: $4 + 4$. Four classes: $12 = 1 + 3 + 4 + 4$.
- $A_6$: type $1^6$: $1$; $2,2,1,1$: $45$; $3,1,1,1$: $40$; $3,3$: $40$; $4,2$: $90$; $5,1$: $72 + 72$. Seven classes: $360 = 1 + 45 + 40 + 40 + 90 + 72 + 72$.
- $A_7$: type $1^7$: $1$; $2,2,1,1,1$: $105$; $3,1^4$: $70$; $3,2,2$: $210$; $3,3,1$: $280$; $4,2,1$: $630$; $5,1,1$: $504$; $7$: $360 + 360$. Nine classes: $2520 = 1 + 105 + 70 + 210 + 280 + 630 + 504 + 360 + 360$.

<!-- unit: kind=theorem id=grp.permutations.number-of-classes-of-an check=attacked -->
**Theorem (the number of classes of $A_n$).** Let $n \ge 2$. Let $e(n)$ be the number of partitions of $n$ with an even number of even parts, and $d(n)$ the number of partitions of $n$ into odd parts that are pairwise distinct. Then $A_n$ has exactly $e(n) + d(n)$ conjugacy classes. For $n = 2, 3, \dots, 8$:

$$e(n) = 1, 2, 3, 4, 6, 8, 12; \qquad d(n) = 0, 1, 1, 1, 1, 1, 2; \qquad e(n) + d(n) = 1, 3, 4, 5, 7, 9, 14 .$$

<!-- unit: kind=theorem id=grp.permutations.conjugate-to-inverse-in-an check=attacked -->
**Theorem (conjugate to the inverse in $A_n$).** Let $n \ge 2$ and $x \in A_n$.

1. If the parts of the cycle type of $x$, fixed points included, are not all odd and pairwise distinct, then $x$ is conjugate to $x^{-1}$ in $A_n$.
2. If they are odd and pairwise distinct, say $k_1, \dots, k_m$, then $x$ is conjugate to $x^{-1}$ in $A_n$ if and only if the number of $j$ with $k_j \equiv 3 \pmod 4$ is even.

So a $3$-cycle in $A_4$ and a $7$-cycle in $A_7$ are not conjugate in $A_n$ to their inverses, and a $5$-cycle in $A_5$ is.

## Proofs

<!-- unit: kind=proof id=grp.permutations.conjugators-of-one-parity.proof-cosets-of-the-centraliser of=grp.permutations.conjugators-of-one-parity check=attacked -->
**Proof of the theorem on the parities of conjugators.**

*Idea.* The permutations carrying $x$ to $y$ form one coset of the centraliser of $x$, so their signs are all equal or are half and half, according as the centraliser has no odd element or has one.

*Part 1.* $e$ is even and $x = e x e^{-1}$. If $y = g x g^{-1}$ with $g$ even, then $x = g^{-1} y g$ with $g^{-1}$ even, since $\operatorname{sgn}(g^{-1}) = \operatorname{sgn}(g)^{-1} = 1$. If moreover $z = h y h^{-1}$ with $h$ even, then $z = (hg) x (hg)^{-1}$ and $hg$ is even. So the relation is reflexive, symmetric and transitive. For $x \in A_n$ its class is $\lbrace g x g^{-1} : g \in A_n \rbrace$, the $A_n$-class of $x$.

*Part 2.* $z = h (g x g^{-1}) h^{-1} = (hg) x (hg)^{-1}$, using $(hg)^{-1} = g^{-1} h^{-1}$, and $\operatorname{sgn}(hg) = \operatorname{sgn}(h)\operatorname{sgn}(g)$ because $\operatorname{sgn}$ is a homomorphism ([[grp.permutations.sign]]). The three cases are the products $(-1)(-1) = 1$, $(1)(-1) = -1$ and $(-1)(1) = -1$. If $y = g x g^{-1}$ with $g$ odd, then $x = g^{-1} y (g^{-1})^{-1}$ and $g^{-1}$ is odd.

*Part 3.* Write $C = C_{S_n}(x)$. By part 3 of [[grp.permutations.conjugacy-is-cycle-type]], the set of permutations carrying $x$ to $y$ is the coset $\sigma C$. If $c \in C$ is odd, then $\sigma$ and $\sigma c$ both lie in $\sigma C$ and $\operatorname{sgn}(\sigma c) = -\operatorname{sgn}(\sigma)$, so one of them is even and the other odd. If every element of $C$ is even, then $\operatorname{sgn}(\sigma c) = \operatorname{sgn}(\sigma)$ for every $c \in C$.

*Part 4.* Take $y = x$ and $\sigma = e$ in part 3: the permutations carrying $x$ to itself are the elements of $C$, and one of them is odd exactly when $x$ commutes with an odd permutation. In $S_3$, $(2\,3)$ carries $(1\,2\,3)$ to $(1\,3\,2)$ by [[grp.permutations.conjugation-relabels]], and $(2\,3)$ is its own inverse, so it carries $(1\,3\,2)$ back. The centraliser of $(1\,2\,3)$ in $S_3$ is $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ by [[grp.permutations.centraliser-of-n-cycle]], and all three are even, so no odd permutation carries $(1\,2\,3)$ to itself. That one example shows the relation is not reflexive, and, since $(1\,2\,3) \to (1\,3\,2) \to (1\,2\,3)$ by odd permutations, not transitive. $\blacksquare$

*Uses.* [[grp.permutations.sign]], [[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.conjugation-relabels]], [[grp.permutations.centraliser-of-n-cycle]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.permutations.at-most-two-classes.proof-two-odd-conjugations-make-an-even-one of=grp.permutations.at-most-two-classes check=attacked -->
**Proof that a class of $S_n$ meets at most two classes of $A_n$.**

*Idea.* Elements in different $A_n$-classes of $K$ can only be joined by odd conjugators, and two odd conjugations in a row make an even one. So a third class has nowhere to go.

If $n = 1$ then $K = \lbrace e \rbrace$ is one class. Let $n \ge 2$ and suppose $y_1, y_2, y_3 \in K$ lie in three different $A_n$-classes. They are all conjugate in $S_n$, since $K$ is a class of $S_n$. Choose $g$ with $y_2 = g y_1 g^{-1}$ and $h$ with $y_3 = h y_2 h^{-1}$. Since $y_1$ and $y_2$ are in different $A_n$-classes, $g$ is not even, so $g$ is odd; likewise $h$ is odd. By part 2 of [[grp.permutations.conjugators-of-one-parity]], $y_3 = (hg) y_1 (hg)^{-1}$ with $hg$ even, so $y_1$ and $y_3$ lie in the same $A_n$-class. That contradicts the choice of $y_1$ and $y_3$. So $K$ meets at most two $A_n$-classes, and it is their union by [[grp.permutations.conjugate-by-even-or-odd]]. $\blacksquare$

*Uses.* [[grp.permutations.conjugators-of-one-parity]], [[grp.permutations.conjugate-by-even-or-odd]].
*Packaging.* Contradiction.

<!-- unit: kind=proof id=grp.permutations.splitting-by-centraliser.proof-repair-the-conjugator-with-an-odd-centralising-element of=grp.permutations.splitting-by-centraliser check=attacked -->
**Proof A of the splitting criterion: repair the conjugator.**

*Idea.* If $c$ is odd and commutes with $x$, then $\sigma$ and $\sigma c$ carry $x$ to the same element and one of them is even. If no such $c$ exists, an even $g$ and an odd $t$ with $g x g^{-1} = t x t^{-1}$ would give the odd element $g^{-1} t$ commuting with $x$.

*Part 3.* Let $y = g x g^{-1} \in K$ and let $t$ be odd with $t x = x t$. Then $g t g^{-1}$ is odd, since its sign is $\operatorname{sgn}(g)\operatorname{sgn}(t)\operatorname{sgn}(g)^{-1} = -1$, and it commutes with $y$:

$$(g t g^{-1})(g x g^{-1}) = g\,t x\,g^{-1} = g\,x t\,g^{-1} = (g x g^{-1})(g t g^{-1}) .$$

*Part 1.* Let $t$ be odd with $t x = x t$, and let $y \in K$, say $y = \sigma x \sigma^{-1}$. If $\sigma$ is even, $y$ is in the $A_n$-class of $x$. If $\sigma$ is odd, then $\sigma t$ is even and $(\sigma t) x (\sigma t)^{-1} = \sigma (t x t^{-1}) \sigma^{-1} = \sigma x \sigma^{-1} = y$. Either way $y$ is in the $A_n$-class of $x$, so that class is all of $K$.

*Part 2.* Suppose no odd permutation commutes with $x$. Let $t$ be any odd permutation ($n \ge 2$, so $(1\,2)$ is one) and put $x' = t x t^{-1} \in K$. Write $[y]$ for the $A_n$-class of $y$.

- *$K = [x] \cup [x']$.* Let $y = \sigma x \sigma^{-1} \in K$. If $\sigma$ is even, $y \in [x]$. If $\sigma$ is odd, $\sigma t^{-1}$ is even and $(\sigma t^{-1}) x' (\sigma t^{-1})^{-1} = \sigma t^{-1} t x t^{-1} t \sigma^{-1} = y$, so $y \in [x']$.
- *$[x] \ne [x']$.* If $x' = g x g^{-1}$ with $g$ even, then $t x t^{-1} = g x g^{-1}$ gives $(g^{-1} t) x (g^{-1} t)^{-1} = x$, so $g^{-1} t$ commutes with $x$; it is odd, a contradiction. Distinct classes are disjoint, so $K$ is the union of exactly two $A_n$-classes.
- *Conjugation by $t$ exchanges them.* If $y = g x g^{-1}$ with $g$ even, then $t y t^{-1} = (t g t^{-1}) x' (t g t^{-1})^{-1}$ with $t g t^{-1}$ even, so conjugation by $t$ carries $[x]$ into $[x']$. The same argument with the odd permutation $t^{-1}$ in place of $t$ and $x'$ in place of $x$ shows that conjugation by $t^{-1}$ carries $[x']$ into $[t^{-1} x' t] = [x]$. The two maps are inverse to each other, so conjugation by $t$ is a bijection from $[x]$ onto $[x']$. The two classes therefore have the same size, which is $|K|/2$ since they partition $K$. Conjugation by $t$ also carries $[x']$ onto $[x]$: $K$ is a class of $S_n$, so conjugation by $t$ and by $t^{-1}$ each map $K$ into $K$, and they are inverse to each other, so conjugation by $t$ is a bijection of $K$; it carries $[x]$ onto $[x']$, so it carries the rest of $K$, which is $[x']$, onto the rest of $K$, which is $[x]$.

*Part 4.* By [[grp.cosets.class-size-is-index]] and [[grp.cosets.lagrange]], $|K| = n!/|C_{S_n}(x)|$ and $|[x]| = (n!/2)/|C_{A_n}(x)|$. In case 1, $|[x]| = |K|$ gives $|C_{A_n}(x)| = |C_{S_n}(x)|/2$. In case 2, $|[x]| = |K|/2$ gives $|C_{A_n}(x)| = |C_{S_n}(x)|$, and as $C_{A_n}(x) = C_{S_n}(x) \cap A_n$ is contained in $C_{S_n}(x)$, the two are equal. $\blacksquare$

*Uses.* [[grp.permutations.sign]], [[grp.permutations.alternating-group]], [[grp.permutations.conjugate-by-even-or-odd]], [[grp.cosets.class-size-is-index]], [[grp.cosets.lagrange]].
*Packaging.* Direct, by cases on the parity of a chosen conjugator; the second bullet of part 2 by contradiction.

<!-- unit: kind=proof id=grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices of=grp.permutations.splitting-by-centraliser check=attacked -->
**Proof B of the splitting criterion: compare two indices.**

*Idea.* A class has as many elements as the index of the centraliser. The centraliser of $x$ in $A_n$ is the even part of its centraliser in $S_n$, which has index $1$ or $2$ in it. So the $A_n$-class of $x$ is either the whole $S_n$-class or half of it.

Let $C = C_{S_n}(x)$. The elements of $A_n$ commuting with $x$ are the even elements of $C$, so $C_{A_n}(x) = C \cap A_n$. By [[grp.permutations.subgroup-half-even]] applied to the subgroup $C$, either $C \le A_n$ and $C \cap A_n = C$, or $C$ contains an odd permutation and $C \cap A_n$ has index $2$ in $C$. By [[grp.cosets.class-size-is-index]] and [[grp.cosets.lagrange]], in $S_n$ and in $A_n$,

$$|K| = \frac{n!}{|C|}, \qquad |[x]| = \frac{n!/2}{|C \cap A_n|},$$

where $[x]$ is the $A_n$-class of $x$.

*If $C$ contains an odd permutation,* $|C \cap A_n| = |C|/2$ and $|[x]| = n!/|C| = |K|$. As $[x] \subseteq K$ and the two have the same number of elements, $[x] = K$. This is part 1, with part 4 in this case.

*If $C \le A_n$,* $|[x]| = |K|/2$. Let $y \in K$, say $y = g x g^{-1}$. Then $C_{S_n}(y) = g C g^{-1}$ (an element commutes with $y$ exactly when its conjugate by $g^{-1}$ commutes with $x$), and $g C g^{-1} \le A_n$ because $A_n$ is normal in $S_n$. So the same count gives $|[y]| = |K|/2$ for every $y \in K$. The $A_n$-classes inside $K$ partition it, and each has $|K|/2$ elements, so there are exactly two. This is part 2 except its last sentence, part 3 (read in the contrapositive: if $x$ commutes with no odd permutation, neither does any $y \in K$), and part 4 in this case.

For the last sentence of part 2: for an odd $t$, conjugation by $t$ carries each $A_n$-class onto an $A_n$-class, because $t A_n t^{-1} = A_n$. It also maps $K$ onto $K$: $K$ is a class of $S_n$, so conjugation by $t$ and conjugation by $t^{-1}$ each map $K$ into $K$, and they are inverse to each other. So it permutes the two $A_n$-classes inside $K$. If it carried $[x]$ onto itself, then $t x t^{-1} = g x g^{-1}$ for some even $g$, and $g^{-1} t$ would be an odd permutation commuting with $x$. So it moves $[x]$, and a permutation of a set of two elements that moves one of them exchanges the two: conjugation by $t$ carries $[x]$ onto the other class and the other class onto $[x]$. $\blacksquare$

*Uses.* [[grp.permutations.subgroup-half-even]], [[grp.permutations.alternating-group]], [[grp.permutations.conjugate-by-even-or-odd]], [[grp.cosets.class-size-is-index]], [[grp.cosets.lagrange]].
*Packaging.* Direct: a count, then an inclusion between sets of the same size.

**Comparing the two proofs.** Proof A works with elements: it repairs a conjugator of the wrong parity by multiplying it by an odd element of the centraliser, and when no such element exists it builds one from a supposed even conjugator, which is impossible. Apart from part 4, which turns sizes into centraliser orders, it never counts, so parts 1 to 3, with "the two have the same size" in place of "each with $|K|/2$ elements", go through for any group with a subgroup of index $2$ in place of $A_n$ (Exercise 14), and it gives the exchange by $t$ directly. Proof B works with sizes: the conjugation action of $S_n$ on $K$ is restricted to $A_n$, and the orbit of $x$ shrinks by the factor $|K|/|[x]| = 2/[C : C \cap A_n]$, which is $[S_n : A_n C]$: by $2$ when $C \le A_n$, and not at all otherwise. It is shorter, it gives the sizes and the centraliser orders at once, but for the exchange by an odd $t$ it borrows Proof A's step. The two proofs have different ideas. Proof B generalises: for a normal subgroup $H$ of a finite group $G$, the same idea, made into an action of $G$ on the classes of $H$ inside the class of $x$, shows that a class of $G$ inside $H$ breaks into $[G : H\,C_G(x)]$ classes of $H$ of equal size (Exercise 17). The proof of [[grp.permutations.at-most-two-classes]] is a third, shorter argument for the bound alone, with the idea of part 2 of the theorem on parities.

<!-- unit: kind=proof id=grp.permutations.class-splitting-in-an.proof-exhibit-an-odd-centralising-element-or-count of=grp.permutations.class-splitting-in-an check=attacked -->
**Proof of the cycle-type criterion.**

*Idea.* By the splitting criterion, the class splits exactly when no odd permutation commutes with $x$. A cycle of even length, or a swap of two cycles of the same odd length, is an odd permutation commuting with $x$. With distinct odd parts the centraliser consists of products of powers of the cycles, which are all even.

Let $x = \gamma_1 \gamma_2 \cdots \gamma_m$ be the disjoint cycle decomposition of $x$, every point lying in exactly one $\gamma_j$, with $\gamma_j$ of length $k_j$. By [[grp.permutations.splitting-by-centraliser]] the $S_n$-class of $x$ splits exactly when no odd permutation commutes with $x$.

*If some $k_j$ is even.* The cycle $c = \gamma_j$ is odd by [[grp.permutations.sign-of-a-cycle]]. It commutes with each $\gamma_i$, $i \ne j$, since these are disjoint from it ([[grp.permutations.disjoint-permutations-commute]]), and with itself, so it commutes with their product $x$. The class does not split.

*If all $k_j$ are odd but two are equal,* say $\gamma_i = (a_1\,\dots\,a_k)$ and $\gamma_j = (b_1\,\dots\,b_k)$ with $i \ne j$ and $k$ odd. Let $w = (a_1\,b_1)(a_2\,b_2)\cdots(a_k\,b_k)$, a product of $k$ disjoint transpositions, so $\operatorname{sgn}(w) = (-1)^k = -1$. By [[grp.permutations.conjugation-relabels]], $w x w^{-1}$ is obtained from $x$ by applying $w$ to every entry: $\gamma_i$ becomes $(b_1\,\dots\,b_k) = \gamma_j$, $\gamma_j$ becomes $\gamma_i$, and every other cycle is unchanged, since $w$ fixes its entries. Disjoint cycles commute, so the product is again $x$: $w x w^{-1} = x$. The class does not split.

*If the $k_j$ are odd and pairwise distinct.* By [[grp.permutations.centraliser-distinct-cycle-lengths]], parts 1 and 3, $C_{S_n}(x)$ is the set of products $\gamma_1^{e_1} \cdots \gamma_m^{e_m}$, and it lies in $A_n$: each $\gamma_j$ is even by [[grp.permutations.sign-of-a-cycle]], so each power of it is even, and so is each product. No odd permutation commutes with $x$, and the class splits. By part 2 of the same corollary the class has $n!/(k_1 \cdots k_m)$ elements, so each half has $n!/(2 k_1 \cdots k_m)$.

The three cases cover every type: either some part is even, or all are odd and then either two coincide or none do. $\blacksquare$

*Uses.* [[grp.permutations.splitting-by-centraliser]], [[grp.permutations.sign]], [[grp.permutations.sign-of-a-cycle]], [[grp.permutations.disjoint-permutations-commute]], [[grp.permutations.conjugation-relabels]], [[grp.permutations.centraliser-distinct-cycle-lengths]].
*Packaging.* Direct, by cases on the cycle type.

No proof by a different idea is offered: every proof known to the writer goes through a criterion on the centraliser, in one of the two forms above.

<!-- unit: kind=proof id=grp.permutations.classes-of-a5.proof-apply-the-criterion-type-by-type of=grp.permutations.classes-of-a5 check=attacked -->
**Proof of the theorem on $A_5$.**

*Idea.* Apply the cycle-type criterion to each even type of $S_5$; only the $5$-cycles split. Then decide which powers of $x$ lie in its half by finding one conjugator and its sign.

*The classes.* A type is even when it has an even number of parts of even length ([[grp.permutations.sign-formulas]]). The even types of $S_5$ are $1^5$, $2,2,1$, $3,1,1$ and $5$, with $1$, $15$, $20$ and $24$ elements by [[grp.permutations.count-by-cycle-type]]. By [[grp.permutations.class-splitting-in-an]], $1^5$ (the part $1$ repeated), $2,2,1$ (even parts) and $3,1,1$ (the part $1$ repeated) do not split, and $5$ splits into two halves of $12$. Every element of $A_5$ lies in one of these classes. So there are five classes, of sizes $1, 15, 20, 12, 12$.

*Which powers of $x$.* The centraliser of $x$ in $S_5$ is $\langle x \rangle$ ([[grp.permutations.centraliser-of-n-cycle]]), all of whose elements are even. So by part 3 of [[grp.permutations.conjugators-of-one-parity]] all permutations carrying $x$ to a given conjugate have one sign, and it is enough to find one.

- $x^4 = x^{-1} = (1\,5\,4\,3\,2)$. Writing it under $x = (1\,2\,3\,4\,5)$ gives $g: 1 \mapsto 1,\ 2 \mapsto 5,\ 3 \mapsto 4,\ 4 \mapsto 3,\ 5 \mapsto 2$, that is $g = (2\,5)(3\,4)$, which is even. By [[grp.permutations.conjugation-relabels]], $g x g^{-1} = x^4$. So $x^4$ is in the $A_5$-class of $x$.
- $x^2 = (1\,3\,5\,2\,4)$. Writing it under $x$ gives $\sigma: 1 \mapsto 1,\ 2 \mapsto 3,\ 3 \mapsto 5,\ 4 \mapsto 2,\ 5 \mapsto 4$, that is $\sigma = (2\,3\,5\,4)$, a $4$-cycle, which is odd. So every permutation carrying $x$ to $x^2$ is odd, and $x^2$ is not in the $A_5$-class of $x$.
- $x^3 = (x^2)^{-1}$. Inverting $\sigma x \sigma^{-1} = x^2$ gives $\sigma x^{-1} \sigma^{-1} = x^3$, and with $x^{-1} = g x g^{-1}$ this gives $(\sigma g) x (\sigma g)^{-1} = x^3$ with $\sigma g$ odd. So $x^3$ is not in the $A_5$-class of $x$ either.

So the class of $x$ contains $x$ and $x^4$, and the other class contains $x^2$ and $x^3$. $\blacksquare$

*Uses.* [[grp.permutations.sign-formulas]], [[grp.permutations.count-by-cycle-type]], [[grp.permutations.class-splitting-in-an]], [[grp.permutations.centraliser-of-n-cycle]], [[grp.permutations.sign-of-a-cycle]], [[grp.permutations.conjugators-of-one-parity]], [[grp.permutations.conjugation-relabels]].
*Packaging.* Direct.

*Remark: the normaliser.* A permutation $h$ normalises $P = \langle x \rangle$ exactly when $h x h^{-1}$ lies in $P$, and then $h x h^{-1}$ is one of $x, x^2, x^3, x^4$, the elements of order $5$ in $P$. For each $k$ the permutations carrying $x$ to $x^k$ form one coset of $\langle x \rangle$, of $5$ elements. So $N_{S_5}(P)$ ([[grp.cosets.normaliser]]) has $4 \cdot 5 = 20$ elements, and by the list above exactly the two cosets for $k = 1$ and $k = 4$ are even: $N_{A_5}(P)$ has $10$ elements. The same comparison of normalisers decides which powers are conjugate for a cycle of any prime length (Exercise 18).

<!-- unit: kind=proof id=grp.permutations.classes-of-small-an.proof-test-each-even-cycle-type of=grp.permutations.classes-of-small-an check=attacked -->
**Proof of the theorem on $A_3$, $A_4$, $A_6$ and $A_7$.**

*Idea.* List the even types, count each with the formula of [[grp.permutations.count-by-cycle-type]], and halve exactly those whose parts are odd and distinct.

The even types are those with an even number of parts of even length ([[grp.permutations.sign-formulas]]). For $n = 3$ they are $1^3$ and $3$; for $n = 4$, $1^4$, $2,2$ and $3,1$. For $n = 6$ the types of $S_6$ are the $11$ partitions of $6$, and the even ones are $1^6$, $2,2,1,1$, $3,1,1,1$, $3,3$, $4,2$ and $5,1$; the other five, $2,1^4$, $2,2,2$, $3,2,1$, $4,1,1$ and $6$, have one or three parts of even length. For $n = 7$ the even types are the eight listed in the statement; the other seven partitions of $7$ have an odd number of even parts.

Each class is counted by $n!/\prod_i i^{m_i} m_i!$, with $m_i$ the number of parts equal to $i$. For example, in $S_6$ the type $2,2,1,1$ has $720 / (2^2 \cdot 2! \cdot 1^2 \cdot 2!) = 45$ elements and the type $3,3$ has $720/(3^2 \cdot 2!) = 40$. The types with odd, pairwise distinct parts are $3$ for $n = 3$, $3,1$ for $n = 4$, $5,1$ for $n = 6$ and $7$ for $n = 7$, and no others: every other even type above has an even part or a repeated part. By [[grp.permutations.class-splitting-in-an]], those four classes split in half ($2 = 1 + 1$, $8 = 4 + 4$, $144 = 72 + 72$, $720 = 360 + 360$) and the others do not. The totals $3$, $12$, $360$ and $2520$ are $n!/2$, as they must be. $\blacksquare$

*Uses.* [[grp.permutations.sign-formulas]], [[grp.permutations.count-by-cycle-type]], [[grp.permutations.class-splitting-in-an]].
*Packaging.* Direct: a finite check, type by type.

<!-- unit: kind=proof id=grp.permutations.number-of-classes-of-an.proof-count-split-types-twice of=grp.permutations.number-of-classes-of-an check=attacked -->
**Proof of the count of classes of $A_n$.**

*Idea.* Each class of $A_n$ lies in exactly one class of $S_n$. An even type contributes one class of $A_n$, or two when it splits.

Every class of $A_n$ is contained in the $S_n$-class of any of its elements, and two $S_n$-classes are disjoint, so the classes of $A_n$ are sorted without overlap by the class of $S_n$ containing them. By [[grp.permutations.number-of-classes-of-sn]] the classes of $S_n$ correspond to the partitions of $n$, by cycle type, and by [[grp.permutations.sign-formulas]] a class lies in $A_n$ exactly when its type has an even number of even parts; there are $e(n)$ of these. By [[grp.permutations.class-splitting-in-an]] each of them is one class of $A_n$, except those whose parts are odd and pairwise distinct, which are two. Such a type has no even parts, so it is among the $e(n)$; there are $d(n)$ of them. So the number of classes of $A_n$ is $(e(n) - d(n)) \cdot 1 + d(n) \cdot 2 = e(n) + d(n)$. The values for $n \le 8$ come from listing the partitions; the script checks them. $\blacksquare$

*Uses.* [[grp.permutations.number-of-classes-of-sn]], [[grp.permutations.sign-formulas]], [[grp.permutations.class-splitting-in-an]].
*Packaging.* Direct: a count.

<!-- unit: kind=proof id=grp.permutations.conjugate-to-inverse-in-an.proof-sign-of-the-cycle-reversing-permutation of=grp.permutations.conjugate-to-inverse-in-an check=attacked -->
**Proof of the theorem on inverses.**

*Idea.* Reversing each cycle carries $x$ to $x^{-1}$, and on a cycle of odd length $k$ the reversal is a product of $(k-1)/2$ transpositions. When the centraliser is even, every conjugator from $x$ to $x^{-1}$ has the sign of this one.

$x^{-1}$ has the same cycle type as $x$ by [[grp.permutations.conjugate-to-coprime-powers]], so it lies in the $S_n$-class $K$ of $x$.

*Part 1.* By [[grp.permutations.class-splitting-in-an]] the class $K$ does not split, so it is the $A_n$-class of $x$, and $x^{-1} \in K$.

*Part 2.* Write $x = \gamma_1 \cdots \gamma_m$ with $\gamma_j = (a_{j,1}\,a_{j,2}\,\dots\,a_{j,k_j})$, every point in exactly one cycle. Let $r$ fix each $a_{j,1}$ and send $a_{j,i}$ to $a_{j,k_j + 2 - i}$ for $2 \le i \le k_j$. Applying $r$ to the entries of $\gamma_j$ gives $(a_{j,1}\,a_{j,k_j}\,a_{j,k_j-1}\,\dots\,a_{j,2})$, which is $\gamma_j^{-1}$: it sends each entry to the one before it in $\gamma_j$. By [[grp.permutations.conjugation-relabels]], $r x r^{-1} = \gamma_1^{-1} \cdots \gamma_m^{-1} = x^{-1}$, the last step because the $\gamma_j$ commute. On the $k_j$ points of $\gamma_j$, with $k_j$ odd, $r$ fixes $a_{j,1}$ and swaps the other $k_j - 1$ points in $(k_j - 1)/2$ pairs. So $r$ is a product of $\sum_j (k_j - 1)/2$ disjoint transpositions, and

$$\operatorname{sgn}(r) = \prod_{j=1}^{m} (-1)^{(k_j - 1)/2} .$$

For odd $k$, $(k-1)/2$ is odd exactly when $k \equiv 3 \pmod 4$. So $r$ is even exactly when the number of $j$ with $k_j \equiv 3 \pmod 4$ is even. No odd permutation commutes with $x$ (the third case of the proof of [[grp.permutations.class-splitting-in-an]]), so by part 3 of [[grp.permutations.conjugators-of-one-parity]] every permutation carrying $x$ to $x^{-1}$ has the sign of $r$. Hence $x$ is conjugate to $x^{-1}$ in $A_n$ exactly when $r$ is even. $\blacksquare$

*Uses.* [[grp.permutations.conjugate-to-coprime-powers]], [[grp.permutations.class-splitting-in-an]], [[grp.permutations.conjugation-relabels]], [[grp.permutations.disjoint-permutations-commute]], [[grp.permutations.sign]], [[grp.permutations.conjugators-of-one-parity]].
*Packaging.* Direct, by cases on the cycle type; the sign is computed cycle by cycle.

## Examples and false neighbours

<!-- unit: kind=example id=grp.permutations.eg-class-splitting-a3-and-subgroup-conjugacy check=attacked,script -->
**Example ($A_3$: conjugate in $S_3$, not in $A_3$).** The two $3$-cycles $(1\,2\,3)$ and $(1\,3\,2)$ form one class of $S_3$, of type $3$. The group $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ is cyclic, hence abelian, so each of its elements is conjugate in $A_3$ only to itself, and the class of $S_3$ splits into the two $A_3$-classes $\lbrace (1\,2\,3) \rbrace$ and $\lbrace (1\,3\,2) \rbrace$. This is the smallest class that splits: the cycle type $3$ has a single part, odd.

The example shows the general relation between conjugacy in a subgroup and in the whole group. Let $H \le G$ and $a, b \in H$. If $b = h a h^{-1}$ with $h \in H$, then $h \in G$, so $a$ and $b$ are conjugate in $G$. The converse fails: here $G = S_3$, $H = A_3$, and $(1\,3\,2) = (2\,3)(1\,2\,3)(2\,3)^{-1}$ with $(2\,3) \notin A_3$, while no element of $A_3$ carries $(1\,2\,3)$ to $(1\,3\,2)$.

<!-- unit: kind=example id=grp.permutations.eg-class-splitting-a4 check=attacked,script -->
**Example (the classes of $A_4$).** $A_4$ has twelve elements of three even types. The identity is a class. The three products of two disjoint transpositions form a class of $S_4$ that does not split: $(1\,2)$ is odd and commutes with $(1\,2)(3\,4)$. The eight $3$-cycles form a class of $S_4$ that splits, since the type $3, 1$ has odd, distinct parts; the two halves are

$$\lbrace (1\,2\,3),\ (1\,4\,2),\ (1\,3\,4),\ (2\,4\,3) \rbrace \quad\text{and}\quad \lbrace (1\,3\,2),\ (1\,2\,4),\ (1\,4\,3),\ (2\,3\,4) \rbrace,$$

the first being the class of $(1\,2\,3)$ found in the pair. So $12 = 1 + 3 + 4 + 4$. The second half consists of the inverses of the first, and conjugation by the odd $(1\,2)$ carries the first half onto the second: for instance $(1\,2)(1\,2\,3)(1\,2)^{-1} = (2\,1\,3) = (1\,3\,2)$. Each half contains exactly one $3$-cycle fixing each of the four points.

<!-- unit: kind=example id=grp.permutations.eg-class-splitting-distinct-odd-types check=attacked,script -->
**Example (the types that split, for $n \le 10$).** The partitions of $n$ into odd, pairwise distinct parts are, for $n = 1, \dots, 10$:

| $n$ | partitions into distinct odd parts |
|---|---|
| $1$ | $1$ (but $A_1 = S_1$, so nothing splits) |
| $2$ | none |
| $3$ | $3$ |
| $4$ | $3+1$ |
| $5$ | $5$ |
| $6$ | $5+1$ |
| $7$ | $7$ |
| $8$ | $7+1$, $5+3$ |
| $9$ | $9$, $5+3+1$ |
| $10$ | $9+1$, $7+3$ |

So for $2 \le n \le 7$ at most one class of $S_n$ splits in $A_n$, and from $n = 8$ there can be several. The type $3, 1$ of $n = 4$ and the type $5, 1$ of $n = 6$ have a fixed point and still split, because the part $1$ occurs only once.

<!-- unit: kind=example id=grp.permutations.eg-class-splitting-which-5-cycles check=attacked,script -->
**Example (which $5$-cycles are in the class of $(1\,2\,3\,4\,5)$ in $A_5$).** Every $5$-cycle in $S_5$ can be written in exactly one way as $(1\,a\,b\,c\,d)$, with $a, b, c, d$ the numbers $2, 3, 4, 5$ in some order. Let $x = (1\,2\,3\,4\,5)$ and let $\sigma$ fix $1$ and send $2, 3, 4, 5$ to $a, b, c, d$. By [[grp.permutations.conjugation-relabels]], $\sigma x \sigma^{-1} = (1\,a\,b\,c\,d)$. The centraliser of $x$ in $S_5$ is $\langle x \rangle$, which lies in $A_5$ and so equals $C_{A_5}(x)$. By part 3 of [[grp.permutations.conjugators-of-one-parity]], $(1\,a\,b\,c\,d)$ is in the $A_5$-class of $x$ exactly when $\sigma$ is even, that is, when $a, b, c, d$ is an even rearrangement of $2, 3, 4, 5$. Twelve of the twenty-four rearrangements are even, which gives the halves $12 + 12$ again. For instance $(1\,2\,3\,5\,4)$ comes from the rearrangement $2, 3, 5, 4$, which is the transposition $(4\,5)$, so it is in the other class; and $x^2 = (1\,3\,5\,2\,4)$ comes from $3, 5, 2, 4$, which is the $4$-cycle $(2\,3\,5\,4)$, so it is in the other class too.

<!-- unit: kind=example id=grp.permutations.eg-class-splitting-classes-that-stay-whole check=attacked,script -->
**Example (classes that stay whole: $3$-cycles for $n \ge 5$, and a product of two $3$-cycles).** For $n \ge 5$ the type of a $3$-cycle is $3, 1, 1, \dots, 1$, with the part $1$ repeated $n - 3 \ge 2$ times. By [[grp.permutations.class-splitting-in-an]] its class does not split: all $3$-cycles are conjugate in $A_n$, as [[grp.permutations.three-cycles-conjugate-in-an]] found by repairing a conjugator with the transposition of two fixed points. For $n = 3, 4$ the part $1$ occurs at most once and the class splits.

The permutation $y = (1\,2\,3)(4\,5\,6)$ in $A_6$ has all its cycles of odd length and no fixed point, but the length $3$ is repeated. The odd permutation $w = (1\,4)(2\,5)(3\,6)$ swaps the two cycles entry by entry: relabelling $y$ by $w$ gives $(4\,5\,6)(1\,2\,3) = y$. So $w$ commutes with $y$, and the $40$ elements of type $3, 3$ form one class of $A_6$.

<!-- unit: kind=false-statement id=grp.permutations.false-same-type-conjugate-in-an check=attacked,script -->
**False: "two elements of $A_n$ with the same cycle type are conjugate in $A_n$."**

*Why it is tempting.* In $S_n$ the cycle type decides conjugacy ([[grp.permutations.conjugacy-is-cycle-type]]), and $A_n$ is a large subgroup, of index $2$.

*Witness.* $(1\,2\,3)$ and $(1\,3\,2)$ in $A_3$, which is abelian. For a non-abelian witness, the same two elements in $A_4$: the three permutations of $S_4$ carrying one to the other are $(1\,2)$, $(1\,3)$ and $(2\,3)$, all odd.

*Where the argument fails.* The proof in $S_n$ builds a conjugator by aligning the cycles. That conjugator, and every other one, lies in one coset of the centraliser, and when the centraliser has no odd element the whole coset may consist of odd permutations.

<!-- unit: kind=false-statement id=grp.permutations.false-every-class-splits check=attacked,script -->
**False: "every class of $S_n$ contained in $A_n$ splits into two classes of $A_n$."**

*Why it is tempting.* $A_n$ has index $2$, so one expects every class to be cut in half, and the first examples ($A_3$, the $3$-cycles in $A_4$) are cut in half.

*Witness.* The three products of two disjoint transpositions form one class of $A_4$: $(1\,3\,2)$ is even and carries $(1\,2)(3\,4)$ to $(3\,1)(2\,4) = (1\,3)(2\,4)$, and $(1\,2\,3)$ carries it to $(2\,3)(1\,4) = (1\,4)(2\,3)$.

*Where the argument fails.* A class is cut in half only when its elements commute with no odd permutation ([[grp.permutations.splitting-by-centraliser]]). Here $(1\,2)$ commutes with $(1\,2)(3\,4)$.

<!-- unit: kind=false-statement id=grp.permutations.false-splits-iff-all-cycles-odd check=attacked,script -->
**False: "the class of $x \in A_n$ splits exactly when every cycle of $x$ has odd length."**

*Why it is tempting.* It is the criterion [[grp.permutations.class-splitting-in-an]] with "pairwise distinct" left out, and it holds for every element of $A_3$ and $A_4$ other than the identity: the $3$-cycles have all cycles odd and their classes split, and the products of two disjoint transpositions have even cycles and their class does not.

*Witness.* The identity of any $A_n$ with $n \ge 2$: all its cycles have length $1$, and its class $\lbrace e \rbrace$ does not split. A witness that is not the identity: $x = (1\,2\,3)$ in $A_5$. Its cycles, with the fixed points, have lengths $3, 1, 1$, all odd. Its class is all $20$ three-cycles and is one class of $A_5$ ([[grp.permutations.classes-of-a5]]). Another witness without fixed points: $(1\,2\,3)(4\,5\,6)$ in $A_6$.

*Where the argument fails.* Two cycles of the same odd length, where two fixed points count as two cycles of length $1$, are swapped by an odd permutation commuting with $x$: for $(1\,2\,3)$ in $A_5$, the transposition $(4\,5)$ of its two fixed points; for $(1\,2\,3)(4\,5\,6)$ in $A_6$, the product $(1\,4)(2\,5)(3\,6)$. The fixed points must be counted as parts.

<!-- unit: kind=false-statement id=grp.permutations.false-5-cycle-conjugate-to-all-powers check=attacked,script -->
**False: "a $5$-cycle is conjugate in $A_5$ to each of its powers other than the identity."**

*Why it is tempting.* In $S_5$ it is true: every power $x^k$ with $k$ coprime to $5$ is again a $5$-cycle ([[grp.permutations.conjugate-to-coprime-powers]]). And in $A_5$ it is true for $x^{-1}$.

*Witness.* $x = (1\,2\,3\,4\,5)$ and $x^2 = (1\,3\,5\,2\,4)$. One permutation carrying $x$ to $x^2$ is $(2\,3\,5\,4)$, which is odd, and since $C_{S_5}(x) = \langle x \rangle$ is even, all of them are odd ([[grp.permutations.classes-of-a5]]).

*Where the argument fails.* The class of $5$-cycles splits, and $x^2$ lands in the other half. Which powers of $x$ share its half is decided by the sign of the conjugator $i \mapsto ki$ on the points numbered modulo $5$ (Exercise 18).

<!-- unit: kind=false-statement id=grp.permutations.false-odd-conjugator-means-not-conjugate-in-an check=attacked,script -->
**False: "if two even permutations are carried to each other by an odd permutation, they are not conjugate in $A_n$."**

*Why it is tempting.* It looks like the definition read backwards: conjugate in $A_n$ means conjugate by an even permutation, so being conjugate by an odd one seems to exclude it.

*Witness.* $(1\,2\,3)$ and $(1\,3\,2)$ in $S_5$: the odd $(2\,3)$ carries one to the other, and so does the even $(2\,3)(4\,5)$, as in the pair.

*Where the argument fails.* The conjugators form a coset of the centraliser, and a coset can contain permutations of both signs; it does exactly when the centraliser has an odd element ([[grp.permutations.conjugators-of-one-parity]], part 3). Finding one odd conjugator says nothing until the centraliser is known to be even.

<!-- unit: kind=false-statement id=grp.permutations.false-split-means-not-conjugate-to-inverse check=attacked,script -->
**False: "if the class of $x$ splits in $A_n$, then $x$ and $x^{-1}$ lie in different halves."**

*Why it is tempting.* In $A_3$ and $A_4$ the two halves of the class of $3$-cycles are exactly the elements and their inverses.

*Witness.* $x = (1\,2\,3\,4\,5)$ in $A_5$. Its class splits, and $x^{-1}$ is in the same half: $(2\,5)(3\,4)$ is even and carries $x$ to $x^{-1}$ ([[grp.permutations.classes-of-a5]]).

*Where the argument fails.* The permutation reversing the cycles has sign $(-1)^{(k-1)/2}$ on a cycle of length $k$, which is $-1$ for $k = 3$ and $+1$ for $k = 5$ ([[grp.permutations.conjugate-to-inverse-in-an]]). What separates $x$ from $x^{-1}$ is the number of parts congruent to $3$ modulo $4$, not the splitting alone.

## Exercises

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** List the cycle types of $S_8$ whose classes split in $A_8$, and the same for $S_9$ and $A_9$. For each, give the size of the class in $S_n$ and of each of the two classes of $A_n$ it splits into.

<details>
<summary>Solution</summary>

**Answer.** In $A_8$: type $7, 1$ (class of $5760$ in $S_8$, halves of $2880$) and type $5, 3$ (class of $2688$, halves of $1344$). In $A_9$: type $9$ (class of $40320$, halves of $20160$) and type $5, 3, 1$ (class of $24192$, halves of $12096$).

By [[grp.permutations.class-splitting-in-an]] a class splits exactly when its type has odd, pairwise distinct parts. A sum of $j$ odd numbers has the parity of $j$, and $j$ distinct odd numbers add up to at least $1 + 3 + \dots + (2j - 1) = j^2$. For $n = 8$ the number of parts is even and $j^2 \le 8$, so $j = 2$: the pairs are $7 + 1$ and $5 + 3$. For $n = 9$ it is odd and $j^2 \le 9$, so $j = 1$, giving $9$, or $j = 3$, where $1 + 3 + 5 = 9$ is the only choice.

With distinct parts every $m_i$, the number of parts equal to $i$, is $0$ or $1$, so the class in $S_n$ has $n!/(k_1 \cdots k_m)$ elements ([[grp.permutations.count-by-cycle-type]]): $40320/7 = 5760$, $40320/15 = 2688$, $362880/9 = 40320$ and $362880/15 = 24192$. Each splits into two halves.

**Techniques.** None from the registry. The criterion is applied to each type and the count of a type is read from its formula.

**Where else.** The same list for $n \le 10$ is [[grp.permutations.eg-class-splitting-distinct-odd-types]]; the count of all classes is [[grp.permutations.number-of-classes-of-an]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $y = (1\,2\,3\,5\,4)$ and $x = (1\,2\,3\,4\,5)$ in $S_5$. Find all $\sigma \in S_5$ with $\sigma y \sigma^{-1} = x$. Are $y$ and $x$ conjugate in $S_5$? In $A_5$?

<details>
<summary>Solution</summary>

**Answer.** There are five such $\sigma$: $(4\,5)$, $(1\,2\,3\,4)$, $(1\,3\,5)(2\,4)$, $(1\,4\,3)(2\,5)$ and $(1\,5\,3\,2)$. All five are odd. So $y$ and $x$ are conjugate in $S_5$ but not in $A_5$, although both are even.

*One conjugator.* Write $x$ under $y$, entry under entry: $1 \mapsto 1$, $2 \mapsto 2$, $3 \mapsto 3$, $5 \mapsto 4$, $4 \mapsto 5$. This is $\sigma_0 = (4\,5)$, and by [[grp.permutations.conjugation-relabels]] $\sigma_0 y \sigma_0^{-1} = (1\,2\,3\,4\,5) = x$.

*All conjugators.* By part 3 of [[grp.permutations.conjugacy-is-cycle-type]] they form the coset $\sigma_0 C_{S_5}(y)$, and $C_{S_5}(y) = \langle y \rangle$ because $y$ is a $5$-cycle ([[grp.permutations.centraliser-of-n-cycle]]). Computing $(4\,5) y^j$ for $j = 0, \dots, 4$, right to left, gives the five permutations listed: for instance $(4\,5)y$ sends $1 \mapsto 2$, $2 \mapsto 3$, $3 \mapsto 5 \mapsto 4$, $4 \mapsto 1$ and $5 \mapsto 4 \mapsto 5$, which is $(1\,2\,3\,4)$.

*Why that settles $A_5$.* $y$ and $x$ are conjugate in $A_5$ exactly when some even permutation carries $y$ to $x$, and the five listed are all the permutations that do. They are a transposition, two $4$-cycles and two products of a $3$-cycle with a disjoint transposition, all odd by [[grp.permutations.sign-of-a-cycle]]. Without listing them: every element of $\langle y \rangle$ is even, so every element of $(4\,5)\langle y \rangle$ has the sign of $(4\,5)$.

**Techniques.** [[tech.conjugate-by-relabelling]], [[tech.fibres-are-cosets]].

**Where else.** The same coset argument shows that a $5$-cycle is not conjugate to its square in $A_5$ ([[grp.permutations.classes-of-a5]]); the description of the whole class by even rearrangements is [[grp.permutations.eg-class-splitting-which-5-cycles]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** True or false? Give a reason or a witness for each.

(a) $(1\,2\,3)$ and $(1\,3\,2)$ are conjugate in $A_5$.
(b) Any two $5$-cycles in $S_6$ are conjugate in $A_6$.
(c) The class of $(1\,2\,3)(4\,5\,6)$ in $S_7$ splits in $A_7$.
(d) The class of $(1\,2\,3\,4\,5)(6\,7\,8)$ in $S_9$ splits in $A_9$.
(e) For every odd $n \ge 3$, the $n$-cycles of $S_n$ form exactly two classes of $A_n$.
(f) The class of $(1\,2\,3\,4)(5\,6)$ in $S_8$ splits in $A_8$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) True. (e) True. (f) False.

(a) $(2\,3)(4\,5)$ is even and carries $(1\,2\,3)$ to $(1\,3\,2)$: relabelling by it changes $2$ to $3$ and $3$ to $2$, and $(2\,3)(4\,5)$ fixes $1$. The type $3, 1, 1$ repeats the part $1$, so the class does not split.

(b) A $5$-cycle in $S_6$ has type $5, 1$, with odd distinct parts, so its class splits ([[grp.permutations.class-splitting-in-an]]). A witness: $(1\,2\,3\,4\,5)$ and $(2\,1\,3\,4\,5)$. The transposition $(1\,2)$ carries the first to the second by relabelling, and the centraliser of $(1\,2\,3\,4\,5)$ in $S_6$ has order $5 \cdot 1 = 5$, so it is $\langle (1\,2\,3\,4\,5) \rangle$, all even; so every conjugator is odd.

(c) The type is $3, 3, 1$, with the part $3$ repeated. The odd permutation $(1\,4)(2\,5)(3\,6)$ swaps the two $3$-cycles and commutes with the element.

(d) The type is $5, 3, 1$, with odd distinct parts.

(e) The type $n$ has a single part, odd, so the class splits into two halves; there are no other $n$-cycles.

(f) The type is $4, 2, 1, 1$; it is even (two even parts), so the class lies in $A_8$, but it has even parts, and the $4$-cycle $(1\,2\,3\,4)$ is odd and commutes with the element.

**Techniques.** None from the registry. Each part applies [[grp.permutations.class-splitting-in-an]] to a cycle type, fixed points included.

**Where else.** The trap of (a) and (c) is [[grp.permutations.false-splits-iff-all-cycles-odd]]; (b) is the reason the $5$-cycles of $A_6$ form two classes in [[grp.permutations.classes-of-small-an]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.04 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 4.** For each of $e$, $(1\,2)(3\,4)$, $(1\,2\,3)$ and $(1\,2\,3\,4\,5)$, find the order of its centraliser in $S_5$, say whether that centraliser contains an odd permutation, find the order of its centraliser in $A_5$, and check that the order of the centraliser in $A_5$ times the size of the class in $A_5$ is $60$. List the centraliser of $(1\,2)(3\,4)$ in $A_5$.

<details>
<summary>Solution</summary>

**Answer.**

| element | centraliser in $S_5$ | odd element | centraliser in $A_5$ | class in $A_5$ |
|---|---|---|---|---|
| $e$ | $120$ | $(1\,2)$ | $60$ | $1$ |
| $(1\,2)(3\,4)$ | $8$ | $(1\,2)$ | $4$ | $15$ |
| $(1\,2\,3)$ | $6$ | $(4\,5)$ | $3$ | $20$ |
| $(1\,2\,3\,4\,5)$ | $5$ | none | $5$ | $12$ |

The products $60 \cdot 1$, $4 \cdot 15$, $3 \cdot 20$, $5 \cdot 12$ are all $60$. The centraliser of $(1\,2)(3\,4)$ in $A_5$ is $\lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$.

The orders in $S_5$ come from $\prod_i i^{m_i} m_i!$, where $m_i$ is the number of cycles of length $i$, fixed points included ([[grp.permutations.centraliser-of-permutation]]): $1^5 \cdot 5! = 120$; type $2, 2, 1$: $2^2 \cdot 2! \cdot 1 = 8$; type $3, 1, 1$: $3 \cdot 1^2 \cdot 2! = 6$; type $5$: $5$. The odd elements listed commute with the element: $(1\,2)$ is a cycle of $(1\,2)(3\,4)$, and $(4\,5)$ is disjoint from $(1\,2\,3)$. The centraliser of the $5$-cycle is $\langle (1\,2\,3\,4\,5) \rangle$, all even. The centraliser in $A_5$ is the even part, of half the order when there is an odd element and of the full order otherwise ([[grp.permutations.subgroup-half-even]]). The class sizes in $A_5$ are those of [[grp.permutations.classes-of-a5]].

For $(1\,2)(3\,4)$: an element commuting with it permutes its fixed point set $\lbrace 5 \rbrace$, so fixes $5$, and permutes the two transpositions; the eight such permutations of $1, 2, 3, 4$ are $e$, $(1\,2)$, $(3\,4)$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$, $(1\,3\,2\,4)$ and $(1\,4\,2\,3)$, and the even ones are the four listed.

**Techniques.** [[tech.act-by-conjugation-on-elements]].

**Where else.** The same table for $S_5$ is in [[grp.zoo.s5-classes]]; the products being $60$ is the orbit–stabiliser theorem for conjugation, [[grp.cosets.class-size-is-index]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** Find the number of conjugacy classes of $A_n$ for $n = 2, 3, \dots, 8$. For which of these $n$ does $A_n$ have more classes than $S_{n-1}$?

<details>
<summary>Solution</summary>

**Answer.** $1, 3, 4, 5, 7, 9, 14$ for $n = 2, \dots, 8$. Write $p(m)$ for the number of partitions of $m$, which is the number of classes of $S_m$. $S_{n-1}$ has $p(n-1) = 1, 2, 3, 5, 7, 11, 15$ classes for $n = 2, \dots, 8$, so $A_n$ has more classes than $S_{n-1}$ exactly for $n = 3$ and $n = 4$.

By [[grp.permutations.number-of-classes-of-an]] the number is $e(n) + d(n)$. For $n = 8$: the $22$ partitions of $8$ include $12$ with an even number of even parts: $1^8$; $2,2,1^4$; $2^4$; $3,1^5$; $3,2,2,1$; $3,3,1,1$; $4,2,1,1$; $4,4$; $5,1,1,1$; $5,3$; $6,2$; $7,1$. Of these, $7, 1$ and $5, 3$ have odd distinct parts. So $A_8$ has $12 + 2 = 14$ classes. For $n \le 7$ the classes are found type by type in [[grp.permutations.classes-of-small-an]] ($n = 3, 4, 6, 7$, with $3, 4, 7, 9$ classes) and [[grp.permutations.classes-of-a5]] ($n = 5$, with $5$), and $A_2$ is the trivial group, with one class. That $S_m$ has $p(m)$ classes is [[grp.permutations.number-of-classes-of-sn]].

**Techniques.** None from the registry. The count is the formula of the theorem, with the partitions of $8$ listed by hand.

**Where else.** The class equation of $A_5$, $60 = 1 + 15 + 20 + 12 + 12$, shows the five classes; the class equation is [[grp.actions.class-equation]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** For each pair, decide whether the two permutations are conjugate in the alternating group named. If they are, give an even permutation carrying the first to the second.

(a) $(1\,2\,3\,4\,5)$ and $(1\,2\,3\,5\,4)$ in $A_6$.
(b) $(1\,2\,3\,4\,5)$ and $(1\,2\,3\,5\,4)$ in $A_7$.
(c) $(1\,2\,3)(4\,5\,6)$ and $(1\,3\,2)(4\,5\,6)$ in $A_6$.
(d) $(1\,2\,3)(4\,5\,6\,7\,8)$ and its inverse in $A_8$.

<details>
<summary>Solution</summary>

**Answer.** (a) Not conjugate. (b) Conjugate, by $(4\,5)(6\,7)$. (c) Conjugate, by $(1\,4)(2\,5\,3\,6)$. (d) Not conjugate.

(a) Writing the second under the first gives the conjugator $(4\,5)$, which is odd. The centraliser of $x = (1\,2\,3\,4\,5)$ in $S_6$ has order $5 \cdot 1 = 5$ ([[grp.permutations.centraliser-of-permutation]]), so it is $\langle x \rangle$, all even. By part 3 of [[grp.permutations.conjugators-of-one-parity]] every conjugator is odd. The type $5, 1$ has distinct odd parts: the spare point $6$ does not help.

(b) In $S_7$ the points $6$ and $7$ are both fixed by $x$, so $(6\,7)$ commutes with $x$. Then $(4\,5)(6\,7)$ is even and carries $x$ to $(4\,5) x (4\,5)^{-1} = (1\,2\,3\,5\,4)$.

(c) Align the cycles crosswise: write $(4\,5\,6)$ under $(1\,2\,3)$ and $(1\,3\,2)$ under $(4\,5\,6)$, which is allowed because the second permutation equals $(4\,5\,6)(1\,3\,2)$. This gives $\sigma: 1 \mapsto 4,\ 2 \mapsto 5,\ 3 \mapsto 6,\ 4 \mapsto 1,\ 5 \mapsto 3,\ 6 \mapsto 2$, that is $\sigma = (1\,4)(2\,5\,3\,6)$, a transposition times a disjoint $4$-cycle, which is even. By [[grp.permutations.conjugation-relabels]], $\sigma (1\,2\,3)(4\,5\,6) \sigma^{-1} = (4\,5\,6)(1\,3\,2)$. The straight alignment gives $(2\,3)$, which is odd; changing the alignment changed the parity.

(d) The type $5, 3$ has distinct odd parts, so by [[grp.permutations.centraliser-distinct-cycle-lengths]] the centraliser in $S_8$ is the set of products $(1\,2\,3)^a (4\,5\,6\,7\,8)^b$, of order $15$, all even. One conjugator to the inverse reverses each cycle: it fixes $1$ and $4$ and swaps $2 \leftrightarrow 3$, $5 \leftrightarrow 8$, $6 \leftrightarrow 7$, giving $(2\,3)(5\,8)(6\,7)$, which is odd. So every conjugator is odd.

**Techniques.** [[tech.conjugate-by-relabelling]], [[tech.fibres-are-cosets]], [[tech.work-cycle-by-cycle]].

**Where else.** The crosswise alignment of (c) is the swap of equal cycles in [[grp.permutations.class-splitting-in-an.proof-exhibit-an-odd-centralising-element-or-count]]; part (d) is an instance of [[grp.permutations.conjugate-to-inverse-in-an]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.07 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 7.** Work in $S_4$.

(a) Find $x \ne y$ such that $y$ is conjugate to $x$ both by an even and by an odd permutation, and give one of each.
(b) Find $x \ne y$, conjugate in $S_4$, such that every permutation carrying $x$ to $y$ is odd.
(c) Find $x \ne y$, conjugate in $S_4$, such that every permutation carrying $x$ to $y$ is even.
(d) For which $x \in S_4$ is every conjugate of $x$ reached from $x$ both by an even and by an odd permutation?

<details>
<summary>Solution</summary>

**Answer.** (a) $x = (1\,2)$, $y = (3\,4)$: the even $(1\,3)(2\,4)$ and the odd $(1\,4\,2\,3)$. (b) $x = (1\,2\,3)$, $y = (1\,3\,2)$. (c) $x = (1\,2\,3)$, $y = (1\,3\,4)$. (d) Every $x$ that is not a $3$-cycle.

By part 3 of [[grp.permutations.conjugacy-is-cycle-type]] the permutations carrying $x$ to $y$ form a coset $\sigma C$ with $C = C_{S_4}(x)$.

(a) Relabelling $(1\,2)$ by $\sigma = (1\,3)(2\,4)$ gives $(3\,4)$, and $\sigma$ is even. The transposition $(1\,2)$ commutes with $x$ and is odd, so $\sigma(1\,2)$ also carries $x$ to $y$; computing right to left, $\sigma(1\,2)$ sends $1 \mapsto 2 \mapsto 4$, $4 \mapsto 2$, $2 \mapsto 1 \mapsto 3$, $3 \mapsto 1$, which is the $4$-cycle $(1\,4\,2\,3)$, odd.

(b) The conjugators are $(1\,2)$, $(1\,3)$, $(2\,3)$, as in the pair.

(c) Writing $(1\,3\,4)$ under $(1\,2\,3)$ gives $1 \mapsto 1$, $2 \mapsto 3$, $3 \mapsto 4$, and then $4 \mapsto 2$: the $3$-cycle $(2\,3\,4)$, even. The centraliser of $(1\,2\,3)$ is $\langle (1\,2\,3) \rangle$, all even, so all three conjugators are even.

(d) By part 3 of [[grp.permutations.conjugators-of-one-parity]] this happens exactly when $C_{S_4}(x)$ contains an odd permutation. For the identity, $C = S_4$. For a transposition and for a product of two disjoint transpositions, one of its transpositions is in $C$. For a $4$-cycle $x$, $x$ itself is odd and lies in $C$. For a $3$-cycle, $C = \langle x \rangle$ by [[grp.permutations.centraliser-of-n-cycle]] (part 2, an $(n-1)$-cycle), which is even. So every type but the $3$-cycles.

**Techniques.** [[tech.fibres-are-cosets]], [[tech.conjugate-by-relabelling]].

**Where else.** The same dichotomy for a subgroup of index $2$ in any group is Exercise 14; for $A_n$ it is [[grp.permutations.splitting-by-centraliser]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.08 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 8.** Find the smallest $n \ge 5$ for which $A_n$ has an element that is not conjugate in $A_n$ to its inverse, and give such an element.

<details>
<summary>Solution</summary>

**Answer.** $n = 7$, with $x = (1\,2\,3\,4\,5\,6\,7)$.

By [[grp.permutations.conjugate-to-inverse-in-an]], an element of $A_n$ fails to be conjugate to its inverse exactly when its cycle type has odd, pairwise distinct parts and an odd number of them are $\equiv 3 \pmod 4$.

*$n = 5$.* The only type with distinct odd parts is $5$, and $5 \equiv 1$: none.
*$n = 6$.* The only one is $5, 1$, and $5 \equiv 1$ and $1 \equiv 1 \pmod 4$: none.
*$n = 7$.* The only one is $7$, and $7 \equiv 3$: one part. So every $7$-cycle works.

Directly for $x = (1\,2\,3\,4\,5\,6\,7)$: the permutation reversing the cycle fixes $1$ and swaps $2 \leftrightarrow 7$, $3 \leftrightarrow 6$, $4 \leftrightarrow 5$, so it is $(2\,7)(3\,6)(4\,5)$, odd, and it carries $x$ to $(1\,7\,6\,5\,4\,3\,2) = x^{-1}$. The centraliser of $x$ in $S_7$ is $\langle x \rangle$, all even, so every permutation carrying $x$ to $x^{-1}$ is odd.

**Techniques.** None from the registry. The criterion of the theorem on inverses is applied to the few types with distinct odd parts, and one conjugator is written down.

**Where else.** An element conjugate to its inverse is one on which every character of the group takes a real value; that belongs to representation theory and is not in this library. For $A_4$ the answer is already yes, with the $3$-cycles ([[grp.permutations.eg-class-splitting-a4]]).

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** The following argument claims that the twenty $3$-cycles of $A_5$ form two classes of $A_5$, of ten each. Exactly one step is wrong. Which, and why? Is the claim true?

1. Let $x = (1\,2\,3) \in A_5$. Written with its fixed points, $x$ has cycles of lengths $3$, $1$ and $1$, all odd.
2. Since every cycle of $x$ has odd length, the permutations commuting with $x$ are exactly the products of powers of the cycles of $x$.
3. A power of a cycle of odd length is even, so every permutation commuting with $x$ is even.
4. So no odd permutation commutes with $x$, and the class of $x$ in $S_5$ is the union of two classes of $A_5$ of equal size.
5. The class of $x$ in $S_5$ is the set of twenty $3$-cycles, so they form two classes of $A_5$ of ten each.

<details>
<summary>Solution</summary>

**Answer.** Step 2 is wrong. The description of the centraliser as the products of powers of the cycles needs the cycle lengths, fixed points included, to be pairwise distinct ([[grp.permutations.centraliser-distinct-cycle-lengths]]); oddness is not enough. Here the length $1$ occurs twice, and the transposition $(4\,5)$ commutes with $x$ without being a product of powers of $(1\,2\,3)$, $(4)$ and $(5)$. The claim is false: the $3$-cycles form one class of $A_5$, of twenty ([[grp.permutations.classes-of-a5]]).

Step 1 is true. Steps 3, 4 and 5 are valid inferences from what comes before them: step 3 from step 2 and [[grp.permutations.sign-of-a-cycle]], step 4 from step 3 by [[grp.permutations.splitting-by-centraliser]], step 5 from step 4 and the count of $3$-cycles. So step 2 is the only invalid step: the only one that does not follow from what comes before it. The conclusions of steps 3, 4 and 5 are false as well, but each follows validly from step 2. Once step 2 is corrected, the centraliser of $x$ in $S_5$ has order $3 \cdot 1^2 \cdot 2! = 6$ and contains $(4\,5)$, so the conclusion of step 3 is false, and so is the claim.

**Techniques.** None from the registry. The flaw is found by checking the hypothesis of the centraliser formula against the cycle type with its fixed points.

**Where else.** The same trap is [[grp.permutations.false-splits-iff-all-cycles-odd]]; in $S_4$ the conclusion of step 2 is correct, but for a different reason: the lengths $3$ and $1$ of $(1\,2\,3)$ are distinct, not merely odd. With that reason in step 2, the argument gives [[grp.permutations.eg-class-splitting-a4]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.10 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 10.** The lines below, in the right order, prove that if the cycle type of $x \in A_n$ ($n \ge 2$) has odd, pairwise distinct parts, then the class of $x$ in $S_n$ splits in $A_n$. Two lines do not belong. Give the order of the others.

- A. Hence $C_{S_n}(x) \le A_n$: no odd permutation commutes with $x$.
- B. Write $x = \gamma_1 \gamma_2 \cdots \gamma_m$ as a product of disjoint cycles covering every point, fixed points as cycles of length $1$, with lengths $k_1, \dots, k_m$ odd and pairwise distinct.
- C. Since $x$ has odd order, $x$ is conjugate to $x^{-1}$ in $A_n$.
- D. Each factor $\gamma_j^{e_j}$ of such a product is a power of a cycle of odd length, hence even, so every element of $C_{S_n}(x)$ is a product of even permutations.
- E. By the splitting criterion, the class of $x$ in $S_n$ is the union of two classes of $A_n$ of equal size.
- F. Since no two of these cycles have the same length, a permutation commuting with $x$ can only rotate each cycle within itself, so $C_{S_n}(x)$ is the set of products $\gamma_1^{e_1} \cdots \gamma_m^{e_m}$.
- G. The transposition of two fixed points of $x$ is odd and commutes with $x$.

<details>
<summary>Solution</summary>

**Answer.** B, F, D, A, E. Lines C and G do not belong.

B sets up the cycles. F describes the centraliser, which needs the distinct lengths of B ([[grp.permutations.centraliser-distinct-cycle-lengths]]). D needs the products of F and the odd lengths of B. A is the consequence of D. E applies [[grp.permutations.splitting-by-centraliser]] to A. Each line uses the one before it, so the order is forced.

C is false in general: a $3$-cycle in $A_4$ has odd order and is not conjugate to its inverse in $A_4$ ([[grp.permutations.conjugate-to-inverse-in-an]]); and it is not used. G is impossible here: with distinct parts the part $1$ occurs at most once, so $x$ has at most one fixed point.

**Techniques.** None from the registry. The order is found by asking which line each line needs.

**Where else.** The full criterion, with the converse, is [[grp.permutations.class-splitting-in-an.proof-exhibit-an-odd-centralising-element-or-count]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.11 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 11.** Let $n \ge 2$, $x \in A_n$, and $t$ an odd permutation. Write $[y]$ for the class of $y$ in $A_n$. The following proof that $y \mapsto t y t^{-1}$ carries $[x]$ into $[t x t^{-1}]$ has one step missing. Supply it, with its reason.

1. Let $y \in [x]$, so $y = g x g^{-1}$ for some $g \in A_n$.
2. Then $t y t^{-1} = t g x g^{-1} t^{-1} = (t g t^{-1})(t x t^{-1})(t g t^{-1})^{-1}$, inserting $t^{-1} t = e$ twice.
3. ?
4. So $t y t^{-1}$ is conjugate to $t x t^{-1}$ by an element of $A_n$, that is, $t y t^{-1} \in [t x t^{-1}]$.

<details>
<summary>Solution</summary>

**Answer.** Step 3: *$t g t^{-1}$ lies in $A_n$*, because $\operatorname{sgn}(t g t^{-1}) = \operatorname{sgn}(t)\operatorname{sgn}(g)\operatorname{sgn}(t)^{-1} = \operatorname{sgn}(g) = 1$; equivalently, because $A_n$ is normal in $S_n$ ([[grp.permutations.alternating-group]]).

Without step 3, step 2 shows only that $t y t^{-1}$ is conjugate to $t x t^{-1}$ in $S_n$, which was known already; the point is that the new conjugator is again even. The same argument with $t^{-1}$ in place of $t$ carries $[t x t^{-1}]$ into $[x]$, so conjugation by $t$ is a bijection between the two classes, and they have the same size.

**Techniques.** None from the registry. The step is the normality of $A_n$, read through the sign.

**Where else.** The same step, with $A_n$ replaced by a normal subgroup $H$ of a group $G$, makes $G$ act on the set of $H$-classes in Exercise 17; it is part 2 of [[grp.permutations.splitting-by-centraliser]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.12 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 12.** (a) How many elements of order $3$ does $A_6$ have, and into how many classes of $A_6$ do they fall? (b) Find the centraliser in $A_6$ of $(1\,2\,3)$ and of $(1\,2\,3)(4\,5\,6)$.

<details>
<summary>Solution</summary>

**Answer.** (a) $80$ elements, in two classes of $40$: the $3$-cycles and the products of two disjoint $3$-cycles. (b) Both centralisers are the same group of order $9$, $\langle (1\,2\,3) \rangle \times \langle (4\,5\,6) \rangle = \lbrace (1\,2\,3)^a (4\,5\,6)^b : 0 \le a, b \le 2 \rbrace$.

(a) An element of $S_6$ has order $3$ when the least common multiple of its cycle lengths is $3$, that is, when its type is $3, 1, 1, 1$ or $3, 3$. Both types are even, with $720/(3 \cdot 3!) = 40$ and $720/(3^2 \cdot 2!) = 40$ elements. Neither splits: $3, 1, 1, 1$ repeats the part $1$ and $3, 3$ repeats the part $3$ ([[grp.permutations.class-splitting-in-an]]).

(b) In $S_6$, $C((1\,2\,3))$ has order $3 \cdot 3! = 18$: it consists of the products of a power of $(1\,2\,3)$ with a permutation of $4, 5, 6$. Its even elements are those in which the permutation of $4, 5, 6$ is even, that is, a power of $(4\,5\,6)$: $9$ elements. In $S_6$, $C((1\,2\,3)(4\,5\,6))$ has order $3^2 \cdot 2! = 18$: it is generated by the two $3$-cycles and the swap $(1\,4)(2\,5)(3\,6)$, which is odd; its even part is the group generated by the two $3$-cycles, the same $9$ elements. In both cases the centraliser in $A_6$ has half the order of the centraliser in $S_6$, as [[grp.permutations.splitting-by-centraliser]] requires for a class that does not split, and $360/9 = 40$.

So two elements with the same centraliser in $A_6$ need not be conjugate in $A_6$; these two are not even conjugate in $S_6$. An automorphism of $S_6$ that is not conjugation by any element exchanges the two types ([[grp.permutations.outer-automorphism-of-s6]]).

**Techniques.** None from the registry. The centralisers are read from the formula and the criterion; the even part is picked out by the sign.

**Where else.** The count of elements of each order in a symmetric group is [[grp.permutations.eg-order-census-s4-s5]] for $S_4$ and $S_5$.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.13 form=true-false marking=rule level=2 check=attacked -->
**Exercise 13.** Let $n \ge 2$ and $x \in A_n$. True or false? Give a proof or a witness for each.

(a) If the class of $x$ in $S_n$ splits in $A_n$, then $x$ is not conjugate to $x^{-1}$ in $A_n$.
(b) If $x$ is not conjugate to $x^{-1}$ in $A_n$, then the class of $x$ in $S_n$ splits in $A_n$.
(c) If $C_{A_n}(x) = C_{S_n}(x)$, then the class of $x$ in $S_n$ splits in $A_n$.
(d) If the class of $x$ in $S_n$ splits in $A_n$, so does the class of $x^2$.
(e) If the class of $x$ in $S_n$ splits in $A_n$, so does the class of $x^3$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True. (d) True. (e) False.

(a) $x = (1\,2\,3\,4\,5)$ in $A_5$: its class splits, and $(2\,5)(3\,4)$ is even and carries $x$ to $x^{-1}$ ([[grp.permutations.classes-of-a5]]).

(b) If the class $K$ of $x$ in $S_n$ does not split, it is the class of $x$ in $A_n$, and it contains $x^{-1}$, which has the same cycle type ([[grp.permutations.conjugate-to-coprime-powers]]). This is the contrapositive.

(c) $C_{A_n}(x) = C_{S_n}(x) \cap A_n$, so the hypothesis says $C_{S_n}(x) \le A_n$: no odd permutation commutes with $x$. By [[grp.permutations.splitting-by-centraliser]] the class splits; here $n \ge 2$ is used.

(d) The type of $x$ has odd, distinct parts. Squaring a cycle of odd length $k$ gives a single $k$-cycle, since $\gcd(2, k) = 1$ ([[grp.permutations.power-of-a-cycle]]), and squaring a fixed point gives a fixed point. So $x^2$ has the same type as $x$ and its class splits.

(e) $x = (1\,2\,3)$ in $A_4$: its class splits, but $x^3 = e$, whose class $\lbrace e \rbrace$ does not split (type $1^4$, part $1$ repeated). Cubing breaks a cycle whose length is divisible by $3$ into three cycles of equal length.

**Techniques.** None from the registry. Each part is settled by the criterion or by a witness from the lessons' tables.

**Where else.** (a) is [[grp.permutations.false-split-means-not-conjugate-to-inverse]]; (d) is the case $k = 2$ of the rule that $x^k$ has the type of $x$ when $k$ is coprime to the order, [[grp.permutations.conjugate-to-coprime-powers]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $G$ be a group, $H$ a subgroup of index $2$, and $x \in H$. Prove:

(a) the conjugacy class of $x$ in $G$ is contained in $H$;
(b) it is a single class of $H$ if some element of $G$ outside $H$ commutes with $x$;
(c) otherwise it is the union of exactly two classes of $H$, and conjugation by any element of $G$ outside $H$ carries each of them onto the other, so that they have the same size.

<details>
<summary>Solution</summary>

A subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]), and the quotient $G/H$ has two elements, $H$ and the other coset $G \setminus H$. Call the elements of $H$ *inside* and the others *outside*. The product of two inside elements is inside; of an inside and an outside element, in either order, outside; of two outside elements, inside, because $(aH)(bH) = abH$ and in a group of order $2$ the product of the non-identity element with itself is the identity.

(a) For $g \in G$, $g x g^{-1} \in g H g^{-1} = H$, by normality.

(b) Let $t$ be outside with $t x = x t$, and let $y = \sigma x \sigma^{-1}$ with $\sigma \in G$. If $\sigma$ is inside, $y$ is in the $H$-class of $x$. If $\sigma$ is outside, $\sigma t$ is inside, and $(\sigma t) x (\sigma t)^{-1} = \sigma t x t^{-1} \sigma^{-1} = \sigma x \sigma^{-1} = y$. So every $y$ in the $G$-class is in the $H$-class of $x$.

(c) Suppose no outside element commutes with $x$. Fix an outside $t$ and put $x' = t x t^{-1}$. If $y = \sigma x \sigma^{-1}$ with $\sigma$ outside, then $\sigma t^{-1}$ is inside and carries $x'$ to $y$; so the $G$-class is the union of the $H$-classes of $x$ and of $x'$. They are different: if $x' = g x g^{-1}$ with $g$ inside, then $g^{-1} t$ is outside and commutes with $x$. Conjugation by $t$ carries the $H$-class of $x$ into that of $x'$: if $y = g x g^{-1}$ with $g$ inside, then $t y t^{-1} = (t g t^{-1}) x' (t g t^{-1})^{-1}$ and $t g t^{-1}$ is inside, by normality. In the same way conjugation by $t^{-1}$, also outside, carries the $H$-class of $x'$ into that of $t^{-1} x' t = x$. The two maps are inverse to each other, so conjugation by $t$ is a bijection from the $H$-class of $x$ onto that of $x'$; this needs no finiteness. Conjugation by $t$ is also a bijection of the $G$-class of $x$ onto itself, with inverse conjugation by $t^{-1}$, and that class is the disjoint union of the two $H$-classes; since it carries the $H$-class of $x$ onto that of $x'$, it carries the rest, the $H$-class of $x'$, onto the rest, the $H$-class of $x$. And $t$ was any outside element. $\blacksquare$

*Packaging.* Direct, by cases on whether a conjugator is inside or outside $H$.

**Techniques.** None from the registry. A conjugator lying outside $H$ is corrected by an element outside $H$ that commutes with $x$; that move is described in the section below.

**Where else.** The case $G = S_n$, $H = A_n$ is [[grp.permutations.splitting-by-centraliser]]; for a normal subgroup of larger index see Exercise 17. Exercise 15 applies the statement to two other groups.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.15 form=compute marking=rule level=2 check=attacked -->
**Exercise 15.** (a) Let $n \ge 3$ and let $D_n = \langle r, s \rangle$ be the dihedral group of order $2n$, with $r$ a rotation of order $n$ and $s$ a reflection, and let $R = \langle r \rangle$. For which $k$ does the class of $r^k$ in $D_n$ split into more than one class of $R$, and into which?
(b) In the quaternion group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$, let $H = \langle i \rangle$. Which classes of $Q_8$ lie in $H$, and which of them split into more than one class of $H$?

<details>
<summary>Solution</summary>

**Answer.** (a) The class of $r^k$ in $D_n$ is $\lbrace r^k, r^{-k} \rbrace$. It splits, into $\lbrace r^k \rbrace$ and $\lbrace r^{-k} \rbrace$, exactly when $r^{2k} \ne e$, that is, when $n$ does not divide $2k$. (b) The classes $\lbrace 1 \rbrace$, $\lbrace -1 \rbrace$ and $\lbrace i, -i \rbrace$ lie in $H$; only $\lbrace i, -i \rbrace$ splits, into $\lbrace i \rbrace$ and $\lbrace -i \rbrace$.

(a) Every reflection has the form $r^j s$, and $s r s^{-1} = r^{-1}$ ([[grp.zoo.dn]]). So $(r^j s) r^k (r^j s)^{-1} = r^j (s r^k s^{-1}) r^{-j} = r^j r^{-k} r^{-j} = r^{-k}$, while every rotation commutes with $r^k$. So the class of $r^k$ is $\lbrace r^k, r^{-k} \rbrace$, inside $R$, and a reflection commutes with $r^k$ exactly when $r^{-k} = r^k$. $R$ has index $2$. If $r^{2k} \ne e$, no element outside $R$ commutes with $r^k$, so the class splits into two classes of $R$; $R$ is abelian, so these are $\lbrace r^k \rbrace$ and $\lbrace r^{-k} \rbrace$. If $r^{2k} = e$ the class is the single element $r^k$, and nothing splits. For instance in $D_4$ the class $\lbrace r, r^3 \rbrace$ splits and $\lbrace r^2 \rbrace$ does not.

(b) The classes of $Q_8$ are $\lbrace 1 \rbrace$, $\lbrace -1 \rbrace$, $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$, $\lbrace \pm k \rbrace$ ([[grp.zoo.q8]]): for instance $j i j^{-1} = j i (-j) = -i$. The subgroup $H = \lbrace 1, i, -1, -i \rbrace$ has index $2$ and contains the first three. The elements commuting with $i$ are $\pm 1$ and $\pm i$, all in $H$, so $\lbrace \pm i \rbrace$ splits into two classes of the abelian group $H$. The central elements $\pm 1$ have one-element classes.

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]].

**Where else.** [[grp.permutations.splitting-by-centraliser]] is the same computation for $A_n$ in $S_n$; the classes of $D_n$ and of $Q_8$ are in the zoo, [[grp.zoo.dn]] and [[grp.zoo.q8]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.16 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 16.** (a) Prove that the only normal subgroups of $A_5$ are $\lbrace e \rbrace$ and $A_5$. (b) Find a normal subgroup of $A_4$ other than $\lbrace e \rbrace$ and $A_4$, and show it is the only one.

<details>
<summary>Solution</summary>

(a) A normal subgroup $N$ of $A_5$ contains, with each of its elements, every conjugate of it in $A_5$, so it is a union of classes of $A_5$ ([[grp.cosets.normal-union-of-classes]]); it contains $e$, so it contains the class $\lbrace e \rbrace$. By [[grp.permutations.classes-of-a5]] the other classes have sizes $15, 20, 12, 12$, so $|N| = 1 + s$ where $s$ is a sum of some of $15, 20, 12, 12$, each used at most once. By Lagrange's theorem ([[grp.cosets.lagrange]]) $|N|$ divides $60$. The possible values of $1 + s$ are

$$1,\ 13,\ 16,\ 21,\ 25,\ 28,\ 33,\ 36,\ 40,\ 45,\ 48,\ 60,$$

and of these only $1$ and $60$ divide $60$. So $N = \lbrace e \rbrace$ or $N = A_5$. $\blacksquare$

(b) The classes of $A_4$ have sizes $1, 3, 4, 4$ ([[grp.permutations.eg-class-splitting-a4]]). Sums $1 + s$ with $s$ a sum of some of $3, 4, 4$: $1, 4, 5, 8, 9, 12$. The divisors of $12$ among them are $1, 4, 12$. A normal subgroup of order $4$ must be $\lbrace e \rbrace$ together with a class of size $3$, since $1 + 3$ is the only way to make $4$: so it is $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$. This set is a subgroup, since the product of any two different non-identity elements is the third, and it is a union of classes, so it is normal. It is the only normal subgroup other than $\lbrace e \rbrace$ and $A_4$, since the other possible orders, $1$ and $12$, give those two. $\blacksquare$

*Packaging.* Direct: a finite list of sums.

**Techniques.** [[tech.build-normal-subgroups-from-classes]].

**Where else.** That $A_5$ is simple is [[grp.permutations.a5-simple]], which may be proved this way or through $3$-cycles; that $V$ is normal in $S_4$ is [[grp.permutations.klein-four-in-s4]]. 

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.17 form=prove marking=judged level=4 check=attacked -->
**Exercise 17.** Let $G$ be a finite group, $H$ a normal subgroup of $G$, and $x \in H$. Prove that the conjugacy class of $x$ in $G$ is the union of exactly $[G : H\,C_G(x)]$ classes of $H$, all of the same size. Deduce the statement of Exercise 14 for finite $G$, and show that the number of pieces divides $[G : H]$.

<details>
<summary>Solution</summary>

Let $K$ be the class of $x$ in $G$; it lies in $H$, since $H$ is normal. Write $[y]_H$ for the class of $y$ in $H$, and let $\mathcal{P}$ be the set of classes of $H$ contained in $K$.

*$G$ acts on $\mathcal{P}$.* For $g \in G$ and $y \in K$, put $g \cdot [y]_H = g [y]_H g^{-1}$. This is $[g y g^{-1}]_H$: an element of $[y]_H$ is $h y h^{-1}$ with $h \in H$, and $g h y h^{-1} g^{-1} = (g h g^{-1})(g y g^{-1})(g h g^{-1})^{-1}$, where $g h g^{-1}$ runs over all of $H$ as $h$ does, by normality. So $g \cdot [y]_H$ is a class of $H$ inside $K$, and the two axioms of an action hold because conjugation by $gg'$ is conjugation by $g'$ followed by conjugation by $g$.

*The action is transitive.* Every element of $K$ is $g x g^{-1}$ for some $g$, so every class in $\mathcal{P}$ is $g \cdot [x]_H$.

*The stabiliser of $[x]_H$ is $H\,C_G(x)$.* $g \cdot [x]_H = [x]_H$ exactly when $g x g^{-1} = h x h^{-1}$ for some $h \in H$, that is, when $h^{-1} g \in C_G(x)$ for some $h \in H$, that is, when $g \in H\,C_G(x)$. (The set $H\,C_G(x)$ is a subgroup because $H$ is normal, [[grp.cosets.product-is-subgroup]]; it is also a stabiliser, which gives the same conclusion.)

By the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]), $|\mathcal{P}| = [G : H\,C_G(x)]$. The classes in $\mathcal{P}$ all have the same size, because $y \mapsto g y g^{-1}$ is a bijection from $[x]_H$ onto $g \cdot [x]_H$, with inverse conjugation by $g^{-1}$.

*Index $2$.* A subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]), so what was proved applies to it. If $[G : H] = 2$, then $H \le H\,C_G(x) \le G$ and the index of $H\,C_G(x)$ is $1$ or $2$. It is $1$, that is $H\,C_G(x) = G$, exactly when $C_G(x) \not\subseteq H$, that is, when some element outside $H$ commutes with $x$. So the class is one class of $H$ in that case and two of equal size otherwise; this is (a) and (b) of Exercise 14 and the count in (c). For the rest of (c): when $C_G(x) \subseteq H$ the stabiliser of $[x]_H$ is $H\,C_G(x) = H$, so every $g$ outside $H$ moves $[x]_H$. The element $g$ permutes the two-element set $\mathcal{P}$ and moves one of its elements, so it exchanges the two: conjugation by $g$ carries each of the two classes onto the other.

*Divisibility.* $H \le H\,C_G(x) \le G$, so $[G : H] = [G : H\,C_G(x)] \cdot [H\,C_G(x) : H]$ ([[grp.cosets.index-multiplicative]]), and the number of pieces divides $[G : H]$. $\blacksquare$

*Packaging.* Direct: an action, its orbit and its stabiliser.

**Techniques.** [[tech.let-the-group-act]], [[tech.restrict-the-action-to-a-subgroup]].

**Where else.** The action of $G$ on the classes of a normal subgroup is the starting point of Clifford theory in representation theory, outside this library. The same shape of argument, $G$ acting transitively on objects attached to a normal subgroup $H$, with $H$ already transitive, gives $G = H\,N_G(P)$ in [[grp.sylow.frattini-argument]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.18 form=explore marking=judged level=4 check=attacked -->
**Exercise 18.** Let $p$ be an odd prime and $x = (1\,2\,\dots\,p)$ in $S_p$.

(a) For $1 \le k \le p - 1$, find all permutations carrying $x$ to $x^k$.
(b) For $p = 5$ and $p = 7$, find which of the powers $x^k$, $1 \le k \le p - 1$, are conjugate to $x$ in $A_p$.
(c) Find the orders of the normalisers of $\langle x \rangle$ in $S_p$ and in $A_p$.
(d) State a rule for which $x^k$ are conjugate to $x$ in $A_p$, and prove it.

<details>
<summary>Solution</summary>

Rename the point $p$ as $0$ and read the points $0, 1, \dots, p - 1$ as the integers modulo $p$. Then $x$ is the map $i \mapsto i + 1$, and the points $1, \dots, p - 1$ keep their names, so a permutation fixing $0$ is written with the same cycles in either numbering.

(a) Let $m_k$ be the permutation $i \mapsto k i$; it is a bijection because $k$ is invertible modulo $p$. For any $i$, $m_k x m_k^{-1}$ sends $i \mapsto k^{-1} i \mapsto k^{-1} i + 1 \mapsto i + k$, so $m_k x m_k^{-1} = x^k$. By part 3 of [[grp.permutations.conjugacy-is-cycle-type]] and $C_{S_p}(x) = \langle x \rangle$ ([[grp.permutations.centraliser-of-n-cycle]]), the permutations carrying $x$ to $x^k$ are the $m_k x^b$, that is, the maps $i \mapsto k(i + b) = k i + kb$ for $b$ modulo $p$: all the maps $i \mapsto k i + c$, $c$ modulo $p$.

(b) $x$ is a cycle of odd length, so $\langle x \rangle \le A_p$, and by part 3 of [[grp.permutations.conjugators-of-one-parity]] $x^k$ is conjugate to $x$ in $A_p$ exactly when $m_k$ is even. $m_k$ fixes $0$.

- $p = 5$: $m_2 = (1\,2\,4\,3)$ and $m_3 = (1\,3\,4\,2)$ are $4$-cycles, odd; $m_4 = (1\,4)(2\,3)$ is even. So only $x^4 = x^{-1}$ (and $x$ itself).
- $p = 7$: $m_2 = (1\,2\,4)(3\,6\,5)$ and $m_4 = (1\,4\,2)(3\,5\,6)$ are even; $m_3 = (1\,3\,2\,6\,4\,5)$ and $m_5 = (1\,5\,4\,6\,2\,3)$ are $6$-cycles, odd; $m_6 = (1\,6)(2\,5)(3\,4)$ is odd. So $x$ is conjugate in $A_7$ to $x^2$ and $x^4$, and not to $x^3$, $x^5$, $x^6$.

(c) $h$ normalises $\langle x \rangle$ exactly when $h x h^{-1}$ is one of the $p - 1$ elements of order $p$ in $\langle x \rangle$, the $x^k$ with $1 \le k \le p - 1$. So $N_{S_p}(\langle x \rangle)$ is the set of maps $i \mapsto k i + c$ with $k \ne 0$, of order $p(p-1)$: $20$ for $p = 5$ and $42$ for $p = 7$. Its even elements are the $m_k x^b$ with $m_k$ even; by (b) that is $k \in \lbrace 1, 4 \rbrace$ for $p = 5$ and $k \in \lbrace 1, 2, 4 \rbrace$ for $p = 7$, so $N_{A_p}(\langle x \rangle)$ has order $10$ and $21$. For a general odd prime $p$, the end of (d) shows that $N_{A_p}(\langle x \rangle)$ has order $p(p-1)/2$.

(d) *Rule.* $x^k$ is conjugate to $x$ in $A_p$ exactly when $k$ is a non-zero square modulo $p$. For $p = 5$ the squares are $1, 4$; for $p = 7$ they are $1, 2, 4$, matching (b).

*Proof.* The group $(\mathbb{Z}/p)^\times$ is cyclic of order $p - 1$ ([[grp.foundations.primitive-root-mod-p]]); let $g$ generate it. On the non-zero residues, $m_g$ sends $1 \mapsto g \mapsto g^2 \mapsto \dots \mapsto g^{p-2} \mapsto 1$, a single cycle of length $p - 1$, and it fixes $0$. As $p - 1$ is even, $m_g$ is odd ([[grp.permutations.sign-of-a-cycle]]). Every $k \ne 0$ is $g^j$ for some $j$ with $0 \le j < p - 1$, and $m_k = m_g^j$ because multiplying by $g$ $j$ times multiplies by $g^j$; so $\operatorname{sgn}(m_k) = (-1)^j$. Finally $k = g^j$ is a square exactly when $j$ is even: if $j = 2i$ then $k = (g^i)^2$; if $k = c^2$ with $c = g^i$, then $g^j = g^{2i}$, so $j \equiv 2i$ modulo $p - 1$, an even number, and $j$ is even. So $m_k$ is even exactly when $k$ is a square. $\blacksquare$

*The normaliser in $A_p$, for every odd prime $p$.* The squares are the $g^j$ with $j$ even and $0 \le j < p - 1$, and there are $(p-1)/2$ of them, since $p - 1$ is even. By (c) the elements of $N_{S_p}(\langle x \rangle)$ are the $p(p-1)$ maps $m_k x^b$, distinct for distinct pairs $(k, b)$, and $\operatorname{sgn}(m_k x^b) = \operatorname{sgn}(m_k)$ because $x^b$ is even. So $N_{A_p}(\langle x \rangle)$ consists of the $m_k x^b$ with $k$ a square, and has $p \cdot (p-1)/2 = p(p-1)/2$ elements; for $p = 5, 7$ this is the $10$ and $21$ of (c).

*What else a reader might find.* The sign of $m_k$ as a function of $k$ is a homomorphism from $(\mathbb{Z}/p)^\times$ onto $\lbrace 1, -1 \rbrace$; this description of the Legendre symbol is Zolotarev's lemma, and it gives a proof of quadratic reciprocity. For $p = 3$ the rule says only $x$ itself, as in $A_3$.

**Techniques.** [[tech.model-a-cycle-as-z-mod-k]], [[tech.fibres-are-cosets]].

**Where else.** The normaliser for $p = 5$ is the Frobenius group [[grp.zoo.f20]]; counting the Sylow $p$-subgroups of $S_p$ as the index of this normaliser is [[grp.sylow.counting]].

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.19 form=explore marking=judged level=3 check=attacked -->
**Exercise 19.** The *transpose* of a partition is obtained by reading its diagram by columns instead of rows: the transpose of $\lambda_1 \ge \lambda_2 \ge \dots$ has as its $j$-th part the number of $i$ with $\lambda_i \ge j$. A partition is *self-transposed* if it equals its transpose.

(a) Tabulate, for $n = 1, \dots, 10$, the number $d(n)$ of partitions of $n$ into odd, pairwise distinct parts and the number $s(n)$ of self-transposed partitions of $n$.
(b) State a conjecture and prove it.
(c) What does it say about the number of classes of $A_n$?

<details>
<summary>Solution</summary>

(a) For $n = 1, \dots, 10$:

$$d(n) = 1, 0, 1, 1, 1, 1, 1, 2, 2, 2, \qquad s(n) = 1, 0, 1, 1, 1, 1, 1, 2, 2, 2 .$$

For instance the self-transposed partitions of $8$ are $4, 2, 1, 1$ and $3, 3, 2$, and those of $9$ are $5, 1, 1, 1, 1$ and $3, 3, 3$.

(b) *Conjecture.* $d(n) = s(n)$ for every $n \ge 1$, by a bijection.

*Proof.* Draw a partition $\lambda$ as rows of cells, $\lambda_i$ cells in row $i$, rows left-justified: the cell $(a, b)$, in row $a$ and column $b$, is in the diagram exactly when $b \le \lambda_a$. Let $\lambda'$ be the transpose; column $b$ has $\lambda'_b$ cells. Let $q$ be the number of $i$ with $\lambda_i \ge i$, that is, of cells $(i, i)$ on the diagonal. These $i$ are exactly $1, \dots, q$: if $\lambda_i \ge i$ and $j < i$, then $\lambda_j \ge \lambda_i \ge i > j$. For $i \le q$, the $i$-th *hook* consists of the cell $(i, i)$, the cells to its right in row $i$, and the cells below it in column $i$; these are the cells $(a, b)$ of the diagram with $\min(a, b) = i$.

*Every cell lies in exactly one hook.* Let $(a, b)$ be a cell. If $a \le b$, then $\lambda_a \ge b \ge a$, so $a \le q$; if $b < a$, then $\lambda_b \ge \lambda_a \ge b$, so $b \le q$. Either way $i = \min(a, b) \le q$, and the cell is in the $i$-th hook and in no other. So the hook lengths add up to $n$.

*Self-transposed partitions give distinct odd parts.* The $i$-th hook has $1 + (\lambda_i - i) + (\lambda'_i - i)$ cells. If $\lambda$ is self-transposed this is $2(\lambda_i - i) + 1$, an odd number, and the hook lengths strictly decrease, because $\lambda_i - i > \lambda_{i+1} - (i+1)$ when $\lambda_i \ge \lambda_{i+1}$. So $\lambda \mapsto$ (its hook lengths) sends self-transposed partitions of $n$ to partitions of $n$ into distinct odd parts.

*Distinct odd parts give a self-transposed partition.* Given odd parts $h_1 > h_2 > \dots > h_q$ adding up to $n$, put $a_i = (h_i - 1)/2$ and $f(i) = i + a_i$. The $a_i$ are integers with $a_{i+1} \le a_i - 1$, so $f(i+1) \le f(i)$, and $f(i) \ge i$. Let $D$ be the set of cells $(a, b)$ with $i = \min(a, b) \le q$ and $\max(a, b) \le f(i)$; it is the union of the nested hooks, the $i$-th with corner $(i, i)$ and two arms of $a_i$ cells, and it is symmetric about the diagonal. $D$ is closed under moving a cell one step left or one step up, staying in row and column at least $1$. By symmetry take $(a, b) \in D$ with $a \le b$, so $i = a$ and $b \le f(a)$. Moving left to $(a, b - 1)$: if $b - 1 \ge a$, the minimum is still $a$ and the maximum is smaller; if $b = a$, the new cell $(a, a - 1)$ has minimum $a - 1$ and maximum $a \le f(a) \le f(a - 1)$. Moving up to $(a - 1, b)$: the minimum is $a - 1$ and the maximum $b \le f(a) \le f(a - 1)$. Closed under moving left, each row of $D$ is an initial run of columns $1, 2, \dots$; closed under moving up, each row is at least as long as the row below it, and the non-empty rows are $1, 2, \dots$ up to some last one. So $D$ is the diagram of a partition of $n$, self-transposed because $D$ is symmetric. Its cells $(i, i)$ are those with $i \le q$, and its $i$-th hook, the cells of $D$ with minimum $i$, has $2a_i + 1 = h_i$ cells.

*The two constructions undo each other.* Starting from distinct odd parts, the partition just built has hook lengths $h_1, \dots, h_q$, as shown. Starting from a self-transposed $\lambda$ with hook lengths $h_i = 2(\lambda_i - i) + 1$, we get $f(i) = \lambda_i$, and the cells of $\lambda$ with minimum $i \le q$ are those with maximum at most $\lambda_i$ (in row $i$ because $b \le \lambda_i$, in column $i$ because $a \le \lambda'_i = \lambda_i$), so the construction rebuilds the diagram of $\lambda$. So the two maps are inverse bijections. $\blacksquare$

(c) By [[grp.permutations.number-of-classes-of-an]], for $n \ge 2$ the number of classes of $A_n$ is $e(n) + s(n)$: the number of even cycle types plus the number of self-transposed partitions of $n$. For $n = 8$: $12 + 2 = 14$.

*What else a reader might find.* In representation theory the irreducible representations of $S_n$ that break up on restriction to $A_n$ are indexed by the self-transposed partitions, which matches $d(n) = s(n)$ from the other side; that is outside this library.

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** The class sizes of $S_n$ are tabulated and read for a pattern in [[x.grp.permutations.conjugacy.17]]; the table of the Landau function, [[grp.permutations.eg-order-landau-table]], is another table read for a pattern.

</details>

<!-- unit: kind=exercise id=x.grp.permutations.class-splitting.20 form=prove marking=judged level=2 check=attacked -->
**Exercise 20.** Let $x, y \in A_n$ be conjugate in $S_n$. Regard them as permutations of $1, \dots, n + 2$ that fix $n + 1$ and $n + 2$.

(a) Prove that $x$ and $y$ are conjugate in $A_{n+2}$.
(b) Is one extra point always enough: are $x$ and $y$, regarded in $S_{n+1}$, always conjugate in $A_{n+1}$?

<details>
<summary>Solution</summary>

(a) Let $\sigma \in S_n$ with $\sigma x \sigma^{-1} = y$, and regard $\sigma$ as a permutation of $1, \dots, n+2$ fixing the two new points; its sign is unchanged, since a factorisation into transpositions of $1, \dots, n$ is one of $1, \dots, n+2$. If $\sigma$ is even we are done. If not, let $t = (n{+}1\;\, n{+}2)$. It is disjoint from $x$, which fixes $n + 1$ and $n + 2$, so it commutes with $x$ ([[grp.permutations.disjoint-permutations-commute]]). Then $\sigma t$ is even and $(\sigma t) x (\sigma t)^{-1} = \sigma (t x t^{-1}) \sigma^{-1} = \sigma x \sigma^{-1} = y$. $\blacksquare$

(b) No. Take $x = (1\,2\,3)$ and $y = (1\,3\,2)$ in $A_3$, conjugate in $S_3$. In $S_4$ they fix only the point $4$, and they are not conjugate in $A_4$ ([[grp.permutations.eg-class-splitting-a4]]). In general, one extra point adds a part $1$ to the type: if $x$ already has a fixed point, the class no longer splits, but if $x$ has no fixed point and its type has odd, distinct parts, the new type still has them, and the class still splits.

*Packaging.* Direct, by cases on the parity of $\sigma$.

**Techniques.** None from the registry. A conjugator of the wrong parity is corrected by an odd permutation that commutes with $x$; that move is described in the section below.

**Where else.** The embedding of $S_n$ in $A_{n+2}$ is [[grp.permutations.eg-alternating-sn-inside-an-plus-2]]; the same correction proves that $3$-cycles are conjugate in $A_n$ for $n \ge 5$, [[grp.permutations.three-cycles-conjugate-in-an]].

</details>

## Techniques in this lesson

**[[tech.fibres-are-cosets]]: the elements with a given effect form a coset.** The permutations carrying $x$ to $y$ form a left coset of $C_{S_n}(x)$; that is the whole content of the theorem on parities of conjugators, and it is used in the pair, in Exercises 2, 6, 7 and 18. Where else: [[grp.actions.transporter-is-coset]]; part 3 of [[grp.permutations.conjugacy-is-cycle-type]]; [[grp.homs.first-isomorphism]].

**[[tech.restrict-the-action-to-a-subgroup]]: let only a subgroup act, and watch an orbit break up.** Proof B of the splitting criterion restricts the conjugation action of $S_n$ to $A_n$, with stabiliser $C_{S_n}(x) \cap A_n$; Exercises 15 and 17 do the same for a subgroup of index $2$ and for a normal subgroup. Where else: [[grp.sylow.conjugacy]]; Exercise 5 of [[lesson.grp.actions.orbit-stabiliser]], [[x.grp.actions.orbit-stabiliser.05]].

**[[tech.act-by-conjugation-on-elements]]: orbits are classes, stabilisers are centralisers.** Proof B of the splitting criterion and Exercise 4 read class sizes off centraliser orders. Where else: [[grp.actions.class-equation]], [[grp.permutations.centraliser-of-permutation.proof-divide-by-the-class-size]].

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion and let the count give equality.** In Proof B, the $A_n$-class of $x$ lies in the $S_n$-class and has as many elements when an odd permutation commutes with $x$. Where else: [[grp.permutations.centraliser-of-n-cycle.proof-count-the-n-cycles]], [[grp.cosets.product-formula]].

**[[tech.conjugate-by-relabelling]]: compute a conjugate by renaming entries; find a conjugator by aligning cycles.** The proof of the cycle-type criterion (the swap of two equal cycles), the proofs on $A_5$ and on inverses, the example of which $5$-cycles share a class, and Exercises 2, 6 and 7. In Exercise 6(c) a different alignment of the same cycles changes the parity of the conjugator. Where else: [[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.three-cycles-conjugate-in-an]].

**[[tech.work-cycle-by-cycle]]: answer the question on each cycle and assemble.** The proof on inverses reverses each cycle separately and multiplies the signs; Exercise 6(d) does the same for a $3$-cycle and a disjoint $5$-cycle. Where else: [[grp.permutations.sign-formulas]], [[grp.permutations.order-from-cycle-type]].

**[[tech.let-the-group-act]]: choose a set for the group to act on.** Exercise 17 lets $G$ act on the set of classes of $H$ inside one class of $G$. Where else: [[grp.actions.orbit-stabiliser]], [[grp.sylow.frattini-argument]].

**[[tech.build-normal-subgroups-from-classes]]: a normal subgroup is a union of classes whose sizes add up to a divisor of the order.** Exercise 16. Where else: [[grp.permutations.a5-simple]], [[grp.permutations.normal-subgroups-of-s4]].

**[[tech.model-a-cycle-as-z-mod-k]]: number the points of a cycle modulo its length.** Exercise 18, where the conjugators become the affine maps $i \mapsto ki + c$. Where else: [[grp.permutations.centraliser-of-n-cycle]], [[grp.permutations.power-of-a-cycle.proof-model-the-cycle-as-addition-mod-k]].

**[[tech.tabulate-and-guess]]: tabulate small cases and guess.** Exercise 19. Where else: [[x.grp.permutations.conjugacy.17]], [[grp.permutations.eg-order-landau-table]].

**A move not in the registry: repair a conjugator with a centralising element.** When a conjugator has the wrong property (here the wrong parity; in Exercise 14, lying outside $H$), multiply it on the right by an element of the centraliser of the element being conjugated that has the opposite property: the conjugate does not change. It is used in Proof A of the splitting criterion, in Exercises 6(b), 14 and 20, and in [[grp.permutations.three-cycles-conjugate-in-an.proof-repair-the-parity-with-a-spare-transposition]]. It is not in the registry, so it is not tagged.

Exercises 1, 3, 5, 8, 9, 10, 11, 12, 13, 14 and 20 use none of the registered techniques; each says so in its solution, with what it does instead.

## Connections

- **What the lesson uses.** The relabelling formula and the fact that the conjugators form a coset of the centraliser ([[grp.permutations.conjugacy-is-cycle-type]]); the centraliser of a permutation, in the general form and for distinct cycle lengths ([[grp.permutations.centraliser-of-permutation]], [[grp.permutations.centraliser-distinct-cycle-lengths]]); the sign and its values on cycles ([[grp.permutations.sign]], [[grp.permutations.sign-of-a-cycle]]); and from the general theory, that the size of a class is the index of a centraliser ([[grp.cosets.class-size-is-index]]).
- **What it generalises.** The theorem that $3$-cycles are conjugate in $A_n$ for $n \ge 5$ ([[grp.permutations.three-cycles-conjugate-in-an]]) is the case of the splitting criterion where the odd centralising element is a transposition of two fixed points. The splitting criterion is itself the case $G = S_n$, $H = A_n$ of the statement for a subgroup of index $2$ (Exercise 14), which is the case of index $2$ of the count $[G : H\,C_G(x)]$ for a normal subgroup (Exercise 17).
- **What it contrasts with.** In $S_n$ the cycle type decides conjugacy and every element is conjugate to its inverse ([[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.conjugate-to-coprime-powers]]). In $A_n$ the first fails for the types with odd, distinct parts, and the second fails for those among them with an odd number of parts congruent to $3$ modulo $4$.
- **What uses it.** The simplicity of $A_5$ by class sizes (Exercise 16, [[grp.permutations.a5-simple]]); the data sheets of $A_4$ and $A_5$ ([[grp.zoo.a4]], [[grp.zoo.a5-classes]]); the automorphisms of $A_n$: conjugation by an odd permutation is an automorphism of $A_n$ that exchanges the two halves of each split class, so it is not conjugation by any element of $A_n$ ([[grp.permutations.aut-of-an]]).
- **What it is easily confused with.** Splitting with "every cycle odd" (the fixed points must be counted, [[grp.permutations.false-splits-iff-all-cycles-odd]]); an odd conjugator with non-conjugacy ([[grp.permutations.false-odd-conjugator-means-not-conjugate-in-an]]); splitting with "not conjugate to the inverse" ([[grp.permutations.false-split-means-not-conjugate-to-inverse]]).

## Check record

**Written.** By one agent on 5 December 2026, from the blueprint entry for this lesson. Nothing in this file has been read by a mathematician.

**Attack.** Two rounds; see "Attack, round 1" and "Attack, round 2" below. Every unit was examined in round 1 and is marked `attacked` (with `script` where the script asserts its concrete claims). Exercise 19, whose proof was re-argued after round 1 and marked `none`, was re-traced step by step in round 2, found complete, and is now marked `attacked`.

**Script.** `checks/class_splitting.py` computes with permutations as tuples, composing right to left as the lesson does, and first checks its composition rule on a product computed by hand in the pair.

*What earns the mark `script`.* The script asserts every concrete claim of these units: the pair (the three conjugators in $S_4$ and the six in $S_5$, with their signs, the two centralisers, and the $A_4$-class of $(1\,2\,3)$ with its fixed points); the classes of $A_5$, the powers of $x$ in each half, the two conjugators named in the proof, and the normaliser orders $20$ and $10$ of the remark; the class sizes of $A_3$, $A_4$, $A_6$ and $A_7$ by type, found by computing every class; the five examples (the classes of $A_3$ and $A_4$, the table of types for $n \le 10$, the twenty-four $5$-cycles sorted by even rearrangements, the classes that stay whole in $A_5$, $A_6$, $A_7$); the witnesses of the six false statements; and the answers of Exercises 1 to 9, 12 and 16. In Exercise 3, part (e) is a statement about every odd $n$ and is checked only for odd $n < 40$; it is one line about a type with a single part.

*Instances that do not earn the mark.* The general theorems are not marked `script`, since the script checks them on instances only: the theorem on parities of conjugators for every pair of conjugate elements of $S_4$ and $S_5$, with the $S_3$ example of part 4; the bound of two pieces, all four parts of the splitting criterion, the cycle-type criterion and its explicit odd centralising elements, by computing every class of $A_n$ for $2 \le n \le 7$; the count of classes for $n \le 7$ by brute force and the values $e(n)$, $d(n)$ for $n \le 8$ from the partitions; the theorem on inverses for every element of $A_n$ with $n \le 7$, and the sign of the reversing permutation for every type with distinct odd parts and $n \le 12$. Among the exercises: Exercise 13 for every class of $A_n$, $n \le 7$, with its two witnesses; Exercise 15(a) for $3 \le n \le 10$ and 15(b) in full; Exercise 18, parts (a) to (c) for $p = 3, 5, 7$ and the rule of part (d) for every odd prime $p \le 23$, with every cycle of $m_k$ listed in part (b); Exercise 19, the table and the hook bijection for $n \le 14$, with the partitions listed for $8$ and $9$; Exercise 20, part (a) for every pair of conjugate elements of $A_n$ with $n \le 5$, and the witness of part (b). Exercises 10, 11, 14 and 17 are not checked by the script. After round 1 the script also asserts: the exchange of the two halves by an odd $t$ in both directions; the claim of "why it is tempting" in [[grp.permutations.false-splits-iff-all-cycles-odd]] for every element of $A_3$ and $A_4$, with the identity as a witness; the centraliser $\langle (1\,2\,3\,4\,5) \rangle$ named in the solution of Exercise 6(a); the centraliser of $(1\,2\,3)$ in $S_4$ named in Exercise 9; the renumbering of Exercise 18 for $p = 5, 7$; and, in Exercise 19, that the nested hooks of every partition of $n \le 14$ into distinct odd parts form a self-transposed partition with those hooks; and the cases $n = 1$ and $n = 2$ of the splitting theorems. After round 2 it also asserts: that the inverses of the $A_4$-class of $(1\,2\,3)$ form a second class, disjoint from it (the pair); that $(4\,5)$ and $(1\,4)(2\,5)(3\,6)$ are odd and commute with $(1\,2\,3)$ in $S_5$ and with $(1\,2\,3)(4\,5\,6)$ in $S_6$ ([[grp.permutations.false-splits-iff-all-cycles-odd]]); the factor $|K|/|[x]| = 2/[C : C \cap A_n]$ of the comparison after Proof B, for every even type with $n \le 7$; and in Exercise 18, for every odd prime $p \le 23$, that there are $(p-1)/2$ non-zero squares and that $p(p-1)/2$ of the $p(p-1)$ affine maps are even.

**Attack, round 1 (2026-12-05).** A second agent, given only the text, read the whole lesson, wrote its own permutation code composing right to left, and recomputed: every class of $A_n$ for $n \le 8$ with its size by type; the splitting criterion, the cycle-type criterion and the theorem on inverses for every class with $n \le 8$, including $n = 1, 2, 3$ and types with fixed points; $e(n)$, $d(n)$, $s(n)$ and $p(n)$; the pair; the powers of $x$ in each half of the $5$-cycles of $A_5$ and the normaliser orders $20/10$ and $42/21$; Exercises 1 to 8, 12, 15, 16, 17 (on $S_4$ with $H = V_4$ and $H = A_4$), 18 and 19; and the witnesses of all six false statements. It found no computational error. It raised the fifteen objections below: 1 *error*, 3 *gap*, 3 *unclear*, 8 *nit*. Each was re-derived before it was accepted. None is open, and no unit is disputed. The front matter is not a unit; objections on it were fixed in place.

1. *error*, [[grp.permutations.false-splits-iff-all-cycles-odd]]. "Why it is tempting" said the false criterion holds for every example in $A_3$ and $A_4$, but the identity has all cycles odd and its class does not split. **Fixed:** it now says every element other than the identity, says why for the $3$-cycles and the products of two transpositions, and the Witness names the identity as a witness. The script asserts both.
2. *gap*, [[grp.permutations.splitting-by-centraliser.proof-repair-the-conjugator-with-an-odd-centralising-element]], part 2, last sentence. The argument "with $t^{-1}$ in place of $t$" gives that conjugation by $t^{-1}$ carries $[x]$ onto $[t^{-1} x t]$, not onto $[x']$. **Fixed** as the attacker proposed: conjugation by $t$ is a bijection of $K$ with inverse conjugation by $t^{-1}$; it carries $[x]$ onto $[x']$, so it carries the complement $[x']$ onto the complement $[x]$.
3. *nit*, [[grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices]], last paragraph. It showed only that conjugation by $t$ moves $[x]$, not that it exchanges the two classes. **Fixed:** conjugation by $t$ maps $K$ onto $K$ and so permutes its two $A_n$-classes; it moves one, so it exchanges them.
4. *gap*, [[x.grp.permutations.class-splitting.17]]. The deduction of Exercise 14 stopped at "one class, or two of equal size" and did not give 14(c), that every element outside $H$ carries each piece onto the other. **Fixed:** when $C_G(x) \subseteq H$ the stabiliser of $[x]_H$ is $H$, so every $g$ outside $H$ moves $[x]_H$, and a permutation of a two-element set that moves one element exchanges the two.
5. *unclear*, [[x.grp.permutations.class-splitting.09]]. The solution called step 2 "the only false assertion" though it also said step 3's conclusion is false, and "Where else" said the argument is correct in $S_4$, where step 2's stated reason is still insufficient. **Fixed:** step 2 is "the only invalid step", the later conclusions being false but validly drawn; in $S_4$ the conclusion of step 2 is correct for a different reason, that the lengths $3$ and $1$ are distinct. The script asserts the centraliser of $(1\,2\,3)$ in $S_4$.
6. *unclear*, Exercises 3, 6, 8 and 13, marked `marking=rule` though their statements ask for a proof. **Fixed for Exercise 6:** a `compute` exercise; "if not, prove it" is dropped, so a rule marks the verdict and, for a conjugate pair, the even conjugator; the solution still shows, for (a) and (d), one odd conjugator and an even centraliser. **Fixed for Exercise 8:** "Show that no smaller $n \ge 5$ works" is dropped; the answer is the number $7$ and an element, and the solution still shows why $5$ and $6$ fail. **Answered for Exercises 3 and 13:** section 5 of the format, which the attacker could not read, defines `true-false` as "a statement to settle, with a proof or a witness", with the verdict rule-marked and the reason in the solution, which is what they ask.
7. *unclear*, [[x.grp.permutations.class-splitting.16]], part (b). "From the class sizes of $A_4$ alone" named the method and was inaccurate, since the solution must also check that $V$ is closed under multiplication. **Fixed:** the phrase is removed.
8. *nit*, [[x.grp.permutations.class-splitting.18]]. Numbering the points modulo $p$ in the statement handed over the technique [[tech.model-a-cycle-as-z-mod-k]]. **Fixed:** the statement now takes $x = (1\,2\,\dots\,p)$; the solution begins by renaming the point $p$ as $0$, which leaves the points $1, \dots, p - 1$ and the listed cycles of the $m_k$ unchanged. The script checks the renaming for $p = 5, 7$.
9. *gap*, [[x.grp.permutations.class-splitting.19]], part (b). Three steps of the hook bijection were asserted: that every cell lies in the hook with $i = \min(a, b) \le q$; that the nested hooks form the diagram of a partition; and that the two constructions undo each other. **Fixed:** the proof now shows that the diagonal cells are $(1, 1), \dots, (q, q)$ and that every cell has $\min(a, b) \le q$; that the union of the nested hooks is closed under moving a cell left or up, hence is a partition diagram, symmetric, with the given hooks; and that both composites are the identity. These steps are new reasoning, so the unit is marked `none`.
10. *nit*, [[x.grp.permutations.class-splitting.14]]. "Conjugation by $t$ also carries the class of $x'$ onto the class of $t x' t^{-1}$" used "onto" where only "into" had been argued. **Fixed:** conjugation by $t$ is a bijection of the $G$-class, which is the disjoint union of the two $H$-classes, and it carries the class of $x$ onto that of $x'$, so it carries the class of $x'$ onto that of $x$.
11. *nit*, the `Uses` lists. **Fixed:** [[grp.permutations.sign]] and [[grp.permutations.disjoint-permutations-commute]] added to the proof on inverses; [[grp.permutations.sign]] to the proof of the cycle-type criterion; [[grp.permutations.sign-of-a-cycle]] to the proof on $A_5$; [[grp.permutations.alternating-group]] to Proof A of the splitting criterion; [[grp.permutations.conjugate-by-even-or-odd]] to Proof B. The `assumes` reasons for the sign of a cycle and for disjoint permutations commuting now name these uses.
12. *nit*, the `assumes` reasons. The reason for [[grp.permutations.centraliser-of-n-cycle]] omitted part 4 of the proof on parities and Exercise 7(d), which uses part 2 (an $(n-1)$-cycle); the reason for [[grp.permutations.conjugation-relabels]] listed Exercise 20, which relabels nothing. **Fixed:** the first reason names both parts and their users; the second drops Exercise 20 and adds part 4 of the proof on parities and the example of which $5$-cycles share a class.
13. *nit*, undefined symbols. **Fixed:** $m_i$ is defined where the formula $\prod_i i^{m_i} m_i!$ appears in the pair and in Exercises 1 and 4; $p(m)$ is defined in the solution of Exercise 5; the introduction explains the exponent notation $1^4$, $3, 1^4$.
14. *nit*, [[x.grp.permutations.class-splitting.08]]. "$5 \equiv 1 \equiv 1$" was garbled. **Fixed:** "$5 \equiv 1$ and $1 \equiv 1 \pmod 4$".
15. *nit*, the paragraph comparing the two proofs of [[grp.permutations.splitting-by-centraliser]]. It said "a normal subgroup $H$ of any finite index", but Exercise 17 assumes $G$ finite. **Fixed:** "a normal subgroup $H$ of a finite group $G$".

**Attack, round 2 (2026-12-05).** A second attacker, given the text after the round-1 fixes, examined: the introduction; [[grp.permutations.pair-splitting-3-cycles-in-a4-and-a5]]; [[grp.permutations.false-splits-iff-all-cycles-odd]]; Proof A and Proof B of [[grp.permutations.splitting-by-centraliser]], with the paragraph comparing them; the proof of [[grp.permutations.class-splitting-in-an]]; the proof on $A_5$, with the remark on the normaliser; the proof of [[grp.permutations.conjugate-to-inverse-in-an]]; Exercises 1, 4, 5, 6, 8, 9, 14, 16, 17, 18 and 19; and the `assumes` reasons in the front matter. It wrote its own code composing right to left and recomputed every concrete claim in these units, and found no computational error; it re-traced Proof A part 2, the last paragraph of Proof B, Exercise 14(c), the index-$2$ deduction in Exercise 17 and every step of the hook bijection in Exercise 19, and found them correct. It judged the round-1 *error* and *gap* objections (1, 2, 4 and 9) resolved, so none was carried over. It raised the eight objections below: 1 *error*, 1 *gap*, 1 *unclear*, 5 *nit*. Each was re-derived before it was accepted. None is open, and no unit is disputed.

1. *error*, [[grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices]], the paragraph comparing the proofs. It said the orbit of $x$ shrinks by the factor $[C : C \cap A_n]$; the factor is $|K|/|[x]| = 2/[C : C \cap A_n]$, so it is $2$ when $C \le A_n$ and $1$ otherwise. **Fixed:** the factor is now $2/[C : C \cap A_n] = [S_n : A_n C]$, by $2$ when $C \le A_n$ and not at all otherwise. The script asserts the factor for every even type with $n \le 7$.
2. *nit*, the same paragraph. "Parts 1 to 3 would go through for any group with a subgroup of index $2$" overlooked that part 2 counts $|K|/2$ elements, meaningless for an infinite group; and Exercise 17 counts the pieces by an action, not by comparing indices. **Fixed:** parts 1 to 3 carry over "with 'the two have the same size' in place of 'each with $|K|/2$ elements'", and Exercise 17 is described as "the same idea, made into an action of $G$ on the classes of $H$".
3. *gap*, [[x.grp.permutations.class-splitting.18]], part (c). It asks for the normaliser orders for a general odd prime, but the solution gave $|N_{A_p}(\langle x \rangle)|$ only for $p = 5, 7$; the general $p(p-1)/2$ appeared only in "What else", undeduced. **Fixed:** after the proof in (d), the solution counts the $(p-1)/2$ non-zero squares and deduces that $N_{A_p}(\langle x \rangle)$, the set of $m_k x^b$ with $k$ a square, has $p(p-1)/2$ elements; (c) points to it, and the sentence in "What else" is removed. The script asserts both counts for odd primes $p \le 23$.
4. *unclear*, [[grp.permutations.false-splits-iff-all-cycles-odd]], "Where the argument fails". "Here $(4\,5)$" followed the last-named witness $(1\,2\,3)(4\,5\,6)$, which $(4\,5)$ does not commute with. **Fixed:** it now names $(4\,5)$ for $(1\,2\,3)$ in $A_5$ and $(1\,4)(2\,5)(3\,6)$ for $(1\,2\,3)(4\,5\,6)$, and says that two fixed points count as two cycles of length $1$. The script asserts both swaps.
5. *nit*, [[grp.permutations.pair-splitting-3-cycles-in-a4-and-a5]], Case 1. That the inverses of the four $3$-cycles form a second class of $A_4$ was asserted without a reason. **Fixed:** since $g x^{-1} g^{-1} = (g x g^{-1})^{-1}$, the inverses of a class form a class, and this one is disjoint from the first. The script asserts it.
6. *nit*, [[grp.permutations.class-splitting-in-an.proof-exhibit-an-odd-centralising-element-or-count]]. First, the class size $n!/(k_1 \cdots k_m)$ was credited to part 2 of [[grp.permutations.centraliser-distinct-cycle-lengths]], which the `assumes` reason described only as giving the centraliser. **Answered:** part 2 of that corollary states exactly that the element has $n!/(k_1 \cdots k_m)$ conjugates in $S_n$, so the citation is right; the `assumes` reason now names parts 1, 2 and 3. Second, the Idea said "powers of the cycles". **Fixed:** "products of powers of the cycles".
7. *nit*, [[x.grp.permutations.class-splitting.05]]. "The smaller cases are listed in the theorem" pointed to a theorem whose values for $n \le 8$ are only script-checked. **Fixed:** it now cites [[grp.permutations.classes-of-small-an]] for $n = 3, 4, 6, 7$ and [[grp.permutations.classes-of-a5]] for $n = 5$, which prove the counts, and says that $A_2$ is trivial.
8. *nit*, the `assumes` reasons. Several did not match where the lesson uses the unit. **Fixed:** the reason for [[grp.permutations.centraliser-of-permutation]] drops Proof B and "the example of $A_5$" and names the pair and Exercises 3(b), 4, 6(a), 9 and 12; [[grp.permutations.count-by-cycle-type]] names the proofs on $A_5$ and on $A_3$, $A_4$, $A_6$, $A_7$ and Exercise 12(a); [[grp.cosets.lagrange]] names part 4 of Proof A and Exercise 16; [[grp.cosets.class-size-is-index]] says "part 4 of Proof A"; [[grp.permutations.sign-formulas]] names $A_3$ and $A_4$; [[grp.permutations.conjugate-to-coprime-powers]] names the false statement about $5$-cycles; [[grp.permutations.subgroup-half-even]] names Exercise 4; [[grp.permutations.conjugation-relabels]] names the pair, the example of $A_4$, the example of classes that stay whole and Exercise 3(a) and (b); [[grp.permutations.centraliser-of-n-cycle]] names the example of which $5$-cycles share a class, the false statement about $5$-cycles and Exercise 8, which use $C_{S_5}(x) = \langle x \rangle$ or $C_{S_7}(x) = \langle x \rangle$ without citing it.

*A further check, from the review of lesson 03.* The fixer of lesson 03 noted that the statements of [[grp.permutations.class-splitting-in-an]] and [[grp.permutations.splitting-by-centraliser]] would fail for $n = 1$, where $A_1 = S_1$ and the type $1$ has distinct odd parts. Both already assume $n \ge 2$ and say why, as do [[grp.permutations.conjugators-of-one-parity]], [[grp.permutations.number-of-classes-of-an]] and [[grp.permutations.conjugate-to-inverse-in-an]]; [[grp.permutations.at-most-two-classes]] allows $n = 1$ and its proof treats it. For $n = 2$ the statements hold: $A_2 = \lbrace e \rbrace$, the type $1, 1$ repeats the part $1$, the odd $(1\,2)$ commutes with $e$, nothing splits, and $e(2) + d(2) = 1 + 0 = 1$. No change was needed, so this is not counted among the objections; the script now asserts the cases $n = 1$ and $n = 2$ explicitly.
