---
id: lesson.grp.abelian.not-sums-of-cyclics
title: A first look at abelian groups that are not direct sums of cyclic groups
cluster: grp.abelian
state: draft
assumes:
  - id: grp.products.internal-product-of-many
    reason: The definition of a direct sum of cyclic groups reads a decomposition as an internal direct sum of a family of subgroups; for finitely many subgroups this is the internal direct product of that theorem, and the notation paragraph says how it is read for an infinite family.
  - id: grp.products.internal-direct-product
    reason: A decomposition into two summands, used in the definition of an indecomposable group and in every proof that a subgroup is or is not a direct summand, is the internal direct product of two subgroups.
  - id: grp.products.direct-product
    reason: The theorem on the product of the groups of prime order and the Baer-Specker theorem are about direct products of infinitely many groups, added coordinate by coordinate.
  - id: grp.products.crt
    reason: Part 4 of the theorem on direct sums of cyclic groups splits a cyclic group whose order is not a prime power into two cyclic groups of coprime orders.
  - id: grp.foundations.subgroups-of-cyclic
    reason: Part 4 of the same theorem uses that a cyclic group of order a power of p has exactly one subgroup of order p; part 3 of the theorem on subgroups of Q uses that a subgroup of a cyclic group is cyclic.
  - id: grp.foundations.cyclic-classification
    reason: A cyclic group is isomorphic to Z or to Z/m; used when a cyclic summand is treated in the two cases "infinite" and "of order m".
  - id: grp.abelian.torsion-subgroup
    reason: Part 1 of the theorem on direct sums of cyclic groups identifies the torsion subgroup; the theorem on the product of the groups of prime order uses that the quotient by the torsion subgroup is torsion-free (part 2).
  - id: grp.abelian.free-abelian-group
    reason: Bases and free abelian groups are used as defined there, in part 1 of the theorem on direct sums of cyclic groups and in both proofs of the Baer-Specker theorem.
  - id: grp.abelian.rank-well-defined
    reason: Proof A of the Baer-Specker theorem uses Step 1 of the first proof of that theorem (distinct basis elements stay distinct modulo 2F); the step is proved again in one line.
  - id: grp.abelian.rank-of-free-abelian
    reason: Fact (ii) of the remark on bases of infinite size (a subgroup of a free abelian group is free), stated there without proof, is the one unproved fact on which Proof A of part 3 of the Baer-Specker theorem rests. Proof B does not use it.
  - id: grp.abelian.divisible-group
    reason: Divisibility of an element by n, and divisible groups, are used as defined there; Proof B of the theorem on Q and Proof A of the theorem on the torsion subgroup turn on them.
  - id: grp.abelian.divisible-closure
    reason: Part 3 of the theorem on direct sums of cyclic groups uses that the image of a divisible group under a homomorphism is divisible (part 1).
  - id: grp.abelian.finitely-generated-structure
    reason: Quoted for the fact that every finitely generated abelian group is a direct sum of cyclic groups and that its torsion subgroup is a direct summand; the solution of Exercise 6(e) uses it.
  - id: grp.abelian.finite-structure
    reason: The solution of Exercise 2 uses the uniqueness of the prime power orders in a decomposition of a finite abelian group.
  - id: grp.abelian.torsion-primary-decomposition
    reason: The second case of the opening pair and the solutions of Exercises 5(b) and 5(e) split a torsion group into its primary components.
  - id: grp.abelian.subgroups-of-prufer
    reason: The false statement on indecomposable groups and the solutions of Exercises 5 and 6 use that the subgroups of a Prufer group form a chain and that the group is divisible.
  - id: grp.abelian.torsion-free-divisible-is-rational-vector-space
    reason: The solution of Exercise 15(d) uses that a torsion-free divisible group is a vector space over Q.
  - id: grp.abelian.free-abelian-universal-property
    reason: The solution of Exercise 18 uses the coordinate homomorphism of a basis element.
  - id: grp.homs.first-isomorphism
    reason: Used in the example on five subgroups of Q, in the witness of the false statement on quotients, and in the solutions of Exercises 11 and 12, to identify a quotient with the image of a homomorphism.
  - id: grp.zoo.q-and-q-mod-z
    reason: The data sheet of Q, Q/Z and the Prufer groups. Cited for notation and witnesses; the proofs here do not rest on it.
  - id: grp.zoo.q-finitely-generated-subgroups-cyclic
    reason: Part 1 of the theorem on subgroups of Q is the same statement; it is proved again here in a few lines so that the default route does not rest on grp.zoo.
techniques: [tech.test-against-infinite-groups, tech.distinguish-by-an-invariant, tech.work-in-a-quotient, tech.drop-a-hypothesis, tech.ask-what-the-proof-used, tech.study-the-nth-power-map, tech.project-onto-a-factor, tech.split-with-a-section, tech.bezout-on-exponents, tech.check-well-definedness, tech.argue-one-prime-at-a-time, tech.identify-a-quotient-by-a-surjection, tech.extend-from-a-free-basis, tech.search-the-small-groups-first]
connections:
  - from: grp.abelian.q-not-sum-of-cyclics
    rel: contrasts-with
    to: grp.abelian.finitely-generated-structure
    reason: Every finitely generated abelian group is a direct sum of cyclic groups; Q is not, although each of its finitely generated subgroups is cyclic.
  - from: grp.abelian.torsion-need-not-split
    rel: contrasts-with
    to: grp.abelian.finitely-generated-structure
    reason: Part 1 of the structure theorem says that the torsion subgroup of a finitely generated abelian group is a direct summand; in the product of the groups of prime order it is not.
  - from: grp.abelian.torsion-need-not-split
    rel: contrasts-with
    to: grp.abelian.divisible-structure
    reason: In a divisible group the torsion subgroup is divisible, hence a direct summand; in the product of the groups of prime order the torsion subgroup is a direct sum of cyclic groups and the quotient by it is divisible, the opposite arrangement, and it does not split.
  - from: grp.abelian.baer-specker
    rel: uses
    to: grp.abelian.rank-of-free-abelian
    reason: Proof A of part 3 passes from the subgroup S to the whole product by fact (ii) of the remark on infinite bases, which is stated there and not proved.
  - from: grp.abelian.finitely-generated-subgroups-of-q
    rel: equivalent-to
    to: grp.zoo.q-finitely-generated-subgroups-cyclic
    reason: Part 1 here is that theorem, with the same generator (the greatest common divisor of the numerators over a common denominator).
  - from: grp.abelian.false-every-abelian-group-sum-of-cyclics
    rel: generalises
    to: grp.abelian.false-torsion-free-is-free
    reason: A torsion-free direct sum of cyclic groups is free abelian (part 1 of the theorem on direct sums of cyclic groups), so "every torsion-free group is free" is this false statement restricted to torsion-free groups; both have the witness Q.
  - from: grp.abelian.properties-of-sums-of-cyclics
    rel: contrasts-with
    to: grp.abelian.divisible-group
    reason: In a divisible group every element is divisible by every n; in a direct sum of cyclic groups only 0 is. A group that is both is 0.
checks:
  scripts: [checks/not_sums_of_cyclics.py]
  attack: {date: 2026-12-10, objections: 2, open: 0, note: "first mathematical attack with SageMath"}
---

# A first look at abelian groups that are not direct sums of cyclic groups

**Notation.** As in lessons 09 to 11, abelian groups are written additively: the operation is $+$, the identity is $0$, and $kx$ is the sum of $k$ copies of $x$ for $k > 0$, with $0x = 0$ and $(-k)x = -(kx)$. Every group in this lesson is abelian. We write $0$ for the subgroup $\lbrace 0 \rbrace$. The cyclic group of order $n$, written $C_n$ in multiplicative lessons, is written here in its additive form $\mathbb{Z}/n\mathbb{Z}$, shortened to $\mathbb{Z}/n$. For an abelian group $A$ and an integer $n \ge 1$:

- $nA = \lbrace nx : x \in A \rbrace$ and $A[n] = \lbrace x \in A : nx = 0 \rbrace$ are the image and the kernel of the homomorphism $x \mapsto nx$ from $A$ to $A$.
- An element $x \in A$ is *divisible by $n$ in $A$* if $x \in nA$, and $A$ is *divisible* if $nA = A$ for every $n \ge 1$ ([[grp.abelian.divisible-group]]).
- $T(A)$ is the torsion subgroup, the set of elements of finite order; $A$ is *torsion-free* if $T(A) = 0$ ([[grp.abelian.torsion-subgroup]]).

*Direct sums.* These are read as in lesson 11. Let $(H_i)_{i \in I}$ be a family of subgroups of $A$, finite or infinite. $A$ is the *internal direct sum* of the family, written $A = \bigoplus_{i \in I} H_i$, if the $H_i$ generate $A$ and a finite sum $h_1 + \cdots + h_k = 0$ with the $h_j$ taken from distinct subgroups of the family forces every $h_j = 0$. Then every element of $A$ is a sum of finitely many non-zero elements taken from distinct $H_i$ in exactly one way, up to the order of the terms. The element of $H_i$ that occurs in the expression of $x$ (or $0$ if none does) is the *component* of $x$ in $H_i$, and the map sending $x$ to its component in $H_i$ is a homomorphism $\pi_i : A \to H_i$, the *projection*; it is the identity on $H_i$ and zero on every $H_j$ with $j \ne i$. For finitely many subgroups this is the internal direct product of [[grp.products.internal-product-of-many]]; for two it says $H_1 + H_2 = A$ and $H_1 \cap H_2 = 0$ ([[grp.products.internal-direct-product]]), and then each of $H_1$, $H_2$ is a *direct summand* of $A$ and a *complement* of the other. If $I = J \cup J'$ with $J \cap J' = \emptyset$, then $A = \bigl( \bigoplus_{i \in J} H_i \bigr) \oplus \bigl( \bigoplus_{i \in J'} H_i \bigr)$, where each bracket is the subgroup generated by its $H_i$: collect the terms of an expression according to whether their index lies in $J$ or in $J'$.

For a family of abelian groups $(A_i)_{i \in I}$, the *direct product* $\prod_{i \in I} A_i$ is the group of all families $(x_i)_{i \in I}$ with $x_i \in A_i$, added coordinate by coordinate ([[grp.products.direct-product]] for finitely many factors), and the *external direct sum* $\bigoplus_{i \in I} A_i$ is its subgroup of families with only finitely many non-zero coordinates. The *support* of a family $(x_i)$ is the set of $i$ with $x_i \ne 0$.

*Rationals.* $\mathbb{Q}$ is the additive group of rational numbers and $\mathbb{Q}/\mathbb{Z}$ its quotient by the integers; the class of $x$ is written $\overline{x}$, and $\overline{a/b}$ has order $b$ when $a/b$ is in lowest terms with $b \ge 1$ ([[grp.zoo.q-and-q-mod-z]]). For an integer $m \ge 1$, $\mathbb{Z}[1/m]$ is the set of rationals $a/m^k$ with $a \in \mathbb{Z}$ and $k \ge 0$; it is a subgroup of $\mathbb{Q}$, since $a/m^k + a'/m^{k'} = (a m^{k'} + a' m^k)/m^{k + k'}$. For a prime $p$, $\mathbb{Z}(p^\infty) = \mathbb{Z}[1/p]/\mathbb{Z}$ is the Prüfer group ([[grp.abelian.prufer-group]]). For a prime $p$ and an integer $c \ne 0$, $v_p(c)$ is the largest $k$ with $p^k \mid c$.

*Countable sets.* A set is *countable* if it is finite or its elements can be listed as a sequence $s_1, s_2, s_3, \dots$. The Baer-Specker theorem and Exercise 18 take four facts about countable sets as known; the library has no unit for them. (C1) A subset of a countable set is countable, and so is the image of a countable set under any map. (C2) The union of a sequence of finite sets is countable. (C3) If $X$ is countable, the set of families $(c_x)_{x \in X}$ of integers with only finitely many $c_x \ne 0$ is countable. (C4) The set of all sequences $(\varepsilon_1, \varepsilon_2, \dots)$ with every $\varepsilon_n \in \lbrace 0, 1 \rbrace$ is not countable (the diagonal argument: a sequence that differs from the $n$-th listed sequence in its $n$-th term is not on the list).

*Choice.* No proof in the Proofs section uses Zorn's lemma ([[grp.order.zorn]]). Where a proof makes infinitely many choices at once, its *Uses* line says so.

## Two cases first

<!-- unit: kind=pair id=grp.abelian.pair-any-two-rationals-in-one-cyclic-group check=attacked,script -->
**Two groups in which every finite piece is as simple as possible.**

*Case 1: $\mathbb{Q}$.* Take two rationals $a/b$ and $c/d$, with integers $a, c$ and $b, d \ge 1$. Then

$$\frac{a}{b} = ad \cdot \frac{1}{bd} , \qquad \frac{c}{d} = bc \cdot \frac{1}{bd} ,$$

so both lie in the cyclic subgroup $\langle 1/(bd) \rangle$. For instance $\tfrac23$ and $\tfrac54$ both lie in $\langle \tfrac1{12} \rangle$, as $8 \cdot \tfrac1{12}$ and $15 \cdot \tfrac1{12}$. So any two elements of $\mathbb{Q}$, and in the same way any finite number, lie in one cyclic subgroup. Yet $\mathbb{Q}$ itself is not cyclic: if $x \ne 0$, the rational $x/2$ is not an integer multiple of $x$, so $\langle x \rangle \ne \mathbb{Q}$; and $\langle 0 \rangle = 0$.

*Case 2: $\mathbb{Q}/\mathbb{Z}$.* Take $\overline{5/12}$, of order $12$. Since $\tfrac23 + \tfrac34 = \tfrac{17}{12} = 1 + \tfrac{5}{12}$,

$$\overline{5/12} = \overline{2/3} + \overline{3/4} ,$$

a sum of an element of order $3$ and an element of order $4$. In the same way every element of $\mathbb{Q}/\mathbb{Z}$ is a sum of elements of prime power order, one for each prime dividing its order, in exactly one way ([[grp.abelian.torsion-primary-decomposition]]). So $\mathbb{Q}/\mathbb{Z}$ is a direct sum, of the subgroups $\mathbb{Z}(p^\infty)$, and every element lies in a finite cyclic subgroup. Yet no cyclic subgroup other than $0$ is a direct summand of $\mathbb{Q}/\mathbb{Z}$. Suppose $\mathbb{Q}/\mathbb{Z} = \langle c \rangle \oplus K$ with $c$ of order $n > 1$. Write $c = \overline{a/n}$ and put $y = \overline{a/n^2}$, so that $ny = c$. Write $y = mc + k$ with $m \in \mathbb{Z}$ and $k \in K$. Then $c = ny = nmc + nk = nk$, because $nc = 0$. So $c$ lies in $\langle c \rangle \cap K = 0$, which contradicts $n > 1$. For $c = \overline{1/2}$: $y = \overline{1/4}$, and whatever $K$ is, $\overline{1/2} = 2 \cdot \overline{1/4}$ lands in $K$.

**Prompt.** In both groups every finitely generated subgroup is cyclic. What stops each group from being built, as a direct sum, out of cyclic subgroups? Name one property of an element of a cyclic group $\langle x \rangle$ that the elements of $\mathbb{Q}$ and of $\mathbb{Q}/\mathbb{Z}$ do not have.

<details>
<summary>What the two cases share</summary>

Every finitely generated subgroup of $\mathbb{Q}$ is cyclic (Case 1), and so is every finitely generated subgroup of $\mathbb{Q}/\mathbb{Z}$: it is the image of a finitely generated subgroup of $\mathbb{Q}$. Both groups are divisible: every element is $n$ times another, for every $n \ge 1$. In a cyclic group that fails: in $\mathbb{Z}$ the element $c \ne 0$ is not $n$ times anything once $n > |c|$, and in a cyclic group of order $m$ a non-zero element is not $m$ times anything. The argument of Case 2 used only that $c$ can be divided by $n$ in the whole group; it shows that an element of a direct summand that is divisible by $n$ in the group is divisible by $n$ inside the summand.

This is the first of the two obstructions of the lesson: a direct sum of cyclic groups has no element other than $0$ that is divisible by every $n$. The second is special to $\mathbb{Q}$ and its subgroups: any two non-zero subgroups of $\mathbb{Q}$ have a non-zero element in common (if $a$ and $c$ are non-zero integers, $ac$ is a multiple of both $a/b$ and $c/d$), so $\mathbb{Q}$ cannot be split into two summands at all, while $\mathbb{Q}/\mathbb{Z}$ can.

The structure theorem for finitely generated abelian groups ([[grp.abelian.finitely-generated-structure]]) says that every finitely generated abelian group is a direct sum of cyclic groups. The two cases show that this does not survive when "finitely generated" is dropped, even if every finitely generated subgroup is cyclic.

</details>

## Statements

<!-- unit: kind=definition id=grp.abelian.sum-of-cyclic-groups check=attacked -->
**Definition (direct sum of cyclic groups).** An abelian group $A$ is a *direct sum of cyclic groups* if it satisfies one, and then all, of the following.

- (i) $A$ is the internal direct sum of a family of cyclic subgroups.
- (ii) $A$ is isomorphic to the external direct sum $\bigoplus_{i \in I} A_i$ of a family of cyclic groups $A_i$.
- (iii) There is a subset $X$ of $A$, not containing $0$, that generates $A$ and has this property: whenever $x_1, \dots, x_k$ are distinct elements of $X$ and $n_1, \dots, n_k$ are integers with $n_1 x_1 + \cdots + n_k x_k = 0$, every term $n_j x_j$ is $0$.

A set $X$ as in (iii) will be called a *cyclic basis* of $A$ (a name used in this lesson only). Then $A = \bigoplus_{x \in X} \langle x \rangle$. If every element of $X$ has infinite order, the condition in (iii) says $n_j = 0$ for all $j$, so $X$ is a basis in the sense of [[grp.abelian.free-abelian-group]] and $A$ is free abelian.

The family may be empty ($A = 0$), finite or infinite, and the summands may be finite or infinite cyclic groups, in any mixture. Every finitely generated abelian group is a direct sum of cyclic groups ([[grp.abelian.finitely-generated-structure]]); so is every free abelian group. The subject of this lesson is that many abelian groups are not.

<!-- unit: kind=definition id=grp.abelian.indecomposable-group check=attacked -->
**Definition (indecomposable group).** An abelian group $A$ is *indecomposable* if $A \ne 0$ and $A$ is not the internal direct sum of two subgroups both different from $0$: whenever $A = H \oplus K$, either $H = 0$ or $K = 0$. Equivalently, $A \ne 0$ and the only direct summands of $A$ are $0$ and $A$.

A sufficient condition, used several times below: if $A \ne 0$ and any two subgroups of $A$ other than $0$ have an element other than $0$ in common, then $A$ is indecomposable, because $H \cap K = 0$ then forces $H = 0$ or $K = 0$.

<!-- unit: kind=theorem id=grp.abelian.properties-of-sums-of-cyclics check=attacked -->
**Theorem (what every direct sum of cyclic groups has).** Let $A$ be a direct sum of cyclic groups, with cyclic basis $X$. Let $X_{\mathrm{fin}}$ be the set of elements of $X$ of finite order and $X_\infty$ the set of those of infinite order.

1. $T(A) = \bigoplus_{x \in X_{\mathrm{fin}}} \langle x \rangle$, the subgroup $F = \bigoplus_{x \in X_\infty} \langle x \rangle$ is free abelian with basis $X_\infty$, and $A = T(A) \oplus F$. So the torsion subgroup of a direct sum of cyclic groups is a direct summand, and a torsion-free direct sum of cyclic groups is free abelian.
2. For every $a \in A$ with $a \ne 0$ there is an integer $n \ge 1$ such that $a$ is not divisible by $n$ in $A$. In other words $\bigcap_{n \ge 1} nA = 0$. If $A$ is torsion-free, then every $a \ne 0$ is divisible in $A$ by only finitely many integers $n \ge 1$; in particular, for every prime $p$ there is $k \ge 1$ with $a \notin p^k A$.
3. The only divisible subgroup of $A$ is $0$, and every homomorphism from a divisible group to $A$ is zero.
4. $A$ is indecomposable if and only if $A$ is isomorphic to $\mathbb{Z}$ or to a cyclic group of order $p^k$ for a prime $p$ and some $k \ge 1$.

Parts 2 and 3 are the tests used below to show that a group is not a direct sum of cyclic groups. Having $\bigcap_{n \ge 1} nA = 0$ and no divisible subgroup other than $0$ is not sufficient: $\mathbb{Z}[1/2]$ has both properties and is not a direct sum of cyclic groups ([[grp.abelian.q-not-sum-of-cyclics]]).

<!-- unit: kind=theorem id=grp.abelian.finitely-generated-subgroups-of-q check=attacked -->
**Theorem (subgroups of $\mathbb{Q}$: finitely generated ones are cyclic, and none splits).**

1. Every finitely generated subgroup of $\mathbb{Q}$ is cyclic. If $x_i = a_i/b$ for $i = 1, \dots, k$, with integers $a_i$ and a common denominator $b \ge 1$, then $\langle x_1, \dots, x_k \rangle = \langle g/b \rangle$ with $g = \gcd(a_1, \dots, a_k)$ (and $g = 0$ if every $a_i = 0$).
2. Any two subgroups of $\mathbb{Q}$ other than $0$ have an element other than $0$ in common. So every subgroup of $\mathbb{Q}$ other than $0$ is indecomposable.
3. For a subgroup $S$ of $\mathbb{Q}$ the following are equivalent: $S$ is a direct sum of cyclic groups; $S$ is cyclic; $S$ is finitely generated.
4. Let $S \ne 0$ be a subgroup of $\mathbb{Q}$ with $pS = S$ for some prime $p$. Then $S$ is not cyclic. In particular $\mathbb{Q}$ is not cyclic, and $\mathbb{Z}[1/m]$ is not cyclic for $m \ge 2$.

Part 1 is [[grp.zoo.q-finitely-generated-subgroups-cyclic]], proved here again. The converse of part 4 is false: the group of rationals with square-free denominator is not cyclic, although no prime divides all its elements (Exercise 17).

<!-- unit: kind=theorem id=grp.abelian.q-not-sum-of-cyclics check=attacked -->
**Theorem ($\mathbb{Q}$ is not a direct sum of cyclic groups).**

1. $\mathbb{Q}$ is not a direct sum of cyclic groups.
2. More generally, a subgroup of $\mathbb{Q}$ that is not cyclic is not a direct sum of cyclic groups. For instance $\mathbb{Z}[1/m]$ is not, for every $m \ge 2$.
3. More generally in another direction, an abelian group that has an element other than $0$ divisible by every $n \ge 1$ is not a direct sum of cyclic groups. In particular no group with a divisible subgroup other than $0$ is: not $\mathbb{Q}/\mathbb{Z}$, not $\mathbb{Z}(p^\infty)$, not $\mathbb{R}$, not $\mathbb{Q} \oplus \mathbb{Z}$.

Two proofs of part 1 are given. Proof A also proves part 2 and Proof B also proves part 3. Neither proves the other's extension: $\mathbb{Z}[1/2]$ has no element other than $0$ divisible by $3^k$ for every $k$, and $\mathbb{Q}/\mathbb{Z}$ is the direct sum of two subgroups other than $0$.

<!-- unit: kind=theorem id=grp.abelian.torsion-need-not-split check=attacked -->
**Theorem (a torsion subgroup that is not a direct summand).** Let $P = \prod_p \mathbb{Z}/p\mathbb{Z}$ be the direct product of the groups $\mathbb{Z}/p\mathbb{Z}$, one for each prime $p$. An element of $P$ is a family $x = (x_p)_p$ with $x_p \in \mathbb{Z}/p\mathbb{Z}$. Let $T = T(P)$.

1. $T$ is the set of elements of finite support, that is, the external direct sum $\bigoplus_p \mathbb{Z}/p\mathbb{Z}$. So $T$ is a direct sum of cyclic groups.
2. If $x \in P$ and $x_p \ne 0$, then $x$ is not divisible by $p$ in $P$. So no element of $P$ other than $0$ is divisible by every prime.
3. $P/T$ is torsion-free, divisible and not $0$.
4. $T$ is not a direct summand of $P$: there is no subgroup $C$ of $P$ with $P = T \oplus C$. Equivalently, there is no homomorphism $r : P \to T$ with $r(t) = t$ for all $t \in T$.
5. $P$ is not isomorphic to $T \oplus (P/T)$, and $P$ is not a direct sum of cyclic groups.

By part 1 of [[grp.abelian.finitely-generated-structure]] the torsion subgroup of a finitely generated abelian group is a direct summand; by part 1 of [[grp.abelian.divisible-structure]] so is the torsion subgroup of a divisible group; by part 1 of [[grp.abelian.properties-of-sums-of-cyclics]] so is that of a direct sum of cyclic groups. $P$ is none of these.

<!-- unit: kind=theorem id=grp.abelian.baer-specker check=attacked -->
**Theorem (Baer-Specker: the group of all integer sequences is not free).** Let $\Pi = \mathbb{Z}^{\mathbb{N}}$ be the group of all sequences $x = (x_1, x_2, x_3, \dots)$ of integers, added term by term. Let $e_n$ be the sequence with $n$-th term $1$ and all other terms $0$, and $\Sigma$ the subgroup of sequences with only finitely many non-zero terms. Let $S$ be the set of $x \in \Pi$ such that for every $k \ge 0$ the power $2^k$ divides $x_n$ for all but finitely many $n$.

1. $\Sigma$ is free abelian with basis $\lbrace e_n : n \ge 1 \rbrace$, and it is countable. $\Pi$ is not countable.
2. $S$ is a subgroup of $\Pi$ containing $\Sigma$; it is not countable, $S = \Sigma + 2S$, and $S/2S$ is countable. Consequently $S$ is not free abelian.
3. $\Pi$ is not free abelian. Hence $\Pi$ is not a direct sum of cyclic groups.

*What is proved and what is not.* Parts 1 and 2 are proved in full, from the four facts (C1) to (C4) about countable sets. For part 3 two proofs are given. Proof A deduces it from part 2 and from the theorem that every subgroup of a free abelian group is free abelian; for groups with an infinite basis that theorem is only stated in this library (fact (ii) in [[grp.abelian.rank-of-free-abelian]]), so Proof A is a proof of part 3 only for a reader who accepts that fact. Proof B does not use it and is complete, again given (C1) to (C4).

*Stated, not proved.* Every countable subgroup of $\Pi$ is free abelian (a theorem of Specker). So $\Pi$ is torsion-free, every countable subgroup of it is free, and it is not free: the same pattern as $\mathbb{Q}$, where every finitely generated subgroup is cyclic and the group is not. Nothing in this lesson uses this.

*Stated, not proved: two positive theorems.* An abelian group $A$ with $nA = 0$ for some $n \ge 1$ is a direct sum of cyclic groups (Prüfer and Baer); for $n$ a prime this is [[grp.order.eg-elementary-abelian-is-a-sum]], which is proved in this library with Zorn's lemma. Every subgroup of a direct sum of cyclic groups is a direct sum of cyclic groups (Kulikov); for free abelian groups this is fact (ii) again. Nothing in this lesson uses either.

## Proofs

<!-- unit: kind=proof id=grp.abelian.sum-of-cyclic-groups.proof-match-the-three-forms of=grp.abelian.sum-of-cyclic-groups check=attacked -->
**Proof that the three forms of the definition agree.**

*Idea.* A cyclic basis is a choice of one generator for each summand; an external direct sum is the internal direct sum of its coordinate subgroups.

*(i) implies (iii).* Let $A = \bigoplus_{i \in I} H_i$ with every $H_i$ cyclic. Leave out the indices with $H_i = 0$; this changes neither the subgroup generated nor the condition on sums. For each remaining $i$ choose a generator $x_i$ of $H_i$, so $x_i \ne 0$, and let $X$ be the set of the $x_i$. For $i \ne j$ we have $x_i \ne x_j$, since otherwise $x_i - x_j = 0$ would be a sum of non-zero elements from two distinct subgroups of the family. $X$ generates $A$, because the $H_i$ do. If $n_1 x_{i_1} + \cdots + n_k x_{i_k} = 0$ with distinct $i_1, \dots, i_k$, the terms lie in distinct subgroups of the family, so each is $0$.

*(iii) implies (i).* Let $X$ be a cyclic basis. The subgroups $\langle x \rangle$, $x \in X$, are cyclic and generate $A$. For distinct $x, x' \in X$ the subgroups $\langle x \rangle$ and $\langle x' \rangle$ are distinct: if they were equal then $x' = nx$ for some integer $n$, and $nx - x' = 0$ would force $x' = 0$. A finite sum of elements from distinct subgroups $\langle x_j \rangle$ has the form $n_1 x_1 + \cdots + n_k x_k$, and if it is $0$ every term is $0$ by (iii). So $A = \bigoplus_{x \in X} \langle x \rangle$.

*(i) implies (ii).* Let $A = \bigoplus_{i \in I} H_i$ with every $H_i$ cyclic. The map from the external direct sum of the groups $H_i$ to $A$ that sends a family $(h_i)$ of finite support to the sum of its non-zero terms is a homomorphism, since $A$ is abelian. It is surjective because the $H_i$ generate $A$, and its kernel is $0$ because a sum of elements from distinct $H_i$ is $0$ only if every term is $0$.

*(ii) implies (i).* In an external direct sum $E = \bigoplus_{i \in I} A_i$ let $A_i'$ be the subgroup of families that are $0$ outside the coordinate $i$; it is isomorphic to $A_i$, hence cyclic. A family of finite support is the sum of its parts in the finitely many $A_i'$ of its support, and a sum of elements of distinct $A_i'$ has these elements as its coordinates, so it is $0$ only if each is $0$. So $E = \bigoplus_i A_i'$. An isomorphism $\varphi : E \to A$ carries the subgroups $A_i'$ to cyclic subgroups $\varphi(A_i')$ of $A$ that generate $A$ and satisfy the same condition on sums, because $\varphi$ is a bijective homomorphism. $\blacksquare$

*Uses.* The notation paragraph on direct sums. In "(i) implies (iii)" one generator is chosen for every summand at once; for an infinite family this is an instance of the axiom of choice ([[grp.order.axiom-of-choice]]). Not Zorn's lemma.
*Packaging.* Direct; a cycle of four implications.

<!-- unit: kind=proof id=grp.abelian.properties-of-sums-of-cyclics.proof-read-off-one-component of=grp.abelian.properties-of-sums-of-cyclics check=attacked -->
**Proof of the theorem on what every direct sum of cyclic groups has.**

*Idea.* Project to one cyclic summand. Whatever is true of $a$ in $A$ (it is killed by $m$, it is $n$ times something) is true of its component in that summand, and in a cyclic group these questions are arithmetic.

Throughout, $A = \bigoplus_{x \in X} \langle x \rangle$ and $\pi_x : A \to \langle x \rangle$ is the projection, a homomorphism (notation paragraph).

*Part 1.* Put $T' = \bigoplus_{x \in X_{\mathrm{fin}}} \langle x \rangle$ and $F = \bigoplus_{x \in X_\infty} \langle x \rangle$, the subgroups generated by the two kinds of summand. Splitting the index set $X$ into $X_{\mathrm{fin}}$ and $X_\infty$ gives $A = T' \oplus F$ (notation paragraph).

*$F$ is free abelian with basis $X_\infty$.* $X_\infty$ generates $F$. If $n_1 x_1 + \cdots + n_k x_k = 0$ with distinct $x_j \in X_\infty$, then every $n_j x_j = 0$ by the property of a cyclic basis, and $n_j = 0$ because $x_j$ has infinite order. So $X_\infty$ is independent, and a basis of $F$ ([[grp.abelian.free-abelian-group]]).

*$T' \subseteq T(A)$.* An element of $T'$ is a finite sum $n_1 x_1 + \cdots + n_k x_k$ with $x_j \in X_{\mathrm{fin}}$, and it is killed by the product of the orders of $x_1, \dots, x_k$.

*$T(A) \subseteq T'$.* Let $a \in T(A)$, with $ma = 0$ for some $m \ge 1$, and write $a = t + f$ with $t \in T'$ and $f \in F$. Then $mt + mf = 0$ with $mt \in T'$ and $mf \in F$, so $mf = 0$ because $T' \cap F = 0$. Write $f = n_1 x_1 + \cdots + n_k x_k$ with distinct $x_j \in X_\infty$. Then $m n_1 x_1 + \cdots + m n_k x_k = 0$, and since $X_\infty$ is independent, $m n_j = 0$ and so $n_j = 0$ for every $j$. Hence $f = 0$ and $a = t \in T'$.

So $T(A) = T'$ and $A = T(A) \oplus F$. If $A$ is torsion-free then $T(A) = 0$ and $A = F$ is free abelian.

*Part 2.* Let $a \ne 0$. Some component of $a$ is not $0$: choose $x \in X$ with $\pi_x(a) = cx \ne 0$, where $c$ is an integer. Suppose $a = nb$ with $b \in A$ and $n \ge 1$, and write $\pi_x(b) = dx$ with $d$ an integer. Applying $\pi_x$ gives

$$cx = n \, \pi_x(b) = nd \, x . \qquad (\ast)$$

*If $x$ has infinite order,* $(\ast)$ gives $c = nd$, so $n$ divides $c$. Here $c \ne 0$, so only finitely many $n \ge 1$ divide $c$, and $a$ is divisible by only finitely many $n$. For instance $n = |c| + 1$ does not divide $c$, and for a prime $p$ the power $p^k$ with $k = v_p(c) + 1$ does not, so $a \notin p^k A$.

*If $x$ has finite order $m$,* take $n = m$: the right side of $(\ast)$ is $d \cdot mx = 0$ and the left side is not. So $a$ is not divisible by $m$.

In both cases some $n$ is found. If $A$ is torsion-free, every $x \in X$ has infinite order, so the first case applies and gives the last statement of part 2.

*Part 3.* Let $D$ be a divisible subgroup of $A$ and $a \in D$. For every $n \ge 1$, $a \in nD \subseteq nA$. By part 2, $a = 0$. So $D = 0$. If $f : E \to A$ is a homomorphism and $E$ is divisible, then $f(E)$ is a divisible subgroup of $A$ (part 1 of [[grp.abelian.divisible-closure]]), so $f(E) = 0$.

*Part 4.* Suppose $A$ is indecomposable. Then $A \ne 0$, so $X$ is not empty. Choose $x \in X$. Splitting $X$ into $\lbrace x \rbrace$ and the rest gives $A = \langle x \rangle \oplus \bigoplus_{x' \ne x} \langle x' \rangle$. The first summand is not $0$, so the second is $0$, which means $X = \lbrace x \rbrace$ (the elements of $X$ are not $0$). So $A = \langle x \rangle$ is cyclic, isomorphic to $\mathbb{Z}$ or to $\mathbb{Z}/m$ with $m > 1$ ([[grp.foundations.cyclic-classification]]). If $m$ is not a power of a prime, write $m = uv$ with $u, v > 1$ coprime (take $u$ to be the largest power of one prime dividing $m$). Then $\mathbb{Z}/m \cong \mathbb{Z}/u \times \mathbb{Z}/v$ ([[grp.products.crt]]), so $A$ is the internal direct sum of two subgroups of orders $u$ and $v$, and is not indecomposable. Hence $m$ is a power $p^k$ of a prime with $k \ge 1$.

Conversely, $\mathbb{Z}$ and $\mathbb{Z}/p^k$ are cyclic, so they are direct sums of cyclic groups, and they are indecomposable by the sufficient condition in [[grp.abelian.indecomposable-group]]. In $\mathbb{Z}$, two subgroups other than $0$ contain non-zero integers $m$ and $n$, and both contain $mn \ne 0$. In a cyclic group of order $p^k$ there is exactly one subgroup of order $p$ ([[grp.foundations.subgroups-of-cyclic]]); a subgroup other than $0$ is cyclic of order $p^j$ with $j \ge 1$ and contains a subgroup of order $p$, which must be that one. So any two subgroups other than $0$ share it. $\blacksquare$

*Uses.* [[grp.abelian.sum-of-cyclic-groups]], [[grp.abelian.free-abelian-group]], [[grp.abelian.divisible-closure]] (part 3 only), [[grp.foundations.cyclic-classification]], [[grp.products.crt]], [[grp.foundations.subgroups-of-cyclic]], [[grp.abelian.indecomposable-group]]. No form of choice.
*Packaging.* Direct, part by part; part 2 by cases on the order of one basis element.

<!-- unit: kind=proof id=grp.abelian.finitely-generated-subgroups-of-q.proof-common-denominator-and-common-multiple of=grp.abelian.finitely-generated-subgroups-of-q check=attacked -->
**Proof of the theorem on subgroups of $\mathbb{Q}$.**

*Idea.* Over a common denominator, finitely many rationals are integer multiples of one fraction, and the integers involved generate a cyclic group. Two non-zero rationals always have a common non-zero multiple.

*Part 1.* Finitely many rationals can be written over one denominator $b \ge 1$ (the product of their denominators will do). So let $x_i = a_i/b$. The map $\mu : \mathbb{Z} \to \mathbb{Q}$, $\mu(n) = n/b$, is a homomorphism, and $\langle x_1, \dots, x_k \rangle$ is the image under $\mu$ of the subgroup $\langle a_1, \dots, a_k \rangle$ of $\mathbb{Z}$. That subgroup is $g\mathbb{Z}$ with $g = \gcd(a_1, \dots, a_k)$: every $a_i$ is a multiple of $g$, and $g$ is an integer combination of the $a_i$ (Bezout's identity; for $g = 0$ all $a_i$ are $0$). So $\langle x_1, \dots, x_k \rangle = \mu(g\mathbb{Z}) = \langle g/b \rangle$.

*Part 2.* Let $H$ and $K$ be subgroups of $\mathbb{Q}$ other than $0$, and take $a/b \in H$ and $c/d \in K$, both non-zero, with integers $a, c \ne 0$ and $b, d \ge 1$. Then

$$ac = bc \cdot \frac{a}{b} \in H \qquad \text{and} \qquad ac = ad \cdot \frac{c}{d} \in K ,$$

and $ac \ne 0$. So $H \cap K \ne 0$. If $S \ne 0$ is a subgroup of $\mathbb{Q}$, any two subgroups of $S$ other than $0$ are such $H$ and $K$, so $S$ is indecomposable by the sufficient condition in [[grp.abelian.indecomposable-group]].

*Part 3.* A cyclic group is finitely generated, and a finitely generated subgroup of $\mathbb{Q}$ is cyclic by part 1. A cyclic group is a direct sum of cyclic groups, with one summand. It remains to show that a subgroup $S$ of $\mathbb{Q}$ that is a direct sum of cyclic groups is cyclic. Let $X$ be a cyclic basis of $S$. If $X$ had two distinct elements $x$ and $x'$, then $\langle x \rangle$ and $\langle x' \rangle$ would be subgroups other than $0$ with $\langle x \rangle \cap \langle x' \rangle = 0$: an element of both is $nx = n'x'$, and $nx - n'x' = 0$ forces $nx = 0$. That contradicts part 2. So $X$ has at most one element, and $S = 0$ or $S = \langle x \rangle$.

*Part 4.* Suppose $S = \langle x \rangle$ with $x \ne 0$ and $pS = S$. Then $x = py$ for some $y \in S$, and $y = kx$ for some integer $k$, so $x = pkx$, that is, $(1 - pk)x = 0$. A product of two non-zero rationals is not $0$, so $pk = 1$, which is impossible for integers with $p \ge 2$. Now $2\mathbb{Q} = \mathbb{Q}$, since $x = 2 \cdot (x/2)$. For $m \ge 2$ let $p$ be a prime dividing $m$; for $x = a/m^k$ in $\mathbb{Z}[1/m]$,

$$\frac{x}{p} = \frac{a \cdot (m/p)}{m^{k+1}} \in \mathbb{Z}[1/m] ,$$

so $x \in p\mathbb{Z}[1/m]$, and $p\mathbb{Z}[1/m] = \mathbb{Z}[1/m]$. $\blacksquare$

*Uses.* Bezout's identity for finitely many integers; [[grp.abelian.sum-of-cyclic-groups]], [[grp.abelian.indecomposable-group]]. Not [[grp.zoo.q-finitely-generated-subgroups-cyclic]], which states part 1. No form of choice.
*Packaging.* Direct in parts 1 and 2; contradiction in parts 3 and 4.

<!-- unit: kind=proof id=grp.abelian.q-not-sum-of-cyclics.proof-no-two-summands of=grp.abelian.q-not-sum-of-cyclics check=attacked -->
**Proof A ($\mathbb{Q}$ cannot be split, so a sum of cyclic groups equal to it would be cyclic).**

*Idea.* Two different summands of a direct sum meet only in $0$, and two non-zero subgroups of $\mathbb{Q}$ never do. So a direct sum of cyclic subgroups inside $\mathbb{Q}$ has at most one summand.

Let $S$ be a subgroup of $\mathbb{Q}$ that is a direct sum of cyclic groups. By part 3 of [[grp.abelian.finitely-generated-subgroups-of-q]], $S$ is cyclic. So a subgroup of $\mathbb{Q}$ that is not cyclic is not a direct sum of cyclic groups: this is part 2 of the theorem. By part 4 of the same theorem $\mathbb{Q}$ is not cyclic, which gives part 1, and $\mathbb{Z}[1/m]$ is not cyclic for $m \ge 2$, which gives the instance named in part 2. $\blacksquare$

*Uses.* [[grp.abelian.finitely-generated-subgroups-of-q]] (parts 2, 3 and 4). Nothing about divisibility by all $n$.
*Packaging.* Contrapositive.

<!-- unit: kind=proof id=grp.abelian.q-not-sum-of-cyclics.proof-an-element-divisible-by-everything of=grp.abelian.q-not-sum-of-cyclics check=attacked -->
**Proof B (in $\mathbb{Q}$ every element is divisible by every $n$; in a sum of cyclic groups only $0$ is).**

*Idea.* Being divisible by every $n$ is a property of an element that every isomorphism preserves. Compare how many elements have it.

Let $A$ be an abelian group with an element $a \ne 0$ that is divisible by every $n \ge 1$ in $A$. If $A$ were a direct sum of cyclic groups, part 2 of [[grp.abelian.properties-of-sums-of-cyclics]] would give an $n \ge 1$ with $a \notin nA$. So $A$ is not a direct sum of cyclic groups: this is part 3 of the theorem. If $A$ has a divisible subgroup $D \ne 0$, any $a \ne 0$ in $D$ is such an element, since $a \in nD \subseteq nA$ for every $n$.

The groups named: $\mathbb{Q}$ is divisible and not $0$, which gives part 1. $\mathbb{Q}/\mathbb{Z}$ and $\mathbb{Z}(p^\infty)$ are divisible ([[grp.abelian.divisible-closure]], [[grp.abelian.subgroups-of-prufer]]) and not $0$. $\mathbb{R}$ is divisible, since $x = n \cdot (x/n)$. In $\mathbb{Q} \oplus \mathbb{Z}$ the subgroup $\mathbb{Q} \oplus 0$ is divisible and not $0$. $\blacksquare$

*Uses.* [[grp.abelian.properties-of-sums-of-cyclics]] (part 2), [[grp.abelian.divisible-group]]. Nothing about subgroups of $\mathbb{Q}$.
*Packaging.* Contradiction.

**Comparing the two proofs.** They have different ideas, and each reaches groups the other does not.

- Proof A uses how the subgroups of $\mathbb{Q}$ sit inside it: any two meet. It never divides. So it applies to every subgroup of $\mathbb{Q}$ that is not cyclic, such as $\mathbb{Z}[1/2]$, in which $1$ is not divisible by $3$. It does not apply to $\mathbb{Q}/\mathbb{Z}$, which is a direct sum of infinitely many subgroups other than $0$.
- Proof B uses one invariant, the set of elements divisible by every $n$, and nothing about subgroups meeting. It applies to every group with a non-zero divisible subgroup, however decomposable. It does not apply to $\mathbb{Z}[1/2]$ as it stands, since there no element other than $0$ is divisible by every $n$. It can be refined for torsion-free groups: by part 2 of [[grp.abelian.properties-of-sums-of-cyclics]] a non-zero element of a torsion-free direct sum of cyclic groups is divisible by only finitely many $n$, and in $\mathbb{Z}[1/2]$ the element $1$ is divisible by every power of $2$. Exercise 17 gives a subgroup $R$ of $\mathbb{Q}$ that is not cyclic and in which, for every prime $p$, no non-zero element is divisible by every power of $p$; there the refinement through powers of one prime fails, and the refinement through infinitely many $n$ still works, because $1$ is divisible in $R$ by every prime.
- Rereading each proof for what it used gives the two general statements: part 2 of the theorem is "what Proof A proves" and part 3 is "what Proof B proves" ([[tech.ask-what-the-proof-used]]).

Exercise 11 gives a third argument for $\mathbb{Q}$, through subgroups of prime index.

<!-- unit: kind=proof id=grp.abelian.torsion-need-not-split.proof-a-complement-would-be-divisible of=grp.abelian.torsion-need-not-split check=attacked -->
**Proof A of the theorem on $P = \prod_p \mathbb{Z}/p\mathbb{Z}$ (a complement of $T$ would be divisible).**

*Idea.* Away from the coordinate $p$, every element of $P$ can be divided by $p$. So modulo the elements of finite support everything is divisible, while in $P$ itself nothing is divisible by every prime. A complement of $T$ would be a copy of $P/T$ inside $P$.

*Part 1.* Let $x \in P$ have finite support and let $m$ be the product of the primes in its support (with $m = 1$ if $x = 0$). Then $(mx)_p = m x_p = 0$ for every $p$: for $p$ in the support because $p \mid m$, and otherwise because $x_p = 0$. So $x \in T$. Conversely let $mx = 0$ with $m \ge 1$. If $p$ is a prime not dividing $m$, then $m x_p = 0$ in $\mathbb{Z}/p\mathbb{Z}$ and $m$ is invertible modulo $p$, so $x_p = 0$. So the support of $x$ lies in the set of primes dividing $m$, which is finite. The elements of finite support form the external direct sum, which is a direct sum of cyclic groups by form (ii) of [[grp.abelian.sum-of-cyclic-groups]].

*Part 2.* If $x = py$ with $y \in P$, then $x_p = p y_p = 0$ in $\mathbb{Z}/p\mathbb{Z}$. So an element with $x_p \ne 0$ is not divisible by $p$. An element other than $0$ has $x_p \ne 0$ for some prime $p$, so it is not divisible by that prime.

*Part 3.* $P/T$ is torsion-free by part 2 of [[grp.abelian.torsion-subgroup]].

*It is not $0$.* Let $u = (1, 1, 1, \dots)$ be the element with every coordinate $1$. Its support is the set of all primes, which is infinite, so $u \notin T$ by part 1.

*It is divisible.* Let $x \in P$ and $n \ge 1$. Define $y \in P$ as follows. For a prime $p$ not dividing $n$, let $n'$ be an integer with $n n' \equiv 1 \pmod p$ and put $y_p = n' x_p$; then $n y_p = x_p$. For a prime $p$ dividing $n$ put $y_p = 0$. Then $x - ny$ has its support among the primes dividing $n$, so it has finite support and lies in $T$ by part 1. Hence $x + T = n(y + T)$ in $P/T$.

*Part 4.* Suppose $P = T \oplus C$ for a subgroup $C$. The map $C \to P/T$, $c \mapsto c + T$, is a homomorphism. It is surjective because every element of $P$ is $t + c$ with $t \in T$, $c \in C$, and $t + c + T = c + T$. Its kernel is $C \cap T = 0$. So $C \cong P/T$, and by part 3, $C$ is divisible and not $0$. Take $c \in C$ with $c \ne 0$. For every prime $p$ there is $c' \in C$ with $pc' = c$; since $c' \in P$, the element $c$ is divisible by $p$ in $P$. So $c$ is a non-zero element of $P$ divisible by every prime, which contradicts part 2.

*The equivalent form.* If $P = T \oplus C$, the projection onto $T$ is a homomorphism $r : P \to T$ that is the identity on $T$. Conversely, if $r : P \to T$ is a homomorphism with $r(t) = t$ for $t \in T$, put $C = \ker r$. For $x \in P$ we have $r(x - r(x)) = r(x) - r(x) = 0$, since $r(x) \in T$; so $x = r(x) + (x - r(x)) \in T + C$. And if $t \in T \cap C$ then $t = r(t) = 0$. So $P = T \oplus C$.

*Part 5.* In $T \oplus (P/T)$ an element $(0, z)$ with $z \ne 0$ is divisible by every prime $p$: $z = pz'$ for some $z' \in P/T$ by part 3, and $(0, z) = p(0, z')$. Such $z$ exists by part 3. An isomorphism $\varphi$ from $T \oplus (P/T)$ to $P$ would carry $(0, z)$ to an element other than $0$ that is divisible by every prime, since $\varphi(pw) = p\varphi(w)$; part 2 says there is none. Finally, if $P$ were a direct sum of cyclic groups, its torsion subgroup $T$ would be a direct summand by part 1 of [[grp.abelian.properties-of-sums-of-cyclics]], contradicting part 4. $\blacksquare$

*Uses.* [[grp.abelian.torsion-subgroup]] (part 2), [[grp.abelian.sum-of-cyclic-groups]], [[grp.abelian.properties-of-sums-of-cyclics]] (part 1, for the last sentence), that there are infinitely many primes, and inverses modulo a prime. In part 3 the element $y$ is given by a rule once $n'$ is taken to be the least positive inverse of $n$ modulo $p$, so no choice is needed.
*Packaging.* Parts 1 to 3 direct; parts 4 and 5 by contradiction.

<!-- unit: kind=proof id=grp.abelian.torsion-need-not-split.proof-follow-one-element-under-a-retraction of=grp.abelian.torsion-need-not-split check=attacked -->
**Proof B of part 4 (follow the element $(1, 1, 1, \dots)$ under a map back to $T$).**

*Idea.* A homomorphism $r : P \to T$ that fixes $T$ must send $u = (1, 1, 1, \dots)$ to an element with only finitely many non-zero coordinates. But at each prime $q$ the coordinate of $r(u)$ can be computed, and it is $1$.

Suppose $r : P \to T$ is a homomorphism with $r(t) = t$ for all $t \in T$. (By the last paragraph of Proof A's part 4, which does not use parts 2 and 3, such an $r$ exists if $T$ is a direct summand.) Let $u = (1, 1, 1, \dots)$. By part 1, $r(u)$ has finite support. There are infinitely many primes, so there is a prime $q$ outside the support of $r(u)$: the coordinate $r(u)_q$ is $0$.

Let $e \in P$ be the element with $e_q = 1$ and all other coordinates $0$. It has finite support, so $e \in T$ and $r(e) = e$. The element $u - e$ has coordinate $0$ at $q$ and coordinate $1$ at every prime $p \ne q$. Define $y \in P$ by $y_q = 0$ and, for $p \ne q$, $y_p = q'$ where $q'$ is the least positive integer with $q q' \equiv 1 \pmod p$. Then $qy = u - e$: at $q$ both sides are $0$, and at $p \ne q$ both are $1$. Hence

$$r(u) = r(e) + r(qy) = e + q \, r(y) .$$

Take coordinates at $q$. The coordinate of $q\,r(y)$ at $q$ is $q \cdot r(y)_q = 0$ in $\mathbb{Z}/q\mathbb{Z}$, and $e_q = 1$. So $r(u)_q = 1 \ne 0$, which contradicts the choice of $q$. Hence no such $r$ exists, and $T$ is not a direct summand of $P$. $\blacksquare$

*Uses.* Part 1 of the theorem (the description of $T$), the equivalence of the two forms of part 4, that there are infinitely many primes. No quotient group, and no form of choice.
*Packaging.* Contradiction.

**Comparing the two proofs.** By the standard of this library they are one idea in two forms. Both turn on the same fact: an element of $P$ whose coordinate at $q$ is $0$ is $q$ times an element of $P$, while multiplication by $q$ kills the coordinate at $q$.

- Proof A packages the fact as "$P/T$ is divisible" and argues with an invariant, the elements divisible by every prime. It yields more: part 3, and with it part 5. It shows the general shape of the obstruction: a torsion subgroup $T$ of a group $G$ with $G/T$ divisible and not $0$ cannot be a summand when $G$ has no non-zero element divisible by all primes.
- Proof B forms no quotient. It follows one explicit element and finds one coordinate that cannot be what it must be. It proves the stronger-looking form of part 4, about maps $r$, directly.

The writer looked for a proof with a different idea and did not find one.

<!-- unit: kind=proof id=grp.abelian.baer-specker.proof-count-modulo-two of=grp.abelian.baer-specker check=attacked -->
**Proof A of the Baer-Specker theorem (count $S$ modulo $2S$). Part 3 rests on a fact this library states without proof.**

*Idea.* A free abelian group $F$ with basis $B$ has at least as many classes modulo $2F$ as $B$ has elements. The subgroup $S$ is too large to have a countable basis and has only countably many classes modulo $2S$.

*Part 1.* A sequence with finitely many non-zero terms is the integer combination $\sum_n x_n e_n$ of the $e_n$, and an integer combination $\sum_n c_n e_n$ is the sequence $(c_1, c_2, \dots)$, which is $0$ only if every $c_n = 0$. So $\lbrace e_n \rbrace$ is a basis of $\Sigma$. The elements of $\Sigma$ are the families $(c_n)$ of integers of finite support indexed by the countable set of positive integers, so $\Sigma$ is countable by (C3). $\Pi$ contains all sequences of $0$s and $1$s, which form a set that is not countable (C4); by (C1), $\Pi$ is not countable.

*Part 2: $S$ is a subgroup containing $\Sigma$.* For $x \in \Pi$ and $k \ge 0$ let $E_k(x)$ be the set of $n$ with $2^k \nmid x_n$; then $x \in S$ exactly when every $E_k(x)$ is finite. The zero sequence is in $S$. $E_k(-x) = E_k(x)$, and $E_k(x + y) \subseteq E_k(x) \cup E_k(y)$, because $2^k$ divides $x_n + y_n$ when it divides both terms. So $S$ is a subgroup. If $x \in \Sigma$, then $E_k(x)$ lies in the support of $x$, which is finite; so $\Sigma \subseteq S$.

*$S$ is not countable.* For a sequence $\varepsilon = (\varepsilon_n)$ of $0$s and $1$s let $x^\varepsilon = (\varepsilon_n 2^n)_n$. Then $2^k$ divides $\varepsilon_n 2^n$ for all $n \ge k$, so $E_k(x^\varepsilon) \subseteq \lbrace 1, \dots, k - 1 \rbrace$ and $x^\varepsilon \in S$. Different $\varepsilon$ give different $x^\varepsilon$. So $S$ contains a copy of the set of (C4), and is not countable by (C1).

*$S = \Sigma + 2S$.* Let $x \in S$. The set $E_1(x)$ of indices $n$ with $x_n$ odd is finite. Let $s$ be the sequence with $s_n = x_n$ for $n \in E_1(x)$ and $s_n = 0$ otherwise; $s \in \Sigma$. Every term of $x - s$ is even; let $y$ be the sequence with $2y = x - s$. For $k \ge 0$, if $2^k \nmid y_n$ then $2^{k+1} \nmid 2y_n = x_n - s_n$, which forces $n \notin E_1(x)$ (there the term is $0$) and then $2^{k+1} \nmid x_n$. So $E_k(y) \subseteq E_{k+1}(x)$, which is finite, and $y \in S$. Hence $x = s + 2y \in \Sigma + 2S$.

*$S/2S$ is countable.* By the last step every coset of $2S$ in $S$ contains an element of $\Sigma$. So $S/2S$ is the image of the countable set $\Sigma$ under $s \mapsto s + 2S$, and is countable by (C1).

*$S$ is not free abelian.* Suppose $S$ has a basis $B$. If $b \ne b'$ are elements of $B$ then $b + 2S \ne b' + 2S$: otherwise $b - b' = 2z$ with $z = \sum_{c \in B} d_c c$, and comparing the coefficients of $b$ in the two expressions $b - b' = \sum_c 2d_c c$ of one element gives $1 = 2d_b$, which no integer $d_b$ satisfies. (This is Step 1 of [[grp.abelian.rank-well-defined.proof-count-f-mod-2f]].) So $b \mapsto b + 2S$ is an injective map from $B$ to the countable set $S/2S$, and $B$ is countable: it is in bijection with a subset of a countable set (C1). Every element of $S$ is an integer combination of $B$, so $S$ is the image of the set of families $(c_b)_{b \in B}$ of finite support, which is countable by (C3). So $S$ is countable by (C1), a contradiction.

*Part 3, given fact (ii).* Suppose $\Pi$ is free abelian. By fact (ii) of the remark in [[grp.abelian.rank-of-free-abelian]], which says that every subgroup of a free abelian group is free abelian, and which this library states without proof, the subgroup $S$ is free abelian. That contradicts part 2. So $\Pi$ is not free abelian. Finally $\Pi$ is torsion-free, since $mx = 0$ with $m \ge 1$ gives $m x_n = 0$ and $x_n = 0$ for every $n$; a torsion-free direct sum of cyclic groups is free abelian (part 1 of [[grp.abelian.properties-of-sums-of-cyclics]]); so $\Pi$ is not a direct sum of cyclic groups. $\blacksquare$ (parts 1 and 2; part 3 subject to fact (ii)).

*Uses.* [[grp.abelian.free-abelian-group]]; (C1), (C3), (C4); for part 3, fact (ii) of [[grp.abelian.rank-of-free-abelian]] (**stated in this library, not proved**; its proof needs a well-ordering of a basis, which is a form of the axiom of choice) and part 1 of [[grp.abelian.properties-of-sums-of-cyclics]]. Parts 1 and 2 use no form of choice.
*Packaging.* Contradiction, twice: once for $S$, once for $\Pi$.

<!-- unit: kind=proof id=grp.abelian.baer-specker.proof-divisible-element-modulo-a-countable-summand of=grp.abelian.baer-specker check=attacked -->
**Proof B of part 3 (a quotient of $\Pi$ that would be free and has an element divisible by every $n$).**

*Idea.* If $\Pi$ had a basis, countably many basis elements would already account for $\Sigma$, and the quotient by what they generate would again be free. But modulo $\Sigma$ a sequence such as $(1!, 2!, 3!, \dots)$ is divisible by every $n$, and a free abelian group has no such element except $0$.

Suppose $\Pi$ has a basis $B$.

*Step 1: a countable part of $B$ that accounts for $\Sigma$.* For each $n \ge 1$ the element $e_n$ is an integer combination of $B$ in exactly one way; let $B_n$ be the finite set of basis elements that occur in it with non-zero coefficient. Let $B_0 = \bigcup_{n \ge 1} B_n$, a countable set by (C2), and $H = \langle B_0 \rangle$. Every $e_n$ lies in $H$, so $\Sigma \subseteq H$. The elements of $H$ are the integer combinations of the countable set $B_0$, so $H$ is countable by (C3) and (C1).

*Step 2: $\Pi/H$ is free abelian.* Let $K = \langle B \setminus B_0 \rangle$. Splitting the basis $B$ into $B_0$ and $B \setminus B_0$ gives $\Pi = H \oplus K$ (notation paragraph, applied to the subgroups $\langle b \rangle$, $b \in B$). The set $B \setminus B_0$ generates $K$ and is independent, being part of a basis; so $K$ is free abelian. The map $K \to \Pi/H$, $c \mapsto c + H$, is a homomorphism; it is surjective because $\Pi = H + K$, and injective because $K \cap H = 0$. So $\Pi/H \cong K$.

*Step 3: an element outside $H$.* For a sequence $\varepsilon = (\varepsilon_n)$ of $0$s and $1$s let $x^\varepsilon = (\varepsilon_n \, n!)_n \in \Pi$. Different $\varepsilon$ give different $x^\varepsilon$, so the set of all $x^\varepsilon$ is not countable, by (C4). $H$ is countable. So some $x = x^\varepsilon$ is not in $H$ (otherwise the set of all $x^\varepsilon$ would be a subset of $H$, hence countable by (C1)).

*Step 4: $x + H$ is divisible by every $n$ in $\Pi/H$.* Let $n \ge 1$. Let $s = (x_1, \dots, x_{n-1}, 0, 0, \dots) \in \Sigma$. For $j \ge n$ the integer $n$ divides $j!$, so $x_j = \varepsilon_j \, j!$ is a multiple of $n$; define $y \in \Pi$ by $y_j = 0$ for $j < n$ and $y_j = x_j/n$ for $j \ge n$. Then $x = s + ny$, and $s \in \Sigma \subseteq H$. So $x + H = n(y + H)$.

*Step 5: the contradiction.* By Step 3, $x + H \ne 0$ in $\Pi/H$; by Step 4 it is divisible by every $n \ge 1$ in $\Pi/H$. The isomorphism of Step 2 carries it to an element of $K$ that is not $0$ and is divisible by every $n \ge 1$ in $K$. But $K$ is free abelian, hence a direct sum of cyclic groups, and part 2 of [[grp.abelian.properties-of-sums-of-cyclics]] says that such an element does not exist. So $\Pi$ has no basis. $\blacksquare$

*Uses.* [[grp.abelian.free-abelian-group]], [[grp.abelian.properties-of-sums-of-cyclics]] (part 2); (C1) to (C4). **Not** fact (ii) of [[grp.abelian.rank-of-free-abelian]], and not Zorn's lemma. (C2), that a union of a sequence of finite sets is countable, is here applied to finite sets of sequences of integers; these can each be listed by a fixed rule (compare sequences at the first term where they differ), so no choice is needed for it.
*Packaging.* Contradiction.

**Comparing the two proofs of part 3.** They have different ideas.

- Proof A reduces modulo $2$ and counts. It needs a subgroup, because $\Pi/2\Pi$ itself is not countable and gives no contradiction; and to return from the subgroup to $\Pi$ it needs the theorem that subgroups of free abelian groups are free, which for infinite bases this library only states. What it proves in full is that the subgroup $S$ is not free.
- Proof B uses divisibility, the invariant of Proof B for $\mathbb{Q}$, in a quotient. It needs no theorem about subgroups, because a quotient of a free abelian group by the subgroup generated by part of a basis is visibly free. It is complete, and it is the argument that generalises: Exercise 18 gives a third proof, through homomorphisms to $\mathbb{Z}$, which begins with the same countable set $B_0$.
- Both use that $\Pi$ is not countable while $\Sigma$ is; neither works for $\Sigma$, which is free.

## Examples and false neighbours

<!-- unit: kind=example id=grp.abelian.eg-subgroups-of-q-not-isomorphic check=attacked -->
**Example (five subgroups of $\mathbb{Q}$, no two isomorphic).** Consider $\mathbb{Z}$, $\mathbb{Z}[1/2]$, $\mathbb{Z}[1/3]$, $\mathbb{Z}[1/6]$ and $\mathbb{Q}$. All five are torsion-free, in each any two elements lie in a cyclic subgroup, and each is indecomposable (part 2 of [[grp.abelian.finitely-generated-subgroups-of-q]]). So neither element orders nor decompositions tell them apart. What does is the set of primes $p$ for which multiplication by $p$ is surjective.

For an abelian group $A$ let $\pi(A)$ be the set of primes $p$ with $pA = A$. An isomorphism $\varphi : A \to B$ satisfies $\varphi(pA) = p\varphi(A) = pB$, so $\pi(A) = \pi(B)$, and also $A/pA \cong B/pB$ for every prime $p$.

Let $A = \mathbb{Z}[1/m]$ with $m \ge 1$, and let $p$ be a prime.

- If $p$ divides $m$, then $pA = A$: this was shown in the proof of part 4 of [[grp.abelian.finitely-generated-subgroups-of-q]].
- If $p$ does not divide $m$, then $1 \notin pA$: an equation $1 = p \cdot a/m^k$ gives $m^k = pa$, so $p$ divides $m$. Moreover $A/pA$ has exactly $p$ elements. The homomorphism $\mathbb{Z} \to A/pA$, $c \mapsto c + pA$, has kernel $p\mathbb{Z}$: if $c = p \cdot a/m^k$ then $m^k c = pa$, and $p \mid c$ because $p \nmid m$. It is surjective: given $a/m^k$, choose an integer $w$ with $w m^k \equiv 1 \pmod p$; then $a/m^k - wa = a(1 - w m^k)/m^k$ is $p$ times the element $a \cdot \tfrac{1 - w m^k}{p} / m^k$ of $A$. So $A/pA \cong \mathbb{Z}/p\mathbb{Z}$ ([[grp.homs.first-isomorphism]]).

In $\mathbb{Q}$ every element is divisible by every prime. This gives the table.

| Group $A$ | $\pi(A)$ | order of $A/2A$ | order of $A/3A$ | order of $A/5A$ |
|---|---|---|---|---|
| $\mathbb{Z}$ | no primes | $2$ | $3$ | $5$ |
| $\mathbb{Z}[1/2]$ | $2$ | $1$ | $3$ | $5$ |
| $\mathbb{Z}[1/3]$ | $3$ | $2$ | $1$ | $5$ |
| $\mathbb{Z}[1/6]$ | $2$ and $3$ | $1$ | $1$ | $5$ |
| $\mathbb{Q}$ | all primes | $1$ | $1$ | $1$ |

The five sets $\pi(A)$ are different, so no two of the groups are isomorphic. In particular $\mathbb{Z}[1/2] \not\cong \mathbb{Z}[1/3]$: in the first every element is twice another, and in the second $1$ is not, since $\tfrac12 = a/3^k$ would give $3^k = 2a$.

The invariant $\pi$ does not decide isomorphism among all subgroups of $\mathbb{Q}$: Exercise 17 gives a subgroup $R$ with $\pi(R)$ empty that is not isomorphic to $\mathbb{Z}$. *Stated, not proved:* a complete invariant exists (the type of the group, a theorem of Baer); the subgroups of $\mathbb{Q}$ as sets, not up to isomorphism, are listed in [[grp.zoo.q-subgroup-classification]].

<!-- unit: kind=example id=grp.abelian.eg-dividing-modulo-finite-support check=attacked,script -->
**Example (dividing $(1, 1, 1, \dots)$ by $6$ in $\prod_p \mathbb{Z}/p\mathbb{Z}$, up to finite support).** Let $P$ and $T$ be as in [[grp.abelian.torsion-need-not-split]] and $u = (1, 1, 1, \dots)$. In $P$ itself $u$ is not divisible by $2$, nor by any prime (part 2 of the theorem). Modulo $T$ it is divisible by $6$. Following the proof of part 3 with $n = 6$: put $y_2 = y_3 = 0$, and for $p \ge 5$ let $y_p$ be the inverse of $6$ modulo $p$:

$$y_5 = 1 , \quad y_7 = 6 , \quad y_{11} = 2 , \quad y_{13} = 11 , \quad y_{17} = 3 , \quad \dots$$

since $6 \cdot 1 = 6 \equiv 1 \pmod 5$, $6 \cdot 6 = 36 \equiv 1 \pmod 7$, $6 \cdot 2 = 12 \equiv 1 \pmod{11}$, $6 \cdot 11 = 66 \equiv 1 \pmod{13}$ and $6 \cdot 3 = 18 \equiv 1 \pmod{17}$. Then $u - 6y$ has coordinate $1$ at $p = 2$ and at $p = 3$ and coordinate $0$ at every other prime. It has finite support, and its order is $6$. So $u + T = 6(y + T)$ in $P/T$.

The element $y$ is not the only choice: $y_2$ and $y_3$ may be anything, and all choices give the same class $y + T$, as they must, since $P/T$ is torsion-free and division in a torsion-free group is unique when it is possible.

<!-- unit: kind=example id=grp.abelian.eg-infinite-sums-of-cyclics check=attacked -->
**Example (direct sums of cyclic groups that are not finitely generated).** The definition does not ask for finitely many summands, and these groups are direct sums of cyclic groups without being finitely generated.

- $\Sigma = \bigoplus_{n \ge 1} \mathbb{Z}$, the sequences of integers of finite support: free abelian with basis $\lbrace e_n \rbrace$.
- The multiplicative group $\mathbb{Q}_{>0}$ of positive rationals: free abelian with the primes as a basis, by unique factorisation (Exercise 16 of lesson 09, `x.grp.abelian.free-abelian.16`).
- $\bigoplus_{n \ge 2} \mathbb{Z}/n\mathbb{Z}$: a torsion group with elements of every finite order, in which, unlike $\mathbb{Q}/\mathbb{Z}$, a non-zero element is never divisible by every $n$.
- The torsion subgroup $\bigoplus_p \mathbb{Z}/p\mathbb{Z}$ of $\prod_p \mathbb{Z}/p\mathbb{Z}$ (part 1 of [[grp.abelian.torsion-need-not-split]]).
- Any infinite abelian group $E$ with $pE = 0$ for a prime $p$ ([[grp.order.eg-elementary-abelian-is-a-sum]], proved there with Zorn's lemma).

None is finitely generated: finitely many elements involve only finitely many summands, so they generate a subgroup of the sum of those summands, which is not the whole group when infinitely many summands are not $0$.

<!-- unit: kind=false-statement id=grp.abelian.false-every-abelian-group-sum-of-cyclics check=attacked -->
**False: "every abelian group is a direct sum of cyclic groups."**

*Why it is tempting.* It is true for every finitely generated abelian group ([[grp.abelian.finitely-generated-structure]]), and every abelian group is the union of its finitely generated subgroups. One expects to decompose each finitely generated subgroup and let the decompositions grow with the subgroup.

*Witness.* $\mathbb{Q}$ ([[grp.abelian.q-not-sum-of-cyclics]], two proofs). Torsion witnesses: $\mathbb{Q}/\mathbb{Z}$ and $\mathbb{Z}(p^\infty)$ (part 3 of the same theorem). A witness with no element other than $0$ divisible by every $n$: $\mathbb{Z}[1/2]$ (part 2), or $\prod_p \mathbb{Z}/p\mathbb{Z}$ (part 5 of [[grp.abelian.torsion-need-not-split]]).

*Where the tempting argument fails.* At "let the decompositions grow". If $H \le H'$ are finitely generated, a decomposition of $H$ into cyclic summands need not be part of any decomposition of $H'$, because $H$ need not be a direct summand of $H'$. In $\mathbb{Q}$ take $H = \langle 1/n! \rangle$ and $H' = \langle 1/(n+1)! \rangle$. Both are infinite cyclic, $H$ has index $n + 1$ in $H'$, and an infinite cyclic group is indecomposable, so its only direct summands are $0$ and itself. Each time the subgroup grows the old generator must be thrown away, and in the union nothing is left. Exercise 9 is this failure in the form of a proof with one wrong step.

<!-- unit: kind=false-statement id=grp.abelian.false-indecomposable-is-cyclic check=attacked -->
**False: "an indecomposable abelian group is cyclic, of infinite or prime power order."**

*Why it is tempting.* For finitely generated groups it is true: such a group is a direct sum of cyclic groups, and part 4 of [[grp.abelian.properties-of-sums-of-cyclics]] applies. The indecomposable finite abelian groups are exactly the cyclic groups of prime power order, the building blocks of [[grp.abelian.finite-structure]].

*Witnesses.* $\mathbb{Q}$, and every subgroup of $\mathbb{Q}$ that is not cyclic, such as $\mathbb{Z}[1/2]$: indecomposable by part 2 of [[grp.abelian.finitely-generated-subgroups-of-q]], not cyclic by part 4. A torsion witness: $\mathbb{Z}(p^\infty)$. Its subgroups form a chain (part 3 of [[grp.abelian.subgroups-of-prufer]]), so of two subgroups other than $0$ one contains the other and their intersection is not $0$; and it is not cyclic, since it is infinite and every element has finite order, while an infinite cyclic group is isomorphic to $\mathbb{Z}$.

*Where the tempting argument fails.* The argument for finitely generated groups starts from a decomposition into cyclic summands and observes that an indecomposable group can have only one summand. For a group that is not finitely generated there may be no such decomposition to start from. Indecomposable groups are the pieces that cannot be split further; they are not always cyclic, and (stated, not proved) not every abelian group is a direct sum of indecomposable groups either.

<!-- unit: kind=false-statement id=grp.abelian.false-torsion-subgroup-is-a-summand check=attacked -->
**False: "the torsion subgroup of an abelian group is a direct summand."**

*Why it is tempting.* It is true for finitely generated groups (part 1 of [[grp.abelian.finitely-generated-structure]]), for divisible groups ([[grp.abelian.divisible-structure]]) and for direct sums of cyclic groups (part 1 of [[grp.abelian.properties-of-sums-of-cyclics]]). And $G/T(G)$ is always torsion-free, so the torsion and the torsion-free part of $G$ look separable.

*Witness.* $P = \prod_p \mathbb{Z}/p\mathbb{Z}$, by part 4 of [[grp.abelian.torsion-need-not-split]]. Exercise 14 gives a second witness, $\prod_{n \ge 1} \mathbb{Z}/2^n\mathbb{Z}$, in which every torsion element has order a power of $2$.

*Where the tempting argument fails.* For a finitely generated group the complement of $T(G)$ is the image of a section $s : G/T(G) \to G$ of the quotient map, and the section exists because $G/T(G)$ is free: one lifts a basis ([[grp.abelian.surjection-onto-free-splits]]). That step uses "finitely generated and torsion-free implies free" (part 3 of [[grp.abelian.torsion-subgroup]]). For $P$ the quotient $P/T$ is torsion-free and as far from free as possible: it is divisible. A section $s : P/T \to P$ would be an injective homomorphism from a non-zero divisible group to $P$; its image would be a non-zero divisible subgroup of $P$, and $P$ has no element other than $0$ divisible by every prime.

<!-- unit: kind=false-statement id=grp.abelian.false-product-of-cyclic-groups-is-sum-of-cyclics check=attacked -->
**False: "a direct product of cyclic groups is a direct sum of cyclic groups."**

*Why it is tempting.* For finitely many factors the direct product and the external direct sum are the same group. The notations $\prod$ and $\bigoplus$ differ by one condition, finite support, that looks like a technicality.

*Witnesses.* $\prod_p \mathbb{Z}/p\mathbb{Z}$ is not a direct sum of cyclic groups (part 5 of [[grp.abelian.torsion-need-not-split]], proved in full). $\mathbb{Z}^{\mathbb{N}}$ is not a direct sum of cyclic groups ([[grp.abelian.baer-specker]], part 3, by Proof B).

*Where the tempting argument fails.* The coordinate subgroups of an infinite product generate only the elements of finite support. The element $(1, 1, 1, \dots)$ is not a finite sum of elements of coordinate subgroups, so the coordinate subgroups do not give a decomposition of the product, and the two theorems say that no other family of cyclic subgroups does.

<!-- unit: kind=false-statement id=grp.abelian.false-quotient-of-sum-of-cyclics-is-sum-of-cyclics check=attacked -->
**False: "a quotient of a direct sum of cyclic groups is a direct sum of cyclic groups."**

*Why it is tempting.* A quotient of a cyclic group is cyclic, and a quotient of a finitely generated abelian group is finitely generated, hence again a direct sum of cyclic groups.

*Witness.* Let $\Sigma = \bigoplus_{n \ge 1} \mathbb{Z}$ with basis $\lbrace e_n \rbrace$ and let $f : \Sigma \to \mathbb{Q}$ be the homomorphism with $f(e_n) = 1/n!$ ([[grp.abelian.free-abelian-universal-property]]). It is surjective: a rational $a/b$ with $b \ge 1$ equals $a(b-1)!/b! = f(a(b-1)!\,e_b)$. So $\mathbb{Q} \cong \Sigma/\ker f$ ([[grp.homs.first-isomorphism]]) is a quotient of a free abelian group, and $\mathbb{Q}$ is not a direct sum of cyclic groups.

*Where the tempting argument fails.* The quotient of $\bigoplus_n H_n$ by a subgroup $K$ is the direct sum of the quotients $H_n/(K \cap H_n)$ only if $K$ is the direct sum of the subgroups $K \cap H_n$. Here $K = \ker f$ contains $e_n - (n+1)e_{n+1}$ for every $n$, so $K \ne 0$; but $K \cap \langle e_n \rangle = 0$ for every $n$, because $f(ce_n) = c/n!$ is $0$ only for $c = 0$. A subgroup of a direct sum need not be the sum of its intersections with the summands ([[grp.abelian.false-subgroup-is-product-of-intersections]]).

<!-- unit: kind=false-statement id=grp.abelian.false-no-divisible-element-means-sum-of-cyclics check=attacked -->
**False: "an abelian group in which no element other than $0$ is divisible by every $n \ge 1$ is a direct sum of cyclic groups."**

*Why it is tempting.* It is the converse of part 2 of [[grp.abelian.properties-of-sums-of-cyclics]], and divisibility is what went wrong in $\mathbb{Q}$, $\mathbb{Q}/\mathbb{Z}$ and $\mathbb{Z}(p^\infty)$. By the theorem on divisible and reduced parts ([[grp.abelian.divisible-and-reduced-parts]]) every abelian group is a divisible group plus a group with no divisible subgroup other than $0$, and one might hope that the second part is always a direct sum of cyclic groups.

*Witnesses.* $\mathbb{Z}[1/2]$: a non-zero element $a/2^k$ is not divisible by $3^j$ once $3^j \nmid a$, since $a/2^k = 3^j \cdot c/2^l$ gives $2^l a = 3^j 2^k c$ and so $3^j \mid a$; and $\mathbb{Z}[1/2]$ is not a direct sum of cyclic groups (part 2 of [[grp.abelian.q-not-sum-of-cyclics]]). $\prod_p \mathbb{Z}/p\mathbb{Z}$: parts 2 and 5 of [[grp.abelian.torsion-need-not-split]]. $\mathbb{Z}^{\mathbb{N}}$: a sequence with $x_n \ne 0$ is not divisible by $|x_n| + 1$, and the group is not free.

*Where the tempting argument fails.* "No element divisible by every $n$" only excludes one obstruction. The three witnesses fail for three other reasons: $\mathbb{Z}[1/2]$ cannot be split at all and is not cyclic; in $\prod_p \mathbb{Z}/p\mathbb{Z}$ the torsion subgroup does not split off; $\mathbb{Z}^{\mathbb{N}}$ has a quotient with elements divisible by every $n$ where quotienting a free abelian group by the subgroup generated by a subset of a basis would give a free abelian quotient.

## Exercises

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each subgroup of $\mathbb{Q}$, find a single rational that generates it.

(a) $\langle \tfrac34, \tfrac56 \rangle$.
(b) $\langle \tfrac43, \tfrac{10}{9} \rangle$.
(c) $\langle \tfrac{6}{35}, \tfrac{9}{14}, \tfrac57 \rangle$.

Then decide whether $\tfrac18$ lies in the subgroup of (a).

<details>
<summary>Solution</summary>

**Answer.** (a) $\tfrac1{12}$. (b) $\tfrac29$. (c) $\tfrac1{70}$. And $\tfrac18 \notin \langle \tfrac1{12} \rangle$. (In each case the negative of the generator is the only other correct answer.)

By part 1 of [[grp.abelian.finitely-generated-subgroups-of-q]], write the generators over a common denominator $b$ and take the greatest common divisor of the numerators.

(a) $\tfrac34 = \tfrac{9}{12}$ and $\tfrac56 = \tfrac{10}{12}$, with $\gcd(9, 10) = 1$. Indeed $\tfrac56 - \tfrac34 = \tfrac1{12}$.

(b) $\tfrac43 = \tfrac{12}{9}$ and $\tfrac{10}{9}$, with $\gcd(12, 10) = 2$. Indeed $\tfrac43 - \tfrac{10}{9} = \tfrac29$, and $\tfrac43 = 6 \cdot \tfrac29$, $\tfrac{10}{9} = 5 \cdot \tfrac29$.

(c) Over the denominator $70$: $\tfrac{6}{35} = \tfrac{12}{70}$, $\tfrac{9}{14} = \tfrac{45}{70}$, $\tfrac57 = \tfrac{50}{70}$, and $\gcd(12, 45, 50) = 1$. Indeed $50 - 45 = 5$, $12 - 2 \cdot 5 = 2$, $5 - 2 \cdot 2 = 1$, so $\tfrac1{70} = 5 \cdot \tfrac{50}{70} - 5 \cdot \tfrac{45}{70} - 2 \cdot \tfrac{12}{70}$.

A cyclic subgroup $\langle x \rangle$ of $\mathbb{Q}$ with $x \ne 0$ has exactly the generators $x$ and $-x$, as $kx$ generates only if $x = l k x$ for some integer $l$, that is $lk = 1$.

$\tfrac18 = k \cdot \tfrac1{12}$ would need $k = \tfrac{12}{8} = \tfrac32$, not an integer.

**Techniques.** None from the registry. The solution applies part 1 of the theorem, which is the Euclidean algorithm on the numerators.

**Where else.** [[grp.zoo.q-finitely-generated-subgroups-cyclic]]; the same reduction to a subgroup of $\mathbb{Z}$ shows that a finitely generated subgroup of $\mathbb{Q}$ is free of rank at most $1$ in [[grp.abelian.eg-q-has-no-basis]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $G = \mathbb{Z}/12 \times \mathbb{Z}/18 \times \mathbb{Z}/20$.

(a) Write $G$ as a direct sum of indecomposable groups. How many summands are there, and could a different decomposition into indecomposable groups have a different number?
(b) What is the least number of summands in a decomposition of $G$ into cyclic groups other than $0$, indecomposable or not?

<details>
<summary>Solution</summary>

**Answer.** (a) Six: $G \cong \mathbb{Z}/4 \oplus \mathbb{Z}/4 \oplus \mathbb{Z}/2 \oplus \mathbb{Z}/3 \oplus \mathbb{Z}/9 \oplus \mathbb{Z}/5$, and every decomposition into indecomposable groups has six summands. (b) Three: $G \cong \mathbb{Z}/2 \oplus \mathbb{Z}/12 \oplus \mathbb{Z}/180$.

(a) By the Chinese remainder theorem ([[grp.products.crt]]), $\mathbb{Z}/12 \cong \mathbb{Z}/4 \times \mathbb{Z}/3$, $\mathbb{Z}/18 \cong \mathbb{Z}/2 \times \mathbb{Z}/9$ and $\mathbb{Z}/20 \cong \mathbb{Z}/4 \times \mathbb{Z}/5$. The six factors are cyclic of prime power order, so they are indecomposable (part 4 of [[grp.abelian.properties-of-sums-of-cyclics]]).

Now let $G = D_1 \oplus \cdots \oplus D_r$ be any decomposition into indecomposable subgroups. Each $D_i$ is finite, so it is a direct sum of cyclic groups ([[grp.abelian.finite-structure]]), and being indecomposable it is cyclic of prime power order (part 4 again). The uniqueness half of [[grp.abelian.finite-structure]] says that the prime powers occurring in such a decomposition, counted with repetition, are determined by $G$: they are $4, 4, 2, 3, 9, 5$. So $r = 6$.

(b) Group the prime powers into invariant factors ([[grp.abelian.invariant-factors]]): the largest power of each prime together, then the next largest, and so on. $4 \cdot 9 \cdot 5 = 180$, $4 \cdot 3 = 12$, $2$. So $G \cong \mathbb{Z}/2 \oplus \mathbb{Z}/12 \oplus \mathbb{Z}/180$, with three summands (and $2 \cdot 12 \cdot 180 = 4320 = 12 \cdot 18 \cdot 20$). Fewer is impossible: in a direct sum of $k$ cyclic groups the elements $x$ with $2x = 0$ number at most $2^k$, since a cyclic group has at most two of them and the condition is tested summand by summand; and $G$ has $2 \cdot 2 \cdot 2 = 8$ such elements, two in each of the three factors $\mathbb{Z}/12$, $\mathbb{Z}/18$, $\mathbb{Z}/20$. So $k \ge 3$.

**Techniques.** [[tech.argue-one-prime-at-a-time]] (the prime power factors), [[tech.study-the-nth-power-map]] (counting $G[2]$ for the lower bound).

**Where else.** [[grp.abelian.elementary-divisors]]; [[grp.abelian.size-of-killed-subgroup]]; the count of generators in [[grp.abelian.generators-and-invariant-factors]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.03 form=true-false marking=rule level=1 check=attacked -->
**Exercise 3.** Which of these groups are direct sums of cyclic groups? Give a reason for each.

(a) $\mathbb{Z} \times \mathbb{Z}/4 \times \mathbb{Q}$.
(b) The positive rationals $\mathbb{Q}_{>0}$ under multiplication.
(c) $\mathbb{Q}/\mathbb{Z}$.
(d) $\bigoplus_{n \ge 2} \mathbb{Z}/n\mathbb{Z}$.
(e) $\mathbb{Z}[1/2]$.
(f) The non-zero rationals $\mathbb{Q}^\times$ under multiplication.
(g) $\mathbb{Z}[1/2] / \mathbb{Z}$.

<details>
<summary>Solution</summary>

**Answer.** (a) No. (b) Yes. (c) No. (d) Yes. (e) No. (f) Yes. (g) No.

(a) The element $(0, 0, 1)$ is not $0$ and is divisible by every $n \ge 1$: $(0, 0, 1) = n \cdot (0, 0, 1/n)$. By part 3 of [[grp.abelian.q-not-sum-of-cyclics]] the group is not a direct sum of cyclic groups.

(b) Every positive rational is a product of integer powers of primes in exactly one way, apart from the order of the factors. Written multiplicatively this says that the primes form a basis: $\mathbb{Q}_{>0}$ is free abelian on the set of primes, the direct sum of the infinite cyclic groups $\lbrace p^k : k \in \mathbb{Z} \rbrace$.

(c) $\mathbb{Q}/\mathbb{Z}$ is divisible, as a quotient of $\mathbb{Q}$, and not $0$; part 3 of the theorem applies.

(d) It is an external direct sum of cyclic groups: form (ii) of [[grp.abelian.sum-of-cyclic-groups]].

(e) It is a subgroup of $\mathbb{Q}$ that is not cyclic (part 4 of [[grp.abelian.finitely-generated-subgroups-of-q]], as $2\mathbb{Z}[1/2] = \mathbb{Z}[1/2]$), so it is not a direct sum of cyclic groups (part 2 of [[grp.abelian.q-not-sum-of-cyclics]]).

(f) Every non-zero rational is $\pm 1$ times a positive rational in exactly one way, so $\mathbb{Q}^\times$ is the internal direct product of $\lbrace 1, -1 \rbrace$, cyclic of order $2$, and $\mathbb{Q}_{>0}$. With (b), the set consisting of $-1$ and the primes is a cyclic basis.

(g) This is the Prüfer group $\mathbb{Z}(2^\infty)$, which is divisible and not $0$ ([[grp.abelian.subgroups-of-prufer]]).

**Techniques.** [[tech.distinguish-by-an-invariant]] in (a), (c), (g): the presence of a non-zero element divisible by every $n$. [[tech.test-against-infinite-groups]] throughout.

**Where else.** Part (b) is `x.grp.abelian.free-abelian.16`; the same invariant separates $\mathbb{Q}$ from $\mathbb{Q}_{>0}$ there. [[grp.abelian.false-torsion-free-is-free]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.04 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 4.** In $P = \prod_p \mathbb{Z}/p\mathbb{Z}$ let $x$ be the element with $x_p = 2$ for every odd prime $p$ and $x_2 = 1$. Let $y \in P$ be the element with $y_2 = y_5 = 0$ for which $x - 10y$ has coordinate $0$ at every prime other than $2$ and $5$. Find $y_3, y_7, y_{11}, y_{13}$. What are the support and the order of $x - 10y$?

<details>
<summary>Solution</summary>

**Answer.** $y_3 = 2$, $y_7 = 3$, $y_{11} = 9$, $y_{13} = 8$. The support of $x - 10y$ is $\lbrace 2, 5 \rbrace$ and its order is $10$.

At a prime $p$ not dividing $10$ the coordinate of $x - 10y$ is $0$ exactly when $10 y_p = 2$ in $\mathbb{Z}/p\mathbb{Z}$, that is, $5 y_p = 1$ (as $2$ is invertible modulo an odd prime). So $y_p$ is the inverse of $5$ modulo $p$, and there is exactly one such $y$. The inverses of $5$: modulo $3$, $5 \cdot 2 = 10 \equiv 1$; modulo $7$, $5 \cdot 3 = 15 \equiv 1$; modulo $11$, $5 \cdot 9 = 45 \equiv 1$; modulo $13$, $5 \cdot 8 = 40 \equiv 1$. At $p = 2$ and $p = 5$ the coordinate of $10y$ is $0$ whatever $y_p$ is, which is why $y_2$ and $y_5$ had to be prescribed.

Then $x - 10y$ has coordinate $x_2 = 1$ at $2$, coordinate $x_5 = 2$ at $5$, and $0$ elsewhere. Its coordinate at $2$ has order $2$ and its coordinate at $5$ has order $5$, so it is killed by $m$ exactly when $2 \mid m$ and $5 \mid m$: its order is $10$.

**Techniques.** [[tech.work-in-a-quotient]] (the equation $x = 10y$ holds modulo the elements of finite support, not in $P$), [[tech.argue-one-prime-at-a-time]].

**Where else.** [[grp.abelian.eg-dividing-modulo-finite-support]]; the same division coordinate by coordinate shows that $q$ acts bijectively on a $p$-primary group in part 4 of [[grp.abelian.divisible-closure]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.05 form=true-false marking=rule level=2 check=attacked -->
**Exercise 5.** True or false? Give a proof or a witness for each.

(a) Every subgroup of $\mathbb{Q}$ other than $0$ is indecomposable.
(b) Every quotient of $\mathbb{Q}$ other than $0$ is indecomposable.
(c) $\mathbb{Z}(p^\infty)$ is indecomposable, for every prime $p$.
(d) If every proper subgroup of an abelian group $A \ne 0$ is cyclic, then $A$ is indecomposable.
(e) Every indecomposable direct summand of $\mathbb{Q}/\mathbb{Z}$ is equal to $\mathbb{Z}(p^\infty)$ for some prime $p$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False. (e) True.

(a) Part 2 of [[grp.abelian.finitely-generated-subgroups-of-q]].

(b) $\mathbb{Q}/\mathbb{Z}$ is the internal direct sum of its primary components $\mathbb{Z}(p^\infty)$ ([[grp.abelian.torsion-primary-decomposition]], [[grp.abelian.eg-q-mod-z-into-prufer-groups]]). Splitting the primes into $\lbrace 2 \rbrace$ and the odd primes gives $\mathbb{Q}/\mathbb{Z} = \mathbb{Z}(2^\infty) \oplus \bigoplus_{p \text{ odd}} \mathbb{Z}(p^\infty)$, and both summands are not $0$: they contain $\overline{1/2}$ and $\overline{1/3}$.

(c) The subgroups of $\mathbb{Z}(p^\infty)$ form a chain (part 3 of [[grp.abelian.subgroups-of-prufer]]). Of two subgroups other than $0$ one contains the other, so their intersection is the smaller one, not $0$. The sufficient condition of [[grp.abelian.indecomposable-group]] applies.

(d) $A = \mathbb{Z}/2 \times \mathbb{Z}/2$: its proper subgroups have order $1$ or $2$ and are cyclic, and $A$ is the direct sum of two subgroups of order $2$. (Also $\mathbb{Z}/6 \cong \mathbb{Z}/2 \times \mathbb{Z}/3$.)

(e) Let $D$ be an indecomposable direct summand of $\mathbb{Q}/\mathbb{Z}$.

*$D$ is divisible.* Let $\pi : \mathbb{Q}/\mathbb{Z} \to D$ be the projection belonging to a decomposition $\mathbb{Q}/\mathbb{Z} = D \oplus K$. It is a surjective homomorphism from a divisible group, so $D$ is divisible (part 1 of [[grp.abelian.divisible-closure]]).

*$D$ lies in one primary component.* $D$ is a torsion group, so it is the internal direct sum of its primary components $D_p = D \cap \mathbb{Z}(p^\infty)$ (parts 1 and 2 of [[grp.abelian.torsion-primary-decomposition]]). $D \ne 0$, so $D_p \ne 0$ for some $p$; then $D = D_p \oplus \bigoplus_{q \ne p} D_q$, and since $D$ is indecomposable the second summand is $0$. So $D = D_p \le \mathbb{Z}(p^\infty)$.

*$D$ is all of it.* $D$ is a divisible subgroup of $\mathbb{Z}(p^\infty)$ other than $0$, and the only divisible subgroups of $\mathbb{Z}(p^\infty)$ are $0$ and the whole group (part 3 of [[grp.abelian.subgroups-of-prufer]]). So $D = \mathbb{Z}(p^\infty)$.

**Techniques.** [[tech.argue-one-prime-at-a-time]] in (b) and (e); [[tech.project-onto-a-factor]] in (e); [[tech.search-the-small-groups-first]] in (d).

**Where else.** [[grp.abelian.divisible-structure]], where the summands $\mathbb{Z}(p^\infty)$ of a divisible torsion group are produced; [[grp.abelian.false-indecomposable-is-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.06 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 6.** For each description give an abelian group that fits it, or show that none exists.

(a) Not cyclic, with every finitely generated subgroup cyclic, and with an element of order $2$.
(b) Torsion-free, with $2A = A$ and $3A \ne A$.
(c) A direct sum of cyclic groups that is not finitely generated, is not a torsion group and is not torsion-free.
(d) Not $0$, divisible, and a direct sum of cyclic groups.
(e) Finitely generated and not a direct sum of indecomposable groups.

<details>
<summary>Solution</summary>

**Answer.** (a) $\mathbb{Z}(2^\infty)$, or $\mathbb{Q}/\mathbb{Z}$. (b) $\mathbb{Z}[1/2]$. (c) $\mathbb{Z}/2 \oplus \bigoplus_{n \ge 1} \mathbb{Z}$, for instance. (d) None. (e) None.

(a) In $\mathbb{Z}(2^\infty)$ every proper subgroup is finite and cyclic, and the group is not finitely generated (finitely many elements lie in one layer), so every finitely generated subgroup is a proper subgroup and is cyclic ([[grp.abelian.subgroups-of-prufer]]). It is infinite with every element of finite order, so it is not cyclic. $\overline{1/2}$ has order $2$. For $\mathbb{Q}/\mathbb{Z}$: a finitely generated subgroup is the image of a finitely generated subgroup of $\mathbb{Q}$, which is cyclic.

(b) $\mathbb{Z}[1/2]$ is a subgroup of $\mathbb{Q}$, so it is torsion-free; $2A = A$ and $1 \notin 3A$ by [[grp.abelian.eg-subgroups-of-q-not-isomorphic]].

(c) The group $\mathbb{Z}/2 \oplus \Sigma$ with $\Sigma = \bigoplus_{n \ge 1} \mathbb{Z}$ is an external direct sum of cyclic groups. $(1, 0)$ has order $2$ and $(0, e_1)$ has infinite order. It is not finitely generated, since $\Sigma$ is a quotient of it and is not finitely generated ([[grp.abelian.eg-infinite-sums-of-cyclics]]).

(d) By part 3 of [[grp.abelian.properties-of-sums-of-cyclics]] the only divisible subgroup of a direct sum of cyclic groups is $0$; a divisible group is a divisible subgroup of itself.

(e) A finitely generated abelian group is a direct sum of finitely many cyclic groups, each infinite or of order $d > 1$ ([[grp.abelian.finitely-generated-structure]]). An infinite cyclic group is indecomposable, and a cyclic group of order $d$ is, by the Chinese remainder theorem ([[grp.products.crt]]), a direct sum of cyclic groups of prime power order, one for each prime dividing $d$; these are indecomposable (part 4 of [[grp.abelian.properties-of-sums-of-cyclics]]). So every finitely generated abelian group is a direct sum of indecomposable groups. (The group $0$ is the empty direct sum.)

**Techniques.** [[tech.test-against-infinite-groups]] in (a), (b), (c).

**Where else.** [[grp.zoo.false-every-finitely-generated-subgroup-cyclic-means-cyclic]] for (a); [[grp.abelian.false-finitely-generated-divisible]] for (d).

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.07 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 7.** Let $A = B \oplus C$ be an abelian group written as the internal direct sum of two subgroups, let $n \ge 1$, and let $b \in B$ be divisible by $n$ in $A$. The following proof that $b$ is divisible by $n$ in $B$ has one step missing. Supply it.

> (1) Choose $a \in A$ with $na = b$, and write $a = b' + c'$ with $b' \in B$ and $c' \in C$.
> (2) Then $b = nb' + nc'$.
> (3) [missing] Hence $nc' = 0$.
> (4) So $b = nb'$ with $b' \in B$.

<details>
<summary>Solution</summary>

**The missing step.** Rearranging (2) gives $nc' = b - nb'$. The left side lies in $C$ and the right side in $B$, so both lie in $B \cap C$, which is $0$ because the sum is direct.

Equivalently: $b = b + 0$ and $b = nb' + nc'$ are two expressions of $b$ as a sum of an element of $B$ and an element of $C$, and such an expression is unique.

*What the statement gives.* Applied to all $b \in B$ and all $n$: a direct summand of a divisible group is divisible. Applied with $B = \langle c \rangle$ cyclic of order $n > 1$: the element $c$ is not divisible by $n$ in $\langle c \rangle$, so if $\langle c \rangle$ is a direct summand of $A$ then $c$ is not divisible by $n$ in $A$. This is the argument of Case 2 of the opening pair: $\mathbb{Q}/\mathbb{Z}$ has no cyclic direct summand other than $0$.

**Techniques.** [[tech.project-onto-a-factor]]: step (3) is the statement that the projection onto $C$ sends $b$ to $0$ and $na$ to $nc'$.

**Where else.** [[grp.abelian.properties-of-sums-of-cyclics.proof-read-off-one-component]], where the same projection is applied to one cyclic summand; [[grp.abelian.divisible-and-reduced-parts]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** The lines below, put in the right order, prove that $\mathbb{Q}$ is not the internal direct sum of two subgroups other than $0$. Two lines do not belong to the proof. Give the order and name the two lines.

- **A.** In the same way $ac = ad \cdot \tfrac{c}{d}$, an integer multiple of an element of $K$, so $ac \in K$.
- **B.** Hence $ac \in H \cap K = 0$.
- **C.** Since $H$ is a direct summand of a divisible group, $H$ is divisible, so $H = \mathbb{Q}$.
- **D.** Suppose $\mathbb{Q} = H \oplus K$ with $H \ne 0$ and $K \ne 0$; choose non-zero elements $\tfrac{a}{b} \in H$ and $\tfrac{c}{d} \in K$, with integers $a, c$ and $b, d \ge 1$.
- **E.** But $a \ne 0$ and $c \ne 0$, so $ac \ne 0$: a contradiction.
- **F.** The integer $ac$ equals $bc \cdot \tfrac{a}{b}$, an integer multiple of an element of $H$, so $ac \in H$.
- **G.** Then $\tfrac{a}{b}$ and $\tfrac{c}{d}$ both lie in $\langle \tfrac{1}{bd} \rangle$, so $H + K$ is cyclic.

<details>
<summary>Solution</summary>

**Answer.** D, F, A, B, E. Lines C and G do not belong.

D sets up the supposed decomposition and two non-zero elements. F and A show that the integer $ac$ lies in both subgroups (A begins "in the same way", so it follows F). B uses that the sum is direct. E contradicts B.

Line C: its first claim is true (Exercise 7), but "so $H = \mathbb{Q}$" is not justified by anything in the list; it would need the fact that a divisible subgroup of $\mathbb{Q}$ is $0$ or $\mathbb{Q}$, and it is not used by the other lines. Line G draws a false conclusion: that two elements lie in one cyclic group does not make $H + K$ cyclic, and $H + K = \mathbb{Q}$ is not cyclic.

**Techniques.** None from the registry. The proof exhibits one element common to the two subgroups.

**Where else.** Part 2 of [[grp.abelian.finitely-generated-subgroups-of-q]]; the same common multiple shows that a basis of $\mathbb{Q}$ would have at most one element in [[grp.abelian.eg-q-has-no-basis]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.09 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 9.** The following argument claims to prove that $\mathbb{Q}$ is a direct sum of cyclic groups. Exactly one step is wrong. Which, and why?

> (1) For $n \ge 1$ let $H_n = \langle 1/n! \rangle$. Each $H_n$ is infinite cyclic, $H_n \le H_{n+1}$ because $1/n! = (n+1) \cdot 1/(n+1)!$, and the union of the $H_n$ is $\mathbb{Q}$ because $a/b = a(b-1)! \cdot 1/b!$.
> (2) For each $n$, $H_n$ is a free abelian subgroup of the free abelian group $H_{n+1}$, so $H_{n+1} = H_n \oplus K_n$ for some subgroup $K_n$ of $H_{n+1}$.
> (3) By induction on $n$, $H_n = H_1 \oplus K_1 \oplus \cdots \oplus K_{n-1}$.
> (4) Every element of $\mathbb{Q}$ lies in some $H_n$, so by (3) it is a sum of elements of $H_1, K_1, K_2, \dots$; and a finite sum of elements of distinct subgroups among $H_1, K_1, K_2, \dots$ that equals $0$ lies in some $H_n$, so by (3) each term is $0$. Hence $\mathbb{Q} = H_1 \oplus \bigoplus_{n \ge 1} K_n$.
> (5) $H_1$ is cyclic, and each $K_n$ is a subgroup of the cyclic group $H_{n+1}$, hence cyclic. So $\mathbb{Q}$ is a direct sum of cyclic groups.

<details>
<summary>Solution</summary>

**Answer.** Step (2).

A subgroup of a free abelian group is free, but it need not be a direct summand. $H_{n+1}$ is infinite cyclic, so it is indecomposable (part 4 of [[grp.abelian.properties-of-sums-of-cyclics]]): its only direct summands are $0$ and $H_{n+1}$. And $H_n$ is neither: it is not $0$, and it is a proper subgroup, of index $n + 1 \ge 2$, because $1/(n+1)! = k/n!$ would need $k = 1/(n+1)$. So no $K_n$ exists. The smallest instance is $2\mathbb{Z} \le \mathbb{Z}$.

Steps (1), (3), (4), (5) are correct as inferences: (1) is true; (3) follows from (2) by induction; (4) is the true general fact that an ascending union of subgroups, each a direct summand of the next, is the direct sum of the first one and the successive complements; (5) is true of subgroups of cyclic groups.

The conclusion is false ([[grp.abelian.q-not-sum-of-cyclics]]). The argument is the tempting one behind [[grp.abelian.false-every-abelian-group-sum-of-cyclics]].

**Techniques.** [[tech.drop-a-hypothesis]]: the step would be valid if $H_{n+1}/H_n$ were free ([[grp.abelian.surjection-onto-free-splits]]); here the quotient is finite of order $n + 1$.

**Where else.** [[grp.abelian.false-full-rank-subgroup-is-whole]]; [[grp.abelian.false-every-subgroup-is-a-summand]]; [[grp.zoo.q-ascending-union]] for step (1).

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** Let $m, n \ge 1$ be integers. Prove that $\mathbb{Z}[1/m]$ and $\mathbb{Z}[1/n]$ are isomorphic if and only if $m$ and $n$ have the same prime divisors.

<details>
<summary>Solution</summary>

*If $m$ and $n$ have the same prime divisors, the two groups are equal as subsets of $\mathbb{Q}$.* Let $j$ be the largest exponent of a prime in the factorisation of $m$ (or $j = 0$ if $m = 1$). Every prime dividing $m$ divides $n$, so $m$ divides $n^j$; write $n^j = mc$. Then for $k \ge 0$,

$$\frac{a}{m^k} = \frac{a c^k}{n^{jk}} \in \mathbb{Z}[1/n] .$$

So $\mathbb{Z}[1/m] \subseteq \mathbb{Z}[1/n]$, and by symmetry the reverse inclusion holds. Equal groups are isomorphic.

*If the two groups are isomorphic, $m$ and $n$ have the same prime divisors.* For an abelian group $A$ let $\pi(A)$ be the set of primes $p$ with $pA = A$. If $\varphi : A \to B$ is an isomorphism then $\varphi(pA) = pB$, so $pA = A$ exactly when $pB = B$, and $\pi(A) = \pi(B)$. It remains to compute $\pi(\mathbb{Z}[1/m])$.

If $p \mid m$: for $x = a/m^k$ we have $x = p \cdot \dfrac{a(m/p)}{m^{k+1}}$, so $p\mathbb{Z}[1/m] = \mathbb{Z}[1/m]$.

If $p \nmid m$: suppose $1 = p \cdot a/m^k$. Then $m^k = pa$, so $p$ divides $m^k$ and hence $m$, a contradiction. So $1 \notin p\mathbb{Z}[1/m]$.

Hence $\pi(\mathbb{Z}[1/m])$ is the set of primes dividing $m$, and an isomorphism $\mathbb{Z}[1/m] \cong \mathbb{Z}[1/n]$ forces the primes dividing $m$ and those dividing $n$ to be the same. $\blacksquare$

**Techniques.** [[tech.distinguish-by-an-invariant]], [[tech.study-the-nth-power-map]] (the invariant is the set of primes for which multiplication by $p$ is surjective).

**Where else.** [[grp.abelian.eg-subgroups-of-q-not-isomorphic]]; [[grp.abelian.isomorphism-criterion]], where the sizes of kernels and images of multiplication by $n$ decide isomorphism of finite abelian groups; [[grp.zoo.q-subgroup-classification]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.**

(a) Prove that a direct sum of cyclic groups other than $0$ has a subgroup of prime index.
(b) Prove that a divisible group has no subgroup of prime index, and say what (a) and (b) give together.
(c) Does $\mathbb{Z}[1/2]$ have a subgroup of prime index? What does the answer say about using (a) as a test?

<details>
<summary>Solution</summary>

(a) Let $A = \bigoplus_{x \in X} \langle x \rangle$ with $X$ a cyclic basis, not empty because $A \ne 0$. Fix $x \in X$; the projection $\pi_x : A \to \langle x \rangle$ is a surjective homomorphism. The cyclic group $\langle x \rangle$ is not $0$, so it is isomorphic to $\mathbb{Z}$ or to $\mathbb{Z}/m$ with $m > 1$ ([[grp.foundations.cyclic-classification]]). Choose a prime $p$: any prime in the first case, a prime dividing $m$ in the second. Reduction modulo $p$ is a surjective homomorphism from $\mathbb{Z}$, or from $\mathbb{Z}/m$ when $p \mid m$, onto $\mathbb{Z}/p$. The composite $g : A \to \mathbb{Z}/p$ is a surjective homomorphism, so $A/\ker g \cong \mathbb{Z}/p$ ([[grp.homs.first-isomorphism]]) and $\ker g$ has index $p$.

(b) Let $D$ be divisible and suppose $M \le D$ has prime index $p$. Then $D/M$ is a group of order $p$, so $p(D/M) = 0$. But $D/M$ is divisible, as a quotient of a divisible group (part 1 of [[grp.abelian.divisible-closure]]), so $p(D/M) = D/M \ne 0$. Contradiction.

Together: a divisible group other than $0$ is not a direct sum of cyclic groups. This proves again that $\mathbb{Q}$, $\mathbb{Q}/\mathbb{Z}$ and $\mathbb{Z}(p^\infty)$ are not, by an argument that looks at quotients of the group where Proof B of [[grp.abelian.q-not-sum-of-cyclics]] looked at elements.

(c) Yes. Let $A = \mathbb{Z}[1/2]$. By [[grp.abelian.eg-subgroups-of-q-not-isomorphic]], $A/3A \cong \mathbb{Z}/3$, so $3A$ is a subgroup of index $3$. But $A$ is not a direct sum of cyclic groups (part 2 of [[grp.abelian.q-not-sum-of-cyclics]]). So having a subgroup of prime index is necessary for a non-zero group to be a direct sum of cyclic groups and is not sufficient. $\blacksquare$

**Techniques.** [[tech.project-onto-a-factor]] in (a); [[tech.work-in-a-quotient]] in (b); [[tech.test-against-infinite-groups]] in (c).

**Where else.** A subgroup of prime index in an abelian group is a maximal subgroup, and an abelian group has one exactly when $pG \ne G$ for some prime $p$: [[grp.order.abelian-maximal-subgroup-criterion]]. [[grp.zoo.q-divisibility-consequences]] (part 2) is (b) for $\mathbb{Q}$.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.12 form=compute marking=rule level=2 check=attacked -->
**Exercise 12.** Let $A = \mathbb{Z}[1/6]$. Find the order of $A/nA$ for $n = 2, 3, 4, 5, 10, 35, 36$.

<details>
<summary>Solution</summary>

**Answer.** $1, 1, 1, 5, 5, 35, 1$. In general $A/nA$ is cyclic of order $n'$, where $n'$ is the largest divisor of $n$ coprime to $6$.

*Multiples of $2$ and $3$ do nothing.* $2A = A$ and $3A = A$ ([[grp.abelian.eg-subgroups-of-q-not-isomorphic]], with $m = 6$). Write $n = 2^i 3^j n'$ with $\gcd(n', 6) = 1$. Then $nA = n' \cdot 2^i 3^j A = n'A$.

*$A/n'A$ is cyclic of order $n'$ when $\gcd(n', 6) = 1$.* Consider the homomorphism $\rho : \mathbb{Z} \to A/n'A$, $c \mapsto c + n'A$.

Kernel: if $c \in n'A$, then $c = n' a/6^k$ for some integer $a$ and $k \ge 0$, so $6^k c = n'a$. Since $\gcd(n', 6^k) = 1$, $n'$ divides $c$. Conversely $n'\mathbb{Z} \subseteq n'A$. So $\ker \rho = n'\mathbb{Z}$.

Image: let $a/6^k \in A$. Since $\gcd(6^k, n') = 1$ there is an integer $w$ with $w 6^k \equiv 1 \pmod{n'}$; write $1 - w6^k = n't$. Then

$$\frac{a}{6^k} - wa = \frac{a(1 - w 6^k)}{6^k} = n' \cdot \frac{at}{6^k} \in n'A ,$$

so $a/6^k + n'A = \rho(wa)$. Hence $\rho$ is surjective.

By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $A/n'A \cong \mathbb{Z}/n'\mathbb{Z}$.

*The values.* $n' = 1$ for $n = 2, 3, 4, 36$; $n' = 5$ for $n = 5$ and $n = 10$; $n' = 35$ for $n = 35$.

**Techniques.** [[tech.study-the-nth-power-map]], [[tech.identify-a-quotient-by-a-surjection]], [[tech.bezout-on-exponents]] (the inverse $w$ of $6^k$ modulo $n'$).

**Where else.** For a free abelian group of rank $r$ the same quotient has $n^r$ elements ([[grp.abelian.rank-well-defined.proof-count-f-mod-2f]]); here the orders $1$ and $5$ for $n = 2$ and $n = 5$ fit no single $r$, which shows again that $A$ is not free. [[grp.abelian.eg-subgroups-of-q-not-isomorphic]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $A \ne 0$ be a torsion-free abelian group in which every subgroup generated by two elements is cyclic. Prove that $A$ is isomorphic to a subgroup of $\mathbb{Q}$.

<details>
<summary>Solution</summary>

Fix $a \in A$ with $a \ne 0$.

*Step 1: every $x \in A$ satisfies $mx = na$ for some integers $m \ne 0$ and $n$.* The subgroup $\langle a, x \rangle$ is cyclic, generated by some $c$. Write $a = mc$ and $x = nc$ with integers $m, n$. Then $m \ne 0$ because $a \ne 0$, and $mx = mnc = na$.

*Step 2: the rational $n/m$ depends only on $x$.* Suppose also $m'x = n'a$ with $m' \ne 0$. Then $m'n\,a = m'm\,x = m\,n'a$, so $(m'n - mn')a = 0$. Since $A$ is torsion-free and $a \ne 0$, $m'n = mn'$, that is, $n/m = n'/m'$. So there is a map $\varphi : A \to \mathbb{Q}$ with $\varphi(x) = n/m$ whenever $mx = na$, $m \ne 0$.

*Step 3: $\varphi$ is a homomorphism.* Let $mx = na$ and $m'y = n'a$ with $m, m' \ne 0$. Then $mm'(x + y) = m'na + mn'a = (m'n + mn')a$ and $mm' \ne 0$, so

$$\varphi(x + y) = \frac{m'n + mn'}{mm'} = \frac{n}{m} + \frac{n'}{m'} = \varphi(x) + \varphi(y) .$$

*Step 4: $\varphi$ is injective.* If $\varphi(x) = 0$ then $mx = 0 \cdot a = 0$ with $m \ne 0$, and $x = 0$ because $A$ is torsion-free.

So $\varphi$ is an isomorphism from $A$ to the subgroup $\varphi(A)$ of $\mathbb{Q}$. (It sends $a$ to $1$.) $\blacksquare$

*Remark.* Together with part 1 of [[grp.abelian.finitely-generated-subgroups-of-q]] this shows that, up to isomorphism, the non-zero subgroups of $\mathbb{Q}$ are exactly the non-zero torsion-free groups in which every finitely generated subgroup is cyclic. Torsion-freeness is needed: $\mathbb{Z}(p^\infty)$ has every finitely generated subgroup cyclic and is not isomorphic to a subgroup of $\mathbb{Q}$.

**Techniques.** [[tech.check-well-definedness]] (Step 2 is the whole difficulty).

**Where else.** The same definition of a fraction $\tfrac{n}{m}$ acting on an element makes a torsion-free divisible group a vector space over $\mathbb{Q}$ in [[grp.abelian.torsion-free-divisible-is-rational-vector-space]]; [[grp.order.well-defined-map]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $G = \prod_{n \ge 1} \mathbb{Z}/2^n\mathbb{Z}$, the group of all sequences $x = (x_1, x_2, \dots)$ with $x_n \in \mathbb{Z}/2^n\mathbb{Z}$. Prove that the torsion subgroup $T(G)$ is not a direct summand of $G$.

<details>
<summary>Solution</summary>

Write $T = T(G)$.

*Step 1: no element of $G$ other than $0$ is divisible by every power of $2$.* Suppose $x = 2^k y^{(k)}$ for every $k \ge 1$, with $y^{(k)} \in G$. Taking the $n$-th coordinate with $k = n$ gives $x_n = 2^n y^{(n)}_n = 0$ in $\mathbb{Z}/2^n\mathbb{Z}$. So $x = 0$.

*Step 2: sequences of finite support are torsion.* A sequence that is $0$ beyond the $N$-th coordinate is killed by $2^N$.

*Step 3: an element of $G/T$ other than $0$ that is divisible by every power of $2$.* Let $x \in G$ have coordinates $x_n = 2^{\lfloor n/2 \rfloor} + 2^n\mathbb{Z}$, so $x = (1, 2, 2, 4, 4, 8, 8, \dots)$.

- $x \notin T$. The order of $x_n$ in $\mathbb{Z}/2^n\mathbb{Z}$ is $2^{n - \lfloor n/2 \rfloor}$, which is at least $2^{n/2}$ and so exceeds any given bound for large $n$. If $mx = 0$ with $m \ge 1$, then every one of these orders would divide $m$, which is impossible.
- $x + T$ is divisible by $2^k$ in $G/T$, for every $k \ge 1$. For $n \ge 2k$ we have $\lfloor n/2 \rfloor \ge k$; define $y \in G$ by $y_n = 2^{\lfloor n/2 \rfloor - k} + 2^n\mathbb{Z}$ for $n \ge 2k$ and $y_n = 0$ for $n < 2k$. Then $x - 2^k y$ is $0$ at every coordinate $n \ge 2k$, so it has finite support and lies in $T$ by Step 2. Hence $x + T = 2^k(y + T)$.

*Step 4: the contradiction.* Suppose $G = T \oplus C$. As in part 4 of [[grp.abelian.torsion-need-not-split.proof-a-complement-would-be-divisible]], $c \mapsto c + T$ is an isomorphism $C \to G/T$. Let $c \in C$ be the element with $c + T = x + T$; then $c \ne 0$. For each $k$ there is $c_k \in C$ with $c_k + T = y + T$ for the $y$ of Step 3, and then $2^k c_k + T = c + T$; as $c - 2^k c_k \in C \cap T = 0$, we get $c = 2^k c_k$. So $c$ is an element of $G$ other than $0$ that is divisible by every power of $2$, contradicting Step 1. $\blacksquare$

*Remark.* Here $T$ is larger than the set of sequences of finite support: $(1, 2, 4, 8, \dots)$, with $x_n = 2^{n-1}$, has order $2$ and infinite support. The proof needs only Step 2.

**Techniques.** [[tech.work-in-a-quotient]] (divide modulo $T$), [[tech.distinguish-by-an-invariant]] (the elements divisible by every power of $2$), [[tech.study-the-nth-power-map]].

**Where else.** [[grp.abelian.torsion-need-not-split]], where the primes vary instead of the exponent; `x.grp.abelian.divisible.19`, where an element divisible by every $n$ lives in a group with no divisible subgroup other than $0$.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.15 form=true-false marking=rule level=2 check=attacked -->
**Exercise 15.** Let $P = \prod_p \mathbb{Z}/p\mathbb{Z}$, $T = T(P)$ and $u = (1, 1, 1, \dots)$. True or false? Give a reason for each.

(a) $u$ has infinite order.
(b) $P/T$ has an element of order $2$.
(c) Every homomorphism from $\mathbb{Q}$ to $P$ is zero.
(d) Every homomorphism from $\mathbb{Q}$ to $P/T$ is zero.
(e) $P/T$ is isomorphic to a subgroup of $P$.
(f) $T$ is a direct summand of the subgroup $T + \langle u \rangle$ of $P$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False. (e) False. (f) True.

(a) For $m \ge 1$ the coordinate of $mu$ at a prime $p \nmid m$ is $m \ne 0$ in $\mathbb{Z}/p\mathbb{Z}$. So $mu \ne 0$.

(b) $P/T$ is torsion-free (part 3 of [[grp.abelian.torsion-need-not-split]]).

(c) The image of a homomorphism $f : \mathbb{Q} \to P$ is a divisible subgroup of $P$ (part 1 of [[grp.abelian.divisible-closure]]). Each of its elements is divisible by every prime in $P$, so it is $0$ by part 2 of the theorem.

(d) $P/T$ is torsion-free, divisible and not $0$. Take $z \ne 0$ in $P/T$. For each $b \ge 1$ there is exactly one $z_b \in P/T$ with $b z_b = z$: one exists by divisibility, and two would differ by an element killed by $b$. Put $f(a/b) = a z_b$. This is the scalar multiplication of the rational vector space $P/T$ ([[grp.abelian.torsion-free-divisible-is-rational-vector-space]]), so $f : \mathbb{Q} \to P/T$ is a well-defined homomorphism, and $f(1) = z \ne 0$.

(e) A subgroup of $P$ isomorphic to $P/T$ would be a divisible subgroup other than $0$, and by the argument of (c) $P$ has none.

(f) $\langle u \rangle \cap T = 0$: if $m \ne 0$ and $k \ge 1$, then $k(mu) = (km)u \ne 0$ by (a), since $km$ is non-zero. Thus $mu$ has infinite order. So $T + \langle u \rangle = T \oplus \langle u \rangle$. The torsion subgroup can split off in a subgroup of $P$ and fail to in $P$.

**Techniques.** [[tech.distinguish-by-an-invariant]] in (c) and (e); [[tech.work-in-a-quotient]] in (d).

**Where else.** [[grp.abelian.false-torsion-subgroup-is-a-summand]]; [[grp.zoo.q-divisibility-consequences]], where homomorphisms out of $\mathbb{Q}$ are studied by the same divisibility.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.16 form=prove marking=judged level=2 check=attacked -->
**Exercise 16.** Let $A$ be an abelian group with torsion subgroup $T = T(A)$.

(a) Prove that if $A/T$ is a direct sum of cyclic groups, then $T$ is a direct summand of $A$.
(b) Is the converse true?

<details>
<summary>Solution</summary>

(a) $A/T$ is torsion-free (part 2 of [[grp.abelian.torsion-subgroup]]), and a torsion-free direct sum of cyclic groups is free abelian (part 1 of [[grp.abelian.properties-of-sums-of-cyclics]]). Let $\lbrace \beta_i : i \in I \rbrace$ be a basis of $A/T$, and for each $i$ choose $a_i \in A$ with $a_i + T = \beta_i$. Let $C = \langle a_i : i \in I \rangle$.

*$T + C = A$.* Let $a \in A$. Write $a + T = \sum_i c_i \beta_i$ with integers $c_i$, finitely many non-zero. Then $a - \sum_i c_i a_i$ has class $0$ in $A/T$, so it lies in $T$, and $a \in T + C$.

*$T \cap C = 0$.* Let $x = \sum_i c_i a_i \in T$. Its class in $A/T$ is $\sum_i c_i \beta_i = 0$, so every $c_i = 0$ because the $\beta_i$ are independent. Hence $x = 0$.

So $A = T \oplus C$. $\blacksquare$

For an infinite basis the proof chooses one $a_i$ for every $i$ at once, an instance of the axiom of choice.

(b) No. Take $A = \mathbb{Q}$. Then $T = 0$ is a direct summand, and $A/T = \mathbb{Q}$ is not a direct sum of cyclic groups ([[grp.abelian.q-not-sum-of-cyclics]]). A witness with $T \ne 0$: $A = \mathbb{Z}/2 \oplus \mathbb{Q}$, with $T = \mathbb{Z}/2 \oplus 0$.

*What (a) says about $\prod_p \mathbb{Z}/p\mathbb{Z}$.* There $T$ is not a summand, so $P/T$ is not a direct sum of cyclic groups; this agrees with part 3 of [[grp.abelian.torsion-need-not-split]], which says that $P/T$ is divisible.

**Techniques.** [[tech.split-with-a-section]] (the $a_i$ define a homomorphism $A/T \to A$ back from the quotient), [[tech.extend-from-a-free-basis]].

**Where else.** [[grp.abelian.surjection-onto-free-splits]], which is the same argument for a finite basis; part 1 of [[grp.abelian.finitely-generated-structure]]; [[grp.abelian.false-every-surjection-splits]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.17 form=explore marking=judged level=3 check=attacked -->
**Exercise 17.** Let $R$ be the set of rationals that can be written $a/b$ with $b \ge 1$ square-free (a product of distinct primes, or $1$).

(a) Show that $R$ is a subgroup of $\mathbb{Q}$, that $pR \ne R$ for every prime $p$, and that $R$ is not cyclic. Conclude that the set $\pi(A)$ of primes $p$ with $pA = A$ does not tell $R$ and $\mathbb{Z}$ apart.

(b) For a torsion-free abelian group $A$, an element $a \ne 0$ of $A$ and a prime $p$, let $h_p(a)$ be the largest $k \ge 0$ with $a \in p^k A$, or $\infty$ if $a \in p^k A$ for every $k$. Compute the sequence $(h_2, h_3, h_5, \dots)$ for $12 \in \mathbb{Z}$, for $12 \in \mathbb{Z}[1/2]$, for $1 \in R$ and for $1 \in \mathbb{Q}$.

(c) How does the sequence change when $a$ is replaced by another non-zero element of the same subgroup of $\mathbb{Q}$? State a conjecture, prove it, and use it to find an invariant that separates $R$ from $\mathbb{Z}$.

<details>
<summary>Solution</summary>

One line of development.

(a) *Subgroup.* $0 = 0/1 \in R$, and $-(a/b) = (-a)/b$. For $a/b, c/d \in R$ with $b, d$ square-free, let $l = \operatorname{lcm}(b, d)$; each prime divides $l$ at most once, so $l$ is square-free, and $a/b + c/d = (a \cdot l/b + c \cdot l/d)/l \in R$.

*A description of $R$.* A rational lies in $R$ exactly when its denominator in lowest terms is square-free: if $a/b$ has $b$ square-free, cancelling common factors leaves a divisor of $b$, which is square-free.

*$pR \ne R$.* $1/p \in R$. If $1/p = p y$ with $y \in R$, then $y = 1/p^2$, which is in lowest terms with denominator $p^2$, not square-free.

*Not cyclic.* A cyclic subgroup $\langle a/b \rangle$ with $a/b$ in lowest terms consists of rationals $ka/b$, whose denominators in lowest terms divide $b$. $R$ contains $1/q$ for a prime $q \nmid b$. So $R \ne \langle a/b \rangle$.

So $\pi(R)$ is empty, like $\pi(\mathbb{Z})$, and $R \not\cong \mathbb{Z}$ because $R$ is not cyclic.

(b) In $\mathbb{Z}$: $12 = 2^2 \cdot 3$, so the sequence of $12$ is $(2, 1, 0, 0, \dots)$. In $\mathbb{Z}[1/2]$: $12 = 2^k \cdot 12/2^k$ for every $k$, so $h_2 = \infty$; $12 = 3 \cdot 4$ and $12 = 9y$ gives $y = 4/3 \notin \mathbb{Z}[1/2]$, so $h_3 = 1$; for $p \ge 5$, $12/p \notin \mathbb{Z}[1/2]$, so $h_p = 0$: the sequence is $(\infty, 1, 0, 0, \dots)$. In $R$: $1 = p \cdot 1/p$ with $1/p \in R$, and $1/p^2 \notin R$, so $h_p(1) = 1$ for every $p$: the sequence is $(1, 1, 1, \dots)$. In $\mathbb{Q}$: $(\infty, \infty, \infty, \dots)$.

(c) *Observation.* In $\mathbb{Z}$ the sequence of $a$ is $(v_2(a), v_3(a), \dots)$, which is $0$ at all but finitely many primes whatever $a$ is. In $R$ the element $1$ has $1$ at every prime. This suggests that changing the element changes only finitely many entries.

*Conjecture.* Let $A$ be a torsion-free abelian group, $a \ne 0$ in $A$ and $m \ne 0$ an integer. Then $h_p(ma) = h_p(a) + v_p(m)$ for every prime $p$, with $\infty + v = \infty$.

*Proof.* Write $m = p^v m'$ with $p \nmid m'$. If $a = p^k c$ then $ma = p^{k+v} m'c$, so $h_p(ma) \ge h_p(a) + v$. Conversely let $ma = p^j d$ with $d \in A$; if $j \le v$ then $j \le h_p(a) + v$ already, so let $j > v$. Then $p^v(m'a - p^{j-v}d) = 0$, and $A$ is torsion-free, so $m'a = p^{j-v}d$. Since $\gcd(m', p^{j-v}) = 1$ there are integers $s, t$ with $sm' + tp^{j-v} = 1$, and

$$a = sm'a + tp^{j-v}a = p^{j-v}(sd + ta) \in p^{j-v}A .$$

So $h_p(a) \ge j - v$ for every such $j$, which gives $h_p(ma) \le h_p(a) + v$. $\blacksquare$

*Consequence for subgroups of $\mathbb{Q}$.* If $a, b$ are non-zero elements of a subgroup $A$ of $\mathbb{Q}$, there are non-zero integers $m, n$ with $ma = nb$ (part 2 of [[grp.abelian.finitely-generated-subgroups-of-q]]). So $h_p(a) + v_p(m) = h_p(b) + v_p(n)$ for all $p$: the sequences of $a$ and $b$ are infinite at the same primes, and differ, by a finite amount, at only finitely many primes (those dividing $m$ or $n$). Call two sequences *equivalent* when they are related in this way. The equivalence class of the sequence of any non-zero element is then attached to $A$ itself.

*It is an invariant.* An isomorphism $\varphi : A \to A'$ satisfies $\varphi(p^kA) = p^kA'$, so $h_p(\varphi(a)) = h_p(a)$. Hence isomorphic subgroups of $\mathbb{Q}$ have equivalent sequences.

*Separating $R$ from $\mathbb{Z}$.* The sequences $(1, 1, 1, \dots)$ and $(0, 0, 0, \dots)$ differ at infinitely many primes, so they are not equivalent, and $R \not\cong \mathbb{Z}$. In words: in $R$ the element $1$ is divisible by infinitely many primes, and in $\mathbb{Z}$ no non-zero element is. The same invariant separates all five groups of [[grp.abelian.eg-subgroups-of-q-not-isomorphic]], since $\pi(A)$ is the set of primes at which the sequence is $\infty$.

*What else a reader might find.* (i) $R$ is a subgroup of $\mathbb{Q}$ that is not cyclic and in which no non-zero element is divisible by every power of any one prime. Still, $1$ is divisible in $R$ by infinitely many integers, and a non-zero element of a free abelian group is divisible by only finitely many (part 2 of [[grp.abelian.properties-of-sums-of-cyclics]]); so $R$ is not free, by divisibility alone, as well as by Proof A of [[grp.abelian.q-not-sum-of-cyclics]]. (ii) The converse holds: two subgroups of $\mathbb{Q}$ with equivalent sequences are isomorphic. This is a theorem of Baer, stated here and not proved. (iii) The exponent sequence attached to a subgroup of $\mathbb{Q}$ in [[grp.zoo.q-subgroup-classification]] is built from denominators; the writer has not worked out its exact relation to the sequences here.

**Techniques.** [[tech.distinguish-by-an-invariant]], [[tech.study-the-nth-power-map]], [[tech.bezout-on-exponents]] (in the proof of the conjecture), [[tech.argue-one-prime-at-a-time]].

**Where else.** `x.grp.abelian.divisible.08`, where the elements divisible by every $n$ in a torsion-free group are shown to form a divisible subgroup by the same cancellation; [[grp.abelian.isomorphism-criterion]] for invariants that do decide isomorphism, among finite groups.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.not-sums-of-cyclics.18 form=prove marking=judged level=4 check=attacked -->
**Exercise 18.** Let $\Pi = \mathbb{Z}^{\mathbb{N}}$ be the group of all sequences of integers and $e_n$ the sequence with $n$-th term $1$ and all other terms $0$.

(a) Let $f : \Pi \to \mathbb{Z}$ be a homomorphism with $f(e_n) = 0$ for every $n \ge 1$. Prove that $f = 0$.
(b) Deduce that $\Pi$ has no basis, without using any theorem about subgroups of free abelian groups and without dividing by $n!$. You may use that $\Pi$ is not countable.

<details>
<summary>Solution</summary>

(a) *Step 1: $f$ vanishes on sequences whose $n$-th term is divisible by $2^n$ for every $n$.* Let $z \in \Pi$ with $z_n = 2^n a_n$. Fix $k \ge 1$. Let $s = (z_1, \dots, z_{k-1}, 0, 0, \dots)$ and let $w$ be the sequence with $w_n = 0$ for $n < k$ and $w_n = 2^{n-k}a_n$ for $n \ge k$. Then $z = s + 2^k w$. Now $s = \sum_{n < k} z_n e_n$, so $f(s) = \sum_{n<k} z_n f(e_n) = 0$, and $f(z) = 2^k f(w)$. So the integer $f(z)$ is divisible by $2^k$ for every $k \ge 1$. A non-zero integer $c$ is not divisible by $2^k$ once $2^k > |c|$. Hence $f(z) = 0$.

*Step 2: the same with $3$ in place of $2$.* If $z_n = 3^n b_n$ for every $n$, the same argument with $3^k$ gives $f(z) = 0$.

*Step 3: every sequence is a sum of one of each kind.* Let $x \in \Pi$. For each $n$, $\gcd(2^n, 3^n) = 1$, so there are integers $s_n, t_n$ with $s_n 2^n + t_n 3^n = 1$; then $x_n = 2^n (s_n x_n) + 3^n (t_n x_n)$. Let $z = (2^n s_n x_n)_n$ and $z' = (3^n t_n x_n)_n$. Then $x = z + z'$ and $f(x) = f(z) + f(z') = 0$ by Steps 1 and 2. $\blacksquare$

(The integers $s_n, t_n$ can be given by a rule, for instance by the Euclidean algorithm, so no choice is involved.)

(b) Suppose $B$ is a basis of $\Pi$. As in Step 1 of [[grp.abelian.baer-specker.proof-divisible-element-modulo-a-countable-summand]], for each $n$ let $B_n$ be the finite set of basis elements occurring in the expression of $e_n$, and let $B_0 = \bigcup_n B_n$, a countable set by (C2).

If $B = B_0$, then $B$ is countable, and $\Pi$, the set of integer combinations of $B$, is countable by (C3) and (C1). But $\Pi$ is not countable (part 1 of [[grp.abelian.baer-specker]]). So there is $b \in B \setminus B_0$.

Let $f : \Pi \to \mathbb{Z}$ be the homomorphism with $f(b) = 1$ and $f(b') = 0$ for every other $b' \in B$; it exists by [[grp.abelian.free-abelian-universal-property]], and $f\bigl(\sum_{b'} c_{b'} b'\bigr) = c_b$. Each $e_n$ is an integer combination of $B_n \subseteq B_0$, in which $b$ does not occur, so $f(e_n) = 0$ for every $n$. By (a), $f = 0$. But $f(b) = 1$. This contradiction shows that $\Pi$ has no basis. $\blacksquare$

*Remark.* This is a third proof of part 3 of the Baer-Specker theorem. Like Proof B it is complete given (C1) to (C4), and like Proof B it starts from the countable set $B_0$; in place of an element divisible by every $n$ in a quotient, it uses that $\Pi$ has too few homomorphisms to $\mathbb{Z}$: a free group with basis $B$ has one for each basis element, independent of the others. *Stated, not proved:* in fact every homomorphism $\Pi \to \mathbb{Z}$ is a finite integer combination of the coordinate maps $x \mapsto x_n$ (a theorem of Specker); part (a) is the first half of its proof.

**Techniques.** [[tech.bezout-on-exponents]] (Step 3 writes each term as a multiple of $2^n$ plus a multiple of $3^n$), [[tech.extend-from-a-free-basis]] (the coordinate map in (b)), [[tech.study-the-nth-power-map]] (an integer divisible by every power of $2$ is $0$).

**Where else.** [[grp.abelian.baer-specker.proof-divisible-element-modulo-a-countable-summand]]; the same use of "divisible by every power of $2$ forces $0$" in part 2 of [[grp.abelian.properties-of-sums-of-cyclics]]; [[grp.abelian.coprime-splitting]] for splitting by two coprime numbers.

</details>

## Techniques in this lesson

**[[tech.test-against-infinite-groups]]: check a statement that holds for finite or finitely generated groups against $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{Q}/\mathbb{Z}$, a Prüfer group.** The whole lesson is this move applied to "every abelian group is a direct sum of cyclic groups", with two witnesses the registry does not list, $\prod_p \mathbb{Z}/p\mathbb{Z}$ and $\mathbb{Z}^{\mathbb{N}}$. Used in the pair, in all six false statements and in Exercises 3, 6 and 11(c). Where else: [[grp.abelian.false-torsion-free-is-free]]; [[grp.abelian.false-subgroup-of-divisible-is-divisible]]; [[grp.zoo.false-torsion-group-is-finite]].

**[[tech.distinguish-by-an-invariant]]: compute something every isomorphism preserves.** Three invariants carry the lesson: the set of elements divisible by every $n$ (Proof B of [[grp.abelian.q-not-sum-of-cyclics]], parts 2 and 5 of [[grp.abelian.torsion-need-not-split]], Proof B of [[grp.abelian.baer-specker]], Exercises 3, 14 and 15); the set of primes $p$ with $pA = A$ and the orders of the quotients $A/pA$ ([[grp.abelian.eg-subgroups-of-q-not-isomorphic]], Exercise 10); the size of $S/2S$ (Proof A of [[grp.abelian.baer-specker]]). Exercise 17 builds a finer invariant. Where else: [[grp.abelian.isomorphism-criterion]]; [[grp.abelian.finitely-generated-invariants-unique]].

**[[tech.work-in-a-quotient]]: pass to $G/N$ so that what lies in $N$ disappears.** In $\prod_p \mathbb{Z}/p\mathbb{Z}$ an element is divisible by $n$ only up to an element of finite support, and in the quotient by $T$ that becomes an equality (part 3 of [[grp.abelian.torsion-need-not-split]], [[grp.abelian.eg-dividing-modulo-finite-support]], Exercises 4 and 14). In Proof B of [[grp.abelian.baer-specker]] the quotient by the countable subgroup $H$ makes $(\varepsilon_n n!)$ divisible by every $n$. Also Exercise 11(b). Where else: [[grp.abelian.rank-well-defined.proof-count-f-mod-2f]]; [[grp.abelian.cauchy-abelian]].

**[[tech.study-the-nth-power-map]] (proposed in this cluster): multiplication by $n$ is a homomorphism; study its image $nA$ and its kernel $A[n]$.** "Divisible by $n$" means lying in the image. Used in part 2 of [[grp.abelian.properties-of-sums-of-cyclics]], in [[grp.abelian.eg-subgroups-of-q-not-isomorphic]], in Proof A of [[grp.abelian.baer-specker]] (the quotient $S/2S$) and in Exercises 2, 10, 12, 14, 17 and 18. Where else: [[grp.abelian.power-and-torsion-subgroups]]; [[grp.abelian.divisible-group]].

**[[tech.project-onto-a-factor]]: study an element of a direct sum through its components.** The proof of [[grp.abelian.properties-of-sums-of-cyclics]] projects onto one cyclic summand and does arithmetic there; Exercise 7 isolates the step; Exercises 5(e) and 11(a) use a projection as a surjective homomorphism. Where else: [[grp.abelian.subgroups-of-free-abelian.proof-project-and-split]]; [[grp.products.direct-product]].

**[[tech.ask-what-the-proof-used]]: reread a proof and state the theorem again with only what was used.** Parts 2 and 3 of [[grp.abelian.q-not-sum-of-cyclics]] are what Proofs A and B of part 1 prove once the special features of $\mathbb{Q}$ are removed; the comparison of the two proofs does this. Proof A of [[grp.abelian.torsion-need-not-split]] is reread in the same way in its comparison (a torsion subgroup with divisible quotient in a group without elements divisible by all primes). Where else: [[grp.abelian.homomorphisms-into-divisible-extend]], whose part 2 says that divisibility is exactly what the extension proof used.

**[[tech.drop-a-hypothesis]]: remove one hypothesis and look for a witness.** "Finitely generated" is dropped from the structure theorem in [[grp.abelian.false-every-abelian-group-sum-of-cyclics]], from the splitting of the torsion subgroup in [[grp.abelian.false-torsion-subgroup-is-a-summand]], and from "indecomposable implies cyclic" in [[grp.abelian.false-indecomposable-is-cyclic]]; "finitely many factors" is dropped in [[grp.abelian.false-product-of-cyclic-groups-is-sum-of-cyclics]]. Exercise 9 locates the hypothesis a step needed. Where else: [[grp.abelian.false-every-surjection-splits]]; [[grp.abelian.false-every-subgroup-is-a-summand]].

**[[tech.split-with-a-section]]: split a quotient off by building a homomorphism back.** Proof B of [[grp.abelian.torsion-need-not-split]] shows that no map $r : P \to T$ fixing $T$ exists, and the equivalent form in part 4 says that this is the same as $T$ having no complement; Exercise 16 builds a section of $A \to A/T$ when $A/T$ is free; [[grp.abelian.false-torsion-subgroup-is-a-summand]] explains why no section exists for $P$. Where else: [[grp.abelian.surjection-onto-free-splits]]; [[grp.abelian.divisible-subgroup-is-summand]].

**[[tech.bezout-on-exponents]]: write $1$ as an integer combination of coprime integers and multiply through.** Used for the greatest common divisor in part 1 of [[grp.abelian.finitely-generated-subgroups-of-q]], for inverses modulo a prime in part 3 of [[grp.abelian.torsion-need-not-split]], and in Exercises 12, 17(c) and 18(a). Where else: [[grp.abelian.coprime-splitting]]; [[grp.abelian.torsion-primary-decomposition]].

**[[tech.argue-one-prime-at-a-time]]** is used in the second case of the pair and in Exercises 2, 4, 5 and 17; where else: [[grp.abelian.primary-decomposition]]. **[[tech.check-well-definedness]]** is the content of Exercise 13; where else: [[grp.order.well-defined-map]]. **[[tech.identify-a-quotient-by-a-surjection]]** is used in [[grp.abelian.eg-subgroups-of-q-not-isomorphic]], in [[grp.abelian.false-quotient-of-sum-of-cyclics-is-sum-of-cyclics]] and in Exercise 12; where else: [[grp.homs.first-isomorphism]]. **[[tech.extend-from-a-free-basis]]** is used in the witness of [[grp.abelian.false-quotient-of-sum-of-cyclics-is-sum-of-cyclics]] and in Exercises 16 and 18(b); where else: [[grp.abelian.free-abelian-universal-property]]. **[[tech.search-the-small-groups-first]]** is used in Exercise 5(d); where else: [[grp.abelian.false-same-order-and-exponent-isomorphic]].

Exercises 1 and 8 use none of these techniques; each says so in its solution, with what it uses instead.

## Connections

- **What the lesson uses.** From this cluster: free abelian groups and bases ([[grp.abelian.free-abelian-group]]), the torsion subgroup ([[grp.abelian.torsion-subgroup]]), divisibility ([[grp.abelian.divisible-group]], [[grp.abelian.divisible-closure]]), and for witnesses the Prüfer groups ([[grp.abelian.subgroups-of-prufer]]). From the clusters it depends on: internal direct sums ([[grp.products.internal-product-of-many]]), the Chinese remainder theorem ([[grp.products.crt]]), subgroups of cyclic groups ([[grp.foundations.subgroups-of-cyclic]]). No proof uses Zorn's lemma. One proof, Proof A of part 3 of [[grp.abelian.baer-specker]], rests on a fact that the library states without proof, fact (ii) of [[grp.abelian.rank-of-free-abelian]]; Proof B does not.
- **What it contrasts with.** The structure theorem for finitely generated abelian groups ([[grp.abelian.finitely-generated-structure]]): every such group is a direct sum of cyclic groups and its torsion subgroup splits off. Both conclusions fail without finite generation ([[grp.abelian.q-not-sum-of-cyclics]], [[grp.abelian.torsion-need-not-split]]). The structure theorem for divisible groups ([[grp.abelian.divisible-structure]]) is the opposite extreme: there the building blocks are $\mathbb{Q}$ and $\mathbb{Z}(p^\infty)$, which are indecomposable and not cyclic, and a group that is both divisible and a direct sum of cyclic groups is $0$ ([[grp.abelian.properties-of-sums-of-cyclics]], part 3).
- **What it generalises.** [[grp.abelian.false-every-abelian-group-sum-of-cyclics]] contains [[grp.abelian.false-torsion-free-is-free]] as its torsion-free case, with the same witness $\mathbb{Q}$ and the same common-multiple argument ([[grp.abelian.eg-q-has-no-basis]]).
- **What it proves again.** Part 1 of [[grp.abelian.finitely-generated-subgroups-of-q]] is [[grp.zoo.q-finitely-generated-subgroups-cyclic]]. The data sheet of the subgroups of $\mathbb{Q}$ as sets is [[grp.zoo.q-subgroup-classification]]; this lesson asks the different question of when two of them are isomorphic, and answers it only in examples ([[grp.abelian.eg-subgroups-of-q-not-isomorphic]], Exercises 10 and 17).
- **What it is easily confused with.** A direct product with a direct sum ([[grp.abelian.false-product-of-cyclic-groups-is-sum-of-cyclics]]); "every finitely generated subgroup is cyclic" with "cyclic" ([[grp.zoo.false-every-finitely-generated-subgroup-cyclic-means-cyclic]]); "indecomposable" with "cyclic" ([[grp.abelian.false-indecomposable-is-cyclic]]); "no element divisible by every $n$" with "direct sum of cyclic groups" ([[grp.abelian.false-no-divisible-element-means-sum-of-cyclics]]); "torsion-free quotient" with "free quotient" ([[grp.abelian.false-torsion-subgroup-is-a-summand]]).
- **Outside this cluster.** Subgroups of prime index and maximal subgroups meet the lesson in Exercise 11 ([[grp.order.abelian-maximal-subgroup-criterion]]). The direct sums of cyclic groups with $pE = 0$ come from Zorn's lemma in [[grp.order.eg-elementary-abelian-is-a-sum]]. The theorems of Prüfer and Baer, Kulikov, Specker and Baer's classification of the subgroups of $\mathbb{Q}$ up to isomorphism are named and not proved; the library has no unit for any of them, so no connection is recorded. A connection to the Krull-Remak-Schmidt theorem planned in the cluster on series was looked for: that theorem concerns decompositions into indecomposable factors of groups with chain conditions on normal subgroups, and $\mathbb{Q}$, $\prod_p \mathbb{Z}/p\mathbb{Z}$ and $\mathbb{Z}^{\mathbb{N}}$ do not satisfy both conditions; none is recorded.

## Check record

**Attack, 10 December 2026.** The mathematical review examined the 44 units. It re-derived the torsion non-splitting arguments and the two self-contained arguments for nonfreeness of the Baer–Specker group. The SageMath computations in [abelian-12.py](../../audit/cas/sage/abelian-12.py) check rational generators and Bézout combinations, finite invariant factors and modular calculations, and finite instances of the factorial and prime-power constructions.

- The last false-neighbour explanation now specifies the quotient by the span of a subset of a basis. For a general subgroup, the quotient of a free abelian group need not be free.
- Exercise 15(f) now rules out every positive multiple of a nonzero multiple of the all-ones sequence. Showing the multiple itself is nonzero would only rule out order one.

**What the script asserts** (exact arithmetic with fractions and with integers modulo primes; infinite products are cut off at finitely many coordinates, and the comment at each place says which):

- [[grp.abelian.pair-any-two-rationals-in-one-cyclic-group]]: $\tfrac23 = 8 \cdot \tfrac1{12}$, $\tfrac54 = 15 \cdot \tfrac1{12}$, and the general formula on a sample of fractions; $\overline{5/12} = \overline{2/3} + \overline{3/4}$ with orders $12$, $3$, $4$; for $n$ from $2$ to $30$ and every generator $c$ of the subgroup of order $n$ of $\mathbb{Q}/\mathbb{Z}$, the element $y$ of Case 2 satisfies $ny = c$.
- [[grp.abelian.eg-dividing-modulo-finite-support]]: the five inverses of $6$, and, on the primes below $200$, that $u - 6y$ is $0$ away from $2$ and $3$ and has order $6$.
- Exercises 1, 2 and 4: every number in the answers, including the Bezout combination in 1(c), the count of $G[2]$ and the comparison of $\mathbb{Z}/12 \times \mathbb{Z}/18 \times \mathbb{Z}/20$ with $\mathbb{Z}/2 \times \mathbb{Z}/12 \times \mathbb{Z}/180$ by the numbers of elements killed by each divisor of $180$.
- Without a `script` mark, because the unit also makes general claims the script cannot reach: instances of part 2 of [[grp.abelian.properties-of-sums-of-cyclics]] (in $\mathbb{Z}/4 \times \mathbb{Z}/6 \times \mathbb{Z}/9$ every non-zero element fails to be divisible by the order of one of its components); instances of parts 1 and 2 of [[grp.abelian.finitely-generated-subgroups-of-q]] (the gcd rule and the common multiple on a sample); the table of [[grp.abelian.eg-subgroups-of-q-not-isomorphic]] on a finite sample of each group; part 3 of [[grp.abelian.torsion-need-not-split]] for $n \le 30$ on the primes below $200$, and the coordinate computation of its Proof B for the first primes $q$; the identity $S = \Sigma + 2S$ of [[grp.abelian.baer-specker]] and Step 4 of its Proof B on sequences cut off at $12$ terms; Exercise 12 (the map $\rho$ on a sample); Exercise 14 cut off at $n \le 12$; the four sequences of Exercise 17(b) by search in a finite sample, and the formula $h_p(ma) = h_p(a) + v_p(m)$ in $\mathbb{Z}$; Step 3 of Exercise 18(a) for $n \le 12$.

**Departures from the plan.**

1. *Units added.* [[grp.abelian.indecomposable-group]] and [[grp.abelian.properties-of-sums-of-cyclics]] are not in the plan's list; the plan's notes use their content ("no proper direct summand", "no non-zero element is divisible by every $n$"). Two examples and four false statements were added to the plan's one example and two false statements, and a pair.
2. *Baer-Specker.* The plan says the proof rests on the infinite-rank subgroup theorem that lesson 09 states without proof, and asks that no more be claimed. Proof A is that proof, and it is marked as resting on the stated fact. What the plan's route proves in full, that the subgroup $S$ is not free, is stated separately as part 2. In addition the lesson gives Proof B of part 3, which does not use the stated fact and which the writer believes complete, and Exercise 18 gives a third. This is more than the plan asked for; the writer's doubts file lists these proofs first. The plan makes Baer-Specker "level 4": the theorem is in the Statements with its proofs, and the level 4 exercise is Exercise 18.
3. *Countable sets.* The Baer-Specker proofs use four facts about countable sets, (C1) to (C4), which are stated in the notation paragraph and taken as known. The library has no unit for them.
4. *The product of the groups of prime order.* The plan's argument is Proof A. Parts 1 and 5 (the description of $T$; $P$ is not isomorphic to $T \oplus P/T$ and is not a direct sum of cyclic groups) and Proof B were added. The comparison says that the two proofs are one idea in two forms.
5. *Subgroups of $\mathbb{Q}$.* [[grp.abelian.finitely-generated-subgroups-of-q]] overlaps with [[grp.zoo.q-finitely-generated-subgroups-cyclic]], which existed when this lesson was written; the plan id is kept and part 1 is proved again, with parts 2 to 4 added. [[grp.abelian.eg-subgroups-of-q-not-isomorphic]] treats five groups where the plan names two.
6. *Assumed units.* The plan's `assumes` has three ids. The lesson also assumes units of lessons 09 to 11 of this cluster, [[grp.products.crt]], two units of grp.foundations and [[grp.homs.first-isomorphism]], each with its reason in the front matter. [[grp.order.axiom-of-choice]], [[grp.order.zorn]], [[grp.order.eg-elementary-abelian-is-a-sum]] and [[grp.order.abelian-maximal-subgroup-criterion]] are cited in remarks, in *Uses* lines about choice and in "Where else" lines, never as a step of a proof.
7. *Techniques.* Of the plan's seven, [[tech.count-two-ways]] is not used: Proof A of Baer-Specker compares two sizes of $S/2S$, but the registry's move is a count of one finite set in two ways, and the lesson does not tag it. The other six are used. [[tech.project-onto-a-factor]], [[tech.split-with-a-section]], [[tech.bezout-on-exponents]], [[tech.check-well-definedness]], [[tech.argue-one-prime-at-a-time]], [[tech.identify-a-quotient-by-a-surjection]], [[tech.extend-from-a-free-basis]] and [[tech.search-the-small-groups-first]] were added. No new technique is proposed.
8. *A name.* "Cyclic basis" for a set as in form (iii) of [[grp.abelian.sum-of-cyclic-groups]] is a name used in this lesson only.

**Known weak points, for the attacker.** Proof B of part 3 of [[grp.abelian.baer-specker]] and Exercise 18 claim complete proofs of a theorem that the plan expected to leave resting on a stated fact; they should be re-derived first. The facts (C1) to (C4) and every remark on where choice is or is not used are the writer's reading. The four theorems named as "stated, not proved" are quoted from memory of the literature. The writer's doubts are in `notes/12-not-sums-of-cyclics.writer.md`.
