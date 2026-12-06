---
id: lesson.tech.choose-an-extremal-object
title: Choose an extremal object
technique: tech.choose-an-extremal-object
state: draft
near:
  - tech.take-least-exponent-and-divide
  - tech.take-a-minimal-counterexample
  - tech.take-a-maximal-object-by-zorn
  - tech.normalise-a-sylow-intersection
  - tech.take-a-self-centralising-normal-subgroup
  - tech.split-off-an-element-of-maximal-order
  - tech.iterate-until-the-chain-stabilises
  - tech.define-the-smallest-such-object
checks:
  scripts: [checks/choose-an-extremal-object.py]
  attack: {date: 2026-12-05, objections: 19, open: 0}
---

# Choose an extremal object

Notation used throughout. Permutations compose right to left. $D_n$, for $n \ge 3$, is the group of the $2n$ symmetries of a regular $n$-gon; $r$ is the rotation through one $n$-th of a turn and $s$ is a reflection, so that $s r s = r^{-1}$. In $S_4$, write

$$V = \lbrace e,\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3) \rbrace ,$$

a normal subgroup of order $4$. $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ is the quaternion group, with identity $1$ and $i^2 = j^2 = k^2 = ijk = -1$. For a prime $p$, a *$p$-subgroup* of a finite group is a subgroup whose order is a power of $p$ (including $p^0 = 1$). Groups written additively, such as $\mathbb{Z}/12 \times \mathbb{Z}/18$, have identity $0$, and $k a$ stands for $a + \dots + a$.

Three words are kept apart in this lesson. In a family of subgroups ordered by inclusion, a member is *maximal* if no member strictly contains it, and *largest* (or *greatest*) if it contains every member; *of largest order* refers to a number. *Minimal*, *smallest* and *of least order* are the same words turned round. A member of largest order is maximal; a maximal member need not be of largest order, and a largest member need not exist ([[grp.order.maximal-and-greatest]], [[grp.sylow.false-maximal-means-largest]]).

## Three problems first

Try each problem before opening its solution.

**Problem 1** (from [[grp.abelian.exponent]]). Let $A$ be a finite abelian group and let $m$ be the largest order of an element of $A$. Show that the order of every element of $A$ divides $m$.

<details>
<summary>Solution</summary>

$A$ is finite, so only finitely many orders occur and $m$ is defined. Choose $a \in A$ of order $m$. Suppose, for a contradiction, that some $b \in A$ has an order $n$ that does not divide $m$. Then some prime $p$ occurs in $n$ to a higher power than in $m$:

$$m = p^j u, \qquad n = p^i v, \qquad i > j \ge 0, \qquad p \nmid u, \quad p \nmid v .$$

By [[grp.foundations.order-of-power]], $a^{p^j}$ has order $m / p^j = u$ and $b^v$ has order $n / v = p^i$. The two commute, since $A$ is abelian, and their orders $u$ and $p^i$ are coprime, so their product has order $p^i u$ ([[grp.foundations.commuting-coprime-orders]]). But $p^i u > p^j u = m$, against the choice of $a$. So every order divides $m$.

*An instance.* In $A = \mathbb{Z}/12 \times \mathbb{Z}/18$ suppose we had picked $a = (0, 1)$, of order $18$, and met $b = (1, 0)$, of order $12$, which does not divide $18$. At $p = 2$: $18 = 2 \cdot 9$ and $12 = 4 \cdot 3$. Then $2a = (0, 2)$ has order $9$, $3b = (3, 0)$ has order $4$, and $(3, 2)$ has order $36$. So $a$ was not of largest order. In fact $36$ is the largest order in $A$, since $36 x = 0$ for every $x \in A$.

</details>

**Problem 2** (from [[grp.order.finite-poset-has-maximal]] and [[grp.foundations.maximal-subgroup]]). A *maximal subgroup* of a group $G$ is a subgroup $M \ne G$ such that no subgroup lies strictly between $M$ and $G$. Let $G$ be a finite group with exactly one maximal subgroup. Show that $G$ is cyclic and that $|G|$ is a power of a prime.

<details>
<summary>Solution</summary>

*Every proper subgroup lies in a maximal subgroup.* Let $H \ne G$ be a subgroup. The subgroups $K$ with $H \le K \ne G$ form a family that contains $H$, and it is finite because $G$ is. Choose a member $K$ of largest order. If some subgroup $L$ satisfied $K < L < G$, then $L$ would be a member of larger order. So $K$ is a maximal subgroup containing $H$.

*$G$ is cyclic.* Let $M$ be the only maximal subgroup; $G \ne \lbrace e \rbrace$, since the trivial group has no proper subgroup at all. Take $g \in G$ with $g \notin M$. If $\langle g \rangle \ne G$, then $\langle g \rangle$ lies in a maximal subgroup, which can only be $M$; but $g \notin M$. So $G = \langle g \rangle$.

*$|G|$ is a prime power.* Let $n = |G|$. The subgroups of a cyclic group of order $n$ are one of each order $d$ dividing $n$, and the one of order $d$ lies in the one of order $d'$ exactly when $d$ divides $d'$ ([[grp.foundations.subgroups-of-cyclic]]). For a prime $q$ dividing $n$, the subgroup of order $n/q$ is therefore maximal: a subgroup containing it has an order $d'$ with $n/q \mid d' \mid n$, so $d' = n/q$ or $d' = n$. Two different primes dividing $n$ would give two different maximal subgroups. So $n = p^k$ with $p$ prime and $k \ge 1$. (Conversely, a cyclic group of order $p^k$ with $k \ge 1$ has exactly one maximal subgroup, the one of order $p^{k-1}$.)

</details>

**Problem 3** (from [[grp.sylow.first-facts]] and [[grp.sylow.p-core]]). Let $G$ be a finite group and $p$ a prime. Let $N$ be a normal $p$-subgroup of $G$ and $T$ any $p$-subgroup. Show that some $p$-subgroup of $G$ contains both $N$ and $T$ and is contained in no larger $p$-subgroup. Find one when $G = S_4$, $p = 2$, $N = V$ and $T = \langle (1\,2) \rangle$.

<details>
<summary>Solution</summary>

*A maximal one over $T$.* The $p$-subgroups of $G$ that contain $T$ form a finite family, and $T$ is in it. Choose a member $P$ of largest order. If $Q$ is a $p$-subgroup with $P \le Q$, then $Q$ contains $T$, so it is a member, so $|Q| \le |P|$ and $Q = P$. So no $p$-subgroup strictly contains $P$.

*It contains $N$.* Since $N$ is normal, $NP$ is a subgroup ([[grp.cosets.product-is-subgroup]]), of order $|N|\,|P| / |N \cap P|$ ([[grp.cosets.product-formula]]). That number divides $|N|\,|P|$, a power of $p$, so $NP$ is a $p$-subgroup. It contains $P$, so $NP = P$ by the previous paragraph, and $N \le P$.

*In $S_4$.* The $2$-subgroups containing $(1\,2)$ have order $2$, $4$ or $8$, since $16$ does not divide $24$. One of order $8$ is

$$P = \lbrace e,\ (1\,3\,2\,4),\ (1\,2)(3\,4),\ (1\,4\,2\,3),\ (1\,2),\ (3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3) \rbrace ,$$

the symmetries of a square with corners $1, 3, 2, 4$ in that order. It contains $(1\,2)$ and all of $V$, as the argument says it must. Nothing of order $16$ contains it, so it is maximal.

</details>

**What did the three solutions share?**

<details>
<summary>Answer</summary>

Each solution picked one object out of a whole family by a measure: an element of largest order, a proper subgroup of largest order above $H$, a $p$-subgroup of largest order above $T$. The choice was possible because the family was finite and not empty. Then each showed that the chosen object has the property wanted by showing that, without it, a *better* object could be built from it: the product $a^{p^j} b^v$ of larger order, the subgroup $L$ strictly above $K$, the $p$-subgroup $NP$ strictly above $P$. None of the three solutions constructed the object it needed. Each took the best available one and argued that it cannot be improved.

</details>

## The move

**What you do.** To show that an object with a property exists, or that a chosen object has it:

1. Name a family of candidates, and check that it is not empty.
2. Name a measure on it (an order, a number of elements, an index, inclusion) and check that some member is extreme for it. Finiteness gives this, and so does the least element of a non-empty set of positive integers.
3. Take an extreme member $X$. Suppose it lacks the property, and from that failure build a member that beats $X$ in the measure. That contradicts the choice, so $X$ has the property.

Step 3 is the real work: the *improvement step*. It is usually a construction made from $X$ and a witness to the failure: a product with another element, a larger subgroup generated by $X$ and one more element, or a subset with one element dropped.

**What you need.** A family in which an extreme member exists, and an improvement step that turns every failure into a strictly better member. The two must use the same measure. If the improvement step only produces a member that is not comparable with $X$, or one that is better in a different measure, the argument proves nothing.

**What it gives.** An object with the property, and often more: every extreme member has it, not just the one chosen. In Problem 3 *every* maximal $p$-subgroup contains every normal $p$-subgroup. The move does not give a formula for the object, and it does not give uniqueness. There may be many extreme members. In Problem 3 with $G = S_4$ and $p = 2$, the choice $T = \lbrace e \rbrace$ gives a family with three extreme members, the three $2$-subgroups of order $8$; the choice $T = \langle (1\,2) \rangle$ gives a family with only one, the $P$ found there, because the three subgroups of order $8$ hold the transpositions $(1\,2)$ and $(3\,4)$, $(1\,3)$ and $(2\,4)$, and $(1\,4)$ and $(2\,3)$ respectively, so $(1\,2)$ lies in only one of them.

**Two choices of measure.** Under inclusion, an extreme member is maximal or minimal. Under a number such as the order, an extreme member is of largest or least order. The second gives the first, since a member of largest order is maximal, and it is the usual way to get a maximal member in a finite group. But the improvement step decides which measure is needed. In Problems 2 and 3 the improvement was a strictly larger subgroup, which beats $X$ under inclusion, so "maximal" was enough. In Problem 1 the improvement $a^{p^j} b^v$ does not contain $a$; it only has a larger order. So there "largest order" was needed.

## The cue

The statement asks for an object that cannot be improved, or the property wanted is one whose failure can be repaired. Signs:

- the words "maximal", "minimal", "cannot be enlarged", "no proper subset", "irredundant", "of largest order";
- an existence statement in which a candidate that fails can visibly be enlarged, shrunk or traded for a better one: add an element, multiply by a normal subgroup, drop a redundant generator;
- a statement about *every* object of a kind that is easy for the best one: "every element order divides the largest" (Problem 1), "every maximal $p$-subgroup contains $N$" (Problem 3);
- a finite family whose members are compared by a number: orders, indices, sizes of sets.

What looks like the cue and is not:

- **"The largest $X$" or "the smallest $X$", meaning one that contains (or lies in) all the others.** That needs a family closed under joins or intersections, and the right move is usually [[tech.define-the-smallest-such-object]]. An extremal choice gives a *maximal* member, and there may be several; see the comparison under Near techniques.
- **An infinite family with no bound.** In an infinite group there may be no member of largest order, and climbing may never stop. Then [[tech.take-a-maximal-object-by-zorn]] is needed, and its hypothesis can fail (the third false statement below).
- **A measure for which no improvement step exists.** Choosing an element of largest order in a non-abelian group is always possible, but the improvement of Problem 1 needs two elements to commute (the first false statement below). An extreme object is useful only if a failure can be turned into something better.
- **A statement about all elements at once**, such as "the union of the conjugates of a proper subgroup is not the whole group". There is no candidate to improve. Counting is the tool (Exercise 11).

## Worked instances

The five instances are in order of increasing disguise, measured by how much of the extremal argument the reader must supply. In the first the statement says "maximal" and the move only needs a measure to be found. In the second the statement says "minimal" and the improvement step goes through characteristic subgroups. In the third one extremal object is named in the hypothesis and the reader must supply a second one, hidden in the proof. In the fourth the extremal object is again the hypothesis, but it is extreme in one measure (inclusion) and the conclusion is in another (a count): the reader must supply both the improvement step and a bridge between the two measures, which here is linear algebra. In the fifth the statement mentions maximal subgroups only through $\Phi(G)$, and the maximal subgroup the proof needs has to be produced.

<!-- unit: kind=example id=tech.choose-an-extremal-object.eg-only-maximal-element check=attacked,script -->
**A finite poset with one maximal element.** *Serves* [[grp.order.poset]] and [[grp.order.finite-poset-has-maximal]].

*Claim.* Let $P$ be a finite partially ordered set with exactly one maximal element $m$. Then $x \le m$ for every $x \in P$.

A poset has no orders or sizes, so a measure has to be made up. For $y \in P$ let $U(y)$ be the set of elements $z$ with $y \le z$; it is finite. Fix $x \in P$. Among the elements $y$ with $x \le y$, a family that contains $x$, choose one for which $U(y)$ has the fewest elements. *Improvement step.* If some $z$ satisfied $y < z$, then $U(z) \subseteq U(y)$ by transitivity, and $y \in U(y)$ but $y \notin U(z)$, since $z \le y$ and $y \le z$ would give $y = z$. So $U(z)$ is strictly smaller, and $z$ is in the family because $x \le y < z$. That contradicts the choice of $y$. So $y$ is maximal, hence $y = m$, and $x \le m$.

*In groups.* The proper subgroups of $C_8 = \langle g \rangle$ are $\lbrace e \rbrace$, $\langle g^4 \rangle$ and $\langle g^2 \rangle$; the only maximal one is $\langle g^2 \rangle$, and it contains the others. The proper subgroups of $Q_8$ have three maximal members, $\langle i \rangle$, $\langle j \rangle$ and $\langle k \rangle$, and none contains the others. The claim needs finiteness, which was used to choose $y$; [[grp.order.false-unique-maximal-is-greatest]] gives an infinite poset with exactly one maximal element and no greatest element.

<!-- unit: kind=example id=tech.choose-an-extremal-object.eg-minimal-normal-subgroup check=attacked,script -->
**A minimal normal subgroup of a solvable group.** *Serves* [[grp.solvable.minimal-normal-elementary-abelian]].

*Claim.* Let $G$ be a finite solvable group with $G \ne \lbrace e \rbrace$. Then $G$ has a minimal normal subgroup (a normal subgroup $N \ne \lbrace e \rbrace$ that contains no normal subgroup of $G$ other than $\lbrace e \rbrace$ and $N$), and every such $N$ is elementary abelian: abelian, with $x^p = e$ for all $x \in N$, for one prime $p$.

*Existence.* The normal subgroups of $G$ other than $\lbrace e \rbrace$ form a finite family containing $G$. One of least order is minimal, since a normal subgroup strictly inside it and not trivial would have smaller order.

*Abelian.* Let $N$ be minimal normal. Its derived subgroup $N'$ is characteristic in $N$, hence normal in $G$ ([[grp.homs.characteristic-in-normal]]). *Improvement step:* if $N' \ne \lbrace e \rbrace$, then $N'$ is a non-trivial normal subgroup of $G$ inside $N$, so $N' = N$ by minimality; but $N$ is solvable ([[grp.solvable.closure-properties]]) and not trivial, and a non-trivial group with $N' = N$ has a derived series ([[grp.solvable.derived-series]]) that never reaches $\lbrace e \rbrace$. So $N' = \lbrace e \rbrace$, and $N$ is abelian.

*Exponent $p$.* Let $p$ be a prime dividing $|N|$ and $N[p] = \lbrace x \in N : x^p = e \rbrace$. As $N$ is abelian, $N[p]$ is a subgroup; it is characteristic in $N$, because an automorphism keeps the equation $x^p = e$; and it is not trivial, by Cauchy's theorem for abelian groups ([[grp.abelian.cauchy-abelian]]). So it is a non-trivial normal subgroup of $G$ inside $N$, and minimality gives $N[p] = N$.

*Examples.* The normal subgroups of $S_4$ are $\lbrace e \rbrace$, $V$, $A_4$ and $S_4$, so $V$ is the only minimal normal subgroup, and it is elementary abelian with $p = 2$. The cyclic group $C_6$ has two minimal normal subgroups, of orders $2$ and $3$; only one has the least order, so "of least order" finds *a* minimal one, not every one. Solvability is used in the improvement step only. In $A_5$, which is simple, the only minimal normal subgroup is $A_5$ itself, and there $N' = N$: the step from $N' \ne \lbrace e \rbrace$ to a contradiction fails.

<!-- unit: kind=example id=tech.choose-an-extremal-object.eg-complement-of-a-largest-cyclic check=attacked,script -->
**Two extremal choices in one proof.** *Serves* [[grp.abelian.cyclic-of-maximal-order-is-direct-factor]] and [[grp.abelian.finite-structure]].

*Claim.* Let $A$ be a finite abelian $p$-group and $u \in A$ an element of the largest order. Then $A = \langle u \rangle \times X$ for some subgroup $X$.

The first extremal object, $u$, is in the hypothesis. The proof [[grp.abelian.cyclic-of-maximal-order-is-direct-factor.proof-largest-subgroup-missing-the-cyclic]] makes a second one. The subgroups of $A$ that meet $\langle u \rangle$ only in the identity form a finite family containing $\lbrace e \rbrace$; choose a member $X$ of largest order, so that no member strictly contains $X$. *Improvement step.* If $\langle u \rangle X \ne A$, pass to $\bar A = A / X$ and write $\bar z$ for the image of $z \in A$. There $\bar u$ still has the largest order. Indeed $\bar u^k$ is the identity exactly when $u^k \in X$, which, as $\langle u \rangle \cap X = \lbrace e \rbrace$, happens exactly when $u^k = e$; so $|\bar u| = |u|$. And every $\bar z$ has order dividing $|z|$, which is at most $|u|$. Also $\langle \bar u \rangle \ne \bar A$, so some $\bar y$ of order $p$ lies outside $\langle \bar u \rangle$ (part 3 of [[grp.abelian.roots-in-a-cyclic-subgroup-of-maximal-order]]). Its preimage $X \langle y \rangle$ strictly contains $X$. It still meets $\langle u \rangle$ only in the identity: if $u^k \in X\langle y \rangle$, then $\bar u^k$ lies in $\langle \bar y \rangle \cap \langle \bar u \rangle$, which is trivial because $\langle \bar y \rangle$ has prime order and $\bar y \notin \langle \bar u \rangle$; so $u^k \in X$, and $u^k = e$. That is against the choice of $X$. So $\langle u \rangle X = A$ and the product is direct.

The first choice is what makes the second one work: the lemma used in $\bar A$ needs an element of the *largest* order there. Repeating the theorem on $X$ writes $A$ as a product of cyclic groups, which is [[tech.split-off-an-element-of-maximal-order]] and gives [[grp.abelian.finite-structure]].

*An instance.* In $A = \mathbb{Z}/4 \times \mathbb{Z}/2$ take $u = (1, 1)$, of order $4$, the largest. Then $\langle u \rangle = \lbrace (0,0), (1,1), (2,0), (3,1) \rbrace$. The subgroups meeting it only in $(0,0)$ are $\lbrace (0,0) \rbrace$, $\langle (0,1) \rangle$ and $\langle (2,1) \rangle$, and both subgroups of order $2$ are complements. With $u = (2, 0)$, of order $2$ and not the largest, the subgroups $\langle (0,1) \rangle$ and $\langle (2,1) \rangle$ are again maximal among those meeting $\langle u \rangle$ only in the identity, but $\langle u \rangle$ together with either has order $4$, not $8$; in fact $\langle (2,0) \rangle$ has no complement ([[grp.abelian.false-every-cyclic-subgroup-is-a-factor]]).

<!-- unit: kind=example id=tech.choose-an-extremal-object.eg-minimal-generating-sets-of-a-p-group check=attacked,script -->
**All minimal generating sets of a $p$-group have the same size.** *Serves* [[grp.pgroups.burnside-basis]].

*Claim.* Let $G$ be a finite $p$-group, let $\Phi(G)$ be the intersection of its maximal subgroups ([[grp.nilpotent.frattini-subgroup-definition]]), and let $\bar G = G / \Phi(G)$, a vector space over $\mathbb{F}_p$ of some dimension $d$ ([[grp.pgroups.frattini-of-p-group]], [[grp.pgroups.elementary-abelian]]). Then every generating set of $G$ with no generating proper subset has exactly $d$ elements.

The hypothesis names an extremal object, a generating set that is minimal under inclusion, but the conclusion is a count. The move is to treat each such set as an extreme member of the family of generating sets and to find an improvement step that turns a failure of the count into a smaller generating set.

*Spanning.* For $S \subseteq G$ write $\bar S$ for its image in $\bar G$. If $S$ generates $G$, the images generate $\bar G$, and in $\bar G$ the subgroup generated by a set is its span, so $\bar S$ spans. Conversely, suppose $\bar S$ spans, so that $\langle S \rangle \Phi(G) = G$. If $\langle S \rangle \ne G$, then by the first step of Problem 2 it lies in a maximal subgroup $M$, and $\Phi(G) \le M$ by the definition of $\Phi(G)$; so $G = \langle S \rangle \Phi(G) \le M \ne G$, which is impossible. So $\langle S \rangle = G$.

*The extremal object.* Let $S$ generate $G$ with no proper subset generating. *Improvement step.* If the family $(\bar s)_{s \in S}$ were linearly dependent (in particular, if two elements of $S$ had the same image), some $\bar s$ would lie in the span of the images of $S \setminus \lbrace s \rbrace$. Then those images still span $\bar G$, so $S \setminus \lbrace s \rbrace$ generates $G$: a smaller generating set, against the hypothesis on $S$. So the images of $S$ are distinct and independent, and they span: they are a basis of $\bar G$, and $|S| = d$.

*In $D_4$.* The maximal subgroups are the three subgroups of order $4$, which meet in $\langle r^2 \rangle$ (they are listed in the next instance), so $\Phi(D_4) = \langle r^2 \rangle$ and $\bar G$ has order $4$, so $d = 2$; for instance $\lbrace r, s \rbrace$ and $\lbrace s, rs \rbrace$ are minimal, and no minimal generating set of $D_4$ has three elements. The claim fails outside $p$-groups; see the second false statement.

<!-- unit: kind=example id=tech.choose-an-extremal-object.eg-frattini-non-generators check=attacked,script -->
**Non-generators.** *Serves* [[grp.nilpotent.frattini-subgroup]].

*Claim.* Let $G$ be a finite group and $\Phi(G)$ the intersection of its maximal subgroups ($\Phi(G) = G$ if there are none; [[grp.nilpotent.frattini-subgroup-definition]]). If $X \subseteq G$ and $x \in \Phi(G)$ and $\langle X, x \rangle = G$, then $\langle X \rangle = G$.

The statement mentions maximal subgroups only inside the definition of $\Phi(G)$. What it asks about is a set $X$, and the extremal object the proof needs, a maximal subgroup above $\langle X \rangle$, is named nowhere in it. Suppose $\langle X \rangle \ne G$. By the first step of Problem 2, the proper subgroups containing $\langle X \rangle$ have a member $M$ of largest order, and it is a maximal subgroup. As $x \in \Phi(G)$, also $x \in M$. So $\langle X, x \rangle \le M \ne G$, a contradiction. The move is used here only to obtain $M$, and its improvement step is that of Problem 2. The rest is a direct contradiction with the hypothesis: $x \in \Phi(G) \le M$ puts $\langle X, x \rangle$ inside $M \ne G$.

The converse holds too: if $x \notin M$ for some maximal subgroup $M$, then $\langle M, x \rangle = G$ while $\langle M \rangle = M \ne G$, so $x$ is not a non-generator. *In $D_4$.* The maximal subgroups are the three subgroups of order $4$: $\langle r \rangle$, $\lbrace e, s, r^2, r^2 s \rbrace$ and $\lbrace e, rs, r^2, r^3 s \rbrace$. They meet in $\Phi(D_4) = \langle r^2 \rangle$. So $\langle s, rs, r^2 \rangle = D_4$ allows $r^2$ to be dropped, and indeed $\langle s, rs \rangle$ contains $rs \cdot s = r$ and is $D_4$.

## Where it fails

<!-- unit: kind=false-statement id=tech.choose-an-extremal-object.false-largest-order-is-exponent check=attacked,script -->
**False: "in a finite group, the order of every element divides the largest order of an element."**

*Why it is tempting.* It is Problem 1 without the word "abelian", and the extremal choice in Problem 1 can be made in any finite group: there is always an element of largest order.

*A witness.* $S_3$. Its elements have orders $1$, $2$ and $3$, so the largest order is $3$, and $2$ does not divide $3$. This is the smallest witness: a group of order less than $6$ is abelian ([[grp.classification.order-up-to-7]]), and there Problem 1 applies. $A_4$ (orders $1$, $2$, $3$) and $S_4$ (orders $1$ to $4$) are further witnesses.

*The step that breaks.* The improvement step. With $a = (1\,2\,3)$ and $b = (1\,2)$ the recipe of Problem 1 has $p = 2$, $j = 0$, $u = 3$, $i = 1$, $v = 1$, and asks for an element of order $p^i u = 6$ from $a^{p^j} b^v = (1\,2\,3)(1\,2)$. But that product is $(1\,3)$, of order $2$: the formula for the order of a product needs the factors to commute ([[grp.foundations.commuting-coprime-orders]]). The extreme object exists; what is missing is a way to beat it. Commutativity is more than is needed: in a finite nilpotent group, elements of coprime orders commute, and the statement is true there (Exercise 13). See also [[grp.abelian.false-exponent-attained-without-commuting]].

<!-- unit: kind=false-statement id=tech.choose-an-extremal-object.false-minimal-generating-set-is-smallest check=attacked,script -->
**False: "in a finite group, a generating set with no generating proper subset has the fewest possible elements."**

*Why it is tempting.* In a vector space every basis has the same size, and the fourth worked instance proves the statement for every finite $p$-group. Choosing a generating set that cannot be shrunk looks like choosing one of least size.

*A witness.* $C_6 = \langle g \rangle$ and $S = \lbrace g^2, g^3 \rbrace$. The subgroups $\langle g^2 \rangle = \lbrace e, g^2, g^4 \rbrace$ and $\langle g^3 \rangle = \lbrace e, g^3 \rbrace$ are proper, so no proper subset of $S$ generates; and $\langle S \rangle$ contains $g^3 (g^2)^{-1} = g$, so $S$ generates. But $\lbrace g \rbrace$ has one element. This is the smallest witness. The groups of order at most $5$ are $C_1, \dots, C_5$ and $V_4$ ([[grp.classification.order-up-to-7]]). In $C_n$ with $2 \le n \le 5$ every generating set contains a single element that generates the whole group: for $n$ prime every non-identity element does, and in $C_4$ a set that avoids $g$ and $g^3$ lies in $\langle g^2 \rangle$. So the minimal generating sets of these groups are single generators; that of $C_1$ is the empty set. In $V_4$ no element generates and any two different non-identity elements do, so every minimal generating set has two elements.

*The step that breaks.* The improvement step of the fourth worked instance drops a redundant element, so it only shows that the chosen set is *minimal under inclusion*. Turning that into a count needed the linear algebra of $G / \Phi(G)$, which is special to $p$-groups. In $C_6$ the two maximal subgroups $\langle g^2 \rangle$ and $\langle g^3 \rangle$ meet in $\lbrace e \rbrace$, so $\Phi(C_6) = \lbrace e \rbrace$, and $C_6$ is not a vector space over one field. The measure that was minimised (inclusion) is not the measure asked about (the number of elements). One can always choose a generating set of fewest elements directly, but then nothing more is known about it. The plan of the $p$-groups cluster records the same witness as [[grp.pgroups.false-minimal-generating-sets-same-size]].

<!-- unit: kind=false-statement id=tech.choose-an-extremal-object.false-every-group-has-a-maximal-subgroup check=attacked -->
**False: "every group other than $\lbrace e \rbrace$ has a maximal subgroup."**

*Why it is tempting.* For finite groups it is the first step of Problem 2, and $\mathbb{Z}$ has maximal subgroups too: $p\mathbb{Z}$ for every prime $p$, because a subgroup containing $p\mathbb{Z}$ is $d\mathbb{Z}$ with $d$ dividing $p$.

*A witness.* The additive group $\mathbb{Q}$. Suppose $M$ were a maximal subgroup. The subgroups of $\mathbb{Q}/M$ correspond to the subgroups of $\mathbb{Q}$ containing $M$ ([[grp.homs.correspondence]]), so $\mathbb{Q}/M$ is a non-trivial group whose only subgroups are itself and the trivial one. Such a group is generated by any non-identity element, so it is cyclic, and it has prime order $p$, since a cyclic group of composite or infinite order has further subgroups ([[grp.foundations.subgroups-of-cyclic]]). Then $p(x + M) = M$ for every $x \in \mathbb{Q}$. But every $x \in \mathbb{Q}$ is $p \cdot (x/p)$, so $x + M = p(x/p + M) = M$, and $\mathbb{Q}/M$ is trivial, a contradiction. Every witness is infinite, by the first step of Problem 2. The Prüfer $2$-group is another ([[grp.order.false-every-group-has-maximal-subgroup]], [[grp.zoo.q-and-q-mod-z]]).

*The step that breaks.* No extreme member exists. The proper subgroups of $\mathbb{Q}$ have no orders to compare, and climbing need not stop: $\langle 1 \rangle < \langle 1/2 \rangle < \langle 1/6 \rangle < \dots < \langle 1/n! \rangle < \dots$ is a chain of proper subgroups whose union is all of $\mathbb{Q}$, since $a/b = (a \cdot (b-1)!)/b!$ lies in $\langle 1/b! \rangle$. So even Zorn's lemma ([[tech.take-a-maximal-object-by-zorn]]) does not apply to the proper subgroups: a chain of them need not have a proper upper bound. Every improvement step in the world is useless without something extreme to improve.

## Near techniques

**[[tech.take-least-exponent-and-divide]].** *Problem: every subgroup $H \ne \lbrace 0 \rbrace$ of $\mathbb{Z}$ is $n\mathbb{Z}$, where $n$ is its least positive element.* $H$ has a positive element, since with $h$ it contains $-h$, so a least one, $n$, exists. *Improvement step:* if $h \in H$ is not a multiple of $n$, write $h = qn + r$ with $0 < r < n$; then $r = h - qn \in H$ is a smaller positive element. So the near technique *is* the present move, with the measure fixed (the size of a positive integer) and the improvement step fixed (division with remainder). The same argument gives the order of an element ([[grp.foundations.order-of-element]]) and the subgroups of a free abelian group of finite rank ([[grp.abelian.subgroups-of-free-abelian]]): let $H$ be a subgroup of $\mathbb{Z}^2$. If no element of $H$ has a positive second coordinate, then none has a negative one either (with $h$, $H$ contains $-h$), and $H$ lies in $\mathbb{Z} \times \lbrace 0 \rbrace$, a copy of $\mathbb{Z}$. Otherwise the second coordinates of the elements of $H$ form a subgroup of $\mathbb{Z}$, so by the problem just solved they are the multiples of the least positive one, $n$. Take $h \in H$ with second coordinate $n$. Every element of $H$ minus a suitable multiple of $h$ has second coordinate $0$, so lies in $K = H \cap (\mathbb{Z} \times \lbrace 0 \rbrace)$, a subgroup of a copy of $\mathbb{Z}$; and a non-zero multiple of $h$ has non-zero second coordinate, so $\langle h \rangle \cap K = \lbrace 0 \rbrace$. Hence $H = \langle h \rangle \oplus K$. Where the near technique has nothing to say: Problem 1. There the improvement is a trade at one prime, not a remainder, and there is no set of integers closed under subtraction to divide in.

**[[tech.take-a-minimal-counterexample]].** *Problem: a finite abelian group $A$ whose order is divisible by a prime $p$ has an element of order $p$* ([[grp.abelian.cauchy-abelian]]). By a minimal counterexample: let $A$ be a counterexample of least order and take $a \ne e$ in $A$. If $p$ divides $|a|$, then $a^{|a|/p}$ has order $p$. If not, $A / \langle a \rangle$ is smaller and its order $|A| / |a|$ is divisible by $p$, so it has an element $b \langle a \rangle$ of order $p$; then $p$ divides $|b|$, because $b^{|b|} = e$ makes $(b \langle a \rangle)^{|b|}$ the identity, and $b^{|b|/p}$ has order $p$. That contradicts the choice of $A$. By the present move, inside one group: let $a$ have the largest order $m$. By Problem 1, $x^m = e$ for every $x \in A$. List the elements of $A$ as $x_1, \dots, x_k$; the map $(\mathbb{Z}/m)^k \to A$, $(c_1, \dots, c_k) \mapsto x_1^{c_1} \cdots x_k^{c_k}$, is well defined because each $x_i^m = e$, a homomorphism because $A$ is abelian, and onto. So $|A|$ divides $m^k$ ([[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]]), $p$ divides $m$, and $a^{m/p}$ has order $p$. Both work. A minimal counterexample is an extremal choice made among *groups*, and its "better object" is a smaller group (here a quotient), so it needs a statement that passes to quotients or subgroups. The present move chooses inside one fixed group and needs an improvement step there. The first proof is [[grp.abelian.cauchy-abelian.proof-induct-through-a-quotient]]; [[grp.abelian.cauchy-abelian.proof-product-of-orders]] is the second without the extremal choice, with the product of all the element orders in place of $m^k$.

**[[tech.take-a-maximal-object-by-zorn]].** *Problem: in a group $G$ generated by finitely many elements $g_1, \dots, g_k$, every proper subgroup $H$ lies in a maximal subgroup* ([[grp.order.maximal-subgroup-exists]]). For infinite $G$, such as $\mathbb{Z} \times \mathbb{Z}$, there is no member of largest order. Zorn's lemma ([[grp.order.zorn]]) replaces the measure: the union of a chain of proper subgroups containing $H$ is a subgroup ([[grp.order.union-of-chain-of-subgroups]]), and it is proper, since otherwise each $g_i$ would lie in some member of the chain, all $g_i$ would lie in the largest of these finitely many members, and that member would be $G$. So a maximal member exists. The improvement step is that of Problem 2; only the way of finding an extreme member has changed. The third false statement shows the hypothesis of Zorn's lemma failing in $\mathbb{Q}$, which is not finitely generated.

**[[tech.normalise-a-sylow-intersection]].** *Problem: in $S_4$, find a normal subgroup of order $4$ by looking at two Sylow $2$-subgroups.* There are three Sylow $2$-subgroups, of order $8$. Two different ones, $P$ and $Q$, satisfy $|P|\,|Q| / |P \cap Q| = |PQ| \le 24$ ([[grp.cosets.product-formula]]), so $|P \cap Q| \ge 64/24 > 2$; as $|P \cap Q|$ divides $8$ and is less than $8$, it is $4$. Choose the pair with $D = P \cap Q$ as large as possible; here every pair has $|D| = 4$. Then $D$ has index $2$ in $P$ and in $Q$, so it is normal in both, and $N_{S_4}(D)$ contains $P$ and $Q$, hence the subgroup $\langle P, Q \rangle$ they generate. That subgroup contains $P$ strictly, so its order is a multiple of $8$ larger than $8$ that divides $24$ ([[grp.cosets.lagrange]]): it is $24$. So $N_{S_4}(D) = S_4$ and $D$ is a normal subgroup of order $4$. (In fact every pair gives $D = V$.) The near technique is the present move applied to *pairs* of Sylow subgroups, with a ready-made improvement step: $N_P(D)$ is strictly larger than $D$ ([[grp.pgroups.normalisers-grow]]), so if a Sylow $p$-subgroup $R \ne P$ contained $N_P(D)$, the pair $P, R$ would meet in more than $D$, against the choice. From there the near technique forces $N_G(D)$ to be large. The move alone does not suggest *which* pairs to compare or what to do with $D$; the near technique does.

**[[tech.take-a-self-centralising-normal-subgroup]].** *Problem: in a finite $p$-group $G$, let $A$ be maximal among the abelian normal subgroups; show that $C_G(A) = A$* ([[grp.pgroups.maximal-normal-abelian-self-centralising]]). Since $A$ is abelian, $A \le C = C_G(A)$, and $C$ is normal in $G$ because $g\, C_G(A)\, g^{-1} = C_G(gAg^{-1}) = C_G(A)$. *Improvement step:* if $C \ne A$, then $C/A$ is a non-trivial normal subgroup of the $p$-group $G/A$, so it contains some $xA \ne A$ that is central in $G/A$ ([[grp.pgroups.normal-meets-centre]]). Let $B = A\langle x \rangle$. It is abelian, because $x$ commutes with $A$ and $A$ is abelian; it is normal, because $B/A = \langle xA \rangle$ is central, hence normal, in $G/A$, and $B$ is its preimage ([[grp.homs.correspondence]]); and it strictly contains $A$. That contradicts the choice of $A$. The near technique is this move with this improvement step, followed by what it is for: $G/A$ then acts faithfully on $A$ by conjugation, so it embeds in $\operatorname{Aut}(A)$. *In $D_4$:* $A = \langle r \rangle$ is maximal among the abelian normal subgroups, $C_{D_4}(A) = A$, and $D_4 / A$, of order $2$, embeds in $\operatorname{Aut}(C_4)$, of order $2$.

**[[tech.split-off-an-element-of-maximal-order]].** This is the present move specialised to finite abelian $p$-groups, followed by induction: the near technique fixes the measure (element order), the improvement step (that of the third worked instance) and the next step (split off the cyclic factor and repeat on the complement). *Problem: write $A = \mathbb{Z}/8 \times \mathbb{Z}/4 \times \mathbb{Z}/2$ as a product of cyclic groups starting from the element $u = (1, 1, 1)$.* The present move, once, gives what the third worked instance gives: $u$ has order $8$, the largest, so $A = \langle u \rangle \times X$ for some $X$ of order $8$, for instance $X = \lbrace 0 \rbrace \times \mathbb{Z}/4 \times \mathbb{Z}/2$, which meets $\langle u \rangle$ only in $0$ because the multiples $k u$ with $k \not\equiv 0 \pmod 8$ have non-zero first coordinate. It says nothing about the shape of $X$. The induction adds that: in $X$ the element $(0, 1, 0)$ has the largest order, $4$, with complement $\lbrace 0 \rbrace \times \lbrace 0 \rbrace \times \mathbb{Z}/2$, and $A = \langle u \rangle \times \langle (0,1,0) \rangle \times \langle (0,0,1) \rangle$, cyclic factors of orders $8$, $4$, $2$. Where the two part: in Problem 3 and Exercise 10 there is no element order to maximise and no factor to split off, so the near technique has nothing to say, while the present move solves both. Both fail outside abelian groups. In $Q_8$ the element $i$ has the largest order, $4$, and $\langle i \rangle$ has no complement: a complement would have order $2$, and the only element of order $2$ in $Q_8$ is $-1$, which lies in $\langle i \rangle$ ([[grp.abelian.false-maximal-order-factor-nonabelian]]). The extreme object exists but the improvement step (the lemma on roots, which uses commutativity) is lost, just as in the first false statement.

**[[tech.iterate-until-the-chain-stabilises]].** Problem 3 can be done by climbing: from $T_0 = T$, while some $p$-subgroup strictly contains $T_i$, pass to one, $T_{i+1}$. The orders strictly increase and are bounded by $|G|$, so the climb stops, at a $p$-subgroup that cannot be enlarged ([[grp.order.finite-poset-has-maximal.proof-climb-until-stuck]]). In a finite family the climb and the choice are one idea in two packagings. The near technique is the right one when there is no family to choose from but a chain is given. *Problem: let $\varphi$ be the endomorphism $x \mapsto 2x$ of $\mathbb{Z}/12$.* The kernels of its powers are $\lbrace 0, 6 \rbrace$, then $\lbrace 0, 3, 6, 9 \rbrace$, then $\lbrace 0, 3, 6, 9 \rbrace$ again; the images are $\lbrace 0, 2, \dots, 10 \rbrace$, then $\lbrace 0, 4, 8 \rbrace$, then $\lbrace 0, 4, 8 \rbrace$. Both chains stop at the second step, and $\mathbb{Z}/12 = \lbrace 0, 3, 6, 9 \rbrace \times \lbrace 0, 4, 8 \rbrace$ ([[grp.series.fitting-lemma]]). Nothing was chosen; the chain was forced.

**[[tech.define-the-smallest-such-object]].** *Problem: show that a finite group $G$ has a normal subgroup of odd order that contains every normal subgroup of odd order.* By the present move: among the normal subgroups of odd order, which include $\lbrace e \rbrace$, choose $N$ of largest order. If $K$ is another, then $NK$ is a normal subgroup of order $|N|\,|K| / |N \cap K|$, which is odd; it contains $N$, so by the choice $NK = N$ and $K \le N$. By the near technique: the family is closed under products of two members (the same computation), so the product of all its members is in it and contains them all. Both rest on the same closure property; the present move uses it as its improvement step. In $S_3$ the answer is $A_3$; in $S_4$, whose normal subgroups have orders $1, 4, 12, 24$, it is $\lbrace e \rbrace$. The two part company without closure. The present move always finds a minimal normal subgroup of a finite group $G \ne \lbrace e \rbrace$ (the second worked instance), but a smallest non-trivial normal subgroup need not exist: in $V_4$ the three subgroups of order $2$ are minimal and meet in $\lbrace e \rbrace$, which is not in the family, so "intersect with another member" is not an improvement step.

## Choose the technique

Fifteen exercises. Some are solved by the move of this lesson and some are not; deciding which is part of each exercise.

<!-- unit: kind=exercise id=x.tech.choose-an-extremal-object.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $g = (1\,2\,3\,4\,5\,6)$ in $S_6$. Let $H_1$, $H_2$ and $H_3$ be the subgroups of permutations that map the set $\lbrace 1, 3, 5 \rbrace$, the set $\lbrace 1, 4 \rbrace$ and the set $\lbrace 1, 2 \rbrace$, respectively, onto itself. For each $i$, find all integers $k$ with $g^k \in H_i$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The set $K_i = \lbrace k \in \mathbb{Z} : g^k \in H_i \rbrace$ is closed under addition and under $k \mapsto -k$, because $H_i$ is a subgroup, and it contains $6$, because $g^6 = e$. A set of integers like that consists of the multiples of its least positive member, which divides $6$. So only the least positive member has to be found. There is no family of objects to improve: the structure of the set of exponents does the work.

**Answer.** $K_1 = 2\mathbb{Z}$, $K_2 = 3\mathbb{Z}$, $K_3 = 6\mathbb{Z}$.

*Why the multiples.* Let $K$ be a set of integers closed under addition and under $k \mapsto -k$, with a least positive member $k_0$. Every multiple of $k_0$ is in $K$. If $k \in K$, divide: $k = q k_0 + r$ with $0 \le r < k_0$. Then $r = k + (-q k_0)$ is in $K$, and as $r < k_0$ it cannot be positive, so $r = 0$ and $k$ is a multiple of $k_0$.

*The least positive members.* The permutation $g^k$ sends each $j$ to the number in $\lbrace 1, \dots, 6 \rbrace$ congruent to $j + k$ modulo $6$; try $k = 1, 2, \dots$ in turn. For $H_1$: $g$ sends $1$ to $2$, outside $\lbrace 1, 3, 5 \rbrace$, while $g^2$ sends $1, 3, 5$ to $3, 5, 1$. So the least positive member of $K_1$ is $2$. For $H_2$: $g$, $g^2$ and $g^3$ send $\lbrace 1, 4 \rbrace$ to $\lbrace 2, 5 \rbrace$, $\lbrace 3, 6 \rbrace$ and $\lbrace 4, 1 \rbrace$. So the least is $3$. For $H_3$: $g, \dots, g^5$ send $\lbrace 1, 2 \rbrace$ to $\lbrace 2, 3 \rbrace$, $\lbrace 3, 4 \rbrace$, $\lbrace 4, 5 \rbrace$, $\lbrace 5, 6 \rbrace$ and $\lbrace 6, 1 \rbrace$, none of them $\lbrace 1, 2 \rbrace$, and $6 \in K_3$. So the least is $6$. By the previous paragraph, $K_1 = 2\mathbb{Z}$, $K_2 = 3\mathbb{Z}$ and $K_3 = 6\mathbb{Z}$.

**Techniques.** [[tech.take-least-exponent-and-divide]].

**Where else.** [[grp.foundations.order-of-element]], where the set of $k$ with $g^k = e$ is treated in the same way; [[grp.foundations.subgroups-of-cyclic.proof-least-positive-exponent]].

</details>

<!-- unit: kind=exercise id=x.tech.choose-an-extremal-object.02 form=true-false marking=rule level=1 check=attacked -->
**Exercise 2.** True or false? (a) In every finite group, every proper subgroup lies in a maximal subgroup. (b) In the additive group $\mathbb{Z}$, every proper subgroup lies in a maximal subgroup. (c) In the additive group $\mathbb{Q}$, every proper subgroup lies in a maximal subgroup.

<details>
<summary>Solution</summary>

*How the choice could be made.* In (a) the family of proper subgroups containing a given one is finite and not empty, so a member of largest order can be taken, and a member that is not maximal can be enlarged. In (b) and (c) the groups are infinite and no order is available: (b) can be settled by listing the subgroups, and (c) is a case where nothing extreme exists.

**Answer.** (a) True. (b) True. (c) False.

(a) Let $H \ne G$. The subgroups $K$ with $H \le K \ne G$ form a finite family containing $H$. A member $K$ of largest order is maximal: a subgroup strictly between $K$ and $G$ would be a member of larger order.

(b) The subgroups of $\mathbb{Z}$ are the $n\mathbb{Z}$ with $n \ge 0$ ([[grp.foundations.subgroups-of-cyclic]]), and $n\mathbb{Z}$ is proper unless $n = 1$. For a prime $p$, $p\mathbb{Z}$ is maximal, since a subgroup $d\mathbb{Z}$ containing it has $d$ dividing $p$. Now $0\mathbb{Z} = \lbrace 0 \rbrace \le 2\mathbb{Z}$, and for $n \ge 2$ any prime $p$ dividing $n$ gives $n\mathbb{Z} \le p\mathbb{Z}$.

(c) $\lbrace 0 \rbrace$ is proper, and $\mathbb{Q}$ has no maximal subgroup at all: a maximal $M$ would make $\mathbb{Q}/M$ cyclic of some prime order $p$, but every element of $\mathbb{Q}$ is $p$ times an element of $\mathbb{Q}$, so $\mathbb{Q}/M$ would be trivial. The details are in the third false statement above.

**Techniques.** [[tech.choose-an-extremal-object]] in (a). Parts (b) and (c) use none from the registry: (b) lists the subgroups of $\mathbb{Z}$, and (c) argues directly that $\mathbb{Q}/M$ would be cyclic of prime order and yet every element of it would be divisible by that prime. The test against an infinite group is made by the exercise, which names $\mathbb{Q}$, not by the solution.

**Where else.** [[grp.order.maximal-subgroup-exists]], the finitely generated case; [[grp.order.false-every-group-has-maximal-subgroup]]; [[grp.order.eg-maximal-subgroups-of-z]].

</details>

<!-- unit: kind=exercise id=x.tech.choose-an-extremal-object.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Let $V$ be a finite elementary abelian $p$-group, written additively and regarded as a vector space over $\mathbb{F}_p$, and let $B \subseteq V$ be linearly independent. Here is a proof that $B$ lies in a basis of $V$, with one step left out. Supply it.

1. $V$ has finitely many subsets, and $B$ is a linearly independent subset containing $B$. Choose a linearly independent subset $C \supseteq B$ with as many elements as possible.
2. Suppose $C$ does not span $V$, and take $v \in V$ outside the span of $C$.
3. *(missing)*
4. So $C \cup \lbrace v \rbrace$ is a linearly independent set containing $B$, with more elements than $C$, which contradicts the choice of $C$.
5. Hence $C$ spans $V$, and it is a basis containing $B$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The proof has chosen an extreme set and supposed it lacks the property; the missing step must build the better set and show that it is admissible.

**Answer.** *Step 3: $C \cup \lbrace v \rbrace$ is linearly independent, and $v \notin C$.* Certainly $v \notin C$, as $C$ lies in its own span. Suppose $\lambda v + \sum_{c \in C} \lambda_c c = 0$ with $\lambda$ and the $\lambda_c$ in $\mathbb{F}_p$. If $\lambda = 0$, this is a relation among the elements of $C$, so every $\lambda_c$ is $0$. If $\lambda \ne 0$, then $\lambda$ is invertible in the field $\mathbb{F}_p$ and $v = -\lambda^{-1} \sum_c \lambda_c c$ lies in the span of $C$, which is false. So all the coefficients are $0$.

**Techniques.** [[tech.choose-an-extremal-object]]; [[tech.do-linear-algebra-over-fp]].

**Where else.** [[grp.pgroups.elementary-abelian-classification.proof-choose-a-basis]]; [[grp.pgroups.elementary-abelian-complements]], where the same extension of a basis gives a complement.

</details>

<!-- unit: kind=exercise id=x.tech.choose-an-extremal-object.04 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 4.** Let $G$ be a finite group and $p$ a prime. (a) Show that $G$ has a $p$-subgroup $P$ such that every element of $N_G(P)$ whose order is a power of $p$ lies in $P$, and $p$ does not divide $[N_G(P) : P]$. (b) Find every such $P$ when $G = S_4$ and $p = 3$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Each property of $P$ says that something cannot happen. If it did, the offending element, or the offending part of the quotient, could be joined to $P$ to make a larger $p$-subgroup. So take $P$ as large as possible.

(a) The $p$-subgroups of $G$ form a finite family containing $\lbrace e \rbrace$; let $P$ be one of the largest order. *Elements of $p$-power order.* Let $x \in N_G(P)$ have order $p^a$. Inside $N_G(P)$ the subgroup $P$ is normal, so $P \langle x \rangle$ is a subgroup ([[grp.cosets.product-is-subgroup]]), of order $|P|\,p^a / |P \cap \langle x \rangle|$ ([[grp.cosets.product-formula]]), a power of $p$. It contains $P$, so by the choice of $P$ its order is at most $|P|$, and $P\langle x \rangle = P$. Hence $x \in P$.

*The index.* Suppose $p$ divides $|N_G(P)/P|$. By Cauchy's theorem ([[grp.actions.cauchy]]) the group $N_G(P)/P$ has a subgroup of order $p$. Its preimage in $N_G(P)$ is a subgroup of order $p\,|P|$ ([[grp.homs.correspondence]]), a $p$-subgroup of $G$ larger than $P$, against the choice of $P$.

(b) **Answer:** the four subgroups of order $3$. As $|S_4| = 24 = 8 \cdot 3$, a $3$-subgroup has order $1$ or $3$. For $P = \lbrace e \rbrace$ the normaliser is $S_4$, which contains $(1\,2\,3)$, of order $3$, outside $P$; so $\lbrace e \rbrace$ fails. Take $P = \langle (1\,2\,3) \rangle$. Its normaliser is the group of the six permutations of $\lbrace 1, 2, 3 \rbrace$ (fixing $4$): these normalise $P$, and a permutation moving $4$ conjugates $(1\,2\,3)$ to a $3$-cycle that moves $4$. The elements of $3$-power order in it are $e$, $(1\,2\,3)$ and $(1\,3\,2)$, all in $P$, and $[N_G(P) : P] = 2$. The other three subgroups of order $3$ are conjugates of $P$ (each is generated by a $3$-cycle, and the $3$-cycles are conjugate), and conjugation carries both properties over to them.

**Techniques.** [[tech.choose-an-extremal-object]]; [[tech.lift-from-a-quotient]] for the index.

**Where else.** [[grp.sylow.normaliser-p-elements]]; [[grp.sylow.existence.proof-maximal-subgroup-index]], which continues from (a) to show $|P| = p^n$; [[grp.sylow.maximal-has-full-order]].

</details>

<!-- unit: kind=exercise id=x.tech.choose-an-extremal-object.05 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 5.** *Claim:* in a finite group $G$, any two $p$-subgroups that are each contained in no larger $p$-subgroup have the same order. Here is a proof. Exactly one step does not follow from what comes before it. Which, and why?

1. Let $P$ and $Q$ be $p$-subgroups of $G$, each contained in no larger $p$-subgroup.
2. The $p$-subgroups of $G$ form a finite family, which contains $\lbrace e \rbrace$; let $R$ be a member of largest order.
3. No $p$-subgroup strictly contains $R$, since it would have larger order.
4. If $|P| < |R|$, then $P$ is not of the largest order, so some $p$-subgroup strictly contains $P$.
5. That contradicts the hypothesis on $P$ in step 1, so $|P| = |R|$; in the same way $|Q| = |R|$, and $|P| = |Q|$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The claim is true (it is a theorem of Sylow theory), so its truth says nothing about the proof. The test is to run the same argument with "abelian" in place of "of $p$-power order" and see whether it proves something false.

**Answer.** Step 4. Its conclusion is in fact true for $p$-subgroups, but it does not follow from its premise: not having the largest order does not mean being strictly contained in a larger member. A member of largest order cannot be enlarged, but a member that cannot be enlarged need not be of largest order; the two are compared by different measures, and step 4 reverses the implication of step 3.

The same five lines with "abelian subgroup" in place of "$p$-subgroup" would prove that all maximal abelian subgroups of a group have the same order. In $S_3$ that is false: $\langle (1\,2) \rangle$ and $A_3$ are both abelian and lie in no larger abelian subgroup (the only larger subgroup is $S_3$, which is not abelian), and their orders are $2$ and $3$. For $p$-subgroups the claim needs a real argument, such as Exercise 4 continued ([[grp.sylow.maximal-has-full-order]]) or the conjugacy of Sylow subgroups. Exercise 4 (a) chooses $P$ of largest order, but its argument uses only that no $p$-subgroup strictly contains $P$: the subgroups $P\langle x \rangle$ and the preimage that it builds both contain $P$. So its conclusions hold for every maximal $p$-subgroup, and that is the form needed here.

**Techniques.** [[tech.search-the-small-groups-first]], which finds the test case $S_3$; [[tech.carry-over-by-analogy]], which puts "abelian subgroup" in place of "$p$-subgroup" and asks whether the argument survives. Beyond that, the solution tells a maximal member from a member of largest order.

**Where else.** [[grp.sylow.false-maximal-means-largest]], the same witness; [[grp.order.false-maximal-is-greatest]].

</details>

<!-- unit: kind=exercise id=x.tech.choose-an-extremal-object.06 form=prove marking=judged level=2 check=attacked -->
**Exercise 6.** A group $G$ of order $p^k$, with $p$ prime, acts on a finite set $X$ whose number of elements is not divisible by $p$. Show that some point of $X$ is fixed by every element of $G$.

<details>
<summary>Solution</summary>

*How the choice could be made.* An existence statement about a point invites looking at an orbit of least size and trying to show that it is a single point. But nothing turns a larger orbit into a smaller one, so there is no improvement step. The sizes of the orbits are what is known, and a count finishes the problem.

By the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]) each orbit has $[G : G_x]$ elements, a divisor of $p^k$, so a power of $p$. A point is fixed by all of $G$ exactly when its orbit has one element. If no orbit had one element, every orbit size would be divisible by $p$, and $X$, the disjoint union of the orbits, would have a number of elements divisible by $p$. It does not; so some orbit is a single fixed point.

**Techniques.** [[tech.orbit-sizes-divide-the-order]]; [[tech.count-fixed-points-mod-p]].

**Where else.** [[grp.actions.fixed-point-congruence]]; [[grp.sylow.containment.proof-fixed-coset]], where the set is the cosets of a Sylow subgroup.

</details>

<!-- unit: kind=exercise id=x.tech.choose-an-extremal-object.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** Let $A = \mathbb{Z}/8 \times \mathbb{Z}/2$. (a) List the subgroups $X$ with $A = \langle (1, 0) \rangle \times X$. (b) Let $v = (2, 1)$. List the cyclic subgroups of $A$ that contain $v$, and the subgroups $X$ with $A = \langle v \rangle \times X$.

<details>
<summary>Solution</summary>

*How the choice could be made.* $(1, 0)$ has order $8$, the largest order in $A$, so a complement exists by the third worked instance, and finding it is a short search. The element $v$ has order $4$; nothing guarantees a complement, and the question has to be settled by listing.

**Answer.** (a) $\langle (0, 1) \rangle$ and $\langle (4, 1) \rangle$. (b) Only $\langle v \rangle$ itself; there is no such $X$.

(a) A complement $X$ has order $16/8 = 2$, so $X = \langle x \rangle$ with $x$ of order $2$ and $x \notin \langle (1, 0) \rangle$. The elements of order $2$ are $(4, 0)$, $(0, 1)$ and $(4, 1)$, and $(4, 0) \in \langle (1, 0) \rangle$. For each of the other two, $\langle (1, 0) \rangle \cap X = \lbrace 0 \rbrace$ and the product has $16$ elements, so it is $A$.

(b) $\langle v \rangle = \lbrace (0,0), (2,1), (4,0), (6,1) \rbrace$, of order $4$. A cyclic subgroup containing it strictly would have order $8$, generated by some $(a, b)$ with $a$ odd; but the multiples of $(a, b)$ with even first coordinate are the even multiples, and their second coordinate is $0$. So $v$ is in no cyclic subgroup of order $8$: it lies in no larger cyclic subgroup. A complement would have order $4$ and meet $\langle v \rangle$ only in $(0, 0)$, so it could not contain $(4, 0)$. But the subgroups of order $4$ are $\langle (2, 0) \rangle$, $\langle (2, 1) \rangle$ and $\lbrace (0,0), (4,0), (0,1), (4,1) \rbrace$ (a cyclic one is generated by an element of order $4$, and these are $(2, 0)$, $(6, 0)$, $(2, 1)$, $(6, 1)$; a non-cyclic one consists of $(0,0)$ and the three elements of order $2$), and each contains $(4, 0)$.

So an element that lies in no larger cyclic subgroup need not split off: the measure that the third worked instance needs is the *order* of the element, not maximality under inclusion among cyclic subgroups.

**Techniques.** None from the registry. Part (a) relies on the existence of a complement proved in the third worked instance and finds the complements by listing the elements of order $2$; (b) is a direct check of the subgroups of order $4$.

**Where else.** [[grp.abelian.false-maximal-cyclic-subgroup-is-a-factor]]; [[grp.abelian.false-every-cyclic-subgroup-is-a-factor]]; [[grp.abelian.cyclic-of-maximal-order-is-direct-factor]].

</details>

<!-- unit: kind=exercise id=x.tech.choose-an-extremal-object.08 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 8.** Let $p$ be a prime and $G \ne \lbrace e \rbrace$ a finite group whose order is a power of $p$. The lines below, in the right order, prove that $G$ has a normal subgroup of index $p$. Two lines do not belong. Put the others in order.

- **A.** $G/N$ is a $p$-group other than the identity, so its centre is a normal subgroup other than the identity (the centre of a non-trivial finite $p$-group is not trivial). As $G/N$ has only two normal subgroups, its centre is all of $G/N$, and $G/N$ is abelian.
- **B.** Take $x \in G/N$ other than the identity. Then $\langle x \rangle = G/N$, of order $p^k$ with $k \ge 1$. If $k \ge 2$, then $\langle x^p \rangle$ has order $p^{k-1}$, neither $1$ nor $p^k$, which is impossible; so $G/N$ has order $p$, and $[G : N] = p$.
- **C.** Since $N$ has the largest order among the proper normal subgroups, $G/N$ has the least order among the quotients of $G$ other than the trivial one, so its order is $p$.
- **D.** Among the proper normal subgroups of $G$, which include $\lbrace e \rbrace$ because $G \ne \lbrace e \rbrace$, choose one, $N$, of largest order.
- **E.** As $G/N$ is abelian, all its subgroups are normal, so $G/N$ has no subgroups other than its identity and itself.
- **F.** Every subgroup of a $p$-group is normal, so $G/N$ has no subgroups other than its identity and itself.
- **G.** If $G/N$ had a normal subgroup other than its identity and itself, its preimage would be a normal subgroup $K$ of $G$ with $N < K < G$, and $|K| > |N|$ would contradict the choice of $N$. So $G/N$ has exactly two normal subgroups.

<details>
<summary>Solution</summary>

*How the choice could be made.* A normal subgroup of index $p$ is one that cannot be enlarged among proper normal subgroups and whose quotient is as small as possible. Taking a proper normal subgroup of largest order gives the first property for free, and the rest of the proof shows that the quotient is then forced to have order $p$.

**Answer.** D, G, A, E, B. Lines C and F do not belong.

D chooses $N$. G uses the choice and the correspondence theorem. A uses G's conclusion that there are only two normal subgroups. E uses A's conclusion that $G/N$ is abelian, together with G. B uses E. Each line needs the one before it, so no other order is a proof.

C assumes what is to be proved: that $G/N$ has the least order among non-trivial quotients is true, but nothing yet shows that a quotient of order $p$ exists. F is false: in $D_4$ the subgroup $\lbrace e, s \rbrace$ is not normal, since $r s r^{-1} = r^2 s$.

**Techniques.** [[tech.choose-an-extremal-object]]; [[tech.take-a-maximal-normal-subgroup]].

**Where else.** [[grp.pgroups.subgroups-of-every-order]]; [[grp.pgroups.maximal-subgroups]], whose maximal subgroups are all normal of index $p$; [[grp.series.composition-series-exists.proof-descend-through-maximal-normal-subgroups]].

</details>

<!-- unit: kind=exercise id=x.tech.choose-an-extremal-object.09 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 9.** Find the smallest group that can be generated by one element and that also has a generating set of three elements no proper subset of which generates it.

<details>
<summary>Solution</summary>

*How the choice could be made.* "Smallest" here is a search, not a move: the group must be cyclic, the cyclic groups are known, and the question is for which $n$ a set of three residues modulo $n$ can generate while no two of them do. That is arithmetic of greatest common divisors.

**Answer.** The cyclic group of order $30$, for instance $\mathbb{Z}/30$ with $\lbrace 6, 10, 15 \rbrace$.

A group generated by one element is cyclic, so it is $\mathbb{Z}/n$ for some $n$ (it must be finite, to be smallest). In $\mathbb{Z}/n$ the subgroup generated by the residues of $a_1, \dots, a_k$ is the image of $a_1\mathbb{Z} + \dots + a_k\mathbb{Z} + n\mathbb{Z} = g\mathbb{Z}$, where $g = \gcd(a_1, \dots, a_k, n)$; so the residues generate $\mathbb{Z}/n$ exactly when $g = 1$.

*$n \ge 30$.* Let $\lbrace a, b, c \rbrace$ generate $\mathbb{Z}/n$ with no two of them generating. Then $\gcd(a, b, n) > 1$; let $p_c$ be a prime dividing it. It does not divide $c$, since $\gcd(a, b, c, n) = 1$. In the same way there are primes $p_a$, dividing $b$, $c$, $n$ but not $a$, and $p_b$, dividing $a$, $c$, $n$ but not $b$. These three primes are different: $p_c$ does not divide $c$, while $p_a$ and $p_b$ do, and likewise for the others. All three divide $n$, so $n \ge 2 \cdot 3 \cdot 5 = 30$.

*$n = 30$ works.* $\gcd(6, 10, 15, 30) = 1$, while $\gcd(6, 10, 30) = 2$, $\gcd(6, 15, 30) = 3$ and $\gcd(10, 15, 30) = 5$; so the three generate and no two do, and no one of them does either.

**Techniques.** None from the registry. The solution translates generation in $\mathbb{Z}/n$ into greatest common divisors and assigns one prime to each element left out.

**Where else.** The second false statement above, whose witness $C_6$ is the case of two elements; [[grp.pgroups.false-minimal-generating-sets-same-size]]; [[grp.zoo.cn-generators]].

</details>

<!-- unit: kind=exercise id=x.tech.choose-an-extremal-object.10 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 10.** (a) Show that every finite group $G$ has an abelian subgroup $H$ with $C_G(H) = H$. (b) Find all such $H$ when $G = S_3$.

<details>
<summary>Solution</summary>

*How the choice could be made.* An abelian subgroup always lies inside its centraliser; the claim is that for a good choice nothing else does. An element of the centraliser outside $H$ would enlarge $H$ to a larger abelian subgroup, so the good choice is one that cannot be enlarged.

(a) The abelian subgroups of $G$ form a finite family containing $\lbrace e \rbrace$. Choose a member $H$ of largest order. As $H$ is abelian, $H \le C_G(H)$. If $x \in C_G(H)$ and $x \notin H$, then $H$ and $x$ generate an abelian subgroup, since its generators commute with one another ([[grp.foundations.generated-by-commuting]]), and it is larger than $H$. That contradicts the choice of $H$; so $C_G(H) = H$.

The argument shows that every *maximal* abelian subgroup satisfies $C_G(H) = H$, and the converse holds: if $C_G(H) = H$ and $K \ge H$ is abelian, then $K \le C_G(H) = H$. So the subgroups asked for are exactly the maximal abelian subgroups.

(b) The abelian subgroups of $S_3$ are $\lbrace e \rbrace$, the three subgroups of order $2$ and $A_3$. The subgroup $\lbrace e \rbrace$ has centraliser $S_3$. The centraliser of $(1\,2)$ is $\langle (1\,2) \rangle$, since $(1\,3)$, $(2\,3)$ and the $3$-cycles do not commute with $(1\,2)$; the same holds for the other two transpositions. The centraliser of $A_3$ is $A_3$, since no transposition commutes with $(1\,2\,3)$. **Answer:** $\langle (1\,2) \rangle$, $\langle (1\,3) \rangle$, $\langle (2\,3) \rangle$ and $A_3$. They have different orders, so "maximal" here does not mean "of largest order".

**Techniques.** [[tech.choose-an-extremal-object]].

**Where else.** [[grp.pgroups.maximal-normal-abelian-self-centralising]], the same improvement step among normal abelian subgroups; [[grp.sylow.false-maximal-means-largest]]; [[grp.cosets.centraliser]].

</details>

<!-- unit: kind=exercise id=x.tech.choose-an-extremal-object.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $G$ be a finite group and $H$ a subgroup with $H \ne G$. Show that some element of $G$ lies in no conjugate $gHg^{-1}$ of $H$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The statement is about the union of all conjugates at once. There is no candidate to choose and improve; what is known is how many conjugates there are and how much they overlap. So count.

The conjugates of $H$ correspond to the cosets of the normaliser $N_G(H)$, so there are $[G : N_G(H)]$ of them ([[grp.cosets.normaliser]]), and as $H \le N_G(H)$ this is at most $n = [G : H]$. Each conjugate has $|H|$ elements, and all contain $e$. So their union has at most $1 + n\,(|H| - 1) = |G| - n + 1$ elements. Since $H \ne G$, $n \ge 2$, and the union has at most $|G| - 1$ elements.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]].

**Where else.** [[grp.cosets.union-of-conjugates]]; [[grp.cosets.false-normal-closure-is-union-of-conjugates]], about what the union is not.

</details>

<!-- unit: kind=exercise id=x.tech.choose-an-extremal-object.12 form=prove marking=judged level=3 check=attacked -->
**Exercise 12.** Let $G$ be a finite group in which, for every positive integer $n$, the equation $x^n = e$ has at most $n$ solutions. Show that $G$ is cyclic.

<details>
<summary>Solution</summary>

*How the choice could be made.* Take $a$ of largest order $m$. If every element order divided $m$, all $|G|$ elements would solve $x^m = e$, so $|G| \le m$ and $G = \langle a \rangle$. But that divisibility is Problem 1, which needs $G$ abelian, and the first false statement shows it can fail otherwise. Nothing in the hypothesis lets two elements be multiplied with control of the order, so the improvement step is not available. The hypothesis is a bound on numbers of solutions; that points to sorting the elements by their orders and counting.

For each divisor $d$ of $|G|$ let $\psi(d)$ be the number of elements of order $d$; every element order divides $|G|$ ([[grp.cosets.lagrange]]), so $\sum_{d} \psi(d) = |G|$, the sum over the divisors of $|G|$. If $\psi(d) \ge 1$, take $g$ of order $d$. The $d$ elements of $\langle g \rangle$ all satisfy $x^d = e$, so by the hypothesis they are all the solutions; every element of order $d$ is one of them, and $\langle g \rangle$ has exactly $\varphi(d)$ elements of order $d$ ([[grp.zoo.cn-generators]]). So $\psi(d)$ is $0$ or $\varphi(d)$, and in either case $\psi(d) \le \varphi(d)$. Now

$$|G| = \sum_{d} \psi(d) \le \sum_{d} \varphi(d) = |G|$$

by [[grp.foundations.totient-sum]]. So $\psi(d) = \varphi(d)$ for every $d$, in particular $\psi(|G|) = \varphi(|G|) \ge 1$: some element has order $|G|$, and $G$ is cyclic.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** [[grp.foundations.cyclic-by-counting]]; [[grp.abelian.finite-subgroup-of-field-cyclic.proof-count-solutions]]; for an abelian $G$ the extremal route above works, and is [[grp.abelian.finite-subgroup-of-field-cyclic.proof-roots-against-exponent]].

</details>

<!-- unit: kind=exercise id=x.tech.choose-an-extremal-object.13 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 13.** For a finite group $G$ let $m(G)$ be the largest order of an element and $\exp(G)$ the least common multiple of the element orders. (a) Compute both for $S_3$, $D_4$, $Q_8$, $A_4$, $D_6$ and $S_4$. (b) For abelian groups $m(G) = \exp(G)$. Find a larger class of groups for which this holds, and prove it. (c) Does the converse of your result hold?

<details>
<summary>Solution</summary>

*How the choice could be made.* The equality $m(G) = \exp(G)$ says that every order divides the largest one, which is what Problem 1 proved by an extremal choice. The question is where that proof's improvement step survives. It needed two elements of coprime orders to commute, so look for groups where such elements always commute.

**(a)**

| Group | Element orders | $m(G)$ | $\exp(G)$ |
|---|---|---|---|
| $S_3$ | 1, 2, 3 | 3 | 6 |
| $D_4$ | 1, 2, 4 | 4 | 4 |
| $Q_8$ | 1, 2, 4 | 4 | 4 |
| $A_4$ | 1, 2, 3 | 3 | 6 |
| $D_6$ | 1, 2, 3, 6 | 6 | 6 |
| $S_4$ | 1, 2, 3, 4 | 4 | 12 |

In $D_6$ the rotations $r$ and $r^{-1} = r^5$ have order $6$, $r^2$ and $r^4$ order $3$, $r^3$ order $2$, and the six reflections order $2$.

**(b)** *Conjecture: $m(G) = \exp(G)$ for every finite nilpotent group.* $D_4$ and $Q_8$, which are $2$-groups and so nilpotent, fit it. *Proof.* In a finite nilpotent group two elements of coprime orders commute ([[grp.nilpotent.coprime-orders-commute]]). Run the proof of Problem 1: take $a$ of order $m = m(G)$, and suppose some $b$ has an order $n$ not dividing $m$, with a prime $p$ and $m = p^j u$, $n = p^i v$, $i > j$, as there. The elements $a^{p^j}$ and $b^v$ have the coprime orders $u$ and $p^i$, so they commute, and their product has order $p^i u > m$. That contradicts the choice of $a$. So every order divides $m$, and $\exp(G) = m$.

**(c)** No. $D_6$ has $m(D_6) = \exp(D_6) = 6$, but it is not nilpotent: $r^2$, of order $3$, and $s$, of order $2$, do not commute, since $s r^2 s = r^{-2} = r^4 \ne r^2$, and in a nilpotent group they would.

*What else a reader might find.* $m(G)$ always divides $\exp(G)$, since $\exp(G)$ is a common multiple of the orders, and the quotient can be large ($3$ for $S_4$). No group of order less than $12$ is a counterexample to the converse, so $D_6$ has the least possible order. A group whose order is a power of a prime is nilpotent, and below $12$ the only orders that are not prime powers (or $1$) are $6 = 2 \cdot 3$ and $10 = 2 \cdot 5$. A group $G$ of order $pq$, with $p \ne q$ primes, has elements of order $p$ and of order $q$ ([[grp.actions.cauchy]]), so $pq$ divides $\exp(G)$; if $m(G) = \exp(G)$, some element has order $pq = |G|$, and $G$ is cyclic, hence nilpotent. The other non-nilpotent groups in the table, and $D_5$ and $C_3 \rtimes C_4$ (the group of order $12$ in which an element of order $4$ inverts a normal subgroup of order $3$), have $m(G) < \exp(G)$: $3 < 6$, $3 < 6$, $4 < 12$, $5 < 10$ and $6 < 12$. The equality says exactly that some element has order $\exp(G)$, which is what [[grp.abelian.exponent]] gives for abelian groups.

**Techniques.** [[tech.choose-an-extremal-object]]; [[tech.tabulate-and-guess]] for the conjecture; [[tech.ask-what-the-proof-used]] for (b), which finds the one thing Problem 1's proof used (elements of coprime orders commute) and states the result for the groups that have it.

**Where else.** [[grp.abelian.exponent.proof-larger-element]]; [[grp.nilpotent.direct-product-of-sylows]], from which the conjecture also follows prime by prime; [[grp.abelian.false-exponent-attained-without-commuting]].

</details>

<!-- unit: kind=exercise id=x.tech.choose-an-extremal-object.14 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 14.** Let $G$ be a finite group and $N$ a normal subgroup. Call a subgroup $H$ a *supplement* of $N$ if $NH = G$. (a) Show that $N$ has a supplement $H$ that contains no other supplement of $N$, and that every such $H$ has the property that $H \cap N$ lies in every maximal subgroup of $H$. (b) Find all such $H$ when $G = S_4$ and $N = V$, and when $G = C_4$ and $N$ is its subgroup of order $2$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A supplement that contains no smaller supplement is an extremal object under inclusion, and it exists because $G$ is finite. The property asked for fails only if some maximal subgroup $M$ of $H$ misses part of $H \cap N$; such an $M$ looks like a candidate for a smaller supplement.

(a) *Existence.* $G$ is a supplement, so the supplements form a finite non-empty family; a member $H$ of least order contains no other member, since that member would have smaller order.

*The property.* Let $H$ be a supplement containing no other supplement, and suppose some maximal subgroup $M$ of $H$ does not contain $H \cap N$. Since $N$ is normal in $G$, $H \cap N$ is normal in $H$, so $(H \cap N) M$ is a subgroup of $H$ ([[grp.cosets.product-is-subgroup]]). It contains $M$ strictly, so it is $H$, by maximality of $M$. Then

$$G = NH = N (H \cap N) M = NM ,$$

because $H \cap N \le N$. So $M$ is a supplement of $N$ strictly inside $H$, against the choice of $H$.

(b) *$S_4$ and $V$.* $|VH| = 4\,|H| / |V \cap H|$, so $H$ is a supplement exactly when $|H| / |V \cap H| = 6$. A subgroup of order $6$ meets $V$ in a subgroup whose order divides $\gcd(6, 4) = 2$; the subgroups of order $6$ are the four stabilisers of a point, each a copy of $S_3$ ([[grp.zoo.s4-subgroups-of-order-6]]), and they contain no product of two transpositions, so they meet $V$ in $\lbrace e \rbrace$ and are supplements. Their proper subgroups have order at most $3$, too small to be supplements, so these four contain no other supplement. Any supplement has $|H| = 6\,|V \cap H|$ with $|V \cap H|$ equal to $1$, $2$ or $4$, so it has order $6$, $12$ or $24$. The only subgroup of order $12$ is $A_4$, which contains $V$, so $|A_4| / |V \cap A_4| = 3$ and it is not a supplement; $S_4$ is one, but it contains the four of order $6$. So the answer is the four point stabilisers. For each, $H \cap V = \lbrace e \rbrace$, which lies in everything.

*$C_4 = \langle g \rangle$ and $N = \langle g^2 \rangle$.* $N \lbrace e \rbrace = N$ and $N N = N$ are not $C_4$, so the only supplement is $C_4$ itself. Then $H \cap N = N$, and the only maximal subgroup of $C_4$ is $\langle g^2 \rangle = N$, which contains it. Here $H \cap N$ is not trivial, and lies in the Frattini subgroup of $H$, as (a) says it must.

**Techniques.** [[tech.choose-an-extremal-object]]; [[tech.supplement-a-maximal-subgroup]] for the step $(H \cap N) M = H$.

**Where else.** [[grp.nilpotent.frattini-supplement]]; [[tech.discard-non-generators]]; the fifth worked instance.

</details>

<!-- unit: kind=exercise id=x.tech.choose-an-extremal-object.15 form=prove marking=judged level=2 check=attacked -->
**Exercise 15.** Let $G$ be a finite group and $S$ a generating set of $G$ no proper subset of which generates $G$. Show that $|G| \ge 2^{|S|}$, and that for every $k \ge 0$ some group of order $2^k$ has such a set with $k$ elements.

<details>
<summary>Solution</summary>

*How the choice could be made.* $S$ is given as an extremal object: it cannot be made smaller. A bound on $|G|$ in terms of $|S|$ suggests a chain of subgroups, one more element of $S$ at each step; the extremal property should make every step strict, since a step that adds nothing would show that an element of $S$ is redundant.

Write $S = \lbrace s_1, \dots, s_k \rbrace$ and $H_i = \langle s_1, \dots, s_i \rangle$, with $H_0 = \lbrace e \rbrace$. If $s_{i+1} \in H_i$ for some $i < k$, then the subgroup generated by $S \setminus \lbrace s_{i+1} \rbrace$ contains $s_1, \dots, s_i$, hence $H_i$, hence $s_{i+1}$, hence all of $S$, so it is $G$: a proper subset of $S$ generates, against the hypothesis. So $H_0 < H_1 < \dots < H_k = G$, each strictly inside the next. By [[grp.cosets.lagrange]] each $|H_{i+1}|$ is a multiple of $|H_i|$ and larger, so at least $2\,|H_i|$, and $|G| \ge 2^k$.

For the second part take $C_2^k$ and its $k$ standard basis vectors (the empty set when $k = 0$): leaving one out generates the subgroup where that coordinate is $0$, of order $2^{k-1}$.

**Techniques.** [[tech.choose-an-extremal-object]]: the improvement step (drop $s_{i+1}$) makes every step of the chain strict.

**Where else.** [[grp.order.chain-length-bound]]; the fourth worked instance, where the same improvement step gives the exact size for a $p$-group; [[grp.abelian.minimal-number-of-generators]].

</details>

## Where it lives

The move is [[tech.choose-an-extremal-object]] in the registry. Places where it is used, or where the plan of the library calls for it:

- **Abelian groups.** [[grp.abelian.exponent]], in [[grp.abelian.exponent.proof-larger-element]]; [[grp.abelian.cyclic-of-maximal-order-is-direct-factor]], in [[grp.abelian.cyclic-of-maximal-order-is-direct-factor.proof-largest-subgroup-missing-the-cyclic]], and through it [[grp.abelian.finite-structure]]; [[grp.abelian.subgroups-of-free-abelian]], with a least positive coordinate.
- **Sylow subgroups.** [[grp.sylow.first-facts]], in [[grp.sylow.first-facts.proof-largest-in-a-finite-family]]; [[grp.sylow.containment]]; [[grp.sylow.p-core]]; [[grp.sylow.normaliser-p-elements]]; [[grp.sylow.existence.proof-maximal-subgroup-index]].
- **$p$-groups.** [[grp.pgroups.burnside-basis]]; [[grp.pgroups.maximal-normal-abelian-self-centralising]]; [[grp.pgroups.subgroups-of-every-order]] (Exercise 8).
- **Orders and lattices.** [[grp.order.poset]], [[grp.order.finite-poset-has-maximal]] and [[grp.order.maximal-and-greatest]]; [[grp.order.well-founded-induction.proof-minimal-counterexample]], where the extreme member is a minimal counterexample.
- **Solvable and nilpotent groups.** [[grp.solvable.minimal-normal-elementary-abelian]]; [[grp.nilpotent.frattini-subgroup]] and [[grp.nilpotent.frattini-supplement]].
- **Series.** [[grp.series.composition-series-exists.proof-take-a-series-of-greatest-length]] and [[grp.series.composition-series-exists.proof-descend-through-maximal-normal-subgroups]].
- **Special cases with their own names.** [[tech.take-least-exponent-and-divide]] (least positive integers), [[tech.split-off-an-element-of-maximal-order]], [[tech.take-a-self-centralising-normal-subgroup]], [[tech.normalise-a-sylow-intersection]], and, among groups rather than inside one group, [[tech.take-a-minimal-counterexample]].
- **In this lesson.** Problems 1 to 3; the five worked instances; Exercises 2 (a), 3, 4, 8, 10, 13, 14 and 15.

## Check record

**State.** This lesson has been written, scripted and attacked twice (rounds 1 and 2, 5 December 2026). In round 1 the attacker examined every unit, re-derived each argument and recomputed the concrete claims by brute force, and raised the thirteen objections numbered 1 to 13 below. In round 2 a second attacker examined every unit in its scope: the third, fourth and fifth worked instances, the first two false statements, Exercises 1, 2, 5, 7, 13, 14 and 15, the introduction to Worked instances, and the passages changed in round 1 ("What it gives" and three comparisons under Near techniques). It re-derived each and recomputed their concrete claims, and raised the six objections numbered 14 to 19. All nineteen were checked by the writer, by computation where possible; the attackers were right on all nineteen, and each has been fixed. No objection is open, and no unit is disputed. Every unit is marked `attacked`: the units outside round 2's scope on the strength of round 1. Nothing here has been read by a mathematician.

**Script.** `checks/choose-an-extremal-object.py` is plain Python, needs no packages, runs in a few seconds and prints one line for each unit it checks. It builds each finite group as a set of permutations, as a product of cyclic groups written additively, or, for $Q_8$ and $C_3 \rtimes C_4$, from an explicit multiplication rule (the quaternion units, and pairs $(a, b)$ with $a$ modulo $3$, $b$ modulo $4$ and the generator of $C_4$ inverting $C_3$), for which it checks associativity, the identity and inverses, that the group is not abelian, and, for $C_3 \rtimes C_4$, that it has a normal subgroup of order $3$ and an element of order $4$. It also lists every group structure on a set of at most five elements, by filling Cayley tables row by row and testing associativity. It finds subgroups, normal subgroups, maximal subgroups, centralisers, normalisers, Frattini subgroups and minimal generating sets by brute force. It does not assume the move: an object said to be extreme is compared with every member of its family, and a property said to follow is tested directly.

**Units marked `script`.** Every concrete claim in the unit is asserted.

- The five worked instances. For the first, the proper subgroups of $C_8$ and of $Q_8$ and their maximal members; the script also tests the claim on every partial order on a set of at most four elements. For the second, the normal subgroups of $S_4$, $C_6$ and $A_5$, the minimal normal subgroups, that $V$ is elementary abelian, and that $A_5$ equals its derived subgroup. For the third, the subgroups of $\mathbb{Z}/4 \times \mathbb{Z}/2$ meeting $\langle (1,1) \rangle$ and $\langle (2,0) \rangle$ only in $0$, the maximal ones, and which are complements; the claim, and the step $|\bar u| = |u|$, are also tested for every element of largest order in six abelian $p$-groups. For the fourth, that every minimal generating set of $D_4$ has two elements, with the same test of the claim for $Q_8$, $C_8$, $C_4 \times C_2$ and $C_2^3$, and, in each of these five groups, that every subset $S$ with $\langle S \rangle \Phi(G) = G$ generates $G$. For the fifth, the maximal subgroups of $D_4$, $\Phi(D_4) = \langle r^2 \rangle$, and $\langle s, rs \rangle = D_4$; the non-generator property is also tested for every subset of size at most two and every element of $\Phi$ in $D_4$, $Q_8$, $S_4$ and $C_{12}$.
- The first two false statements: the element orders of $S_3$, $A_4$, $S_4$, the product $(1\,2\,3)(1\,2) = (1\,3)$, the claims about $C_6$, $\Phi(C_6)$, the minimal generating sets of $C_1, \dots, C_5$ and $V_4$, that no element generates $V_4$, and that every two different non-identity elements of $V_4$ generate it. That every group of order at most $5$ is abelian, is cyclic or is $V_4$, and has minimal generating sets of only one size, is asserted over every group table of order at most $5$.
- Exercises 1, 4, 5, 7, 8, 9, 10, 13 and 14: every concrete answer and every concrete claim in their solutions. For Exercise 1, all $k$ from $-12$ to $12$ (the answer depends only on $k$ modulo $6$), the images of the three sets under $g, \dots, g^5$, and the least positive members $2$, $3$, $6$. For Exercise 4, that the subgroups $P$ of $S_4$ with the two properties for $p = 3$ are exactly the four of order $3$, and the normaliser computation; the two properties are also tested for a $p$-subgroup of largest order in eight small groups and $p = 2, 3, 5$. For Exercise 8, that $\lbrace e, s \rbrace$ is not normal in $D_4$. For Exercise 9, that no $\mathbb{Z}/n$ with $n < 30$ has a three-element generating set with no generating proper subset, and that $\lbrace 6, 10, 15 \rbrace$ is one in $\mathbb{Z}/30$. For Exercise 13, the table, the order of each rotation $r^k$ of $D_6$ ($1, 6, 3, 2, 3, 6$ for $k = 0, \dots, 5$) and of each reflection ($2$), that $D_4$ and $Q_8$ have elements of coprime orders commuting while $S_3$, $A_4$, $D_6$, $S_4$, $D_5$ and $C_3 \rtimes C_4$ do not, the values of $m$ and $\exp$ for $D_5$ and $C_3 \rtimes C_4$, and that $6$ and $10$ are the only orders below $12$ other than $1$ that are not prime powers; the rest of the claim about orders below $12$ is the argument in the text, using that groups of prime-power order are nilpotent. For Exercise 14, all minimal supplements of $V$ in $S_4$ and of the subgroup of order $2$ in $C_4$, found by brute force, and the property of (a) for every normal subgroup of $S_3$, $S_4$, $D_4$, $Q_8$, $A_4$, $D_6$ and $C_{12}$.
- Not units, but asserted as well: the concrete claims of the three opening problems (Problem 2 is also tested for every cyclic group of order at most $40$ and for $V_4$, $S_3$, $D_4$, $Q_8$ and $A_4$); the claims under "What it gives" (with $T = \lbrace e \rbrace$ three maximal $2$-subgroups of $S_4$, with $T = \langle (1\,2) \rangle$ exactly one, $P$; each holds two of the six transpositions); and those of the comparisons under Near techniques (the endomorphism of $\mathbb{Z}/12$; the Sylow $2$-subgroups of $S_4$, their pairwise intersections of order $4$, normal in both members of the pair, and the subgroup each pair generates, $S_4$; the decomposition of $\mathbb{Z}/8 \times \mathbb{Z}/4 \times \mathbb{Z}/2$ from $(1,1,1)$; the abelian normal subgroups of $D_4$ and their centralisers; the complement question in $Q_8$; the normal subgroups of odd order in $S_3$, $S_4$ and $V_4$).

**Units not marked `script` for which the script checks instances only.** The third false statement: that $a/b$ lies in $\langle 1/b! \rangle$ for $1 \le b \le 8$ and $|a| \le 50$; the rest is an argument about an infinite group. Exercise 2 (a): every proper subgroup of each finite group above lies in a maximal subgroup. Exercise 11: for every proper subgroup of $S_4$, $A_4$ and $D_6$, the union of its conjugates misses an element. Exercise 15: the bound for every minimal generating set of each group above of order at most $16$, and the example $C_2^k$ for $k \le 4$.

**Not checked by the script.** Exercises 3, 6 and 12 and parts (b) and (c) of Exercise 2, which are general arguments with no finite instance in the lesson. The general arguments of every unit are checked only through the instances above and through the attack.

**Round 1 (attack of 5 December 2026): thirteen objections, all fixed.**

1. *The move, "What it gives" (not a unit; also the Check record). Error.* The text cited "three $2$-subgroups of order $8$" as many extreme members of Problem 3's family, but with $T = \langle (1\,2) \rangle$ that family has exactly one extreme member. *Verified* by brute force: one of the three Sylow $2$-subgroups contains $(1\,2)$. *Fixed:* the text now says that $T = \lbrace e \rbrace$ gives three extreme members and $T = \langle (1\,2) \rangle$ gives one, and why; the script asserts both counts.
2. *Near techniques, normalise-a-sylow-intersection (not a unit). Error.* The argument appealed to Problem 3, which assumes the normality of $V$ it was meant to prove. *Verified:* the appeal was circular. *Fixed:* $|D| = 4$ gives $D$ index $2$, hence normal, in both $P$ and $Q$, so $N_{S_4}(D) \ge \langle P, Q \rangle = S_4$ by Lagrange; the appeal to Problem 3 is gone. The script asserts each step for all three pairs.
3. *Worked instances, introduction and tech.choose-an-extremal-object.eg-minimal-generating-sets-of-a-p-group. Error.* The order of increasing disguise failed between the fourth and fifth instances, and "nothing in it asks for a best object" was false. *Verified* against the lesson's own cue list. *Fixed:* the two instances are swapped (the minimal-generating-sets instance is now fourth, the non-generators instance fifth), the introduction is rewritten, the false sentence is replaced, and every reference by ordinal is updated. The minimal-generating-sets instance no longer relies on the later instance: its spanning step now argues directly through a maximal subgroup.
4. *tech.choose-an-extremal-object.eg-complement-of-a-largest-cyclic. Gap.* Two claims of the improvement step had no reasons: that $\bar u$ keeps the largest order, and that $X\langle y \rangle$ still meets $\langle u \rangle$ trivially. *Fixed:* both reasons are now given. The script also tests the claim and the step $|\bar u| = |u|$ in six abelian $p$-groups.
5. *tech.choose-an-extremal-object.eg-frattini-non-generators. Unclear.* "An extreme member that is too small is shown to contain everything" did not describe the argument. *Fixed:* the text now says the move only obtains $M$, with the improvement step of Problem 2, and the rest is a direct contradiction.
6. *Near techniques, split-off-an-element-of-maximal-order (not a unit). Unclear.* The text claimed the two part "outside abelian groups" and gave $Q_8$, where both fail. *Fixed:* a problem ($\mathbb{Z}/8 \times \mathbb{Z}/4 \times \mathbb{Z}/2$) now shows what the induction adds to one extremal choice; Problem 3 and Exercise 10 are named as places where only the present move applies; $Q_8$ is kept as a case where both fail. The script asserts the new decomposition.
7. *Near techniques, take-least-exponent-and-divide (not a unit). Gap.* The $\mathbb{Z}^2$ sentence ignored the case with no positive second coordinate and did not say how a basis results. *Fixed:* that case is handled, the second coordinates are shown to be the multiples of the least positive one, and $H = \langle h \rangle \oplus (H \cap (\mathbb{Z} \times \lbrace 0 \rbrace))$ is stated with its reason.
8. *x.tech.choose-an-extremal-object.05. Unclear.* Step 5 said "the choice of $P$", but $P$ was given, not chosen, so a reader could rightly flag step 5 too. *Fixed:* step 5 now says "the hypothesis on $P$ in step 1", so step 4 is the only flawed step.
9. *x.tech.choose-an-extremal-object.05. Nit.* (a) Exercise 4 (a) takes $P$ of largest order, so citing it for a merely maximal $P$ needed a remark; (b) "None from the registry" was followed by a registry id. *Fixed:* (a) a sentence now notes that the argument of Exercise 4 (a) uses only that no $p$-subgroup strictly contains $P$; (b) the solution is tagged [[tech.search-the-small-groups-first]], which it uses to find $S_3$.
10. *x.tech.choose-an-extremal-object.01. Nit.* The tag [[tech.take-least-exponent-and-divide]] was weakly earned, since the solution checked all residues. *Fixed:* the solution now proves by division with remainder that $K_i$ is the multiples of its least positive member and finds that member by trying $k = 1, 2, \dots$; the script asserts each image used.
11. *x.tech.choose-an-extremal-object.02. Nit.* The tag [[tech.test-against-infinite-groups]] in (c) was not a move the solution makes. *Fixed:* (b) and (c) are now tagged as using none from the registry, with what they do instead, and the test is credited to the exercise.
12. *x.tech.choose-an-extremal-object.07. Nit.* The tag [[tech.split-off-an-element-of-maximal-order]] did not match a solution that finds complements by listing. *Fixed:* tagged "None from the registry", with a sentence on what (a) relies on and what it does.
13. *tech.choose-an-extremal-object.false-largest-order-is-exponent, tech.choose-an-extremal-object.false-minimal-generating-set-is-smallest and x.tech.choose-an-extremal-object.13. Nit.* Each carried `script` while resting on a cited classification. *Fixed:* the script now lists every group table of order at most $5$ and asserts that each is abelian, is cyclic or is $V_4$, and has minimal generating sets of one size, which covers both false statements. In Exercise 13 the cited list of non-nilpotent groups of order at most $12$ is replaced by a short argument (groups of order $pq$ with $m = \exp$ are cyclic) and asserted facts, so the unit's concrete claims are all asserted.

**Round 2 (second attack, 5 December 2026): six objections, all fixed.**

14. *x.tech.choose-an-extremal-object.13. Error.* The sentence under the table said that in $D_6$ only $r$ has order $6$ among the rotations; but $r^5 = r^{-1}$ also has order $6$. The script asserted the sorted list $1, 2, 3, 3, 6, 6$, which contradicted the sentence, so the unit's `script` mark and this record's line for Exercise 13 overstated what was checked until now. *Verified* by computation: the orders of $r^0, \dots, r^5$ are $1, 6, 3, 2, 3, 6$. *Fixed:* the sentence now gives the order of every rotation and of the reflections, and the script asserts the order of each $r^k$ by exponent, which matches the sentence.
15. *tech.choose-an-extremal-object.eg-frattini-non-generators and the introduction to Worked instances. Error.* "Nothing in the statement is extremal" was false: $\Phi(G)$ is defined through maximal subgroups, and "maximal" is the first cue word in the lesson's own list. Round 1's swap of the fourth and fifth instances had moved this defect rather than removed it. *Verified* against the cue list. *Fixed:* the unit now says that the statement mentions maximal subgroups only inside the definition of $\Phi(G)$, and that the maximal subgroup above $\langle X \rangle$ which the proof needs is named nowhere in it; the introduction says the same of the fifth instance.
16. *Worked instances, introduction (not a unit). Nit.* "In order of increasing disguise" was not supported between the third and fourth instances by the paragraph's own descriptions: the fourth hides nothing, and is harder because its conclusion is in a different measure from its hypothesis. *Verified* by rereading the paragraph. *Fixed:* the paragraph now says what the order measures (how much of the extremal argument the reader must supply) and describes the fourth instance as extreme in one measure with a conclusion in another, so that the reader must supply the improvement step and a bridge between the measures. The order of the instances is kept, as section 7 of the format asks for increasing disguise and other units refer to the instances by position.
17. *x.tech.choose-an-extremal-object.05. Nit.* Running the argument with "abelian subgroup" in place of "$p$-subgroup" is the registry's move [[tech.carry-over-by-analogy]], but the Techniques line described it as outside the registry. *Verified* against the registry entry. *Fixed:* the tag is added, and the remaining sentence names only the distinction between a maximal member and a member of largest order.
18. *x.tech.choose-an-extremal-object.13. Nit.* Part (b) finds the one property Problem 1's proof used and states the result for groups with that property, which is the registry's move [[tech.ask-what-the-proof-used]]; it was not tagged. *Verified* against the registry entry. *Fixed:* the tag is added for (b).
19. *tech.choose-an-extremal-object.false-minimal-generating-set-is-smallest. Nit.* The unit was marked `script`, but its claim that any two different non-identity elements of $V_4$ generate it was not asserted; the asserted facts do not imply it. *Verified* by brute force: the claim is true. *Fixed:* the script now asserts it for every such pair.

**Exercises solved by the move.** Exercises 2 (in part (a)), 3, 4, 8, 10, 13, 14 and 15 make the registry's move (choose an extreme member of a family and show that a failure would give a better member): eight of fifteen. In Exercises 3 and 15 the extreme object is given (in the proof to be completed, or in the hypothesis), and in Exercise 8 one of the lines makes the choice, so there the reader makes only the improvement step; in Exercises 2, 4, 10, 13 and 14 the reader must see that a choice is wanted. Exercise 1 is [[tech.take-least-exponent-and-divide]], the special case with the measure and the improvement step fixed, and Exercise 7 (a) applies the existence result of the third worked instance and then lists; Exercises 5, 6, 9, 11 and 12 need other ideas, and Exercises 5 and 12 are set so that the move looks available and is not.
