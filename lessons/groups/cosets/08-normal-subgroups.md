---
id: lesson.grp.cosets.normal-subgroups
title: Normal subgroups and their equivalent descriptions
cluster: grp.cosets
state: draft
assumes:
  - id: grp.foundations.subgroup
    reason: "The solution of Exercise 17 checks that a kernel is a subgroup; the false statement on the test without inverses and Exercise 14 check that the permutations of Z fixing every negative integer form a subgroup."
  - id: grp.foundations.generated-subgroup
    reason: "The test on generators is stated for N = ⟨S⟩ and G = ⟨T⟩; Proof A (finite-order case) and Proof B write elements of a generated subgroup as products of generators and their inverses."
  - id: grp.foundations.subgroups-of-cyclic
    reason: "The solutions of Exercises 13(a) and 18 use that the subgroups of the rotation group ⟨r⟩ of D_n are the subgroups ⟨r^d⟩."
  - id: grp.foundations.general-linear-group
    reason: "The examples of SL_n and of the upper triangular matrices, and Exercise 9, work in GL_n over a field."
  - id: grp.cosets.set-product
    reason: "Condition 7 of the definition, the pair, the example in S_3 and Exercise 16 multiply cosets as subsets."
  - id: grp.cosets.set-product-laws
    reason: "The steps 1 ⇒ 3 and 3 ⇒ 7 of the proof of the equivalences, and line B of Exercise 5, regroup set products and use HH = H."
  - id: grp.cosets.coset
    reason: "The step 4 ⇒ 3 of the proof of the equivalences, and Exercise 11(a), use that two right cosets with a common element are equal."
  - id: grp.cosets.coset-equality
    reason: "The step 4 ⇒ 3 and Exercise 5 decide Hk = Hg by whether g lies in Hk; Exercise 17(b) rewrites gxN = xN as x^{-1} g x ∈ N."
  - id: grp.cosets.lagrange
    reason: "Part 3 of the theorem on classes says that the order of a normal subgroup of a finite group divides the order of the group; the solutions of Exercises 12 and 20 use Lagrange's theorem in a subgroup."
  - id: grp.cosets.index-multiplicative
    reason: "Proof A of the test on generators, in the case where N has finite index, and the solution of Exercise 20 use the tower law."
  - id: grp.cosets.prime-index-maximal
    reason: "The solution of Exercise 18 uses that a subgroup of index 2 in D_n is maximal."
  - id: grp.cosets.product-formula
    reason: "The solutions of Exercises 12, 16 and 20 count a product set HK as |H||K|/|H ∩ K|."
  - id: grp.cosets.product-is-subgroup
    reason: "The solution of Exercise 20 uses that NK is a subgroup when NK = KN."
  - id: grp.cosets.conjugate
    reason: "Condition 5 of the definition, the theorem on classes, the example of S_4 and the witness in D_6 are about conjugacy classes."
  - id: grp.cosets.conjugate-subset
    reason: "The conjugate g S g^{-1} of a subset is used throughout, starting with condition 1 of the definition."
  - id: grp.cosets.conjugation-preserves-structure
    reason: "The proofs and Exercises 4 and 10 use that x ↦ g x g^{-1} preserves products, inverses, powers and orders, and that conjugating by g and then by h is conjugating by hg."
  - id: grp.cosets.conjugate-of-coset
    reason: "The answer to the pair writes the left coset rH as the right coset (r H r^{-1}) r."
  - id: grp.cosets.conjugate-subgroup
    reason: "The theorem on subgroups without rivals, Proof A of the test on generators (finite N or finite index), the remark after the proof of the equivalences and Exercise 14(b) use that g H g^{-1} is a subgroup of the same order and index as H."
  - id: grp.cosets.conjugation-respects-meets-and-joins
    reason: "Proof A of the test on generators and the solution of Exercise 10 use g⟨S⟩g^{-1} = ⟨g S g^{-1}⟩."
  - id: grp.cosets.class-of-central-element
    reason: "The proof that subgroups of central elements are normal, and the solution of Exercise 19, use that an element is alone in its class exactly when it is central."
  - id: grp.cosets.eg-classes-of-small-groups
    reason: "The solutions of Exercises 1 and 2 and the false statement on Q_8 read off the conjugacy classes of S_3, D_4 and Q_8 from this example."
  - id: grp.cosets.eg-classes-of-dn
    reason: "The solution of Exercise 18 and the witness in D_6 use the rules for conjugating rotations and reflections of D_n."
  - id: grp.cosets.eg-conjugate-subgroups-s3-d4
    reason: "The example of a point stabiliser in S_4 that is not normal uses that conjugation by σ carries the stabiliser of i to the stabiliser of σ(i)."
  - id: grp.cosets.eg-affine-group-of-q
    reason: "The example of the translations, the false statements on one-sided containment and on the test without inverses, and Exercise 15 use the maps q ↦ 2q and q ↦ q + 1 of this example."
  - id: grp.cosets.prime-order-cyclic
    reason: "The claim that no group of order less than 6 witnesses the false statement on non-normal subgroups uses that groups of prime order are cyclic."
  - id: grp.classification.order-up-to-7
    reason: "The minimality claims of the false statements on non-normal subgroups and on Q_8 use the list of groups of order at most 7."
  - id: x.grp.cosets.conjugation.15
    reason: "The solution of Exercise 19 uses that the size of a conjugacy class of a finite group divides the order of the group."
  - id: grp.actions.action
    reason: "The solution of Exercise 17(b) uses that an action of G on a set is a homomorphism from G to the permutations of that set."
  - id: grp.actions.kernel-of-action
    reason: "The solution of Exercise 17(b) identifies the elements fixing every coset with the kernel of the action."
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: "The examples of V_4 and of the normal subgroups of S_4, and Exercise 6, use that the conjugacy classes of S_4 are its cycle types."
  - id: grp.permutations.sign
    reason: "The example of A_n in S_n uses that the sign is multiplicative."
  - id: grp.permutations.classes-of-a5
    reason: "Exercise 8 takes the class sizes 1, 15, 20, 12, 12 of A_5 from this theorem, and its solution adds them up."
techniques: [tech.check-on-generators, tech.show-normal-by-uniqueness, tech.build-normal-subgroups-from-classes, tech.transport-structure-along-an-isomorphism, tech.turn-coset-equality-into-membership, tech.compare-sizes-to-force-equality, tech.test-against-infinite-groups, tech.search-the-small-groups-first, tech.use-the-smallest-prime-divisor, tech.multiply-by-a-normal-subgroup, tech.squeeze-by-coprime-divisibility, tech.act-on-cosets, tech.show-normal-as-a-kernel, tech.tabulate-and-guess]
connections:
  - from: grp.cosets.normal-subgroup
    rel: uses
    to: grp.cosets.conjugate-subgroup
    reason: "A subgroup is normal when it equals every one of its conjugates; the proof that one-sided containment for all g suffices conjugates the inclusion for g^{-1} by g."
  - from: grp.cosets.normality-on-generators
    rel: uses
    to: grp.cosets.conjugation-respects-meets-and-joins
    reason: "Proof A turns the condition on the generators of N into an inclusion of subgroups by g⟨S⟩g^{-1} = ⟨g S g^{-1}⟩."
  - from: grp.cosets.coset-multiplication-well-defined
    rel: uses
    to: grp.cosets.move-past-normal
    reason: "Changing the representatives of two cosets of N changes their product only by an element of N, because an element of N can be moved past b at the cost of conjugating it by b^{-1}; the proof of condition 7 here makes the same step."
  - from: grp.cosets.false-one-sided-containment
    rel: same-idea-as
    to: grp.cosets.false-conjugate-into-is-equal
    reason: "Both rest on the same witness, the translations by integers conjugated by q ↦ 2q; here the point is that the inclusion for one g does not give normality, while the inclusion for every g does."
  - from: grp.cosets.unique-subgroup-of-its-order-normal
    rel: generalises
    to: grp.sylow.normal-iff-unique
    reason: "A Sylow p-subgroup that is the only one is the only subgroup of its order, hence normal; the converse in that statement needs Sylow's conjugacy theorem."
  - from: grp.cosets.false-all-subgroups-normal-implies-abelian
    rel: same-idea-as
    to: grp.zoo.false-all-subgroups-normal-implies-abelian
    reason: "The same false statement with the same witness, Q_8, recorded in the catalogue of standard groups."
  - from: grp.cosets.normal-union-of-classes
    rel: uses
    to: grp.cosets.conjugate
    reason: "A normal subgroup contains the whole conjugacy class of each of its elements, so its order is a sum of class sizes."
  - from: grp.homs.kernel-normal
    rel: uses
    to: grp.cosets.normal-subgroup
    reason: "The kernel of a homomorphism satisfies condition 2 of the definition, since φ(g k g^{-1}) = φ(g)φ(g)^{-1} = e; Exercise 17 shows this and the converse."
checks:
  scripts: [checks/normal_subgroups.py]
  attack: {date: 2026-12-05, objections: 21, open: 0, note: "two rounds: round 1 read the whole lesson (10 objections: 1 gap, 3 unclear, 6 nit); round 2 the 11 changed units and the assumes (11 objections: 4 unclear, 7 nit); all 21 fixed; no error of mathematics found in either round; nothing disputed"}
---

# Normal subgroups and their equivalent descriptions

Throughout, $G$ is a group with identity $e$. For $g \in G$ and a subset $S$ of $G$, the conjugate of $S$ by $g$ is $g S g^{-1} = \lbrace g s g^{-1} : s \in S \rbrace$ ([[grp.cosets.conjugate-subset]]), and **$g$ normalises $H$** means $g H g^{-1} = H$. Products of subsets are set products: $AB = \lbrace ab : a \in A,\ b \in B \rbrace$ ([[grp.cosets.set-product]]). Permutations compose right to left, $(\sigma\tau)(i) = \sigma(\tau(i))$, and $D_n$ is the group of symmetries of a regular $n$-gon, of order $2n$, with a rotation $r$ of order $n$ and a reflection $s$ such that $s r s^{-1} = r^{-1}$. An element is **central** if it commutes with every element of $G$. Conjugation by $g$ preserves inclusions: if $A \subseteq B$ then $g A g^{-1} \subseteq g B g^{-1}$, since each $g a g^{-1}$ with $a \in A$ has $a \in B$.

## Two cases first

<!-- unit: kind=pair id=grp.cosets.pair-rotations-and-a-reflection-in-d4 check=attacked,script -->
**Two subgroups of the symmetries of a square.**

Label the corners of a square $1, 2, 3, 4$ anticlockwise, and let $r = (1\,2\,3\,4)$ be the quarter turn and $s = (2\,4)$ the reflection in the diagonal through corners $1$ and $3$. Then $rs = (1\,2)(3\,4)$, $r^2 s = (1\,3)$, $r^3 s = (1\,4)(2\,3)$, and $s r = r^3 s$.

*Case 1: the rotations $R = \lbrace e, r, r^2, r^3 \rbrace$.* There are two left cosets, $R$ and $sR = \lbrace s, sr, sr^2, sr^3 \rbrace = \lbrace s, rs, r^2 s, r^3 s \rbrace$ (since $s r^i = r^{-i} s$), the rotations and the reflections. There are two right cosets, $R$ and $Rs$, and $Rs$ is again the set of the four reflections. So every left coset is a right coset. Multiply the cosets as sets: $R R = R$; using $Rs = sR$, $R(sR) = (Rs)R = (sR)R = s(RR) = sR$, which gives both $R(sR) = sR$ and $(sR)R = sR$; and $(sR)(sR) = R$, since a product of two reflections is a rotation, and $(sR)(sR)$ contains $s \cdot s r^i = r^i$ for each $i$, so equality holds. Each product of two cosets is a coset. Finally, $s r s^{-1} = r^3$, so $s R s^{-1} = R$, and every rotation commutes with $r$, so $r R r^{-1} = R$. Every element of $D_4$ is a product of copies of $r$ and $s$, and conjugating by a product $gh$ is conjugating by $h$ and then by $g$, so every conjugate of $R$ is $R$.

*Case 2: the subgroup $H = \lbrace e, s \rbrace$.* The left and right cosets of $H$ are

| Element $g$ | left coset $gH$ | right coset $Hg$ |
|---|---|---|
| $e$ | $\lbrace e, s \rbrace$ | $\lbrace e, s \rbrace$ |
| $r$ | $\lbrace r, rs \rbrace$ | $\lbrace r, r^3 s \rbrace$ |
| $r^2$ | $\lbrace r^2, r^2 s \rbrace$ | $\lbrace r^2, r^2 s \rbrace$ |
| $r^3$ | $\lbrace r^3, r^3 s \rbrace$ | $\lbrace r^3, rs \rbrace$ |

The left coset $rH = \lbrace r, rs \rbrace$ is not a right coset: the right cosets containing $r$ and $rs$ are $\lbrace r, r^3 s \rbrace$ and $\lbrace r^3, rs \rbrace$. Multiply $rH$ by itself: $r \cdot r = r^2$, $r \cdot rs = r^2 s$, $rs \cdot r = r r^{-1} s = s$ and $rs \cdot rs = e$, so

$$(rH)(rH) = \lbrace e, r^2, s, r^2 s \rbrace ,$$

a set of four elements, which is not a left coset of $H$ (those have two). Finally, $r s r^{-1} = r^2 s$, so $r H r^{-1} = \lbrace e, r^2 s \rbrace \ne H$.

**Prompt.** In each case, collect three facts: whether every left coset is a right coset, whether a product of two left cosets is a left coset, and whether every conjugate of the subgroup equals it. What do you notice? Can you guess why the three facts stand or fall together?

<details>
<summary>What the two cases share</summary>

For $R$ all three facts hold; for $H$ all three fail. They are three faces of one property. If $g R g^{-1} = R$, multiplying on the right by $g$ gives $gR = Rg$: each left coset is the right coset with the same representative. And then $(aR)(bR) = a(Rb)R = a(bR)R = abR$, so cosets multiply like their representatives. For $H$ the conjugate $r H r^{-1}$ is a different subgroup, and the same two calculations break: $rH = (r H r^{-1})\, r$ is a right coset of $r H r^{-1}$, not of $H$ ([[grp.cosets.conjugate-of-coset]]), and $(rH)(rH) = r (H r) H$ cannot be simplified to $r^2 H$.

A subgroup with these properties is called *normal*. The rest of the lesson proves that the three facts, and four more, are equivalent for every subgroup of every group.

</details>

## Statements

<!-- unit: kind=definition id=grp.cosets.normal-subgroup check=attacked -->
**Definition and theorem (normal subgroup).** Let $H$ be a subgroup of $G$. The following seven conditions are equivalent.

1. $g H g^{-1} = H$ for every $g \in G$.
2. $g H g^{-1} \subseteq H$ for every $g \in G$; that is, $g h g^{-1} \in H$ for all $g \in G$ and $h \in H$.
3. $gH = Hg$ for every $g \in G$.
4. Every left coset of $H$ is a right coset of $H$; and, equivalently, every right coset of $H$ is a left coset of $H$.
5. $H$ is a union of conjugacy classes of $G$: with each of its elements it contains the whole class of that element.
6. For all $a, b \in G$: $ab \in H$ if and only if $ba \in H$.
7. The set product of any two left cosets of $H$ is a left coset of $H$. (When this holds, $(aH)(bH) = abH$ for all $a, b \in G$.)

$H$ is **normal in $G$**, written $H \trianglelefteq G$, when these hold. No finiteness is assumed anywhere. Conditions 1 and 2 differ only in "$=$" against "$\subseteq$": inclusion for *every* $g$ already forces equality, although inclusion for one particular $g$ does not ([[grp.cosets.false-one-sided-containment]]).

Some authors also use a second symbol, a strict version of this one, for a normal subgroup that is not the whole group. This library uses one symbol only and says "proper" in words when it is needed.

<!-- unit: kind=theorem id=grp.cosets.move-past-normal check=attacked -->
**Proposition (moving an element past a normal subgroup).** Let $N \trianglelefteq G$, $a \in G$ and $n \in N$. Then

$$a n = n' a \quad \text{with } n' = a n a^{-1} \in N, \qquad n a = a n'' \quad \text{with } n'' = a^{-1} n a \in N .$$

So an element of $G$ can be carried from one side of an element of $N$ to the other, at the price of replacing that element of $N$ by a conjugate of it, which is again in $N$. In general $n' \ne n$ ([[grp.cosets.false-normal-means-elementwise-commuting]]). This is the elementwise form of condition 3, and it is the step used whenever a product of elements has to be rearranged modulo $N$.

<!-- unit: kind=theorem id=grp.cosets.abelian-all-normal check=attacked -->
**Proposition (normal subgroups for free).**

1. $\lbrace e \rbrace$ and $G$ are normal in $G$.
2. If every element of a subgroup $H$ is central in $G$, then $H \trianglelefteq G$. In particular, the set of all central elements of $G$, the centre $Z(G)$, is normal as soon as it is known to be a subgroup (it is one: see [[grp.cosets.centre]], later in this cluster), and so is every subgroup of it.
3. Every subgroup of an abelian group is normal.

<!-- unit: kind=theorem id=grp.cosets.normality-on-generators check=attacked -->
**Theorem (testing normality on generators).** Let $N = \langle S \rangle$ be a subgroup of $G$ and suppose that $G = \langle T \rangle$, for subsets $S$ and $T$ of $G$.

1. $N \trianglelefteq G$ if and only if $t s t^{-1} \in N$ and $t^{-1} s t \in N$ for all $s \in S$ and $t \in T$.
2. The second family of conditions, on $t^{-1} s t$, may be dropped, so that $t s t^{-1} \in N$ for all $s \in S$ and $t \in T$ suffices, in each of these cases:
   - each $t^{-1}$ with $t \in T$ is a product of elements of $T$; for instance, every element of $T$ has finite order (in particular, $G$ is finite), or $T$ is closed under inverses;
   - $N$ is finite;
   - $N$ has finite index in $G$.
3. Nothing is ever needed about the inverses $s^{-1}$ of the generators of $N$, nor about their orders.

When none of the three hypotheses of part 2 holds, the condition on $t^{-1} s t$ cannot in general be dropped ([[grp.cosets.false-generator-test-without-inverses]]).

<!-- unit: kind=theorem id=grp.cosets.unique-subgroup-of-its-order-normal check=attacked -->
**Theorem (a subgroup without rivals is normal).** Let $H \le G$.

1. If no subgroup of $G$ other than $H$ has the same order as $H$, then $H \trianglelefteq G$. The order may be infinite: "the same order" means a bijection between the two subgroups.
2. If no subgroup of $G$ other than $H$ has the same index as $H$, then $H \trianglelefteq G$. The index may be infinite.
3. If no subgroup of $G$ other than $H$ is isomorphic to $H$, then $H \trianglelefteq G$.

<!-- unit: kind=theorem id=grp.cosets.normal-union-of-classes check=attacked -->
**Theorem (a normal subgroup is a union of classes).** Let $N \trianglelefteq G$.

1. $N$ is the disjoint union of the conjugacy classes of $G$ of its elements, and $\lbrace e \rbrace$ is one of them.
2. If $N$ is finite, then $|N|$ is the sum of the sizes of the classes it contains, each finite, and one of the summands is the $1$ of the class $\lbrace e \rbrace$.
3. If $G$ is finite, then $|N|$ is such a sum and also divides $|G|$.

Conversely, a *subgroup* that is a union of classes is normal (condition 5). A union of classes that contains $e$ and whose size divides $|G|$ need not be a subgroup ([[grp.cosets.false-union-of-classes-is-normal-subgroup]]): the theorem gives candidates, and each must still be tested.

## Proofs

<!-- unit: kind=proof id=grp.cosets.normal-subgroup.proof-cycle-of-implications of=grp.cosets.normal-subgroup check=attacked -->
**Proof of the seven equivalences.**

*Idea.* Conjugating the inclusion for $g^{-1}$ by $g$ turns inclusion into equality; multiplying $g H g^{-1} = H$ on the right by $g$ gives $gH = Hg$; and a left coset that is a right coset must be the right coset through its own representative. Conditions 5 and 6 are condition 2 in other words, and condition 7 is condition 3 put to work.

Let $H \le G$. The proof shows $1 \Rightarrow 2 \Rightarrow 1$, then $1 \Rightarrow 3 \Rightarrow 4 \Rightarrow 3 \Rightarrow 2$, then $2 \Leftrightarrow 5$, $2 \Leftrightarrow 6$ and $3 \Rightarrow 7 \Rightarrow 2$.

*$1 \Rightarrow 2$.* Equality implies inclusion.

*$2 \Rightarrow 1$.* Let $g \in G$. Condition 2 for $g$ gives $g H g^{-1} \subseteq H$. Condition 2 for the element $g^{-1}$ gives $g^{-1} H g \subseteq H$. Conjugating a subset by $g$ preserves inclusions (see the opening paragraph), and conjugating by $g^{-1}$ and then by $g$ is conjugating by $g g^{-1} = e$ ([[grp.cosets.conjugation-preserves-structure]], part 7). So conjugating $g^{-1} H g \subseteq H$ by $g$ gives $H \subseteq g H g^{-1}$. With the first inclusion, $g H g^{-1} = H$.

*$1 \Rightarrow 3$.* Multiply both sides of $g H g^{-1} = H$ on the right by $g$, as set products: $(g H g^{-1}) g = g H (g^{-1} g) = gH$ by associativity of set products ([[grp.cosets.set-product-laws]]), and the right side becomes $Hg$. So $gH = Hg$.

*$3 \Rightarrow 4$.* Under condition 3, the left coset $gH$ is the right coset $Hg$, and the right coset $Hg$ is the left coset $gH$.

*$4 \Rightarrow 3$.* Suppose every left coset is a right coset, and let $g \in G$. Then $gH = Hk$ for some $k \in G$. Since $g = ge \in gH = Hk$, the right cosets $Hk$ and $Hg$ both contain $g$, so they are equal, because two right cosets with a common element coincide ([[grp.cosets.coset]], [[grp.cosets.coset-equality]]). So $gH = Hg$. If instead every right coset is a left coset, the same argument with sides exchanged gives $Hg = gH$ for every $g$. Either half of condition 4 therefore gives condition 3, which gives both halves.

*$3 \Rightarrow 2$.* Let $g \in G$ and $h \in H$. Then $gh \in gH = Hg$, so $gh = h' g$ for some $h' \in H$, and $g h g^{-1} = h' \in H$.

*$2 \Leftrightarrow 5$.* The class of $h$ is $\lbrace g h g^{-1} : g \in G \rbrace$ ([[grp.cosets.conjugate]]). "$H$ contains the class of each of its elements" says that $g h g^{-1} \in H$ for all $h \in H$ and $g \in G$, which is condition 2 word for word. A set that contains the class of each of its elements is the union of those classes, since each element lies in its own class.

*$2 \Rightarrow 6$.* Let $ab \in H$. Then $ba = a^{-1}(ab)a$, which is the conjugate of $ab$ by $a^{-1}$, so it lies in $H$ by condition 2. Exchanging the names $a$ and $b$ gives the converse.

*$6 \Rightarrow 2$.* Let $g \in G$ and $h \in H$. Put $a = h g^{-1}$ and $b = g$. Then $ab = h \in H$, so by condition 6 also $ba = g h g^{-1} \in H$.

*$3 \Rightarrow 7$.* For $a, b \in G$, using associativity of set products, then $Hb = bH$, then $HH = H$ (a subgroup is closed under products and contains $e$):

$$(aH)(bH) = a(Hb)H = a(bH)H = ab(HH) = abH .$$

The same computation element by element: for $h, h' \in H$, [[grp.cosets.move-past-normal]] gives $a h\, b h' = a b\, (b^{-1} h b) h' \in abH$, and conversely $ab h = (a e)(b h) \in (aH)(bH)$. Condition 3 gives condition 2 as shown above, so the proposition applies.

*$7 \Rightarrow 2$.* Let $a \in G$. By condition 7 the set $(aH)(a^{-1}H)$ is a left coset of $H$. It contains $a e \cdot a^{-1} e = e$, and the only left coset containing $e$ is $eH = H$. So $(aH)(a^{-1}H) = H$. For $h \in H$ it contains $(ah)(a^{-1} e) = a h a^{-1}$; so $a h a^{-1} \in H$. $\blacksquare$

*Uses.* [[grp.cosets.conjugation-preserves-structure]], [[grp.cosets.set-product-laws]], [[grp.cosets.coset]], [[grp.cosets.coset-equality]], [[grp.cosets.conjugate]], [[grp.cosets.move-past-normal]] (whose proof below uses only condition 2).
*Packaging.* Direct; a cycle of implications with two side loops.

**On the step $2 \Rightarrow 1$.** When $H$ is finite there is a second argument for one $g$ at a time: $g H g^{-1}$ has as many elements as $H$ ([[grp.cosets.conjugate-subgroup]]), so an inclusion $g H g^{-1} \subseteq H$ between finite sets of the same size is an equality. That argument needs the inclusion for one $g$ only, but it needs $H$ finite. The argument in the proof needs the inclusion for $g$ and for $g^{-1}$, but nothing finite. The two arguments have different ideas: one counts, the other uses that inverses exist in $G$. Only the second survives in every group, and [[grp.cosets.false-one-sided-containment]] shows that the counting idea cannot be stretched to infinite $H$.

<!-- unit: kind=proof id=grp.cosets.move-past-normal.proof-solve-for-the-new-element of=grp.cosets.move-past-normal check=attacked -->
**Proof of the proposition on moving an element past $N$.**

*Idea.* Solve $a n = n' a$ for $n'$.

$(a n a^{-1}) a = a n (a^{-1} a) = a n$, so $an = n' a$ with $n' = a n a^{-1}$, and $n' \in N$ by condition 2 of [[grp.cosets.normal-subgroup]]. Likewise $a (a^{-1} n a) = n a$, so $na = a n''$ with $n'' = a^{-1} n a$, which is the conjugate of $n$ by $a^{-1}$ and so lies in $N$. $\blacksquare$

*Uses.* Condition 2 of [[grp.cosets.normal-subgroup]] (and only it, so there is no circularity in using this proposition in the proof of $3 \Rightarrow 7$).
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.cosets.abelian-all-normal.proof-conjugation-is-trivial of=grp.cosets.abelian-all-normal check=attacked -->
**Proof of the proposition on normal subgroups for free.**

*Idea.* Conjugating a central element does nothing.

1. For $\lbrace e \rbrace$: $g e g^{-1} = e$. For $G$: $g x g^{-1}$ is an element of $G$. So condition 2 of [[grp.cosets.normal-subgroup]] holds for both.
2. If $h$ is central then $g h g^{-1} = h g g^{-1} = h$ ([[grp.cosets.class-of-central-element]]). So $g H g^{-1} = H$ for every $g$ whenever every element of $H$ is central, which is condition 1. The centre and every subgroup of it consist of central elements.
3. In an abelian group every element is central, so part 2 applies to every subgroup. $\blacksquare$

*Uses.* [[grp.cosets.normal-subgroup]], [[grp.cosets.class-of-central-element]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.cosets.normality-on-generators.proof-conjugators-form-a-subgroup of=grp.cosets.normality-on-generators check=attacked -->
**Proof A of the test on generators: the elements normalising $N$ form a subgroup.**

*Idea.* The elements $g$ with $g N g^{-1} = N$ form a subgroup of $G$. A subgroup that contains $T$ contains $\langle T \rangle = G$. So it is enough to show that each $t \in T$ normalises $N$, and for that it is enough to look at the generators of $N$, because conjugation by $t$ carries $\langle S \rangle$ to $\langle t S t^{-1} \rangle$.

*Part 1.* If $N \trianglelefteq G$, every $t s t^{-1}$ and $t^{-1} s t$ lies in $N$ by condition 2 of [[grp.cosets.normal-subgroup]]. Conversely, suppose the conditions hold. Let

$$M = \lbrace g \in G : g N g^{-1} = N \rbrace .$$

$M$ is a subgroup of $G$. It contains $e$. If $g, h \in M$ then $(gh) N (gh)^{-1} = g (h N h^{-1}) g^{-1} = g N g^{-1} = N$, by part 7 of [[grp.cosets.conjugation-preserves-structure]]; so $gh \in M$. If $g \in M$, conjugate both sides of $g N g^{-1} = N$ by $g^{-1}$: the left side becomes $(g^{-1} g) N (g^{-1} g)^{-1} = N$ and the right side $g^{-1} N g$, so $g^{-1} N g = N$, which says $g^{-1} \in M$.

Now let $t \in T$. By [[grp.cosets.conjugation-respects-meets-and-joins]], $t N t^{-1} = t \langle S \rangle t^{-1} = \langle t S t^{-1} \rangle$. By hypothesis $t S t^{-1} \subseteq N$, and $N$ is a subgroup, so $\langle t S t^{-1} \rangle \subseteq N$: that is, $t N t^{-1} \subseteq N$. In the same way, from $t^{-1} S t \subseteq N$, we get $t^{-1} N t \subseteq N$, and conjugating this by $t$ gives $N \subseteq t N t^{-1}$. So $t N t^{-1} = N$ and $t \in M$. Thus $T \subseteq M$; since $M$ is a subgroup, $G = \langle T \rangle \subseteq M$, and $N$ satisfies condition 1.

*Part 2.* Assume only $t S t^{-1} \subseteq N$ for all $t \in T$. As above, $t N t^{-1} \subseteq N$ for each $t \in T$. Each of the three hypotheses leads from here to normality: when $N$ is finite or of finite index, by showing $t N t^{-1} = N$, so that $t \in M$ and the last step of part 1 applies; when each $t^{-1}$ is a product of elements of $T$, by a variant of that step. The cases are taken in the order of the statement.

- Suppose each $t^{-1}$ with $t \in T$ is a product of elements of $T$. Let $M' = \lbrace g \in G : g N g^{-1} \subseteq N \rbrace$. It contains $e$ and is closed under products by the computation for $M$ with $\subseteq$ in place of $=$. It contains $T$, so it contains every product of elements of $T$, and so every $t^{-1}$ with $t \in T$. The two instances in the statement are of this kind. If $t$ has finite order $k$, then $t^{-1} = t^{k-1}$, a product of copies of $t$, when $k \ge 2$, and $t^{-1} = t$ when $k = 1$. If $T$ is closed under inverses, $t^{-1}$ is itself an element of $T$. Every element of $G = \langle T \rangle$ is a product of elements of $T$ and their inverses ([[grp.foundations.generated-subgroup]]), so lies in $M'$. Hence $g N g^{-1} \subseteq N$ for all $g \in G$, which is condition 2.
- If $N$ is finite, $t N t^{-1}$ has $|N|$ elements ([[grp.cosets.conjugate-subgroup]]), and a subset of the finite set $N$ with $|N|$ elements is $N$.
- If $[G:N]$ is finite, then $[G : t N t^{-1}] = [G:N]$ ([[grp.cosets.conjugate-subgroup]], part 3), and the tower law for $t N t^{-1} \le N \le G$ gives $[G:N] = [G:N]\,[N : t N t^{-1}]$ ([[grp.cosets.index-multiplicative]]). Since $[G : t N t^{-1}]$ is finite, part 1 of the tower law also makes $[N : t N t^{-1}]$ finite. Dividing by the finite non-zero number $[G:N]$ gives $[N : t N t^{-1}] = 1$, so $t N t^{-1} = N$.

*Part 3.* The conditions mention only the elements $s \in S$. That suffices because conjugation by $t$ carries the whole subgroup $\langle S \rangle$, inverses of generators included, to $\langle t S t^{-1} \rangle$. $\blacksquare$

*Uses.* [[grp.cosets.normal-subgroup]], [[grp.cosets.conjugation-preserves-structure]], [[grp.cosets.conjugation-respects-meets-and-joins]], [[grp.cosets.conjugate-subgroup]], [[grp.cosets.index-multiplicative]], [[grp.foundations.generated-subgroup]].
*Packaging.* Direct: find a subgroup containing the generators.

<!-- unit: kind=proof id=grp.cosets.normality-on-generators.proof-induct-on-word-length of=grp.cosets.normality-on-generators check=attacked -->
**Proof B of part 1 of the test on generators: by induction on the length of a word.**

*Idea.* Write $g$ as a word in $T$ and the inverses of elements of $T$, and conjugate one letter at a time; write each element of $N$ as a word in $S$ and conjugate one letter at a time.

Suppose $t s t^{-1} \in N$ and $t^{-1} s t \in N$ for all $s \in S$ and $t \in T$.

*Step 1: one letter.* Let $u$ be an element of $T$ or the inverse of one; then $u N u^{-1} \subseteq N$. Indeed, an element of $N$ is a product $n = s_1^{\varepsilon_1} \cdots s_m^{\varepsilon_m}$ with $m \ge 0$, $s_j \in S$ and $\varepsilon_j = \pm 1$, the empty product ($m = 0$) being $e$ ([[grp.foundations.generated-subgroup]]), and by parts 2 and 3 of [[grp.cosets.conjugation-preserves-structure]]

$$u n u^{-1} = (u s_1 u^{-1})^{\varepsilon_1} \cdots (u s_m u^{-1})^{\varepsilon_m} .$$

Each $u s_j u^{-1}$ is $t s_j t^{-1}$ or $t^{-1} s_j t$ for some $t \in T$, so lies in $N$ by hypothesis; $N$ is closed under inverses and products and contains $e$; so $u n u^{-1} \in N$.

*Step 2: a word.* Every $g \in G$ is a product $u_1 u_2 \cdots u_k$ of letters as in Step 1, with $k \ge 0$ and the empty product equal to $e$. Induction on $k$ shows $g N g^{-1} \subseteq N$. For $k = 0$, $e N e^{-1} = N$. If the claim holds for $g' = u_2 \cdots u_k$, then $g N g^{-1} = u_1 (g' N g'^{-1}) u_1^{-1}$ (part 7 of [[grp.cosets.conjugation-preserves-structure]]: conjugating by $u_1 g'$ is conjugating by $g'$ and then by $u_1$), and $u_1 (g' N g'^{-1}) u_1^{-1} \subseteq u_1 N u_1^{-1} \subseteq N$, using that conjugation by $u_1$ preserves inclusions and then Step 1.

So condition 2 holds, and $N \trianglelefteq G$ by [[grp.cosets.normal-subgroup]]. The converse is as in Proof A. $\blacksquare$

*Uses.* [[grp.foundations.generated-subgroup]], [[grp.cosets.conjugation-preserves-structure]], [[grp.cosets.normal-subgroup]].
*Packaging.* Induction on the length of a word in the generators of $G$.

**Comparing the two proofs.** Proof A never looks inside a word: it shows that a set of conjugators is a subgroup and lets "the subgroup generated by $T$" do the rest. Proof B builds every element from letters and pushes the property along one letter at a time. They are two forms of one idea, "a property that holds on generators and survives products and inverses holds on the generated subgroup", in order-theoretic and in computational dress. Proof A shows *where the inverses are needed*: the one-sided set $M'$ is closed under products but not, in general, under inverses, and part 2 lists hypotheses under which the missing inverses are recovered after all. Proof B hides this inside the phrase "letters of $T$ and their inverses". Proof A is the one that generalises: the same argument shows that commuting with a fixed element, or agreeing under two homomorphisms, can be tested on generators.

<!-- unit: kind=proof id=grp.cosets.unique-subgroup-of-its-order-normal.proof-conjugate-has-the-same-order of=grp.cosets.unique-subgroup-of-its-order-normal check=attacked -->
**Proof that a subgroup without rivals is normal.**

*Idea.* Each conjugate $g H g^{-1}$ is a subgroup with every property of $H$ that is defined from the group operation, so if $H$ is the only subgroup with one of those properties, the conjugate must be $H$ itself.

Let $g \in G$. By [[grp.cosets.conjugate-subgroup]], $g H g^{-1}$ is a subgroup of $G$, the map $h \mapsto g h g^{-1}$ is a bijection from $H$ onto it that preserves products (so the two have the same order and are isomorphic), and $[G : g H g^{-1}] = [G:H]$. Under the hypothesis of part 1, $g H g^{-1}$ is a subgroup of the same order as $H$, so it is $H$. Under part 2, it is a subgroup of the same index, so it is $H$. Under part 3, it is a subgroup isomorphic to $H$, so it is $H$. In each case $g H g^{-1} = H$ for every $g \in G$, which is condition 1 of [[grp.cosets.normal-subgroup]]. $\blacksquare$

*Uses.* [[grp.cosets.conjugate-subgroup]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct.

The argument shows more: $\varphi(H) = H$ for every automorphism $\varphi$ of $G$, not only for conjugations, since an automorphism also carries subgroups to subgroups of the same order, index and isomorphism type. Such subgroups are called characteristic; they are studied in [[grp.homs.characteristic-subgroup]].

<!-- unit: kind=proof id=grp.cosets.normal-union-of-classes.proof-unwind-the-definition of=grp.cosets.normal-union-of-classes check=attacked -->
**Proof that a normal subgroup is a union of classes.**

*Idea.* Condition 5 of the definition, and then counting.

1. By condition 5 of [[grp.cosets.normal-subgroup]], $N$ contains the class of each of its elements, so $N$ is the union of those classes. Distinct classes are disjoint, since conjugacy is an equivalence relation ([[grp.cosets.conjugate]]). The class of $e$ is $\lbrace e \rbrace$, because $g e g^{-1} = e$, and $e \in N$.
2. If $N$ is finite, the classes inside it are finitely many finite disjoint sets whose union is $N$, so their sizes add up to $|N|$.
3. If $G$ is finite, then so is $N$, and part 2 applies; and $|N|$ divides $|G|$ by Lagrange's theorem ([[grp.cosets.lagrange]]). $\blacksquare$

*Uses.* [[grp.cosets.normal-subgroup]], [[grp.cosets.conjugate]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

## Examples and false neighbours

<!-- unit: kind=example id=grp.cosets.eg-normal-subgroups check=attacked -->
**Example (five normal subgroups).**

- *$A_n$ in $S_n$, for $n \ge 2$.* The sign is multiplicative ([[grp.permutations.sign]]), so $\operatorname{sgn}(\sigma \tau \sigma^{-1}) = \operatorname{sgn}\sigma \cdot \operatorname{sgn}\tau \cdot \operatorname{sgn}(\sigma)^{-1} = \operatorname{sgn}\tau$. A conjugate of an even permutation is even: condition 2 of [[grp.cosets.normal-subgroup]].
- *The rotations in $D_n$, for $n \ge 3$.* $D_n = \langle r, s \rangle$ and $R = \langle r \rangle$. The two conjugates of the generator $r$ by the generators are $r r r^{-1} = r$ and $s r s^{-1} = r^{-1}$, both in $R$. The group $D_n$ is finite, so by part 2 of [[grp.cosets.normality-on-generators]] nothing else needs checking.
- *$SL_n(F)$ in $GL_n(F)$, for a field $F$.* The determinant is multiplicative, so $\det(P A P^{-1}) = \det P \cdot \det A \cdot (\det P)^{-1} = \det A$. A conjugate of a matrix of determinant $1$ has determinant $1$.
- *$V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ in $S_4$.* Conjugation in $S_4$ preserves cycle type, and the three products of two disjoint transpositions form one class ([[grp.permutations.conjugacy-is-cycle-type]]). So $V_4$ is $\lbrace e \rbrace$ together with a whole class; it is a subgroup; so it is normal by condition 5.
- *The translations among the maps $q \mapsto \alpha q + \beta$ of $\mathbb{Q}$, $\alpha \ne 0$* ([[grp.cosets.eg-affine-group-of-q]]). Write $t_b$ for $q \mapsto q + b$ and $g$ for $q \mapsto \alpha q + \beta$. Then $g^{-1}$ is $q \mapsto \alpha^{-1}(q - \beta)$, and

$$g t_b g^{-1} : q \mapsto \alpha\bigl(\alpha^{-1}(q - \beta) + b\bigr) + \beta = q + \alpha b ,$$

so $g t_b g^{-1} = t_{\alpha b}$, again a translation. Conjugation does not fix each translation: it rescales it. The set of translations is fixed.

The check script tests instances of the first four (for $n = 3, 4, 5$; for $3 \le n \le 12$; for $GL_2$ over the field with three elements; and $V_4$) and the formula $g t_b g^{-1} = t_{\alpha b}$ for three choices of $g$ and $b$.

<!-- unit: kind=example id=grp.cosets.eg-not-normal check=attacked,script -->
**Example (three subgroups that are not normal).**

- *A reflection subgroup of $D_4$.* With $r = (1\,2\,3\,4)$ and $s = (2\,4)$ as in the pair, $r s r^{-1} = (1\,3) = r^2 s$, which is not in $\langle s \rangle = \lbrace e, s \rbrace$.
- *A point stabiliser in $S_4$.* Let $\operatorname{St}(i)$ be the set of permutations fixing $i$. Conjugating by $\sigma$ carries $\operatorname{St}(i)$ to $\operatorname{St}(\sigma(i))$ ([[grp.cosets.eg-conjugate-subgroups-s3-d4]]), so $(1\,4) \operatorname{St}(4) (1\,4)^{-1} = \operatorname{St}(1) \ne \operatorname{St}(4)$; for instance $(1\,2) \in \operatorname{St}(4)$ is carried to $(4\,2) \notin \operatorname{St}(4)$.
- *The invertible upper triangular matrices in $GL_2(\mathbb{Q})$.* With

$$w = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \qquad u = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \qquad w u w^{-1} = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix},$$

the conjugate of the upper triangular $u$ is lower triangular and not upper triangular.

<!-- unit: kind=example id=grp.cosets.eg-normal-subgroups-of-s4 check=attacked,script -->
**Example (all normal subgroups of $S_4$, from the class sizes).** The conjugacy classes of $S_4$ are its cycle types ([[grp.permutations.conjugacy-is-cycle-type]]): the identity ($1$ element), the products of two disjoint transpositions ($3$), the transpositions ($6$), the $4$-cycles ($6$) and the $3$-cycles ($8$). By [[grp.cosets.normal-union-of-classes]], the order of a normal subgroup is $1$ plus a sum of some of $3, 6, 6, 8$, and divides $24$. The possible sums are

$$1, 4, 7, 9, 10, 12, 13, 15, 16, 18, 21, 24 ,$$

and of these only $1, 4, 12, 24$ divide $24$. The sum $4$ arises only as $1 + 3$, and $12$ only as $1 + 3 + 8$. So the only candidates are $\lbrace e \rbrace$; the identity with the three products of two transpositions, which is $V_4$; the identity with those three and the eight $3$-cycles, which is $A_4$ (the even permutations of $S_4$ are exactly these twelve); and $S_4$. Each candidate is a subgroup, so each is normal by condition 5, and $S_4$ has exactly four normal subgroups. The test "is a subgroup" was needed: the class method only lists candidates ([[grp.cosets.false-union-of-classes-is-normal-subgroup]]). The script lists all thirty subgroups of $S_4$ and confirms that exactly these four are normal.

<!-- unit: kind=example id=grp.cosets.eg-product-of-cosets-in-s3 check=attacked,script -->
**Example (a product of two cosets that is not a coset).** In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$ and $a = (1\,3)$. Then $(1\,3)(1\,2) = (1\,2\,3)$, so $aH = \lbrace (1\,3), (1\,2\,3) \rbrace$. The four products of an element of $aH$ with an element of $aH$ are

$$(1\,3)(1\,3) = e, \quad (1\,3)(1\,2\,3) = (1\,2), \quad (1\,2\,3)(1\,3) = (2\,3), \quad (1\,2\,3)(1\,2\,3) = (1\,3\,2),$$

so $(aH)(aH)$ has four elements. Every coset of $H$, left or right, has two, so $(aH)(aH)$ is not a coset of either kind; condition 7 fails, as it must for a subgroup that is not normal. With the normal subgroup $A_3$ in place of $H$, the same computation gives $(aA_3)(aA_3) = a^2 A_3 = A_3$.

<!-- unit: kind=false-statement id=grp.cosets.false-every-subgroup-normal check=attacked,script -->
**False: "every subgroup is normal."**

*Why it is tempting.* In an abelian group it is true ([[grp.cosets.abelian-all-normal]]), and the first groups one meets ($\mathbb{Z}$, $\mathbb{Z}/n$, the non-zero rationals) are abelian.

*Witness.* $H = \langle (1\,2) \rangle = \lbrace e, (1\,2) \rbrace$ in $S_3$: $(1\,3)(1\,2)(1\,3)^{-1} = (3\,2)$, by relabelling the entries of the cycle, and $(2\,3) \notin H$. No smaller group will do: every group of order at most $5$ is abelian, since groups of prime order are cyclic ([[grp.cosets.prime-order-cyclic]]) and a group of order $4$ is $C_4$ or $V_4$ ([[grp.classification.order-up-to-7]]).

*Where the argument fails.* Conjugation carries a subgroup to a subgroup of the same order ([[grp.cosets.conjugate-subgroup]]), but not necessarily to itself: here to $\langle (2\,3) \rangle$.

<!-- unit: kind=false-statement id=grp.cosets.false-normal-means-elementwise-commuting check=attacked,script -->
**False: "if $N \trianglelefteq G$ then $gn = ng$ for all $g \in G$ and $n \in N$."**

*Why it is tempting.* Condition 3 reads $gN = Ng$, which looks like $gn = ng$ with the letter $n$ "cancelled".

*Witness.* $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ is normal in $S_3$ (it is $A_n$ in $S_n$ for $n = 3$). But $(1\,2)(1\,2\,3) = (2\,3)$ and $(1\,2\,3)(1\,2) = (1\,3)$.

*Where the argument fails.* $gN = Ng$ is an equality of sets: each $gn$ equals $n'g$ for *some* $n' \in N$, namely $n' = g n g^{-1}$ ([[grp.cosets.move-past-normal]]). Here $(1\,2)(1\,2\,3) = (1\,3\,2)(1\,2)$: moving $(1\,2)$ to the right turned $(1\,2\,3)$ into its conjugate $(1\,3\,2)$. The statement does hold when every element of $N$ is central.

<!-- unit: kind=false-statement id=grp.cosets.false-all-subgroups-normal-implies-abelian check=attacked,script -->
**False: "a group in which every subgroup is normal is abelian."**

*Why it is tempting.* It is the converse of [[grp.cosets.abelian-all-normal]], and if every cyclic subgroup $\langle x \rangle$ is normal then every conjugate $y x y^{-1}$ is a power of $x$, which looks close to $y x y^{-1} = x$.

*Witness.* $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$. Its six subgroups are $\lbrace 1 \rbrace$, $\lbrace \pm 1 \rbrace$, $\langle i \rangle = \lbrace \pm 1, \pm i \rbrace$, $\langle j \rangle$, $\langle k \rangle$ and $Q_8$. Its classes are $\lbrace 1 \rbrace$, $\lbrace -1 \rbrace$, $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$, $\lbrace \pm k \rbrace$ ([[grp.cosets.eg-classes-of-small-groups]]), and each of the six subgroups is a union of classes, so each is normal by condition 5. Yet $ij = k$ and $ji = -k$. No smaller group will do: the only non-abelian group of order less than $8$ is $S_3$ ([[grp.classification.order-up-to-7]]), which has a subgroup that is not normal. The other non-abelian group of order $8$ met so far, $D_4$, is not a witness either (its subgroup $\langle s \rangle$ is not normal).

*Where the argument fails.* Normality of $\langle x \rangle$ gives $y x y^{-1} = x^m$ for some $m$, and nothing forces $m = 1$: in $Q_8$, $j i j^{-1} = -i = i^3$. A non-abelian group whose subgroups are all normal is studied as a Dedekind group in [[grp.cosets.dedekind-group]].

<!-- unit: kind=false-statement id=grp.cosets.false-one-sided-containment check=attacked,script -->
**False: "if $g H g^{-1} \subseteq H$ for one element $g$, then $g H g^{-1} = H$, so $g$ normalises $H$."**

*Why it is tempting.* Conditions 1 and 2 of [[grp.cosets.normal-subgroup]] are equivalent, and it is natural to read the equivalence one $g$ at a time. When $H$ is finite the reading is correct, by counting.

*Witness.* The same witness as in [[grp.cosets.false-conjugate-into-is-equal]] of lesson 7, restated here in full: in the group of maps $q \mapsto \alpha q + \beta$ of $\mathbb{Q}$ with $\alpha \ne 0$, let $g$ be $q \mapsto 2q$ and $H$ the group of translations $q \mapsto q + m$ by integers $m$. Then $g H g^{-1}$ is the set of translations by even integers, a proper subset of $H$. Any witness has $H$ infinite, by the counting remark after the proof of the equivalences.

*Where the argument fails.* The proof of $2 \Rightarrow 1$ uses the inclusion for $g$ *and for $g^{-1}$*. Here the inclusion for $g^{-1}$ fails: $g^{-1} (q \mapsto q + 1) g$ is $q \mapsto q + \tfrac12$, which is not in $H$. Inclusion for all $g$ is equivalent to equality for all $g$, because the set of all $g$ is closed under inverses; inclusion for one $g$ is not.

<!-- unit: kind=false-statement id=grp.cosets.false-generator-test-without-inverses check=attacked,script -->
**False: "if $G = \langle T \rangle$, $N = \langle S \rangle$ and $t s t^{-1} \in N$ for all $s \in S$ and $t \in T$, then $N \trianglelefteq G$."** (The test on generators, with the conditions on $t^{-1} s t$ dropped and none of the hypotheses of part 2 of [[grp.cosets.normality-on-generators]].)

*Why it is tempting.* For finite groups it is true, and the conditions on $t^{-1} s t$ look like a duplicate of those on $t s t^{-1}$.

*Witness.* Let $a$ be $q \mapsto 2q$ and $b$ be $q \mapsto q + 1$, maps of $\mathbb{Q}$, and let $G = \langle a, b \rangle$ (a subgroup of the group of maps $q \mapsto \alpha q + \beta$, not the whole of it). Let $N = \langle b \rangle$, $S = \lbrace b \rbrace$ and $T = \lbrace a, b \rbrace$. Then $a b a^{-1}$ is $q \mapsto q + 2$, which is $b^2 \in N$, and $b b b^{-1} = b \in N$. But $a^{-1} b a$ is $q \mapsto q + \tfrac12$, which is not in $N$, since every element of $N$ moves each point by an integer. So $N$ is not normal in $G$. None of the hypotheses of part 2 holds: $N$ is infinite, since $b^m$ is $q \mapsto q + m$; its index is infinite, since the elements $a^m$ ($m \in \mathbb{Z}$) lie in different cosets, $a^{-m} a^{m'}$ being $q \mapsto 2^{m' - m} q$, which is not a translation when $m' \ne m$; and $a^{-1}$ is not a product of elements of $T$, since a product of copies of $a$ and $b$ has the form $q \mapsto 2^m q + \beta$ with $m \ge 0$, while $a^{-1}$ is $q \mapsto \tfrac12 q$.

The generators of $N$ may even have finite order. Among the permutations of $\mathbb{Z}$, let $\sigma$ be $n \mapsto n + 1$, let $S$ be the set of transpositions $(i\ \ i{+}1)$ for $i \ge 0$, each of order $2$, let $N = \langle S \rangle$, and let $G = \langle T \rangle$ with $T = S \cup \lbrace \sigma \rbrace$. Each element of $N$ fixes every negative integer, since each element of $S$ does and the permutations fixing every negative integer form a subgroup. For $i \ge 0$, the permutation $\sigma (i\ \ i{+}1) \sigma^{-1}$ sends $i + 1 = \sigma(i)$ to $\sigma(i+1) = i + 2$, sends $i + 2$ to $\sigma(i) = i + 1$, and fixes every other point $n$, since then $\sigma^{-1}(n) = n - 1$ is neither $i$ nor $i + 1$; so $\sigma (i\ \ i{+}1) \sigma^{-1} = (i{+}1\ \ i{+}2) \in S \subseteq N$; and for $t \in S$ the conjugate $t s t^{-1}$ is a product of elements of $N$. So the hypotheses hold. But $\sigma^{-1} (0\ \ 1) \sigma = (-1\ \ 0)$: it sends $-1$ to $\sigma^{-1}((0\ \ 1)(0)) = \sigma^{-1}(1) = 0$ and $0$ to $\sigma^{-1}((0\ \ 1)(1)) = \sigma^{-1}(0) = -1$, and fixes every other $n$, since then $\sigma(n) = n + 1$ is neither $0$ nor $1$. It moves $-1$, so it is not in $N$, and $N$ is not normal in $G$. Again none of the hypotheses of part 2 holds: $N$ contains the infinitely many elements of $S$; its index is infinite, since $\sigma^m$ moves every integer when $m \ne 0$, so is not in $N$, and the powers of $\sigma$ lie in different cosets; and $\sigma^{-1}$ is not a product of elements of $T$, since each element of $T$ maps the non-negative integers into themselves, so every product of them does, while $\sigma^{-1}$ sends $0$ to $-1$. So the orders of the generators of $N$ do not help. What lets the conditions on $t^{-1} s t$ be dropped is a hypothesis on $T$, on $N$ or on the index, such as those of part 2.

*Where the argument fails.* Proof A of [[grp.cosets.normality-on-generators]] shows that the set $M'$ of $g$ with $g N g^{-1} \subseteq N$ contains $T$ and is closed under products. It is not closed under inverses: in the first witness $a \in M'$ and $a^{-1} \notin M'$. So $M'$ contains every product of elements of $T$, but not every element of $\langle T \rangle$.

<!-- unit: kind=false-statement id=grp.cosets.false-union-of-classes-is-normal-subgroup check=attacked,script -->
**False: "a union of conjugacy classes that contains $e$ and whose size divides $|G|$ is a normal subgroup."**

*Why it is tempting.* It reverses [[grp.cosets.normal-union-of-classes]], and in the example of $S_4$ every candidate passed.

*Witness.* In $\mathbb{Z}/4$, written additively, every class has one element, so $\lbrace 0, 1 \rbrace$ is a union of classes containing $0$, of size $2$, which divides $4$. It is not a subgroup: $1 + 1 = 2$. A non-abelian witness: in $D_6$, of order $12$, the class of the reflection $s$ is $\lbrace s, s r^2, s r^4 \rbrace$, since every element of $D_6$ is a rotation $r^j$ or a reflection $r^j s$, and $r^j s r^{-j} = r^{2j} s = s r^{-2j}$ and $(r^j s) s (r^j s)^{-1} = r^j s r^{-j} = r^{2j} s$ ([[grp.cosets.eg-classes-of-dn]]). With $e$ it forms a set of $4$ elements, and $4$ divides $12$. It is not a subgroup: $s \cdot s r^2 = r^2$ is not in it.

*Where the argument fails.* Being closed under conjugation and having a possible size say nothing about closure under products. The class method narrows the search; the subgroup test must still be made.

## Exercises

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** List the six subgroups of $S_3$ and say which of them are normal.

<details>
<summary>Solution</summary>

**Answer.** The subgroups are $\lbrace e \rbrace$, $\langle (1\,2) \rangle$, $\langle (1\,3) \rangle$, $\langle (2\,3) \rangle$, $A_3 = \langle (1\,2\,3) \rangle$ and $S_3$. The normal ones are $\lbrace e \rbrace$, $A_3$ and $S_3$.

The classes of $S_3$ are $\lbrace e \rbrace$, the three transpositions and the two $3$-cycles ([[grp.cosets.eg-classes-of-small-groups]]). By condition 5 of [[grp.cosets.normal-subgroup]], a subgroup is normal exactly when it is a union of classes. $A_3 = \lbrace e \rbrace \cup \lbrace (1\,2\,3), (1\,3\,2) \rbrace$ is one; so are $\lbrace e \rbrace$ and $S_3$. A subgroup of order $2$ contains exactly one transposition, while the class of a transposition has three elements, so it is not a union of classes. For instance $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3) \notin \langle (1\,2) \rangle$.

**Techniques.** [[tech.build-normal-subgroups-from-classes]].

**Where else.** The same reading of subgroups against classes is made in [[grp.cosets.eg-normal-subgroups-of-s4]], in Exercise 7 for $A_4$ and in [[grp.zoo.dn-normal-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** (a) $D_4$ has ten subgroups: $\lbrace e \rbrace$; $\langle r^2 \rangle$, $\langle s \rangle$, $\langle r^2 s \rangle$, $\langle rs \rangle$, $\langle r^3 s \rangle$ of order $2$; $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$, $\lbrace e, r^2, rs, r^3 s \rbrace$ of order $4$; and $D_4$. Which are normal?

(b) Which subgroups of $Q_8$ are normal?

<details>
<summary>Solution</summary>

**Answer.** (a) Six: $\lbrace e \rbrace$, $\langle r^2 \rangle$, $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$, $\lbrace e, r^2, rs, r^3 s \rbrace$ and $D_4$. The four subgroups generated by one reflection are not normal. (b) All six.

(a) The classes of $D_4$ are $\lbrace e \rbrace$, $\lbrace r^2 \rbrace$, $\lbrace r, r^3 \rbrace$, $\lbrace s, r^2 s \rbrace$ and $\lbrace rs, r^3 s \rbrace$ ([[grp.cosets.eg-classes-of-small-groups]]). Each of the six subgroups named is a union of classes: for instance $\langle r \rangle = \lbrace e \rbrace \cup \lbrace r^2 \rbrace \cup \lbrace r, r^3 \rbrace$ and $\lbrace e, r^2, s, r^2 s \rbrace = \lbrace e \rbrace \cup \lbrace r^2 \rbrace \cup \lbrace s, r^2 s \rbrace$. So they are normal by condition 5 of [[grp.cosets.normal-subgroup]]. A subgroup generated by one reflection has two elements and contains half of a class of size $2$: $\langle s \rangle$ contains $s$ but not $r^2 s = r s r^{-1}$, and $\langle rs \rangle$ contains $rs$ but not $r^3 s = r (rs) r^{-1}$.

(b) This is the witness of [[grp.cosets.false-all-subgroups-normal-implies-abelian]]: the six subgroups $\lbrace 1 \rbrace$, $\lbrace \pm 1 \rbrace$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$, $Q_8$ are unions of the classes $\lbrace 1 \rbrace$, $\lbrace -1 \rbrace$, $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$, $\lbrace \pm k \rbrace$.

**Techniques.** [[tech.build-normal-subgroups-from-classes]].

**Where else.** $D_4$ and $Q_8$ have the same class sizes but different subgroups; how they are told apart is [[grp.zoo.q8-versus-d4]]. The two four-groups in $D_4$ that contain reflections reappear in [[grp.zoo.d4-normality-not-transitive]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** True or false? Give a proof or a witness for each.

(a) If $N \trianglelefteq G$, then $gn = ng$ for every $g \in G$ and $n \in N$.
(b) If every subgroup of $G$ is normal, then $G$ is abelian.
(c) If $A$ is an abelian normal subgroup of $G$, then every element of $A$ commutes with every element of $G$.
(d) If $N \trianglelefteq G$ and $N$ has exactly two elements, then both elements of $N$ commute with every element of $G$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) False. (d) True.

(a) $A_3 \trianglelefteq S_3$, and $(1\,2)(1\,2\,3) = (2\,3) \ne (1\,3) = (1\,2\,3)(1\,2)$ ([[grp.cosets.false-normal-means-elementwise-commuting]]).

(b) $Q_8$: every subgroup is normal (Exercise 2(b)), and $ij = k \ne -k = ji$.

(c) $A_3 = \langle (1\,2\,3) \rangle$ is cyclic, so abelian, and normal in $S_3$, but by the computation in (a) $(1\,2\,3)$ does not commute with $(1\,2)$. Since every group of order less than $6$ is abelian (see [[grp.cosets.false-every-subgroup-normal]]), $S_3$ is the smallest group that can serve. Another witness is the rotation group $R = \langle r \rangle$ of $D_n$ for any $n \ge 3$, which is cyclic and normal in $D_n$ ([[grp.cosets.eg-normal-subgroups]]): from $s r s^{-1} = r^{-1}$ we get $sr = r^{-1} s$, and $r^{-1} s \ne rs$ because $r^{-1} \ne r$, as $r^2 \ne e$. Being abelian is a statement about pairs of elements of $A$; commuting with all of $G$ is a statement about pairs with one element outside $A$.

(d) Write $N = \lbrace e, n \rbrace$ and let $g \in G$. By condition 2, $g n g^{-1} \in N$. It is not $e$, since $g n g^{-1} = e$ would give $n = g^{-1} e g = e$. So $g n g^{-1} = n$, that is $gn = ng$. And $e$ commutes with everything. So $N$ lies in the centre $Z(G)$, the set of central elements (see [[grp.cosets.centre]], later in this cluster).

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** Part (d) is the case $p = 2$ of Exercise 19, which needs $G$ finite; part (d) does not. The smallest witnesses here come from the list of small groups, as in [[grp.cosets.false-every-subgroup-normal]] and [[grp.zoo.smallest-hamiltonian-group]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.04 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 4.** Supply the missing step in this proof that condition 2 implies condition 1.

> Suppose $x H x^{-1} \subseteq H$ for every $x \in G$, and let $g \in G$. Taking $x = g$ gives $g H g^{-1} \subseteq H$. $\underline{\qquad\qquad}$. Conjugating that inclusion by $g$ gives $H = g (g^{-1} H g) g^{-1} \subseteq g H g^{-1}$. So $g H g^{-1} = H$.

<details>
<summary>Solution</summary>

**Answer.** Taking $x = g^{-1}$ gives $g^{-1} H (g^{-1})^{-1} = g^{-1} H g \subseteq H$.

The hypothesis is used twice, once for $g$ and once for $g^{-1}$. The equality $H = g (g^{-1} H g) g^{-1}$ in the next sentence holds because conjugating by $g^{-1}$ and then by $g$ is conjugating by $g g^{-1} = e$ ([[grp.cosets.conjugation-preserves-structure]], part 7), and the inclusion after it because conjugation by $g$ preserves inclusions: if $A \subseteq B$ then each $g a g^{-1}$ with $a \in A$ lies in $g B g^{-1}$.

**Techniques.** None from the registry. The step applies the hypothesis to the inverse of the element at hand, which is available because the hypothesis is about every element of a group.

**Where else.** The same use of $g^{-1}$ closes Proof A of [[grp.cosets.normality-on-generators]] (the set $M$ is closed under inverses), and its absence is what breaks [[grp.cosets.false-one-sided-containment]] and [[grp.cosets.false-generator-test-without-inverses]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.05 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 5.** Put some of these lines in order to prove: *if every left coset of $H \le G$ is a right coset of $H$, then $g H g^{-1} = H$ for every $g \in G$.* Two lines do not belong. Give the order and name the two.

> A. Let $g \in G$; by hypothesis $gH = Hk$ for some $k \in G$.
> B. Multiplying on the right by $g^{-1}$ gives $g H g^{-1} = H g g^{-1} = H$.
> C. Since $g = ge$ lies in $gH = Hk$, the right cosets $Hk$ and $Hg$ have the element $g$ in common, so $Hk = Hg$.
> D. Hence $gh = hg$ for every $h \in H$.
> E. Hence $gH = Hg$.
> F. Since $gH = Hk$, comparing representatives gives $g = k$.

<details>
<summary>Solution</summary>

**Answer.** A, C, E, B. Lines D and F do not belong.

A introduces $g$ and $k$. C needs $k$ and shows $Hk = Hg$. E combines A and C. B multiplies E on the right by $g^{-1}$, using associativity of set products ([[grp.cosets.set-product-laws]]). No other order works: C uses the $k$ of A, E uses C, and B uses E.

Line F is false: equal cosets can have different representatives, and here only $k \in Hg$ follows, that is $k g^{-1} \in H$. Line D is false: $gH = Hg$ is an equality of sets and does not mean that $g$ commutes with each element of $H$ ([[grp.cosets.false-normal-means-elementwise-commuting]]).

**Techniques.** [[tech.turn-coset-equality-into-membership]].

**Where else.** Line C is the step $4 \Rightarrow 3$ of [[grp.cosets.normal-subgroup.proof-cycle-of-implications]], and Exercise 11 uses it again. Deciding when $Hk = Hg$ by asking whether $g \in Hk$ is also the core of [[grp.cosets.coset-equality]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.06 form=prove marking=judged level=1 check=attacked,script -->
**Exercise 6.** Let $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, a subgroup of $S_4$. Show that $V \trianglelefteq S_4$.

<details>
<summary>Solution</summary>

*From the classes.* Conjugation preserves cycle type, and in $S_4$ two permutations are conjugate exactly when they have the same cycle type ([[grp.permutations.conjugacy-is-cycle-type]]). The permutations with two cycles of length $2$ are exactly the three non-identity elements of $V$: choosing the partner of $1$ ($3$ ways) fixes the other pair. So $V$ is the union of the classes $\lbrace e \rbrace$ and $\lbrace (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, and it is a subgroup, so $V \trianglelefteq S_4$ by condition 5 of [[grp.cosets.normal-subgroup]].

*On generators.* $S_4 = \langle (1\,2), (1\,2\,3\,4) \rangle$ and $V = \langle (1\,2)(3\,4), (1\,3)(2\,4) \rangle$, since the product of the two named elements is the third. Conjugating a permutation by $\sigma$ renames each entry $i$ of its cycles as $\sigma(i)$. So

$$\begin{aligned}
(1\,2)\,(1\,2)(3\,4)\,(1\,2)^{-1} &= (2\,1)(3\,4) = (1\,2)(3\,4), \\
(1\,2)\,(1\,3)(2\,4)\,(1\,2)^{-1} &= (2\,3)(1\,4), \\
(1\,2\,3\,4)\,(1\,2)(3\,4)\,(1\,2\,3\,4)^{-1} &= (2\,3)(4\,1), \\
(1\,2\,3\,4)\,(1\,3)(2\,4)\,(1\,2\,3\,4)^{-1} &= (2\,4)(3\,1),
\end{aligned}$$

and all four lie in $V$. Since $S_4$ is finite, part 2 of [[grp.cosets.normality-on-generators]] says these four checks suffice: no conjugation by an inverse of a generator is needed.

**Techniques.** [[tech.build-normal-subgroups-from-classes]], [[tech.check-on-generators]].

**Where else.** The class argument is the first step of [[grp.cosets.eg-normal-subgroups-of-s4]]; the generator check is made again in Exercise 13 and in [[grp.cosets.eg-normal-subgroups]] for the rotations of $D_n$. The quotient $S_4 / V$ is [[grp.zoo.s4-quotient-by-v4]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** The conjugacy classes of $A_4$ have sizes $1, 3, 4, 4$, the class of size $3$ being the three products of two disjoint transpositions. Find all normal subgroups of $A_4$.

<details>
<summary>Solution</summary>

**Answer.** $\lbrace e \rbrace$, $V_4$ and $A_4$.

By [[grp.cosets.normal-union-of-classes]], a normal subgroup has order $1$ plus a sum of some of $3, 4, 4$, dividing $12$. The sums are $1, 4, 5, 8, 9, 12$, and those dividing $12$ are $1, 4, 12$. The sum $4$ arises only as $1 + 3$: the candidate is $\lbrace e \rbrace$ with the three products of two transpositions, which is $V_4$, a subgroup, hence normal by condition 5. The sum $12$ is all of $A_4$. So the normal subgroups are $\lbrace e \rbrace$, $V_4$, $A_4$.

**Techniques.** [[tech.build-normal-subgroups-from-classes]].

**Where else.** The count rules out a normal subgroup of order $6$; since a subgroup of index $2$ is always normal ([[grp.cosets.index-two-normal]]), it follows that $A_4$ has no subgroup of order $6$ at all, which is [[grp.permutations.a4-no-subgroup-of-order-6]]. The same method gives the normal subgroups of $S_4$ in [[grp.cosets.eg-normal-subgroups-of-s4]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.08 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 8.** The conjugacy classes of $A_5$ have sizes $1, 15, 20, 12, 12$ ([[grp.permutations.classes-of-a5]]). Show that the only normal subgroups of $A_5$ are $\lbrace e \rbrace$ and $A_5$.

<details>
<summary>Solution</summary>

Let $N \trianglelefteq A_5$. By [[grp.cosets.normal-union-of-classes]], $|N|$ is $1$ plus a sum of some of $15, 20, 12, 12$, and $|N|$ divides $60$. The sixteen choices give the sums

$$1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60$$

(some sums arise twice, because two classes have $12$ elements). The divisors of $60$ are $1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60$. The only numbers on both lists are $1$ and $60$. So $|N| = 1$, and $N = \lbrace e \rbrace$, or $|N| = 60$, and $N = A_5$. $\blacksquare$

**Techniques.** [[tech.build-normal-subgroups-from-classes]].

**Where else.** This is one proof that $A_5$ is simple, [[grp.permutations.a5-simple]]; that unit and [[grp.permutations.an-simple]] also give proofs that do not count. For $S_4$ and $A_4$ the same count does not prove simplicity, and rightly so: the sums that divide the order other than $1$ and the order itself are $4$ and $12$ for $S_4$, the orders of the normal subgroups $V_4$ and $A_4$ ([[grp.cosets.eg-normal-subgroups-of-s4]]), and $4$ alone for $A_4$, the order of its normal subgroup $V_4$ (Exercise 7).

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.09 form=compute marking=rule level=2 check=attacked -->
**Exercise 9.** Let $n \ge 2$. Which of the following subgroups of $GL_n(\mathbb{Q})$ are normal? (a) The scalar matrices $\lambda I$ with $\lambda \ne 0$. (b) The invertible diagonal matrices. (c) The invertible upper triangular matrices. (d) $SL_n(\mathbb{Q})$, the matrices of determinant $1$. (e) The orthogonal matrices, those $A$ with $A A^{\mathsf T} = I$.

<details>
<summary>Solution</summary>

**Answer.** (a) and (d) are normal; (b), (c) and (e) are not.

(a) $\lambda I$ commutes with every matrix, so every scalar matrix is central in $GL_n(\mathbb{Q})$, and part 2 of [[grp.cosets.abelian-all-normal]] applies.

(d) $\det$ is a homomorphism from $GL_n(\mathbb{Q})$ to the non-zero rationals under multiplication, and $SL_n(\mathbb{Q})$ is its kernel; directly, $\det(P A P^{-1}) = \det A$.

For (b), (c) and (e) it is enough to find, for $n = 2$, a matrix $X$ in the subgroup and $P \in GL_2(\mathbb{Q})$ with $P X P^{-1}$ outside it. For larger $n$, put $X$ and $P$ in the top left corner of an $n \times n$ matrix with the identity in the bottom right corner and zeros elsewhere: such block matrices multiply block by block, so $P X P^{-1}$ is the same $2 \times 2$ block, and the block matrix of $X$ lies in the subgroup.

(b) $P = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, $X = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$: $P X P^{-1} = \begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix}$, not diagonal.

(c) $P = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $X = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$: $P X P^{-1} = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, not upper triangular.

(e) $P = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$, $X = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, the quarter turn, with $X X^{\mathsf T} = I$: $P X P^{-1} = \begin{pmatrix} 0 & -2 \\ \tfrac12 & 0 \end{pmatrix}$, whose first column has length $\tfrac12$, so it is not orthogonal.

The hypotheses matter. For $n = 1$ the group is abelian and every subgroup is normal. Over the field with two elements the only invertible diagonal matrix is $I$, so (b) becomes the trivial subgroup, which is normal.

**Techniques.** [[tech.show-normal-as-a-kernel]] for (d). The other parts use no registered technique: each non-normal case is settled by one explicit conjugate.

**Where else.** That $SL_n$ is normal is [[grp.linear.sl-normal-in-gl]], and that the scalars are the whole centre is [[grp.linear.centre-of-gl]]. The upper triangular group is not normal, but it contains the unitriangular group as a normal subgroup ([[grp.linear.unitriangular-normal-in-triangular]]).

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.10 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 10.** Let $C$ be a subset of $G$ such that $g C g^{-1} \subseteq C$ for every $g \in G$.

(a) Show that $\langle C \rangle \trianglelefteq G$.
(b) Deduce that for each $n \ge 1$ the subgroup generated by all elements of order $n$ is normal, and that the subgroup generated by all squares $x^2$, $x \in G$, is normal.
(c) Find the subgroup of $S_4$ generated by the squares, and the subgroups of $D_4$ generated by the squares and by the elements of order $2$.

<details>
<summary>Solution</summary>

(a) Let $g \in G$. By [[grp.cosets.conjugation-respects-meets-and-joins]], $g \langle C \rangle g^{-1} = \langle g C g^{-1} \rangle$, and $g C g^{-1} \subseteq C \subseteq \langle C \rangle$, so $g \langle C \rangle g^{-1} \subseteq \langle C \rangle$. This holds for every $g$, which is condition 2 of [[grp.cosets.normal-subgroup]].

(b) Conjugation preserves orders ([[grp.cosets.conjugation-preserves-structure]], part 4), so the set of elements of order $n$ satisfies the hypothesis on $C$. And $g x^2 g^{-1} = (g x g^{-1})^2$ (part 3 of the same theorem), so a conjugate of a square is a square. Apply (a) to each set.

(c) In $S_4$: a transposition or a product of two transpositions squares to $e$; the square of a $3$-cycle $(a\,b\,c)$ is the $3$-cycle $(a\,c\,b)$, and every $3$-cycle arises, as the square of its inverse; the square of a $4$-cycle is a product of two transpositions, and each of the three such products arises: $(1\,2)(3\,4) = (1\,3\,2\,4)^2$, $(1\,3)(2\,4) = (1\,2\,3\,4)^2$ and $(1\,4)(2\,3) = (1\,2\,4\,3)^2$. So the set of squares is $\lbrace e \rbrace$ with the eight $3$-cycles and the three products of two transpositions, which is $A_4$, a subgroup already. The subgroup generated is $A_4$.

In $D_4$: rotations square to $e$, $r^2$, $e$, $r^2$, and reflections square to $e$. So the squares are $e$ and $r^2$, generating $\langle r^2 \rangle$. The elements of order $2$ are $r^2$ and the four reflections; they include $s$ and $rs$, and $(rs)s = r$, so they generate a subgroup containing $r$ and $s$, which is $D_4$.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]]: "has order $n$" and "is a square" are defined from the group operation, so conjugation preserves them.

**Where else.** The normal closure of a subset, the subgroup generated by all its conjugates, is the general form of (a): [[grp.cosets.normal-closure]]. The subgroup generated by the commutators $x y x^{-1} y^{-1}$ is normal for the same reason, since a conjugate of a commutator is a commutator; it and the subgroup generated by the squares, from (b), reappear when abelian quotients and quotients of exponent $2$ are studied.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $H \le G$.

(a) Show that if $aH = Hb$ for some $a, b \in G$, then $aH = Ha$.
(b) Show that the partition of $G$ into left cosets of $H$ equals the partition of $G$ into right cosets of $H$ if and only if $H \trianglelefteq G$.

<details>
<summary>Solution</summary>

(a) $a = ae \in aH = Hb$, so the right cosets $Hb$ and $Ha$ both contain $a$; two right cosets with a common element are equal ([[grp.cosets.coset]]), so $Hb = Ha$, and $aH = Hb = Ha$. No normality is assumed: the point is that a left coset can only coincide with the right coset through its own representative.

(b) If $H \trianglelefteq G$, then $gH = Hg$ for every $g$ (condition 3 of [[grp.cosets.normal-subgroup]]), so the two families of sets are the same. Conversely, if the two partitions are equal, every left coset is a member of the right partition, that is, a right coset; that is condition 4, so $H$ is normal. By (a), each left coset $aH$ is then the right coset $Ha$ in particular.

**Techniques.** [[tech.turn-coset-equality-into-membership]].

**Where else.** The same step is line C of Exercise 5 and the step $4 \Rightarrow 3$ of [[grp.cosets.normal-subgroup.proof-cycle-of-implications]]. For a subgroup that is not normal, the number of right cosets still equals the number of left cosets, by inversion ([[grp.cosets.left-right-bijection]]), even though the partitions differ.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $p$ be a prime and $G$ a group of order $pm$ with $m < p$. Show that a subgroup of $G$ of order $p$ is normal.

<details>
<summary>Solution</summary>

Let $H \le G$ with $|H| = p$, and suppose $K \le G$ also has order $p$ and $K \ne H$. Then $H \cap K$ is a subgroup of $H$ other than $H$ (otherwise $H \subseteq K$, and equal orders would give $H = K$), so its order is a divisor of $p$ less than $p$ (Lagrange's theorem, [[grp.cosets.lagrange]]), that is $1$. By the product formula ([[grp.cosets.product-formula]]), the set $HK$ has $|H||K| / |H \cap K| = p^2$ elements. But $HK \subseteq G$ and $|G| = pm < p^2$. This is impossible, so $H$ is the only subgroup of order $p$, and it is normal by part 1 of [[grp.cosets.unique-subgroup-of-its-order-normal]]. $\blacksquare$

**Techniques.** [[tech.show-normal-by-uniqueness]].

**Where else.** A Sylow subgroup is shown to be normal in the same way, by showing it is the only one ([[grp.sylow.normal-iff-unique]]). Uniqueness of a subgroup of given order inside a cyclic normal subgroup is the reason in [[grp.cosets.subgroup-of-normal-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.13 form=prove marking=judged level=2 check=attacked -->
**Exercise 13.** (a) Let $n \ge 3$. Show that every subgroup of the rotation group $\langle r \rangle$ of $D_n$ is normal in $D_n$.

(b) Let $A$ be the group of maps $q \mapsto \alpha q + \beta$ of $\mathbb{Q}$ with $\alpha \ne 0$, and $N$ its subgroup of translations $q \mapsto q + \beta$. The set $T$ of all translations and all maps $q \mapsto \alpha q$ ($\alpha \ne 0$) generates $A$. Someone checks that $t n t^{-1} \in N$ for every $n \in N$ and every $t \in T$, and concludes that $N \trianglelefteq A$. The group $A$ is infinite and $q \mapsto 2q$ has infinite order. Is the conclusion justified? Give the reason.

<details>
<summary>Solution</summary>

(a) Let $K \le \langle r \rangle$. A subgroup of a cyclic group is cyclic ([[grp.foundations.subgroups-of-cyclic]]), so $K = \langle r^d \rangle$ for some $d$. Take $S = \lbrace r^d \rbrace$ and the generating set $T = \lbrace r, s \rbrace$ of $D_n$. Then $r\, r^d r^{-1} = r^d$ and $s\, r^d s^{-1} = (s r s^{-1})^d = r^{-d}$, both in $K$. Since $D_n$ is finite, part 2 of [[grp.cosets.normality-on-generators]] gives $K \trianglelefteq D_n$.

(b) Yes. Write $t_\beta$ for $q \mapsto q + \beta$ and $m_\alpha$ for $q \mapsto \alpha q$. Every element of $A$ is $q \mapsto \alpha q + \beta$, which is $t_\beta \circ m_\alpha$, so $T$ generates $A$; and $N$ is generated by $S = N$. The checks made are $t_\beta t_b t_\beta^{-1} = t_b$, since translations commute, and $m_\alpha t_b m_\alpha^{-1} = t_{\alpha b}$, since $q \mapsto \alpha(\alpha^{-1} q + b) = q + \alpha b$. Neither finiteness hypothesis of part 2 of [[grp.cosets.normality-on-generators]] holds ($N$ is infinite, and of infinite index since the cosets of $N$ correspond to the values of $\alpha$), and the finite-order instance of its first hypothesis fails too, since $m_2$ has infinite order. So the facts quoted in the question do not settle it. But $T$ is closed under inverses ($t_\beta^{-1} = t_{-\beta}$ and $m_\alpha^{-1} = m_{\alpha^{-1}}$), which is the other instance of the first hypothesis of part 2; directly, every condition $t^{-1} s t \in N$ of part 1 is among the conditions already checked. So $N \trianglelefteq A$.

**Techniques.** [[tech.check-on-generators]].

**Where else.** In (b), keeping $T$ closed under inverses is what makes the infinite case safe; dropping the inverses from a generating set that is not closed under them is the error of [[grp.cosets.false-generator-test-without-inverses]] and Exercise 15. The same normal subgroup of translations, in the Euclidean group, is [[grp.linear.translations-normal-in-euclidean-group]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.14 form=example-hunt marking=rule level=3 check=attacked -->
**Exercise 14.** (a) Find a group $G$, a subgroup $H$ and an element $g$ with $g H g^{-1} \subsetneq H$, using permutations of $\mathbb{Z}$.

(b) Show that in every such example $H$ is infinite and $g$ has infinite order.

<details>
<summary>Solution</summary>

(a) Let $G$ be the group of all permutations of $\mathbb{Z}$, let $H$ be the set of permutations that fix every negative integer, a subgroup since the identity fixes them and products and inverses of such permutations fix them, and let $g$ be the shift $n \mapsto n + 1$. For $h \in H$ and $n \in \mathbb{Z}$, $g h g^{-1}(n) = h(n - 1) + 1$. If $n \le 0$ then $n - 1 < 0$, so $h(n-1) = n - 1$ and $g h g^{-1}(n) = n$. So every element of $g H g^{-1}$ fixes every integer $n \le 0$, and $g H g^{-1} \subseteq H$. The inclusion is strict: the transposition $(0\ \ 1)$ is in $H$ but moves $0$, so it is not in $g H g^{-1}$.

(b) If $H$ is finite, $g H g^{-1}$ is a subset of $H$ with $|H|$ elements ([[grp.cosets.conjugate-subgroup]]), hence equal to $H$. Suppose $g$ has finite order $k$. Conjugation by $g$ preserves inclusions, so from $g H g^{-1} \subseteq H$ we get, by conjugating $j$ times, $g^{j+1} H g^{-(j+1)} \subseteq g^j H g^{-j}$ for each $j \ge 0$. The chain

$$H \supsetneq g H g^{-1} \supseteq g^2 H g^{-2} \supseteq \cdots \supseteq g^k H g^{-k} = H$$

ends at $H$ because $g^k = e$, and so gives $H \subsetneq H$, which is absurd. $\blacksquare$

**Techniques.** [[tech.test-against-infinite-groups]], [[tech.compare-sizes-to-force-equality]].

**Where else.** The witness in the affine group of $\mathbb{Q}$ is [[grp.cosets.eg-affine-group-of-q]], and the same phenomenon gives [[grp.cosets.false-one-sided-normaliser]]: the set of $g$ with $g H g^{-1} \subseteq H$ need not be a subgroup. The size count in (b) is the remark after [[grp.cosets.normal-subgroup.proof-cycle-of-implications]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.15 form=find-flaw marking=rule level=3 check=attacked,script -->
**Exercise 15.** The following argument claims: *if $G = \langle T \rangle$, $N = \langle S \rangle \le G$ and $t s t^{-1} \in N$ for all $s \in S$ and $t \in T$, then $N \trianglelefteq G$.* Exactly one step contains an invalid inference. Which, and why? Give a hypothesis on $G$ under which the claim is nevertheless true.

> (1) For $t \in T$: $t N t^{-1} = \langle t S t^{-1} \rangle \subseteq N$, since $t S t^{-1} \subseteq N$ and $N$ is a subgroup.
> (2) Let $M' = \lbrace g \in G : g N g^{-1} \subseteq N \rbrace$. It contains $e$, and it is closed under products: if $g, h \in M'$ then $(gh) N (gh)^{-1} = g (h N h^{-1}) g^{-1} \subseteq g N g^{-1} \subseteq N$.
> (3) $M'$ is closed under inverses: if $g \in M'$, conjugating $g N g^{-1} \subseteq N$ by $g^{-1}$ gives $N \subseteq g^{-1} N g$, and therefore $g^{-1} N g \subseteq N$.
> (4) So $M'$ is a subgroup; by (1) it contains $T$, so it contains $\langle T \rangle = G$.
> (5) So $g N g^{-1} \subseteq N$ for every $g \in G$, and $N \trianglelefteq G$ by condition 2.

<details>
<summary>Solution</summary>

**Answer.** Step (3); the claim is true, for instance, when $G$ is finite. Step (3) reverses an inclusion: from $N \subseteq g^{-1} N g$ it concludes $g^{-1} N g \subseteq N$, but what follows is that $g^{-1} N g$ *contains* $N$, not that it lies inside $N$.

The claim is false in general: in $G = \langle a, b \rangle$ with $a : q \mapsto 2q$ and $b : q \mapsto q + 1$, $N = \langle b \rangle$ and $T = \lbrace a, b \rbrace$, the hypotheses hold ($a b a^{-1} = b^2$, $b b b^{-1} = b$) but $a^{-1} b a$ is $q \mapsto q + \tfrac12$, which is not in $N$ ([[grp.cosets.false-generator-test-without-inverses]]). Steps (1) and (2) are true. Steps (4) and (5) follow correctly from the steps before them, although the conclusion of (4) is false in this witness ($a \in M'$ but $a^{-1} \notin M'$); the falsehood enters at (3). So the only invalid inference is in step (3).

The claim is true when each $t^{-1}$ with $t \in T$ is a product of elements of $T$ (for instance when every element of $T$ has finite order, in particular when $G$ is finite, or when $T$ is closed under inverses), when $N$ is finite, or when $[G:N]$ is finite: these are the three cases of part 2 of [[grp.cosets.normality-on-generators]]. In the first case steps (3) and (4) can be replaced by this: $M'$ contains $T$ by (1), and it is closed under products by (2), so it contains every product of elements of $T$, and so every $t^{-1}$ with $t \in T$; for $t$ of finite order $k$, such a product is $t^{k-1}$ when $k \ge 2$, and $t$ itself when $k = 1$. Every element of $\langle T \rangle$ is a product of elements of $T$ and their inverses, so $M' = G$. Step (5) then goes through unchanged.

**Techniques.** [[tech.check-on-generators]], [[tech.test-against-infinite-groups]].

**Where else.** Lesson 7 has a find-the-flaw exercise with the same reversed inclusion, for a single conjugate ([[x.grp.cosets.conjugation.10]]). The one-sided set $M'$ is the subject of [[grp.cosets.false-one-sided-normaliser]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.16 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 16.** In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$.

(a) Compute the set product $H \cdot (1\,3)H$.
(b) There are three left cosets of $H$, so nine ordered pairs $(X, Y)$ of left cosets. For how many of them is the set product $XY$ a left coset of $H$?

<details>
<summary>Solution</summary>

**Answer.** (a) $\lbrace (1\,3), (1\,2\,3), (1\,3\,2), (2\,3) \rbrace$. (b) Three: exactly the pairs with $Y = H$.

(a) $(1\,3)H = \lbrace (1\,3), (1\,2\,3) \rbrace$, as in [[grp.cosets.eg-product-of-cosets-in-s3]]. Multiplying on the left by $e$ gives these two, and by $(1\,2)$ gives $(1\,2)(1\,3) = (1\,3\,2)$ and $(1\,2)(1\,2\,3) = (2\,3)$.

(b) Let $X = aH$ and $Y = bH$. Using associativity, $XY = a H b H = ab\,(b^{-1} H b) H$. Left multiplication by $ab$ is a bijection, so $|XY| = |(b^{-1} H b) H|$, and by the product formula ([[grp.cosets.product-formula]]) this is $|H|^2 / |b^{-1} H b \cap H|$. If $b^{-1} H b = H$, this is $2$ and $XY = ab\,HH = abH$, a left coset. If not, $b^{-1} H b$ is another subgroup of order $2$, meeting $H$ only in $e$, so $|XY| = 4$ and $XY$ is not a coset. Now $b^{-1} (1\,2) b$ is the transposition $(b^{-1}(1)\ \ b^{-1}(2))$, which is $(1\,2)$ exactly when $b^{-1}$ maps $\lbrace 1, 2 \rbrace$ to itself, that is when $b \in H$, that is when $Y = H$. So $XY$ is a coset for the three pairs $(X, H)$ and for none of the other six.

**Techniques.** None from the registry. The solution moves $b$ to the left past $H$, which turns $H$ into the conjugate $b^{-1} H b$, and then counts with the product formula.

**Where else.** For a normal subgroup the same rearrangement gives $(aN)(bN) = abN$ for all pairs: condition 7 of [[grp.cosets.normal-subgroup]], and the multiplication of [[grp.cosets.quotient-group]]. The rearrangement is [[grp.cosets.move-past-normal]] applied to a subgroup that is not normal.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.17 form=prove marking=judged level=3 check=attacked -->
**Exercise 17.** (a) Let $\varphi : G \to K$ be a homomorphism. Show that its kernel $\lbrace g \in G : \varphi(g) = e \rbrace$ is a normal subgroup of $G$.

(b) Let $N \trianglelefteq G$. The group $G$ acts on the set of left cosets of $N$ by $g \cdot xN = gxN$. Show that the set of elements of $G$ that fix every coset is exactly $N$, and conclude that every normal subgroup is the kernel of some homomorphism.

(c) For a subgroup $H$ that is not normal, what is the set of elements fixing every left coset of $H$?

<details>
<summary>Solution</summary>

(a) The kernel contains $e$, since $\varphi(e) = e$, and if $\varphi(g) = \varphi(h) = e$ then $\varphi(g h^{-1}) = \varphi(g)\varphi(h)^{-1} = e$; so it is a subgroup ([[grp.foundations.subgroup]]). For $g \in G$ and $k$ in the kernel, $\varphi(g k g^{-1}) = \varphi(g) \varphi(k) \varphi(g)^{-1} = \varphi(g)\varphi(g)^{-1} = e$, so $g k g^{-1}$ is in the kernel: condition 2 of [[grp.cosets.normal-subgroup]].

(b) For $g, x \in G$: $g x N = xN$ if and only if $x^{-1} g x \in N$ ([[grp.cosets.coset-equality]]), if and only if $g \in x N x^{-1}$. So $g$ fixes every coset exactly when $g$ lies in $x N x^{-1}$ for every $x$. Since $N$ is normal, each $x N x^{-1}$ is $N$, so the set is $N$. An action of $G$ on a set is the same as a homomorphism from $G$ to the group of permutations of that set ([[grp.actions.action]]), and the elements that fix every point form its kernel ([[grp.actions.kernel-of-action]]). So $N$ is the kernel of the homomorphism from $G$ to the permutations of the set of left cosets of $N$.

(c) The same computation, without normality, gives the intersection $\bigcap_{x \in G} x H x^{-1}$ of all conjugates of $H$. It is a normal subgroup contained in $H$ (by (a), as a kernel), and here it is strictly smaller than $H$, since if it equalled $H$ then $H \subseteq x H x^{-1}$ for every $x$, and applying this to $x^{-1}$ and conjugating by $x$ gives $x H x^{-1} \subseteq H$ for every $x$, which would make $H$ normal. It is the core of $H$ ([[grp.cosets.core]]).

**Techniques.** [[tech.show-normal-as-a-kernel]] in (a) and (c); [[tech.act-on-cosets]] in (b) and (c).

**Where else.** The statement that kernels are normal, and that every normal subgroup is the kernel of the map onto a quotient, is [[grp.homs.kernel-normal]]; (b) gives a kernel without building the quotient group. The action on cosets of a subgroup of small index is the engine of [[grp.actions.n-factorial]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.18 form=explore marking=judged level=3 check=attacked -->
**Exercise 18.** Let $n \ge 3$.

(a) List the normal subgroups of $D_n$ for $n = 3, 4, 5, 6$.
(b) Guess a formula for the number of normal subgroups of $D_n$ in terms of $n$.
(c) Prove your formula.

<details>
<summary>Solution</summary>

(a) $D_3$: $\lbrace e \rbrace$, $\langle r \rangle$, $D_3$. $D_4$: $\lbrace e \rbrace$, $\langle r^2 \rangle$, $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$, $D_4$ (Exercise 2). $D_5$: $\lbrace e \rbrace$, $\langle r \rangle$, $D_5$. $D_6$: $\lbrace e \rbrace$, $\langle r^3 \rangle$, $\langle r^2 \rangle$, $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$, $D_6$.

(b) Every subgroup of the rotations appears in each list, so compare the counts $3, 6, 3, 7$ with the number $d(n)$ of positive divisors of $n$, which is $2, 3, 2, 4$. They suggest: $d(n) + 1$ normal subgroups when $n$ is odd, and $d(n) + 3$ when $n$ is even.

(c) Every subgroup of $R = \langle r \rangle$ is normal (Exercise 13(a)), and these are the $d(n)$ subgroups $\langle r^m \rangle$, one for each divisor $m$ of $n$ ([[grp.foundations.subgroups-of-cyclic]]). It remains to find the normal subgroups $N$ that contain a reflection $r^k s$. By [[grp.cosets.eg-classes-of-dn]], $r^j (r^k s) r^{-j} = r^{k + 2j} s$, so $N$ contains $r^{k + 2j} s$ for every $j$.

*$n$ odd.* Then $2$ is invertible modulo $n$, so $k + 2j$ runs through every residue modulo $n$ and $N$ contains every reflection. Then $N$ contains $(r^{k+1} s)(r^k s) = r^{k+1} r^{-k} s s = r$, using $s r^k = r^{-k} s$. So $N$ contains $r$ and $s$, and $N = D_n$.

*$n$ even.* Now $k + 2j$ runs through the residues of the same parity as $k$, and $N$ contains $(r^{k+2} s)(r^k s) = r^2$. If $k$ is even, $N$ contains $r^2$ and $s$, so $N \supseteq \langle r^2, s \rangle = \lbrace r^{2i}, r^{2i} s \rbrace$, which has $n$ elements and index $2$. A subgroup of prime index is maximal ([[grp.cosets.prime-index-maximal]]), so $N = \langle r^2, s \rangle$ or $N = D_n$. If $k$ is odd, in the same way $N = \langle r^2, rs \rangle$ or $N = D_n$. Both $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$ are normal: each is a union of classes, since the class of $r^{2i}$ is $\lbrace r^{2i}, r^{-2i} \rbrace$ and the class of a reflection $r^k s$ is the set of $r^{k'} s$ with $k'$ of the parity of $k$.

So the normal subgroups are the $d(n)$ subgroups of $R$ and $D_n$ when $n$ is odd, and these together with $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$ when $n$ is even. None of the extra ones lies in $R$, so the counts are $d(n) + 1$ and $d(n) + 3$. $\blacksquare$

*What else a reader might find.* For $n$ even one of the subgroups of $R$ is $\langle r^{n/2} \rangle$, which is the centre of $D_n$ ([[grp.zoo.dn-centre]]); for $n$ odd the centre is trivial. The script confirms the counts for $3 \le n \le 12$.

**Techniques.** [[tech.build-normal-subgroups-from-classes]], [[tech.tabulate-and-guess]].

**Where else.** The result is recorded as [[grp.zoo.dn-normal-subgroups]], and the false belief that every normal subgroup of $D_n$ lies in the rotations is [[grp.zoo.false-normal-subgroups-of-dn-lie-in-the-rotations]]. The two extra subgroups for even $n$ have index $2$, as in [[grp.cosets.index-two-normal]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.19 form=prove marking=judged level=3 check=attacked -->
**Exercise 19.** Let $G$ be a finite group, $p$ the smallest prime dividing $|G|$, and $N \trianglelefteq G$ with $|N| = p$. Show that every element of $N$ commutes with every element of $G$.

<details>
<summary>Solution</summary>

$N$ is a union of conjugacy classes of $G$ ([[grp.cosets.normal-union-of-classes]]), one of which is $\lbrace e \rbrace$. Let $x \in N$ with $x \ne e$. The class of $x$ does not contain $e$ (a conjugate of $x$ is $e$ only if $x$ is), so it lies inside $N$ minus $e$, and has at most $p - 1$ elements. The size of a conjugacy class of a finite group divides the order of the group ([[x.grp.cosets.conjugation.15]]). A divisor of $|G|$ other than $1$ has a prime factor, which divides $|G|$ and so is at least $p$; such a divisor is at least $p$. Since $p - 1 < p$, the class of $x$ has exactly one element, and by [[grp.cosets.class-of-central-element]] $x$ commutes with every element of $G$. $\blacksquare$

The hypothesis on $p$ is needed: in $S_3$ the normal subgroup $A_3$ has prime order $3$, but $3$ is not the smallest prime dividing $6$, and $(1\,2\,3)$ does not commute with $(1\,2)$.

**Techniques.** [[tech.use-the-smallest-prime-divisor]].

**Where else.** The case $p = 2$ is Exercise 3(d). The same choice of the smallest prime shows that a subgroup whose index is the smallest prime dividing $|G|$ is normal ([[grp.actions.smallest-prime-index]]).

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.20 form=prove marking=judged level=4 check=attacked -->
**Exercise 20.** Let $G$ be a finite group and $N \trianglelefteq G$ with $|N|$ and $[G:N]$ coprime. Show that $N$ is the only subgroup of $G$ of order $|N|$.

<details>
<summary>Solution</summary>

Let $K \le G$ with $|K| = |N|$.

*$NK$ is a subgroup.* For $n \in N$ and $k \in K$, [[grp.cosets.move-past-normal]] gives $kn = (k n k^{-1}) k \in NK$ and $nk = k (k^{-1} n k) \in KN$. So $KN \subseteq NK$ and $NK \subseteq KN$, that is $NK = KN$, and $NK$ is a subgroup by [[grp.cosets.product-is-subgroup]].

*Its index over $N$.* By the product formula ([[grp.cosets.product-formula]]), $|NK| = |N||K| / |N \cap K|$, so

$$[NK : N] = \frac{|NK|}{|N|} = \frac{|K|}{|N \cap K|} = [K : N \cap K] ,$$

using Lagrange's theorem in $NK$ and in $K$ ([[grp.cosets.lagrange]]). The right side divides $|K| = |N|$. The tower law for $N \le NK \le G$ ([[grp.cosets.index-multiplicative]]) gives $[G:N] = [G:NK]\,[NK:N]$, so $[NK : N]$ also divides $[G:N]$. A common divisor of two coprime numbers is $1$, so $[NK : N] = 1$, that is $NK = N$, and $K \subseteq NK = N$. Since $|K| = |N|$ and $N$ is finite, $K = N$. $\blacksquare$

So such an $N$ is a subgroup without rivals in the sense of [[grp.cosets.unique-subgroup-of-its-order-normal]], and it is even carried to itself by every automorphism of $G$. For instance $V_4$, of order $4$ and index $3$ in $A_4$, is the only subgroup of $A_4$ of order $4$.

**Techniques.** [[tech.multiply-by-a-normal-subgroup]], [[tech.squeeze-by-coprime-divisibility]].

**Where else.** A normal Sylow subgroup is the case where $|N|$ is a prime power and the index is prime to it ([[grp.sylow.normal-iff-unique]]). The squeeze between two coprime numbers is also [[grp.cosets.coprime-indices]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.normal-subgroups.21 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 21.** Let $H \le G$. True or false?

(a) If, for all $a, b \in G$, $ab \in H$ implies $ba \in H$, then $H \trianglelefteq G$.
(b) If $H \trianglelefteq G$, then every subgroup of $H$ is normal in $G$.
(c) If $H \trianglelefteq G$ and $K \le G$, then $H \cap K \trianglelefteq K$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) The hypothesis, applied once with the pair $(a, b)$ and once with $(b, a)$, gives condition 6 of [[grp.cosets.normal-subgroup]]. Directly: for $g \in G$ and $h \in H$, put $a = h g^{-1}$ and $b = g$; then $ab = h \in H$, so $ba = g h g^{-1} \in H$.

(b) $V_4 \trianglelefteq S_4$ (Exercise 6), and $K = \lbrace e, (1\,2)(3\,4) \rbrace \le V_4$. But $(1\,3)\,(1\,2)(3\,4)\,(1\,3)^{-1} = (3\,2)(1\,4) \notin K$, so $K$ is not normal in $S_4$. (It is normal in $V_4$, which is abelian.)

(c) $H \cap K$ is a subgroup of $K$. For $k \in K$ and $x \in H \cap K$: $k x k^{-1} \in H$ because $H$ is normal in $G$, and $k x k^{-1} \in K$ because $K$ is a subgroup containing $k$ and $x$. So $k x k^{-1} \in H \cap K$, which is condition 2 inside the group $K$.

**Techniques.** [[tech.search-the-small-groups-first]] for (b).

**Where else.** Part (b) is the first sign that normality is not transitive, studied in [[grp.cosets.normality-is-relative]] and [[grp.zoo.d4-normality-not-transitive]]. Part (c) is used in [[grp.cosets.subgroup-times-normal]].

</details>

## Techniques in this lesson

**[[tech.check-on-generators]]: test a property on generators, after showing that the elements with the property form a subgroup.** Used in Proof A and Proof B of [[grp.cosets.normality-on-generators]], in [[grp.cosets.eg-normal-subgroups]] for the rotations of $D_n$, and in Exercises 6, 13 and 15. The lesson's point about it is where the inverses of the generators of $G$ are needed: the one-sided set is closed under products only. Where else: commuting with an element and agreeing under two homomorphisms are tested in the same way ([[grp.cosets.centraliser]], [[grp.homs.determined-on-generators]]).

**[[tech.show-normal-by-uniqueness]]: a subgroup that is the only one of its kind is normal.** Used in [[grp.cosets.unique-subgroup-of-its-order-normal]] and in Exercise 12; Exercise 20 proves the uniqueness that this move needs. Where else: [[grp.sylow.normal-iff-unique]]; [[grp.cosets.subgroup-of-normal-cyclic]].

**[[tech.build-normal-subgroups-from-classes]]: list class sizes and look for sums that divide the order.** Used in [[grp.cosets.eg-normal-subgroups-of-s4]] and in Exercises 1, 2, 6, 7, 8 and 18. Where else: [[grp.permutations.a5-simple]]; [[grp.zoo.a4-normal-subgroups]].

**[[tech.transport-structure-along-an-isomorphism]]: conjugation preserves every property defined from the operation.** Used in [[grp.cosets.unique-subgroup-of-its-order-normal.proof-conjugate-has-the-same-order]] (order, index and isomorphism type of $g H g^{-1}$) and in Exercise 10 (orders and squares). Where else: [[grp.cosets.conjugate-subgroup]]; [[grp.cosets.class-of-central-element]].

**[[tech.turn-coset-equality-into-membership]]: decide $Hk = Hg$ by asking whether $g \in Hk$.** Used in the step $4 \Rightarrow 3$ of [[grp.cosets.normal-subgroup.proof-cycle-of-implications]], and in Exercises 5 and 11. Where else: [[grp.cosets.coset-equality]]; [[grp.cosets.coset-multiplication-well-defined]].

**[[tech.compare-sizes-to-force-equality]]: an inclusion between finite sets of equal size is an equality.** Used in part 2 of Proof A of the test on generators (the case of finite $N$), in the remark on $2 \Rightarrow 1$, and in Exercise 14(b). Where else: [[grp.cosets.false-conjugate-into-is-equal]]; [[grp.cosets.factorisation-criterion]].

**[[tech.test-against-infinite-groups]]: check whether a statement proved by counting survives in an infinite group.** Used in [[grp.cosets.false-one-sided-containment]], [[grp.cosets.false-generator-test-without-inverses]] and Exercises 14 and 15. Where else: [[grp.cosets.eg-affine-group-of-q]]; [[grp.cosets.false-infinite-intersection-finite-index]].

**[[tech.search-the-small-groups-first]]: try $S_3$, $D_4$, $Q_8$, $A_4$, $S_4$ in turn.** Used in Exercises 3 and 21 and in the smallest-witness claims of the false statements. Where else: [[grp.zoo.smallest-hamiltonian-group]]; [[grp.cosets.false-converse-of-lagrange]].

**[[tech.show-normal-as-a-kernel]]: exhibit a homomorphism with the subgroup as kernel.** Used in Exercise 9(d) and Exercise 17. Where else: [[grp.homs.kernel-normal]]; [[grp.actions.kernel-of-action]].

**[[tech.act-on-cosets]]: let $G$ act on the left cosets of a subgroup.** Used in Exercise 17(b) and (c). Where else: [[grp.actions.n-factorial]]; [[grp.cosets.core]].

**[[tech.use-the-smallest-prime-divisor]]: no prime factor of $|G|$ is smaller than $p$, so no divisor of $|G|$ other than $1$ is smaller than $p$.** Used in Exercise 19, to force a class of size less than $p$ to have size $1$. Where else: [[grp.actions.smallest-prime-index]].

**[[tech.multiply-by-a-normal-subgroup]]: form $HN$ with $N$ normal, which is a subgroup of order $|H||N|/|H \cap N|$.** Used in Exercise 20, where $NK$ is built from a rival $K$. Where else: [[grp.cosets.subgroup-times-normal]].

**[[tech.squeeze-by-coprime-divisibility]]: a number dividing two coprime numbers is $1$.** Used in Exercise 20, where $[NK : N]$ divides both $|N|$ and $[G:N]$. Where else: [[grp.cosets.coprime-indices]].

**[[tech.tabulate-and-guess]]: compute small cases, tabulate, and guess.** Used in Exercise 18, on the normal subgroups of $D_n$ for $n = 3, 4, 5, 6$. Where else: [[x.grp.cosets.conjugation.02]], on the number of classes of $D_n$.

Exercises 4 and 16 use no registered technique; each says so in its solution, with what it uses instead.

## Connections

- **What the lesson uses.** Conjugation of elements and of subgroups ([[grp.cosets.conjugate]], [[grp.cosets.conjugation-preserves-structure]], [[grp.cosets.conjugate-subgroup]]), set products and cosets ([[grp.cosets.set-product-laws]], [[grp.cosets.coset]]), and, for the test on generators, that conjugation carries $\langle S \rangle$ to $\langle g S g^{-1} \rangle$ ([[grp.cosets.conjugation-respects-meets-and-joins]]).
- **What uses it.** Everything that follows in the cluster: the calculus of normal subgroups ([[grp.cosets.normal-intersection-and-product]], [[grp.cosets.subgroup-times-normal]]), subgroups of index $2$ ([[grp.cosets.index-two-normal]]), the quotient group, whose multiplication is condition 7 and whose well-definedness is [[grp.cosets.move-past-normal]] ([[grp.cosets.coset-multiplication-well-defined]], [[grp.cosets.quotient-group]]), the centre ([[grp.cosets.centre]]), and the normaliser and core, which measure how far a subgroup is from being normal ([[grp.cosets.normaliser]], [[grp.cosets.core]]). Outside the cluster: kernels ([[grp.homs.kernel-normal]]), simplicity ([[grp.permutations.a5-simple]]) and the Sylow theorems ([[grp.sylow.normal-iff-unique]]).
- **What it generalises.** The theorem on a subgroup without rivals contains the statement that a unique Sylow subgroup is normal. Proof A of the test on generators is one instance of a general pattern, recorded as the technique of checking on generators.
- **What it is easily confused with.** Normal does not mean that elements commute ([[grp.cosets.false-normal-means-elementwise-commuting]]); all subgroups normal does not mean abelian ([[grp.cosets.false-all-subgroups-normal-implies-abelian]]); inclusion for one conjugate is not normalising ([[grp.cosets.false-one-sided-containment]]); the test on generators needs inverses in infinite groups ([[grp.cosets.false-generator-test-without-inverses]]); a union of classes of a possible size need not be a subgroup ([[grp.cosets.false-union-of-classes-is-normal-subgroup]]). The false statement on one-sided containment repeats, with the same witness, the one of lesson 7 ([[grp.cosets.false-conjugate-into-is-equal]]); here its role is to show that condition 2 must quantify over all of $G$.
- No connection was looked for outside group theory.

## Check record

**Attack, round 1 (5 December 2026).** A second agent, given only the text, read the whole lesson, re-derived the proofs and solutions and tried to break them; it also recomputed every concrete claim (the pair in $D_4$ and its coset table, the products in $S_3$, Exercises 6, 10(c) and 21(b), the class sums for $S_4$, $A_4$ and $A_5$, the matrices of Exercise 9, the affine conjugations, the count of normal subgroups of $D_n$ for $3 \le n \le 10$, and every witness and minimality claim) and found no error. It examined every unit, so every unit is now marked `attacked`. It raised ten objections (1 gap, 3 unclear, 6 nit). The writer re-derived each one; all ten were accepted and fixed, none is open, and no unit is disputed.

1. [[grp.cosets.normality-on-generators.proof-conjugators-form-a-subgroup]], unclear. Part 2 spoke of "the first two cases" and "the third", counting the proof's bullets (finite $N$, finite index, finite order), while the statement lists the cases in another order (finite order, finite $N$, finite index). *Fixed:* the bullets now follow the order of the statement, and the sentence names the cases: when $N$ is finite or of finite index, by showing $t N t^{-1} = N$; when every element of $T$ has finite order, by a variant.
2. Same unit, nit. The finite-index bullet divided by $[G:N]$ in $[G:N] = [G:N]\,[N : t N t^{-1}]$ without saying that $[N : t N t^{-1}]$ is finite. *Fixed:* added that $[G : t N t^{-1}]$ is finite, so part 1 of [[grp.cosets.index-multiplicative]] (the index of a tower is finite exactly when both factors are) makes $[N : t N t^{-1}]$ finite.
3. [[grp.cosets.false-union-of-classes-is-normal-subgroup]], gap. The class of $s$ in $D_6$ was justified by conjugation by rotations and by $s$ only, not by the other reflections $r^j s$. *Fixed:* the witness now says that every element is $r^j$ or $r^j s$ and computes $(r^j s) s (r^j s)^{-1} = r^j s r^{-j} = r^{2j} s$. The script asserts both conjugations for $0 \le j \le 5$.
4. [[grp.cosets.false-generator-test-without-inverses]], nit. The second witness relied on the relabelling rule of [[grp.cosets.pair-square-reflection-and-relabelled-cycle]], not in `assumes` and met only for finite symmetric groups, applied to permutations of $\mathbb{Z}$. *Fixed:* the citation is removed and the conjugate is checked point by point: $\sigma (i\ \ i{+}1) \sigma^{-1}$ sends $i + 1$ to $i + 2$, $i + 2$ to $i + 1$, and fixes every other point. The script now checks this pointwise on a window for $0 \le i \le 5$, without the relabelling rule.
5. [[grp.cosets.pair-rotations-and-a-reflection-in-d4]], nit. Case 1 showed $s R s^{-1} = R$ and $r R r^{-1} = R$ and took the other conjugators for granted; and "a product of two reflections is a rotation" showed only $(sR)(sR) \subseteq R$. *Fixed:* added that every element of $D_4$ is a product of copies of $r$ and $s$, and conjugating by a product is conjugating by its factors in turn; and that $(sR)(sR)$ contains $s \cdot s r^i = r^i$ for each $i$. The script asserts both.
6. [[grp.cosets.normality-on-generators.proof-induct-on-word-length]], nit. Step 2 had "$e N e = N$". *Fixed:* "$e N e^{-1} = N$".
7. [[x.grp.cosets.normal-subgroups.15]], unclear. The repair "replace step (3) by: $t^{-1} = t^{k-1}$ lies in $M'$" did not make step (4)'s "so $M'$ is a subgroup" follow, since only inverses of elements of $T$ were shown to lie in $M'$. *Fixed:* the solution now replaces steps (3) and (4): $M'$ contains $T$ and every $t^{-1}$ (as $t^{k-1}$, or $e$ when $k = 1$), is closed under products, and every element of $\langle T \rangle$ is a product of these, so $M' = G$.
8. [[x.grp.cosets.normal-subgroups.08]], unclear. Where else said the count "fails for $S_4$ and $A_4$ only because there the sums happen to hit divisors", but those sums are the orders of real normal subgroups. *Fixed:* it now says the count does not prove simplicity there, and rightly: for $S_4$ the sums other than $1$ and $24$ that divide $24$ are $4$ and $12$, the orders of $V_4$ and $A_4$; for $A_4$ (class sizes $1, 3, 4, 4$, sums $1, 4, 5, 8, 9, 12$) the only one is $4$, the order of $V_4$. The suggested wording, which named $A_4$ as a normal subgroup for both groups, was adjusted for $A_4$. The script asserts both lists.
9. [[x.grp.cosets.normal-subgroups.10]], nit. Where else ended by saying that the subgroup generated by the squares is normal, which part (b) already proves. *Fixed:* the clause is gone; the sentence now gives the reason for the commutator subgroup (a conjugate of a commutator is a commutator) and points to (b) for the squares.
10. [[grp.cosets.abelian-all-normal]], [[x.grp.cosets.normal-subgroups.03]] (d) and [[grp.cosets.false-one-sided-containment]], nit. Three ids were cited but not in `assumes`. *Fixed:* [[grp.cosets.centre]] belongs to a later lesson of this cluster and nothing here depends on it, so both citations of it are now pointers ("see …, later in this cluster"); the witness of the false statement is restated in full, so [[grp.cosets.false-conjugate-into-is-equal]] is now cited as "the same witness as in …"; and [[grp.permutations.classes-of-a5]], whose class sizes Exercise 8 uses, is added to `assumes` with a reason. All three ids resolve in the blueprint or in a written lesson.

*Changed in substance:* [[grp.cosets.normality-on-generators.proof-conjugators-form-a-subgroup]] (part 2: order of the cases and the finiteness of $[N : t N t^{-1}]$), [[grp.cosets.false-union-of-classes-is-normal-subgroup]], [[grp.cosets.false-generator-test-without-inverses]] (the second witness), [[grp.cosets.pair-rotations-and-a-reflection-in-d4]] (Case 1), [[x.grp.cosets.normal-subgroups.15]] (the repair for finite order), [[x.grp.cosets.normal-subgroups.08]] (Where else). *Changed in wording only:* [[grp.cosets.normality-on-generators.proof-induct-on-word-length]], [[x.grp.cosets.normal-subgroups.10]] (Where else), [[grp.cosets.abelian-all-normal]], [[x.grp.cosets.normal-subgroups.03]], [[grp.cosets.false-one-sided-containment]], and the front matter (`assumes`). No unit was added and no id changed.

**Attack, round 2 (5 December 2026).** A second agent read the eleven units changed in round 1 and the front matter's `assumes`, re-derived Proof A and Proof B, and recomputed every concrete claim in those units with its own scripts (the pair and its coset table, the class of $s$ in $D_6$, the affine conjugations in exact arithmetic, the shift on $\mathbb{Z}$ point by point, Exercises 3, 8 and 10(c)). It found no error of mathematics, confirmed that round-1 fixes 1–3 and 6–10 resolve their objections and that fixes 4 and 5 do so in part, and raised eleven objections (4 unclear, 7 nit). The writer re-derived each one; all eleven were accepted and fixed, none is open, and no unit is disputed. Check attributes are unchanged: every unit was already `attacked`, and the units marked `script` still have every concrete claim asserted.

11. [[x.grp.cosets.normal-subgroups.03]], unclear. "Where else" said the smallest witnesses come from the list of small groups, but the witness for (c) was $D_4$, of order $8$, while $A_3 \trianglelefteq S_3$ already serves. *Fixed:* (c) now uses $A_3 \trianglelefteq S_3$, with the computation of (a), and says $S_3$ is the smallest possible since groups of order less than $6$ are abelian; the rotations of $D_n$ are kept as a second witness.
12. Same unit, nit. The cycle forms of $rs$ and $sr$ in (c) depended on the labelling of the pair, which the exercise did not mention. *Fixed:* the $D_n$ witness is now argued abstractly: $sr = r^{-1} s \ne rs$ because $r^2 \ne e$. The script asserts this for $3 \le n \le 8$, and that $A_3$ is abelian and normal in $S_3$.
13. [[grp.cosets.normality-on-generators]], unclear. "Without one of the three hypotheses of part 2, the condition on $t^{-1} s t$ cannot be dropped" read as saying the condition is needed whenever any one hypothesis is missing, which is false, and the condition can sometimes be dropped when none holds (Exercise 13(b)). *Fixed:* "When none of the three hypotheses of part 2 holds, the condition on $t^{-1} s t$ cannot in general be dropped."
14. [[grp.cosets.false-generator-test-without-inverses]], unclear. "Only the three hypotheses of part 2 matter" suggested that they are the only way to drop the conditions on $t^{-1} s t$; the finite-order case of Proof A uses only that each $t^{-1}$ is a product of elements of $T$, which also covers $T = T^{-1}$. *Fixed:* the first hypothesis of part 2 is restated in the weaker form "each $t^{-1}$ with $t \in T$ is a product of elements of $T$; for instance, every element of $T$ has finite order (in particular, $G$ is finite), or $T$ is closed under inverses", and the first bullet of part 2 of Proof A is rewritten to prove it (the argument is unchanged: $M'$ contains $T$ and is closed under products, so it contains every $t^{-1}$; for $t$ of order $k$, $t^{-1} = t^{k-1}$ when $k \ge 2$ and $t^{-1} = t$ when $k = 1$). The false statement now ends "What lets the conditions on $t^{-1} s t$ be dropped is a hypothesis on $T$, on $N$ or on the index, such as those of part 2", and both its witnesses now show that none of the three hypotheses holds (in particular that $a^{-1}$, respectively $\sigma^{-1}$, is not a product of elements of $T$). The other units citing part 2 were re-read: [[grp.cosets.eg-normal-subgroups]] and Exercises 6 and 13(a) cite it for a finite group and read correctly unchanged; Exercise 13(b), which said none of the hypotheses holds, now says that the finiteness hypotheses and the finite-order instance fail but $T = T^{-1}$ is the other instance; Exercise 15's list of cases and its repair follow the new form.
15. [[grp.cosets.false-generator-test-without-inverses]], nit. The decisive conjugate $\sigma^{-1} (0\ \ 1) \sigma = (-1\ \ 0)$ was only asserted. *Fixed:* it is now computed point by point: $-1 \mapsto 0$, $0 \mapsto -1$, and every other $n$ fixed since $\sigma(n)$ is neither $0$ nor $1$. The script already checked this on a window.
16. [[x.grp.cosets.normal-subgroups.15]], unclear. The solution called steps (1), (2), (4) and (5) "correct as stated", but the conclusion of (4), that $M'$ is a subgroup, is false in the witness; only its inference is valid, so a student naming (4) for its false conclusion had a case under rule marking. *Fixed:* the prompt now says "Exactly one step contains an invalid inference", and the solution says that (1) and (2) are true, (4) and (5) follow correctly from what precedes them though the conclusion of (4) is false in the witness ($a \in M'$, $a^{-1} \notin M'$), and the only invalid inference is in (3).
17. [[x.grp.cosets.normal-subgroups.10]], nit. In (c), "every such product arises" was supported by two of the three products of two disjoint transpositions. *Fixed:* all three are given, adding $(1\,4)(2\,3) = (1\,2\,4\,3)^2$; the script asserts it.
18. [[grp.cosets.pair-rotations-and-a-reflection-in-d4]], nit. Case 1 omitted the product $(sR)R$ and gave no reason for $R(sR) = sR$. *Fixed:* "$R(sR) = (Rs)R = (sR)R = s(RR) = sR$, using $Rs = sR$", which gives both; and $sR = \lbrace s, sr, sr^2, sr^3 \rbrace$ is shown equal to $\lbrace s, rs, r^2 s, r^3 s \rbrace$ by $s r^i = r^{-i} s$. The script asserts both.
19. [[grp.cosets.normality-on-generators.proof-induct-on-word-length]], nit. Step 1 did not allow the empty word ($n = e$, or $S$ empty), and Step 2 used part 7 of [[grp.cosets.conjugation-preserves-structure]] without citing it. *Fixed:* Step 1 now has $m \ge 0$ with the empty product $e$ (and notes $e \in N$); Step 2 cites part 7 for $g N g^{-1} = u_1 (g' N g'^{-1}) u_1^{-1}$.
20. Same unit, paragraph "Comparing the two proofs", nit. "Part 2 is exactly a list of reasons why it is closed under inverses after all" overstated: the list is not exhaustive, and for finite $N$ or finite index Proof A shows $T \subseteq M$ rather than that $M'$ is closed under inverses. *Fixed:* "part 2 lists hypotheses under which the missing inverses are recovered after all".
21. [[grp.cosets.false-generator-test-without-inverses]] and [[x.grp.cosets.normal-subgroups.15]], nit. The letter $t$ was both the bound variable of the test and the specific map $q \mapsto q + 1$, giving "$T = \lbrace a, t \rbrace$" and "$t t t^{-1} = t$". *Fixed:* the translation is now $b$ in both units: $T = \lbrace a, b \rbrace$, $a b a^{-1} = b^2$, $a^{-1} b a : q \mapsto q + \tfrac12$.

On `assumes`, the attacker found no missing id for the units in scope, and could not check from its scope the use of [[grp.cosets.eg-conjugate-subgroups-s3-d4]] for the stabiliser rule in $S_4$. That use is in [[grp.cosets.eg-not-normal]], which round 1 read; the `assumes` reason states it, and the rule itself (conjugation by $\sigma$ carries the stabiliser of $i$ to that of $\sigma(i)$) is the same in any symmetric group. Nothing was changed.

*Changed in substance:* [[grp.cosets.normality-on-generators]] (first hypothesis of part 2 restated in a weaker form; last sentence), [[grp.cosets.normality-on-generators.proof-conjugators-form-a-subgroup]] (part 2, first bullet), [[grp.cosets.false-generator-test-without-inverses]] (renamed $b$; $\sigma^{-1}(0\ \ 1)\sigma$ computed; both witnesses shown to meet none of the hypotheses; last sentence), [[x.grp.cosets.normal-subgroups.03]] (part (c)), [[x.grp.cosets.normal-subgroups.13]] (solution of (b)), [[x.grp.cosets.normal-subgroups.15]] (prompt and solution), [[grp.cosets.pair-rotations-and-a-reflection-in-d4]] (Case 1 products), [[x.grp.cosets.normal-subgroups.10]] (the third square in (c)). *Changed in wording only:* [[grp.cosets.normality-on-generators.proof-induct-on-word-length]] (Step 1, Step 2 and the comparison paragraph). No unit was added and no id changed. This was the last round.

**Script.** `checks/normal_subgroups.py` asserts every concrete claim of the units marked `script`: the products, cosets and conjugates of the pair; the three non-normal subgroups of [[grp.cosets.eg-not-normal]]; the class sizes, the list of sums, the uniqueness of the decompositions $4 = 1 + 3$ and $12 = 1 + 3 + 8$, and the four normal subgroups among the thirty subgroups of $S_4$ in [[grp.cosets.eg-normal-subgroups-of-s4]]; the products in [[grp.cosets.eg-product-of-cosets-in-s3]]; the witnesses of all six false statements, including that the cyclic groups of order at most $5$ and $V_4$ are abelian, the six subgroups of $Q_8$, the affine maps by exact arithmetic, and the shift and transpositions of $\mathbb{Z}$ on a window of points, the conjugates $\sigma (i\ \ i{+}1) \sigma^{-1}$ point by point; since round 1 also every conjugate of $R$ in the pair and the conjugates of $s$ by rotations and by reflections in $D_6$; since round 2 also $s r^i = r^{-i} s$ and $(sR)R = sR$ in the pair, $A_3$ abelian and normal in $S_3$ and $sr = r^{-1} s \ne rs$ in $D_n$ for $3 \le n \le 8$ (Exercise 3(c)), and $(1\,2\,4\,3)^2 = (1\,4)(2\,3)$ (Exercise 10(c)); and, as instances only, that the products of $a$ and $b$ of length at most $8$ have the form $q \mapsto 2^m q + \beta$ with $m \ge 0$, and that the words of length at most $4$ in $\sigma$ and the first transpositions keep the non-negative integers non-negative on a window; and the answers to Exercises 1, 2, 3, 6, 7, 8 (with the sums that divide the order for $S_4$ and $A_4$), 10, 15, 16 and 21. It also checks, as instances only, which do not earn the mark `script`: that the seven conditions of [[grp.cosets.normal-subgroup]] agree on every subgroup of $S_3$, $D_4$, $S_4$ and $Q_8$; [[grp.cosets.move-past-normal]] in $S_4$; [[grp.cosets.abelian-all-normal]] and [[grp.cosets.normal-union-of-classes]] in $S_4$, $D_4$ and $Q_8$; the five families of [[grp.cosets.eg-normal-subgroups]] for small cases; the witnesses of Exercise 9 for $n = 2$ and $n = 3$; the counts of Exercise 18 for $3 \le n \le 12$; and Exercise 20 for $V_4$ in $A_4$.

**Independent mathematics review, 10 December 2026.** Re-derived the normality equivalences, both tests on generators, and the argument counting conjugacy classes in a normal subgroup. SageMath independently reproduced the subgroup classifications and generator tests through $S_4$ and checked the affine one-sided containment calculation. The lesson's computation script passed.
