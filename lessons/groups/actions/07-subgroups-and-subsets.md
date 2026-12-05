---
id: lesson.grp.actions.subgroups-and-subsets
title: "Acting on subgroups and on subsets: normalisers and counting conjugates"
cluster: grp.actions
state: draft
assumes:
  - id: grp.actions.action
    reason: The proofs that conjugation of subgroups and translation and conjugation of subsets are actions check the two axioms; Exercise 7 and the false statement on unions of conjugates use the second form of an action, a homomorphism to a symmetric group.
  - id: grp.actions.coset-action
    reason: The false statement on unions of conjugates lets G act on the left cosets of a subgroup of finite index, to show that only an infinite index lets the conjugates cover G.
  - id: grp.actions.orbit
    reason: Part 3 of the proof of the theorem on conjugation of subgroups reads off the orbit of H from the definition of an orbit.
  - id: grp.actions.stabiliser
    reason: Proof A of the theorem on translation uses that the stabiliser of a point is a subgroup, to see that the stabiliser of a subset under left translation is one.
  - id: grp.actions.quotient-acts-faithfully
    reason: Exercise 7(b) uses that the kernel of an action on a set of n points has index dividing n factorial.
  - id: grp.actions.orbit-stabiliser
    reason: Proof A of the theorem on the number of conjugates is statement 1 of the orbit–stabiliser theorem for the action on subgroups; Proof B of the theorem on translation uses statement 2; most exercises turn a count of conjugates into the order of a normaliser with it.
  - id: grp.actions.orbits-partition
    reason: Proof B of the theorem on translation uses that the orbits of an action partition the set acted on; Exercise 10 uses it for the action on subsets of a fixed size.
  - id: grp.actions.stabilisers-conjugate
    reason: Part 4 of the theorem on conjugation of subgroups, N_G(aHa^{-1}) = a N_G(H) a^{-1}, is this proposition for the action on subgroups.
  - id: grp.foundations.subgroup
    reason: The proof that a conjugate of a subgroup is a subgroup checks the subgroup test.
  - id: grp.cosets.coset
    reason: Proof B of the theorem on the number of conjugates uses the criterion that aN = bN exactly when b^{-1}a lies in N; Proof A of the theorem on translation uses that distinct right cosets are disjoint and have equal size.
  - id: grp.cosets.index
    reason: The number of conjugates is stated as an index.
  - id: grp.cosets.lagrange
    reason: Turns the index of a normaliser into a quotient of orders for finite groups; Exercise 10 uses that the order of a stabiliser divides the order of the group, and Exercise 7(b) that the order of a subgroup of S_n divides n factorial.
  - id: grp.cosets.index-multiplicative
    reason: The theorem on the number of conjugates writes [G:H] = [G:N_G(H)][N_G(H):H]; Exercise 14(c) uses the same formula.
  - id: grp.cosets.normaliser
    reason: The stabiliser of a subgroup under conjugation is its normaliser, and the lesson is about that subgroup throughout.
  - id: grp.cosets.normal-subgroup
    reason: Part 5 of the theorem on conjugation of subgroups uses the description of a normal subgroup as one equal to each of its conjugates.
  - id: grp.cosets.centraliser
    reason: The example on dihedral groups uses that the normaliser of a subgroup of order 2 is the centraliser of its non-identity element; Exercises 12 and 16 compute centralisers of subgroups and of elements.
  - id: grp.cosets.index-two-normal
    reason: Exercises 6, 7, 11 and 13 use that a subgroup of index 2 is normal.
  - id: grp.homs.n-over-c
    reason: Exercise 12 uses that N_G(H)/C_G(H) embeds in Aut(H).
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: Exercises 1, 4, 12, 15 and 16 and the false statement on isomorphic subgroups find conjugates in symmetric groups by cycle type.
  - id: grp.zoo.s3
    reason: The first case of the pair, and several witnesses.
  - id: grp.zoo.a4
    reason: The second case of the pair takes the ten subgroups of A_4 as known.
  - id: grp.zoo.dn
    reason: The example on reflections and the witnesses in D_4 use the relations of a dihedral group.
  - id: grp.zoo.d4
    reason: Exercise 13 compares its list of the normal subgroups of the dihedral group of order 8 with the data sheet; the solution also derives the list.
  - id: grp.zoo.q8
    reason: Exercise 11 uses the quaternion group.
techniques: [tech.act-by-conjugation-on-subgroups, tech.act-on-subsets-of-fixed-size, tech.interpret-the-fixed-points, tech.restrict-the-action-to-a-subgroup, tech.measure-the-failure-with-a-subgroup, tech.compute-order-by-orbit-and-stabiliser, tech.test-against-infinite-groups, tech.act-on-itself-by-translation, tech.conjugate-by-relabelling, tech.act-on-normal-subgroup-by-automorphisms, tech.combine-all-conjugates, tech.compare-sizes-to-force-equality, tech.search-the-small-groups-first, tech.realise-inside-a-concrete-group]
connections:
  - from: grp.actions.number-of-conjugates
    rel: uses
    to: grp.actions.orbit-stabiliser
    reason: The conjugates of H form one orbit of the action of G on its subgroups, the stabiliser of H is N_G(H), and statement 1 of the orbit–stabiliser theorem gives the number of conjugates as [G:N_G(H)].
  - from: grp.actions.conjugation-on-subgroups
    rel: uses
    to: grp.actions.stabilisers-conjugate
    reason: N_G(aHa^{-1}) = a N_G(H) a^{-1} is the statement G_{a.x} = a G_x a^{-1} for the point x = H of the action on subgroups.
  - from: grp.actions.number-of-conjugates
    rel: same-idea-as
    to: grp.actions.class-equation
    reason: Both are the orbit–stabiliser theorem for a conjugation action. On elements the stabiliser of a is the centraliser and the class of a has [G:C_G(a)] elements, which the class equation adds up; on subgroups the stabiliser of H is the normaliser and H has [G:N_G(H)] conjugates.
  - from: grp.sylow.counting
    rel: uses
    to: grp.actions.number-of-conjugates
    reason: Once the Sylow p-subgroups are known to be conjugate, their number is [G:N_G(P)], which divides [G:P] by this theorem since P lies in N_G(P).
  - from: grp.sylow.existence
    rel: uses
    to: grp.actions.stabiliser-of-subset-under-translation
    reason: Wielandt's proof lets G act by left translation on its subsets of size p^k and needs that the stabiliser of such a subset has order dividing p^k, which is this theorem.
  - from: grp.actions.fixed-point-congruence
    rel: uses
    to: grp.actions.cosets-fixed-by-a-subgroup
    reason: When a subgroup H of p-power order acts on its own left cosets, the congruence counts the fixed cosets, and by part 2 of the proposition these are the cosets of H in N_G(H); that gives [N_G(H):H] congruent to [G:H] modulo p.
  - from: grp.actions.union-of-conjugates
    rel: uses
    to: grp.actions.number-of-conjugates
    reason: The bound on the union counts at most [G:H] conjugates, which is statement 2 of the theorem on the number of conjugates.
  - from: grp.homs.n-over-c
    rel: uses
    to: grp.actions.conjugation-on-subgroups
    reason: The homomorphism from N_G(H) to Aut(H) is conjugation restricted to H, and it is defined on exactly N_G(H) because N_G(H) is the stabiliser of H in the action on subgroups.
checks:
  scripts: [checks/subgroups_and_subsets.py]
  attack: {date: 2026-12-05, objections: 23, open: 0, note: "two rounds: round 1 read the whole lesson (2 errors, 2 gaps, 3 unclear, 12 nits); round 2 examined the 13 changed units, the Techniques entry and the Check record (4 nits); no statement, proof, witness or stated answer was found wrong in either round; all 23 accepted, 22 fixed in the text and 1 (objection 17, the script marks on Exercises 10 and 14) answered with added assertions; round 2 could not open the script; the round-2 changes to 3 units (the pair, grp.actions.false-isomorphic-subgroups-are-conjugate, grp.actions.false-no-group-is-a-union-of-conjugates), to the assumes list and to the Check record are not re-examined"}
---

# Acting on subgroups and on subsets: normalisers and counting conjugates

Throughout, $G$ is a group with identity $e$. For $a \in G$ and a subset $S$ of $G$ write $aS = \lbrace as : s \in S \rbrace$, $Sa = \lbrace sa : s \in S \rbrace$ and $aSa^{-1} = \lbrace asa^{-1} : s \in S \rbrace$. The *normaliser* of a subgroup $H$ is $N_G(H) = \lbrace a \in G : aHa^{-1} = H \rbrace$ ([[grp.cosets.normaliser]]). In $D_n$, the dihedral group of order $2n$, $r$ is a rotation of order $n$ and $s$ a reflection, so that $s r s^{-1} = r^{-1}$ ([[grp.zoo.dn]]). Permutations compose right to left.

## Two cases first

<!-- unit: kind=pair id=grp.actions.pair-s3-and-a4-on-subgroups check=attacked,script -->
**Two groups moving their own subgroups around.**

*Case 1: $S_3$ and its six subgroups.* The group $S_3$ has six subgroups: the trivial subgroup, the three subgroups of order $2$,

$$\langle (1\,2) \rangle, \quad \langle (1\,3) \rangle, \quad \langle (2\,3) \rangle,$$

the subgroup $A_3 = \langle (1\,2\,3) \rangle$ of order $3$, and $S_3$ itself. Conjugate each of them by each element of $S_3$. Conjugating a transposition gives a transposition: $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3)$ and $(2\,3)(1\,2)(2\,3)^{-1} = (1\,3)$. So $\langle (1\,2) \rangle$ is carried to each of the three subgroups of order $2$. The trivial subgroup, $A_3$ and $S_3$ are each carried to themselves by every element: conjugating a $3$-cycle gives a $3$-cycle, so $A_3$ goes to $A_3$. The elements that carry $\langle (1\,2) \rangle$ to itself are $e$ and $(1\,2)$, and no others, since each of the other four sends $(1\,2)$ to a transposition other than $(1\,2)$: $(1\,3)$ and $(1\,2\,3)$ send it to $(2\,3)$, and $(2\,3)$ and $(1\,3\,2)$ send it to $(1\,3)$.

| Subgroups | Where conjugation sends them | Elements carrying the first to itself |
|---|---|---|
| the trivial subgroup | itself | all $6$ |
| the three of order $2$ | each to each of the three | $2$, those of the subgroup itself |
| $A_3$ | itself | all $6$ |
| $S_3$ | itself | all $6$ |

*Case 2: $A_4$ and its ten subgroups.* Take as known that $A_4$ has exactly ten subgroups ([[grp.zoo.a4]]): the trivial subgroup; three of order $2$, generated by $(1\,2)(3\,4)$, by $(1\,3)(2\,4)$ and by $(1\,4)(2\,3)$; four of order $3$, each generated by a $3$-cycle and determined by the one point it fixes; the subgroup $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ of order $4$; and $A_4$.

Conjugating by $t = (1\,2\,3)$ relabels $1, 2, 3$ as $2, 3, 1$, so $t (1\,2)(3\,4) t^{-1} = (2\,3)(1\,4)$, and doing it again gives $(3\,1)(2\,4)$. So $t$ carries the three subgroups of order $2$ round in a cycle. Conjugating the subgroup $\langle (1\,2\,3) \rangle$, which fixes $4$, by an element $x$ gives a subgroup of order $3$ fixing $x(4)$; the three elements of $V$ other than $e$ send $4$ to $3$, $2$ and $1$, so $\langle (1\,2\,3) \rangle$ is carried to each of the four subgroups of order $3$. The trivial subgroup, $V$ and $A_4$ are carried to themselves: $V$ is the identity together with all the elements of $A_4$ of cycle type $(2,2)$, and conjugation preserves cycle type.

| Subgroups | Number in the orbit | Elements carrying the first to itself |
|---|---|---|
| the trivial subgroup | $1$ | all $12$ |
| the three of order $2$ | $3$ | the $4$ elements of $V$ |
| the four of order $3$ | $4$ | the $3$ elements of the subgroup itself |
| $V$ | $1$ | all $12$ |
| $A_4$ | $1$ | all $12$ |

So $10 = 1 + 3 + 4 + 1 + 1$. Two rows of the last column need a reason. For $\langle (1\,2\,3) \rangle$: an element $x$ carries it to the subgroup of order $3$ fixing $x(4)$, so it carries it to itself exactly when $x(4) = 4$, and the elements of $A_4$ fixing $4$ are $e$, $(1\,2\,3)$ and $(1\,3\,2)$, the three elements of the subgroup. For $\langle u \rangle$ with $u = (1\,2)(3\,4)$: each element of $V$ commutes with $u$, because $V$ is abelian, so the four elements of $V$ carry $\langle u \rangle$ to itself. No other element does. The left cosets $V$, $tV$ and $t^2 V$ are distinct, because $t$, $t^2$ and $t^{-1}t^2 = t$ are not in $V$; so they are three disjoint sets of four elements and make up all of $A_4$. For $v \in V$, the element $tv$ carries $u$ to $t(vuv^{-1})t^{-1} = tut^{-1} = (1\,4)(2\,3)$, and $t^2 v$ carries it to $t^2 u t^{-2} = (1\,3)(2\,4)$; so the elements outside $V$ move $\langle u \rangle$.

**Prompt.** In each case the group conjugates its own subgroups. Which subgroups stay where they are? For a subgroup $H$ that moves, compare three numbers: the number of subgroups $H$ is carried to, the number of elements carrying $H$ to itself, and the number of left cosets of $H$. What relations hold?

<details>
<summary>What the two cases share</summary>

Conjugation permutes the subgroups and keeps their orders, so the subgroups of each order are shuffled among themselves. The subgroups that stay where they are, under every element, are exactly the normal ones: the trivial subgroup, $A_3$ and $S_3$ in Case 1, and the trivial subgroup, $V$ and $A_4$ in Case 2.

For each subgroup $H$, (number of subgroups $H$ is carried to) $\times$ (number of elements carrying $H$ to itself) $= |G|$: $3 \times 2 = 6$ in Case 1, and $3 \times 4 = 12$ and $4 \times 3 = 12$ in Case 2. That is the orbit–stabiliser theorem, for the action of $G$ on its subgroups; the elements carrying $H$ to itself form the normaliser $N_G(H)$, which always contains $H$.

The number of conjugates is not always the number of cosets. A subgroup of order $2$ in $S_3$ has $3$ conjugates and $3$ left cosets, but a subgroup of order $2$ in $A_4$ has $3$ conjugates and $6$ left cosets. In every case the number of conjugates divides the number of cosets, because the normaliser lies between $H$ and $G$.

</details>

## Statements

<!-- unit: kind=theorem id=grp.actions.conjugation-on-subgroups check=attacked -->
**Theorem (conjugation of subgroups).** Let $\mathrm{Sub}(G)$ be the set of all subgroups of $G$.

1. For $a \in G$ and $H \in \mathrm{Sub}(G)$ the set $aHa^{-1}$ is a subgroup of $G$, and $h \mapsto aha^{-1}$ is an isomorphism from $H$ onto it. In particular $|aHa^{-1}| = |H|$.
2. The rule $a \cdot H = aHa^{-1}$ is an action of $G$ on $\mathrm{Sub}(G)$. It restricts to an action on the set of subgroups of any one order.
3. The orbit of $H$ is the set of its conjugates $aHa^{-1}$, called its *conjugacy class* of subgroups. The stabiliser of $H$ is the normaliser $N_G(H)$, and $H \le N_G(H)$.
4. For every $a \in G$, $N_G(aHa^{-1}) = a\, N_G(H)\, a^{-1}$.
5. $H$ is a fixed point of the action, that is $aHa^{-1} = H$ for all $a$, exactly when $H$ is normal in $G$.

Nothing is assumed about $G$ or $H$: both may be infinite.

<!-- unit: kind=theorem id=grp.actions.number-of-conjugates check=attacked -->
**Theorem (the number of conjugates of a subgroup).** Let $H \le G$. The number of conjugates of $H$ is the index of its normaliser:

$$\bigl|\lbrace aHa^{-1} : a \in G \rbrace\bigr| = [G : N_G(H)] .$$

This holds for every group, as an equality of cardinals. Consequently:

1. If $G$ is finite, the number of conjugates of $H$ is $|G| / |N_G(H)|$, which divides $|G|$.
2. If $[G : H]$ is finite, the number of conjugates of $H$ divides $[G : H]$. It is at most $[G : H]$, with equality exactly when $N_G(H) = H$.
3. $H$ has exactly one conjugate, itself, exactly when $H$ is normal.

The index of the normaliser measures how far $H$ is from being normal: it is $1$ for a normal subgroup and as large as $[G:H]$ for a subgroup that is its own normaliser.

<!-- unit: kind=theorem id=grp.actions.union-of-conjugates check=attacked -->
**Theorem (the conjugates of a proper subgroup do not cover a finite group).** Let $G$ be finite and $H$ a subgroup with $H \ne G$. The union of all the conjugates of $H$ has at most $|G| - [G:H] + 1$ elements. In particular it is not all of $G$: some element of $G$ lies in no conjugate of $H$.

The hypothesis that $G$ is finite cannot be dropped ([[grp.actions.false-no-group-is-a-union-of-conjugates]]).

<!-- unit: kind=definition id=grp.actions.action-on-subsets check=attacked -->
**Definition and proposition (actions on subsets).** Let $\mathcal{P}(G)$ be the set of all subsets of $G$, and for a whole number $k$ let $\mathcal{P}_k(G)$ be the set of subsets with exactly $k$ elements.

- *Left translation*: $a \cdot S = aS$.
- *Conjugation*: $a \cdot S = aSa^{-1}$.

Each rule is an action of $G$ on $\mathcal{P}(G)$, and each keeps the number of elements of a subset, so each restricts to an action on $\mathcal{P}_k(G)$ for every $k$.

Conjugation of subsets carries subgroups to subgroups; restricted to $\mathrm{Sub}(G)$ it is the action of [[grp.actions.conjugation-on-subgroups]], and restricted to the one-element subsets $\lbrace x \rbrace$ it is the action of $G$ on itself by conjugation ([[grp.actions.class-equation]]). Left translation does not keep subgroups: $aH$ is a subgroup only when $e \in aH$, that is when $a \in H$. Right translation $S \mapsto Sa$ is a left action only when $G$ is abelian; the rule $a \cdot S = Sa^{-1}$ is a left action in every group.

<!-- unit: kind=theorem id=grp.actions.stabiliser-of-subset-under-translation check=attacked -->
**Theorem (the stabiliser of a finite subset under translation).** Let $S$ be a finite non-empty subset of $G$, and let

$$K = \lbrace g \in G : gS = S \rbrace$$

be its stabiliser under left translation, a subgroup of $G$. Then:

1. $Ks \subseteq S$ for every $s \in S$, so $S$ is a union of right cosets of $K$.
2. $K \subseteq S s^{-1}$ for every $s \in S$. So $K$ is finite and $|K| \le |S|$.
3. $|K|$ divides $|S|$: precisely, $|S| = m\,|K|$, where $m$ is the number of right cosets of $K$ contained in $S$.

The hypothesis that $S$ is finite is used to make $|K|$ and $|S|$ numbers. The word *translation* matters: under conjugation the stabiliser of a finite subset need not have order dividing its size ([[grp.actions.false-conjugation-stabiliser-divides-size]]). The stabiliser can be much smaller than $S$ ([[grp.actions.false-stabiliser-of-a-subset-has-its-size]]); when it has exactly $|S|$ elements, $S$ is a right coset of it (Exercise 9).

<!-- unit: kind=theorem id=grp.actions.cosets-fixed-by-a-subgroup check=attacked -->
**Proposition (the cosets fixed by a subgroup).** Let $H$ and $K$ be subgroups of $G$, and let $K$ act on the set of left cosets of $H$ by left multiplication, $k \cdot aH = kaH$.

1. A coset $aH$ is fixed by every element of $K$ exactly when $a^{-1}Ka \subseteq H$.
2. If $H$ is finite, the cosets $aH$ fixed by every element of $H$ itself are exactly those with $a \in N_G(H)$, that is, the cosets of $H$ that lie in $N_G(H)$. If moreover $[N_G(H) : H]$ is finite, there are $[N_G(H) : H]$ of them.

The hypothesis that $H$ is finite in part 2 is used to pass from $a^{-1}Ha \subseteq H$ to $a^{-1}Ha = H$; without it that step fails ([[grp.actions.false-conjugate-inside-means-normalises]]), although the conclusion still holds when $[G:H]$ is finite (Exercise 14).

## Proofs

<!-- unit: kind=proof id=grp.actions.conjugation-on-subgroups.proof-check-the-action-and-read-off of=grp.actions.conjugation-on-subgroups check=attacked -->
**Proof of the theorem on conjugation of subgroups.**

*Idea.* Conjugation by a fixed element is an automorphism of $G$, so it carries subgroups to subgroups of the same order. Once that is known, the rest is the general theory of an action read off for this one.

*Part 1.* Fix $a \in G$ and let $c_a : G \to G$ be $c_a(x) = axa^{-1}$. It is a homomorphism, because $c_a(x)c_a(y) = axa^{-1}aya^{-1} = axya^{-1} = c_a(xy)$, and it is a bijection, because $c_{a^{-1}}$ undoes it: $a^{-1}(axa^{-1})a = x$ and $a(a^{-1}ya)a^{-1} = y$. Now $aHa^{-1} = c_a(H)$. It contains $e = c_a(e)$; it is closed under products, since $c_a(h)c_a(h') = c_a(hh')$ with $hh' \in H$; and it is closed under inverses, since $c_a(h)^{-1} = c_a(h^{-1})$ with $h^{-1} \in H$. By the subgroup test ([[grp.foundations.subgroup]]) it is a subgroup. The restriction of $c_a$ to $H$ is a homomorphism onto $aHa^{-1}$, and it is injective because $c_a$ is, so it is an isomorphism and $|aHa^{-1}| = |H|$.

*Part 2.* By part 1 the rule sends subgroups to subgroups. The first axiom: $eHe^{-1} = H$. The second: for $a, b \in G$ and $h \in H$, $(ab)h(ab)^{-1} = a(bhb^{-1})a^{-1}$; as $h$ runs over $H$, the left side runs over $(ab)H(ab)^{-1}$ and the right side over $a(bHb^{-1})a^{-1}$, so the two sets are equal. So the rule is an action ([[grp.actions.action]]). By part 1 it keeps the order of a subgroup, so it carries the set of subgroups of a given order to itself, and the action restricts to that set.

*Part 3.* The orbit of $H$ is $\lbrace a \cdot H : a \in G \rbrace = \lbrace aHa^{-1} : a \in G \rbrace$ by the definition of an orbit ([[grp.actions.orbit]]). The stabiliser is $\lbrace a : aHa^{-1} = H \rbrace$, which is $N_G(H)$ by definition. For $h \in H$, the set $hHh^{-1}$ lies in $H$ because $H$ is closed under products and inverses; and every $x \in H$ lies in $hHh^{-1}$, since $x = h(h^{-1}xh)h^{-1}$ with $h^{-1}xh \in H$. So $hHh^{-1} = H$, that is $h \in N_G(H)$, and $H \le N_G(H)$.

*Part 4.* Apply [[grp.actions.stabilisers-conjugate]] to this action, with the point $H$ and the element $a$: the stabiliser of $a \cdot H = aHa^{-1}$ is $a\, G_H\, a^{-1}$, and $G_H = N_G(H)$ by part 3.

*Part 5.* $H$ is a fixed point when its stabiliser is all of $G$, that is when $aHa^{-1} = H$ for every $a \in G$. That is one of the equivalent descriptions of a normal subgroup ([[grp.cosets.normal-subgroup]]). $\blacksquare$

*Uses.* [[grp.foundations.subgroup]], [[grp.actions.action]], [[grp.actions.orbit]], [[grp.actions.stabilisers-conjugate]], [[grp.cosets.normaliser]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.number-of-conjugates.proof-orbit-stabiliser-on-subgroups of=grp.actions.number-of-conjugates check=attacked -->
**Proof A of the theorem on the number of conjugates: orbit–stabiliser for the action on subgroups.**

*Idea.* The conjugates of $H$ are an orbit and the normaliser is the stabiliser; count the orbit by the index of the stabiliser.

By [[grp.actions.conjugation-on-subgroups]], $G$ acts on its subgroups by conjugation, the orbit of $H$ is the set of its conjugates, and the stabiliser of $H$ is $N = N_G(H)$. Statement 1 of [[grp.actions.orbit-stabiliser]] gives that the orbit has $[G : N]$ elements. That is the main formula.

*Statement 1.* If $G$ is finite, Lagrange's theorem ([[grp.cosets.lagrange]]) gives $[G : N] = |G| / |N|$, and $|G| = [G:N] \cdot |N|$ shows that it divides $|G|$.

*Statement 2.* By part 3 of [[grp.actions.conjugation-on-subgroups]], $H \le N \le G$. If $[G : H]$ is finite, the index is multiplicative along this chain ([[grp.cosets.index-multiplicative]]): $[G : H] = [G : N] \cdot [N : H]$, with both factors finite. So $[G : N]$ divides $[G : H]$ and is at most $[G:H]$, with equality exactly when $[N : H] = 1$, that is when $N = H$.

*Statement 3.* $H$ has one conjugate exactly when $[G : N] = 1$, that is $N = G$, which by part 5 of [[grp.actions.conjugation-on-subgroups]] says that $H$ is normal. $\blacksquare$

*Uses.* [[grp.actions.conjugation-on-subgroups]], [[grp.actions.orbit-stabiliser]], [[grp.cosets.lagrange]], [[grp.cosets.index-multiplicative]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.number-of-conjugates.proof-cosets-of-the-normaliser-directly of=grp.actions.number-of-conjugates check=attacked -->
**Proof B of the main formula: a bijection from the cosets of the normaliser, by hand.**

*Idea.* Two elements conjugate $H$ to the same subgroup exactly when one, followed by the inverse of the other, normalises $H$.

Let $N = N_G(H)$ and let $a, b \in G$. Conjugating both sides of $aHa^{-1} = bHb^{-1}$ by $b^{-1}$ gives $(b^{-1}a)H(b^{-1}a)^{-1} = H$, and conjugating that by $b$ gives back the first equation; here the second axiom of the action, part 2 of [[grp.actions.conjugation-on-subgroups]], is used in the form $x(yHy^{-1})x^{-1} = (xy)H(xy)^{-1}$. So

$$aHa^{-1} = bHb^{-1} \iff b^{-1}a \in N \iff aN = bN ,$$

the last step by the criterion for two left cosets to be equal ([[grp.cosets.coset]]). Define $\psi$ on the left cosets of $N$ by $\psi(aN) = aHa^{-1}$. Read from right to left, the chain says that $\psi$ does not depend on the element chosen to name the coset; read from left to right, it says that $\psi$ is injective. Every conjugate of $H$ is $aHa^{-1} = \psi(aN)$ for some $a$, so $\psi$ is surjective. The number of left cosets of $N$ is $[G : N]$ ([[grp.cosets.index]]), which proves the main formula; statements 1 to 3 follow from it as in Proof A. $\blacksquare$

*Uses.* [[grp.actions.conjugation-on-subgroups]], [[grp.cosets.coset]], [[grp.cosets.index]].
*Packaging.* Direct: an explicit bijection.

**Comparing the two proofs.** They are one idea. Proof B is the proof of the orbit–stabiliser theorem by a bijection from cosets ([[grp.actions.orbit-stabiliser.proof-coset-bijection]]), written out for this one action, with the lemma that the elements carrying a point to a given point form a coset of its stabiliser ([[grp.actions.transporter-is-coset]]) done by conjugating equations. Proof A is shorter and shows where the formula comes from. Proof B makes the condition $b^{-1}a \in N_G(H)$ visible, which is the form used when one checks by hand whether two conjugates coincide (Exercise 5 turns on it). The same pair of proofs, with elements in place of subgroups and the centraliser in place of the normaliser, gives the size of a conjugacy class of elements ([[grp.actions.class-equation]]). No proof by a different idea is known to the writer of this lesson.

<!-- unit: kind=proof id=grp.actions.union-of-conjugates.proof-count-non-identity-elements of=grp.actions.union-of-conjugates check=attacked -->
**Proof that the conjugates of a proper subgroup do not cover a finite group.**

*Idea.* There are at most $[G:H]$ conjugates, all of them share the identity, and each brings at most $|H| - 1$ other elements.

By [[grp.actions.number-of-conjugates]], $H$ has at most $[G:H]$ conjugates. Each conjugate has $|H|$ elements, by part 1 of [[grp.actions.conjugation-on-subgroups]], and each contains $e$. So the union of the conjugates consists of $e$ together with at most $[G:H]\,(|H| - 1)$ other elements, and by Lagrange's theorem ([[grp.cosets.lagrange]])

$$1 + [G:H]\,(|H| - 1) = 1 + |G| - [G:H] .$$

Since $H \ne G$, $[G:H] \ge 2$, so this is at most $|G| - 1$. $\blacksquare$

*Uses.* [[grp.actions.number-of-conjugates]], [[grp.actions.conjugation-on-subgroups]], [[grp.cosets.lagrange]].
*Packaging.* Direct: a count. The same argument is the solution of [[x.grp.actions.orbit-stabiliser.09]].

<!-- unit: kind=proof id=grp.actions.action-on-subsets.proof-check-the-axioms of=grp.actions.action-on-subsets check=attacked -->
**Proof that translation and conjugation are actions on subsets.**

*Idea.* Each rule moves a subset one element at a time, and on single elements each rule is already an action; injectivity on elements keeps the size.

*Left translation.* $eS = S$. For $a, b \in G$, $(ab)S = \lbrace abs : s \in S \rbrace = a\lbrace bs : s \in S \rbrace = a(bS)$, by associativity. The map $s \mapsto as$ from $S$ to $aS$ is onto by definition and injective because $as = as'$ gives $s = s'$ on multiplying by $a^{-1}$ on the left; so $|aS| = |S|$.

*Conjugation.* $eSe^{-1} = S$, and $(ab)S(ab)^{-1} = a(bSb^{-1})a^{-1}$ because $(ab)s(ab)^{-1} = a(bsb^{-1})a^{-1}$ for each $s$. The map $s \mapsto asa^{-1}$ is injective, since $asa^{-1} = as'a^{-1}$ gives $s = s'$ on multiplying by $a^{-1}$ on the left and $a$ on the right; so $|aSa^{-1}| = |S|$.

Both rules satisfy the two axioms of an action ([[grp.actions.action]]), and both keep sizes, so each carries $\mathcal{P}_k(G)$ to itself. For the remark on right translation: $a \cdot S = Sa^{-1}$ gives $(ab) \cdot S = S b^{-1} a^{-1} = a \cdot (b \cdot S)$, while $S \mapsto Sa$ gives $S(ab) = (Sa)b$, which is $b$ applied after $a$, the wrong order ([[grp.actions.false-right-multiplication-is-a-left-action]]). The order matters only when $G$ is not abelian. If $G$ is abelian, $S(ab) = S(ba) = (Sb)a$, so the rule is a left action. If $ab \ne ba$ for some $a, b$, take $S = \lbrace e \rbrace$: the left-action axiom would need $\lbrace ab \rbrace = \lbrace ba \rbrace$. $\blacksquare$

*Uses.* [[grp.actions.action]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.stabiliser-of-subset-under-translation.proof-union-of-cosets of=grp.actions.stabiliser-of-subset-under-translation check=attacked -->
**Proof A of the theorem on translation: $S$ is a union of right cosets.**

*Idea.* If $K$ carries $S$ to itself, then $K$ carries each element $s$ of $S$ into $S$; so with each $s$, the whole right coset $Ks$ lies in $S$.

$K$ is the stabiliser of the point $S$ for the action of left translation on $\mathcal{P}(G)$ ([[grp.actions.action-on-subsets]]), so it is a subgroup ([[grp.actions.stabiliser]]).

*Part 1.* Let $s \in S$ and $k \in K$. Then $ks \in kS = S$. So $Ks \subseteq S$. Since $s = es \in Ks$, the set $S$ is the union of the right cosets $Ks$ for $s \in S$.

*Part 2.* Let $s \in S$ and $k \in K$. By part 1, $t = ks$ lies in $S$, and $k = ts^{-1} \in Ss^{-1}$. So $K \subseteq Ss^{-1}$. The map $t \mapsto ts^{-1}$ is injective, so $|Ss^{-1}| = |S|$, which is finite; hence $K$ is finite and $|K| \le |S|$.

*Part 3.* Two right cosets of $K$ are equal or disjoint, and each has $|K|$ elements, because $k \mapsto ks$ is a bijection from $K$ to $Ks$ ([[grp.cosets.coset]]). By part 1, $S$ is the disjoint union of the distinct right cosets of $K$ that it contains; if there are $m$ of them, $|S| = m\,|K|$. $\blacksquare$

*Uses.* [[grp.actions.action-on-subsets]], [[grp.actions.stabiliser]], [[grp.cosets.coset]].
*Packaging.* Direct: a partition into equal pieces.

<!-- unit: kind=proof id=grp.actions.stabiliser-of-subset-under-translation.proof-free-action-of-the-stabiliser of=grp.actions.stabiliser-of-subset-under-translation check=attacked -->
**Proof B of part 3: the stabiliser acts on $S$ without fixed points.**

*Idea.* $K$ permutes the elements of $S$ by left multiplication, and only $e$ fixes an element; so every orbit of $K$ on $S$ has $|K|$ elements.

By part 2 of the theorem (whose proof above is two lines and uses only part 1), $K$ is finite. Let $K$ act on the set $S$ by $k \cdot s = ks$. This lands in $S$ because $kS = S$, and it is an action because it is left multiplication. The stabiliser of $s \in S$ in $K$ is $\lbrace k \in K : ks = s \rbrace = \lbrace e \rbrace$, since $ks = s$ gives $k = e$ on multiplying by $s^{-1}$ on the right. By [[grp.actions.orbit-stabiliser]] every orbit of $K$ on $S$ has $|K| / 1 = |K|$ elements. The orbits partition $S$ ([[grp.actions.orbits-partition]]), so $|S|$ is $|K|$ times the number of orbits. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]], [[grp.actions.orbits-partition]], and part 2 of the theorem.
*Packaging.* Direct: an action with trivial stabilisers.

**Comparing the two proofs.** They are one idea in two packagings: the orbit of $s$ under $K$ in Proof B is the right coset $Ks$ of Proof A. Proof A works with the partition of $G$ into right cosets and needs nothing about actions beyond the definition of $K$. Proof B shows the reason in the language of this cluster: a group acting by left multiplication acts freely, so its orbits all have its own size. Proof B is the one that generalises: whenever a finite group acts on a finite set and every stabiliser is trivial, the size of the set is a multiple of the order of the group.

<!-- unit: kind=proof id=grp.actions.cosets-fixed-by-a-subgroup.proof-unwind-the-fixing-condition of=grp.actions.cosets-fixed-by-a-subgroup check=attacked -->
**Proof of the proposition on fixed cosets.**

*Idea.* $k$ fixes $aH$ exactly when $a^{-1}ka$ lies in $H$; ask that for every $k$.

*Part 1.* For $k \in K$, $kaH = aH$ holds exactly when $a^{-1}kaH = H$ (multiply on the left by $a^{-1}$, and back by $a$), that is exactly when $a^{-1}ka \in H$, by the criterion $yH = H \iff y \in H$, the case $b = e$ of the criterion for two left cosets to be equal ([[grp.cosets.coset]]). So $aH$ is fixed by every $k \in K$ exactly when $a^{-1}ka \in H$ for every $k \in K$, that is, $a^{-1}Ka \subseteq H$.

*Part 2.* Take $K = H$. By part 1, $aH$ is fixed by $H$ exactly when $a^{-1}Ha \subseteq H$. If $a \in N_G(H)$ then $a^{-1} \in N_G(H)$ and $a^{-1}Ha = H$. Conversely, if $a^{-1}Ha \subseteq H$ and $H$ is finite, then $a^{-1}Ha$ has $|H|$ elements by part 1 of [[grp.actions.conjugation-on-subgroups]], so $a^{-1}Ha = H$, $a^{-1} \in N_G(H)$ and $a \in N_G(H)$. So the fixed cosets are the $aH$ with $a \in N_G(H)$. Since $H \le N_G(H)$, these are the left cosets of $H$ inside $N_G(H)$, and there are $[N_G(H) : H]$ of them ([[grp.cosets.index]]). $\blacksquare$

*Uses.* [[grp.actions.conjugation-on-subgroups]], [[grp.cosets.coset]], [[grp.cosets.index]].
*Packaging.* Direct; a chain of equivalences.

## Examples and false neighbours

<!-- unit: kind=example id=grp.actions.eg-reflection-subgroups-of-dihedral check=attacked,script -->
**Example (the subgroups generated by reflections in $D_n$).** Let $n \ge 3$. The group $D_n = \lbrace r^i, r^i s : 0 \le i < n \rbrace$ has $n$ reflections $r^i s$, each of order $2$, so $n$ subgroups $\langle r^i s \rangle = \lbrace e, r^i s \rbrace$, one for each residue $i$ modulo $n$. Let $D_n$ act on these by conjugation.

From $s r s^{-1} = r^{-1}$ follow $s r^{-1} = r s$ and $s r^i s^{-1} = r^{-i}$. So

$$r\,(r^i s)\,r^{-1} = r^{i+1} s r^{-1} = r^{i+1} r s = r^{i+2} s, \qquad s\,(r^i s)\,s^{-1} = s r^i = r^{-i} s .$$

Conjugation by $r$ moves the index $i$ to $i + 2$, and conjugation by $s$ moves it to $-i$. Every element of $D_n$ is a product of $r$'s and $s$'s, so the indices reachable from $0$ are those of the form $\pm 0 + 2j$, that is, the multiples of $2$ modulo $n$.

- *$n$ odd.* $2$ is invertible modulo $n$, so the multiples of $2$ are all residues: the $n$ subgroups form one orbit. By [[grp.actions.number-of-conjugates]] the normaliser of $\langle s \rangle$ has order $2n / n = 2$, so it is $\langle s \rangle$ itself.
- *$n$ even.* Adding $2$ and negating keep the parity of $i$, so there are two orbits, the subgroups with $i$ even and those with $i$ odd, each with $n/2$ elements. The normaliser of $\langle s \rangle$ has order $2n / (n/2) = 4$. The normaliser of a subgroup $\lbrace e, x \rbrace$ of order $2$ is the centraliser of $x$ ([[grp.cosets.centraliser]]), because $a\lbrace e, x\rbrace a^{-1} = \lbrace e, axa^{-1} \rbrace$. The element $r^{n/2}$ commutes with $s$, since $s r^{n/2} s^{-1} = r^{-n/2} = r^{n/2}$. So $\lbrace e, r^{n/2}, s, r^{n/2} s \rbrace$ is a subgroup of order $4$ inside the normaliser, and it is the whole normaliser.

For a regular $n$-gon with $n$ odd, every mirror line passes through one vertex and the midpoint of the opposite side, and all mirror lines look alike. For $n$ even there are two kinds, lines through two opposite vertices and lines through two opposite midpoints, and no symmetry carries one kind to the other.

For $n = 4$: $\langle s \rangle$ has the two conjugates $\langle s \rangle$ and $\langle r^2 s \rangle$, its normaliser is $\lbrace e, r^2, s, r^2 s \rbrace$, and its index is $[D_4 : \langle s \rangle] = 4$. So the number of conjugates, $2$, is neither $1$ nor the index.

<!-- unit: kind=example id=grp.actions.eg-two-element-subsets-of-s3 check=attacked,script -->
**Example (translating the two-element subsets of $S_3$).** Let $S_3$ act by left translation on the $\binom{6}{2} = 15$ subsets of $S_3$ with two elements. By [[grp.actions.stabiliser-of-subset-under-translation]], the stabiliser $K$ of such a subset $P$ has order $1$ or $2$, and if it has order $2$ then $P$, being a union of right cosets of $K$, is a single right coset of $K$.

Write $P = \lbrace a, b \rbrace$. If $ba^{-1}$ is a transposition $t$, then $P = \lbrace a, ta \rbrace = \langle t \rangle a$ is a right coset of $\langle t \rangle$, and $t$ carries $P$ to itself (it swaps $a$ and $ta$), so $|K| = 2$ and the orbit of $P$ has $6/2 = 3$ elements. If $ba^{-1}$ is a $3$-cycle $c$, an element $g \ne e$ fixing $P$ would have to swap $a$ and $b$, so $ga = ca$ and $g\,ca = a$, giving $g = c$ and $c^2 = e$, which is false; so $|K| = 1$ and the orbit has $6$ elements.

There are $3 \times 3 = 9$ subsets of the first kind (three subgroups of order $2$, each with three right cosets) and $15 - 9 = 6$ of the second, so the orbits have sizes $3, 3, 3, 6$. For instance the orbit of $\lbrace e, (1\,2) \rbrace$ is the set of left cosets of $\langle (1\,2) \rangle$:

$$\lbrace e, (1\,2) \rbrace, \qquad \lbrace (1\,3), (1\,2\,3) \rbrace, \qquad \lbrace (2\,3), (1\,3\,2) \rbrace ,$$

since $(1\,3)(1\,2) = (1\,2\,3)$ and $(2\,3)(1\,2) = (1\,3\,2)$. The orbit of $\lbrace e, (1\,2\,3) \rbrace$ has all six subsets $\lbrace a, ca \rbrace$ with $c$ a $3$-cycle, among them $(1\,3\,2) \lbrace e, (1\,2\,3) \rbrace = \lbrace (1\,3\,2), e \rbrace$.

<!-- unit: kind=false-statement id=grp.actions.false-normaliser-is-normal check=attacked,script -->
**False: "the normaliser $N_G(H)$ of a subgroup is a normal subgroup of $G$."**

*Why it is tempting.* $N_G(H)$ is defined by a condition about conjugation, $H$ is normal in it, and other subgroups defined by conjugation, such as the centre, are normal.

*Witness.* $G = S_3$ and $H = \langle (1\,2) \rangle$. By the pair, $N_G(H) = H$, and $H$ is not normal: $(1\,3) H (1\,3)^{-1} = \langle (2\,3) \rangle$.

*Where the argument fails.* Normality of $N_G(H)$ would need $a N_G(H) a^{-1} = N_G(H)$ for all $a$. But $a N_G(H) a^{-1} = N_G(aHa^{-1})$ by [[grp.actions.conjugation-on-subgroups]], the normaliser of a different subgroup when $a \notin N_G(H)$. Here $N_G(\langle (2\,3) \rangle) = \langle (2\,3) \rangle \ne \langle (1\,2) \rangle$. What is true is that $N_G(H)$ is normal when $H$ is: then it is $G$.

<!-- unit: kind=false-statement id=grp.actions.false-number-of-conjugates-is-index check=attacked,script -->
**False: "a subgroup $H$ of finite index has exactly $[G : H]$ conjugates."**

*Why it is tempting.* In $S_3$ the subgroups of order $2$ have $3$ conjugates and index $3$, and [[grp.actions.number-of-conjugates]] gives $[G:H]$ as an upper bound. The map $aH \mapsto aHa^{-1}$ from left cosets to conjugates is well defined and onto, which looks like half of a bijection.

*Witness.* The trivial subgroup of $C_2$ has one conjugate and index $2$. A witness that is not normal: $\langle s \rangle$ in $D_4$ has $2$ conjugates and index $4$ ([[grp.actions.eg-reflection-subgroups-of-dihedral]]).

*Where the argument fails.* The map $aH \mapsto aHa^{-1}$ is not injective: $aHa^{-1} = bHb^{-1}$ says that $b^{-1}a$ lies in $N_G(H)$, not in $H$. In $D_4$, $r^2 \langle s \rangle r^{-2} = \langle s \rangle$ while $r^2 \langle s \rangle \ne \langle s \rangle$. The count is the index of the stabiliser, $N_G(H)$, and it equals $[G:H]$ only when $H$ is its own normaliser.

<!-- unit: kind=false-statement id=grp.actions.false-conjugate-inside-means-normalises check=attacked,script -->
**False: "if $gHg^{-1} \subseteq H$, then $g$ normalises $H$."**

*Why it is tempting.* For normality it is enough to check $gHg^{-1} \subseteq H$ for every $g$; and for a finite subgroup, $gHg^{-1}$ has as many elements as $H$, so the inclusion forces equality.

*Witness.* Let $G$ be the group of maps $x \mapsto \alpha x + \beta$ of the rational numbers to themselves, with $\alpha \ne 0$ and $\beta$ rational, under composition. Let $H = \lbrace t_m : m \in \mathbb{Z} \rbrace$, where $t_m(x) = x + m$, and let $g(x) = 2x$, so $g^{-1}(x) = x/2$. Then

$$g\, t_m\, g^{-1}(x) = 2\left(\tfrac{x}{2} + m\right) = x + 2m ,$$

so $g t_m g^{-1} = t_{2m}$ and $gHg^{-1} = \lbrace t_{2m} : m \in \mathbb{Z} \rbrace$, which lies in $H$ and misses $t_1$. So $gHg^{-1} \ne H$ and $g \notin N_G(H)$.

*Where the argument fails.* For normality, the inclusion is assumed for every element, $g^{-1}$ included, and the inclusion for $g^{-1}$, read after conjugating by $g$, gives $H \subseteq gHg^{-1}$. Here the inclusion fails for $g^{-1}$: $g^{-1} t_1 g = t_{1/2} \notin H$. The finite-size argument fails because $H$ is infinite, and an infinite set can be in bijection with a proper subset of itself. The statement is true when $H$ is finite, when $g$ has finite order, or when $[G:H]$ is finite (Exercise 14).

<!-- unit: kind=false-statement id=grp.actions.false-isomorphic-subgroups-are-conjugate check=attacked,script -->
**False: "two isomorphic subgroups of a finite group are conjugate."**

*Why it is tempting.* Conjugate subgroups are isomorphic by part 1 of [[grp.actions.conjugation-on-subgroups]], and in the pair all subgroups of each order were conjugate.

*Witness.* In $S_4$, let $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ and $W = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$. Both are abelian of order $4$ with every non-identity element of order $2$, so both are isomorphic to $V_4$. But $V$ is normal in $S_4$ (it is the identity with all the elements of cycle type $(2,2)$, and conjugation preserves cycle type, [[grp.permutations.conjugacy-is-cycle-type]]), so its only conjugate is itself, while $W$ has three conjugates. To see the three: $W$ is the identity, the two transpositions swapping inside the pairs $\lbrace 1, 2 \rbrace$ and $\lbrace 3, 4 \rbrace$, and their product; conjugating by $\sigma \in S_4$ relabels these pairs as $\lbrace \sigma(1), \sigma(2) \rbrace$ and $\lbrace \sigma(3), \sigma(4) \rbrace$, so the conjugates of $W$ are the three subgroups built in the same way from the three splittings of $\lbrace 1, 2, 3, 4 \rbrace$ into two pairs, $\langle (1\,2), (3\,4) \rangle$, $\langle (1\,3), (2\,4) \rangle$ and $\langle (1\,4), (2\,3) \rangle$, each reached by a permutation carrying one splitting to the other. Exercise 12 gives the same count as $24 / |N_{S_4}(W)| = 24/8$. Simpler: in $D_4$ the subgroups $\langle r^2 \rangle$ and $\langle s \rangle$ both have order $2$; the first is normal and the second is not. Simplest: in an abelian group every conjugate of a subgroup is the subgroup itself, so in $V$, taken as a group on its own, the three subgroups of order $2$ are isomorphic and no two of them are conjugate.

*Where the argument fails.* An isomorphism between subgroups need not extend to an automorphism of $G$, let alone an inner one. Conjugation in $S_4$ keeps cycle types, and $W$ contains transpositions while $V$ does not.

<!-- unit: kind=false-statement id=grp.actions.false-conjugation-stabiliser-divides-size check=attacked,script -->
**False: "the stabiliser of a finite subset $S$ under conjugation has order dividing $|S|$" (translation replaced by conjugation).**

*Why it is tempting.* It is [[grp.actions.stabiliser-of-subset-under-translation]] with the other action on subsets.

*Witness.* In any group $G \ne \lbrace e \rbrace$ the subset $\lbrace e \rbrace$ is fixed by every element under conjugation, and $|G|$ does not divide $1$. A less degenerate witness: in $S_3$ the subset $\lbrace (1\,2\,3), (1\,3\,2) \rbrace$ is a conjugacy class, so its stabiliser under conjugation is all of $S_3$, of order $6$, which does not divide $2$.

*Where the argument fails.* In Proof B of the theorem, $ks = s$ forced $k = e$. Under conjugation, $ksk^{-1} = s$ only says that $k$ commutes with $s$, so the stabiliser need not act on $S$ without fixed points, and its orbits on $S$ can be smaller than the stabiliser. Part 1 of Proof A fails at the first step: $ksk^{-1} \in S$ does not put $ks$ in $S$.

<!-- unit: kind=false-statement id=grp.actions.false-stabiliser-of-a-subset-has-its-size check=attacked,script -->
**False: "the stabiliser of a finite subset $S$ under left translation has exactly $|S|$ elements."**

*Why it is tempting.* For a subgroup, and for any left or right coset, the stabiliser does have $|S|$ elements (Exercise 2, Exercise 9), and those are the subsets one meets first.

*Witness.* Let $C_3 = \lbrace e, g, g^2 \rbrace$ and $S = \lbrace e, g \rbrace$. If $xS = S$ with $x \ne e$, then $x = xe$ is $e$ or $g$, so $x = g$; but $gS = \lbrace g, g^2 \rbrace \ne S$. So the stabiliser is trivial, with $1$ element, not $2$.

*Where the argument fails.* [[grp.actions.stabiliser-of-subset-under-translation]] gives only that $|K|$ divides $|S|$: $S$ is a union of right cosets of $K$, and there may be several of them. Equality holds exactly when $S$ is a single right coset (Exercise 9); here $S$ has $2$ elements in a group of order $3$, so it is not a coset of anything.

<!-- unit: kind=false-statement id=grp.actions.false-no-group-is-a-union-of-conjugates check=attacked -->
**False: "no group is the union of the conjugates of a proper subgroup" (the hypothesis that $G$ is finite, dropped).**

*Why it is tempting.* It is [[grp.actions.union-of-conjugates]] with the word *finite* left out, and the proof there never mentions finiteness by name.

*Witness.* Let $G = GL_2(\mathbb{C})$, the invertible $2 \times 2$ complex matrices, and $B$ its subgroup of invertible upper triangular matrices; $B \ne G$, since the matrix with rows $(0, 1)$ and $(1, 0)$ is not upper triangular. Every $M \in G$ is conjugate to an element of $B$. Its characteristic polynomial has degree $2$, so it has a complex root $\lambda$ (take as known that every non-constant complex polynomial has a root), and $M$ has an eigenvector $v \ne 0$ with $Mv = \lambda v$. Choose $w$ with $v, w$ a basis of $\mathbb{C}^2$, and let $P$ be the invertible matrix with columns $v, w$. Then $P$ sends the first standard basis vector $e_1$ to $v$, so $P^{-1}MP\,e_1 = P^{-1}Mv = \lambda P^{-1}v = \lambda e_1$: the first column of $P^{-1}MP$ is $(\lambda, 0)$, and $P^{-1}MP$ is upper triangular. It is invertible because $M$ and $P$ are, so it lies in $B$. So $M = P(P^{-1}MP)P^{-1}$ lies in the conjugate $PBP^{-1}$, and $G$ is the union of the conjugates of $B$.

*Where the argument fails.* The count $1 + [G:H](|H| - 1)$ needs $|G|$, $|H|$ and $[G:H]$ to be numbers. Here $B$ is infinite, and so is each of its conjugates; once the sizes are not numbers, the count gives no bound.

Even so, what the witness needs is that the index is infinite; an infinite $H$ alone is not enough. $B$ has infinite index: an invertible matrix is upper triangular exactly when it sends $e_1$ to a multiple of $e_1$, so $gB = hB$ exactly when $ge_1$ and $he_1$ span the same line, and every non-zero vector is $ge_1$ for some $g \in G$; so the left cosets of $B$ match the lines through $0$ in $\mathbb{C}^2$, of which there are infinitely many. If instead $[G:H] = n$ is finite and $H \ne G$, some element of $G$ still lies in no conjugate of $H$, however large $H$ is. Let $G$ act on the $n$ left cosets of $H$ by $a \cdot xH = axH$ ([[grp.actions.coset-action]]), and let $\rho : G \to S_n$ be the homomorphism this action gives ([[grp.actions.action]]). If $\rho(g) = \rho(h)$ with $h \in H$, then $h^{-1}g$ fixes the coset $H$, so $h^{-1}g \in H$ and $g \in H$; since $H \ne G$, this gives $\rho(H) \ne \rho(G)$. Apply [[grp.actions.union-of-conjugates]] to the finite group $\rho(G)$ and its proper subgroup $\rho(H)$: some $\rho(g)$ lies in no conjugate $\rho(a)\rho(H)\rho(a)^{-1} = \rho(aHa^{-1})$, and then $g$ lies in no $aHa^{-1}$.

## Exercises

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $H = \langle (1\,2\,3) \rangle$ in $S_4$. List the conjugates of $H$, find the order of $N_{S_4}(H)$, and list its elements.

<details>
<summary>Solution</summary>

**Answer.** Four conjugates: $\langle (1\,2\,3) \rangle$, $\langle (1\,2\,4) \rangle$, $\langle (1\,3\,4) \rangle$, $\langle (2\,3\,4) \rangle$. The normaliser has order $6$ and consists of the six permutations fixing $4$: $e$, $(1\,2\,3)$, $(1\,3\,2)$, $(1\,2)$, $(1\,3)$, $(2\,3)$.

*Conjugates.* For $\sigma \in S_4$, $\sigma (1\,2\,3) \sigma^{-1} = (\sigma(1)\,\sigma(2)\,\sigma(3))$, so $\sigma H \sigma^{-1}$ is the subgroup generated by a $3$-cycle. Any two $3$-cycles are conjugate ([[grp.permutations.conjugacy-is-cycle-type]]), so every subgroup generated by a $3$-cycle is a conjugate of $H$. There are $8$ three-cycles and each subgroup of order $3$ contains two of them (a $3$-cycle and its inverse), so there are $4$ such subgroups, one for each point left fixed.

*Normaliser.* By [[grp.actions.number-of-conjugates]], $|N_{S_4}(H)| = 24 / 4 = 6$. A permutation $\sigma$ fixing $4$ sends $(1\,2\,3)$ to a $3$-cycle on $1, 2, 3$, which lies in $H$; so the six permutations fixing $4$ lie in the normaliser. That is six elements of a set of six, so they are all of it.

The index of $H$ is $8$, and $4$ divides $8$, as statement 2 of the theorem requires.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]], [[tech.conjugate-by-relabelling]], [[tech.compare-sizes-to-force-equality]].

**Where else.** The same count, done for every prime $p$ and every Sylow $p$-subgroup, is how [[grp.sylow.counting]] is used. The normaliser found here is the stabiliser of the point $4$; in [[grp.actions.stabilisers-conjugate]] the stabilisers of the four points are conjugate, and here so are the four normalisers.

</details>

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.02 form=fill-step marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $H \le G$ and let $G$ act on its subsets by left translation. The orbit of $H$ is $\lbrace gH : g \in G \rbrace$, the set of left cosets of $H$. The following proof that the stabiliser of the coset $gH$ is $gHg^{-1}$ has one step missing. Supply it, with its reason.

> Let $x \in G$. Then $x(gH) = gH \iff (g^{-1}xg)H = H \iff \underline{\qquad\qquad} \iff x \in gHg^{-1}$.

<details>
<summary>Solution</summary>

**Answer.** The missing step is $g^{-1}xg \in H$.

Its reason: for $y \in G$, $yH = H$ holds exactly when $y \in H$. If $yH = H$ then $y = ye \in yH = H$; if $y \in H$ then $yH \subseteq H$ by closure, and every $h \in H$ is $y(y^{-1}h)$ with $y^{-1}h \in H$, so $yH = H$.

For completeness, the other two steps: the first multiplies $xgH = gH$ on the left by $g^{-1}$ (and back by $g$); the last says $g^{-1}xg = h$ with $h \in H$ exactly when $x = ghg^{-1}$.

If $H$ is finite, the stabiliser of $gH$ has $|gHg^{-1}| = |H| = |gH|$ elements, the largest size allowed by [[grp.actions.stabiliser-of-subset-under-translation]], and $gH = (gHg^{-1})\,g$ is a right coset of its stabiliser. In $S_3$ with $H = \langle (1\,2) \rangle$ the three cosets have the three subgroups of order $2$ as stabilisers.

**Techniques.** None from the registry. The step is the criterion $yH = H \iff y \in H$, which is the case $b = e$ of the criterion for two cosets to be equal.

**Where else.** The same computation, with the coset action, is the statement that the stabiliser of $gH$ in [[grp.actions.coset-action]] is $gHg^{-1}$; the stabilisers of the points of one orbit are conjugate in general by [[grp.actions.stabilisers-conjugate]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** True or false? Let $H \le K \le G$.

(a) $N_G(H) \le N_G(K)$.
(b) $N_G(K) \le N_G(H)$.
(c) $N_K(H) = N_G(H) \cap K$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True.

(a) Take $G = S_3$, $H = \lbrace e \rbrace$, $K = \langle (1\,2) \rangle$. Then $N_G(H) = S_3$, since the trivial subgroup is normal, while $N_G(K) = K$ by the pair. So $N_G(H) \not\le N_G(K)$.

(b) Take $G = K = S_3$ and $H = \langle (1\,2) \rangle$. Then $N_G(K) = S_3$ and $N_G(H) = H$.

(c) By definition $N_K(H) = \lbrace k \in K : kHk^{-1} = H \rbrace$, and $N_G(H) \cap K$ is the set of elements of $K$ that satisfy the same condition. The two sets are equal.

So the normaliser does not respect inclusion in either direction; it only behaves well when the ambient group shrinks, as in (c).

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** Part (c) says that the stabiliser of a point for an action restricted to a subgroup is the intersection of that subgroup with the full stabiliser: in the letters of this exercise, $N_K(H) = K \cap G_H$ for the action of $G$ on its subgroups, as in [[grp.sylow.conjugacy]]. The failure of (a) and (b) is one reason why chains of normalisers are studied in [[grp.pgroups.normalisers-grow]] and [[grp.sylow.normaliser-self-normalising]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** (a) How many subgroups of order $5$ does $S_5$ have? Let $P = \langle (1\,2\,3\,4\,5) \rangle$. Find the order of $N_{S_5}(P)$ and two permutations that generate it.
(b) Find the order of $N_{A_5}(P)$ and two permutations that generate it. How many conjugates does $P$ have in $A_5$?

<details>
<summary>Solution</summary>

**Answer.** (a) Six subgroups. $|N_{S_5}(P)| = 20$, generated by $(1\,2\,3\,4\,5)$ and $(2\,3\,5\,4)$. (b) $|N_{A_5}(P)| = 10$, generated by $(1\,2\,3\,4\,5)$ and $(2\,5)(3\,4)$; $P$ has six conjugates in $A_5$.

(a) An element of order $5$ in $S_5$ is a $5$-cycle, and there are $5!/5 = 24$ of them. A subgroup of order $5$ is cyclic and contains four $5$-cycles, and two such subgroups that share a $5$-cycle are equal; so there are $24/4 = 6$ subgroups. Any two $5$-cycles are conjugate ([[grp.permutations.conjugacy-is-cycle-type]]), and conjugating a generator of one subgroup to a generator of another conjugates the subgroups, so all six are conjugates of $P$. By [[grp.actions.number-of-conjugates]], $|N_{S_5}(P)| = 120 / 6 = 20$.

For generators: let $\sigma = (2\,3\,5\,4)$. It relabels $1, 2, 3, 4, 5$ as $1, 3, 5, 2, 4$, so $\sigma (1\,2\,3\,4\,5) \sigma^{-1} = (1\,3\,5\,2\,4) = (1\,2\,3\,4\,5)^2$. So $\sigma \in N_{S_5}(P)$. The subgroup generated by $\sigma$ (order $4$) and $P$ (order $5$) has order divisible by $4$ and by $5$, hence by $20$, and it lies in a group of order $20$; so it is the whole normaliser.

The order can also be found from an action of the normaliser itself. $N = N_{S_5}(P)$ acts on the five points, transitively because $P \le N$ already moves $1$ to every point. An element of $N$ fixing $1$ conjugates $(1\,2\,3\,4\,5)$ to a generator $(1\,2\,3\,4\,5)^j$ of $P$ with $j \in \lbrace 1,2,3,4 \rbrace$, and since it fixes $1$ it is the relabelling that sends the cycle $(1\,2\,3\,4\,5)$, read from $1$, to the cycle $(1\,2\,3\,4\,5)^j$, read from $1$; there is exactly one such permutation for each $j$. So the stabiliser of $1$ in $N$ has $4$ elements (the powers of $\sigma$), and $|N| = 5 \times 4 = 20$.

(b) $N_{A_5}(P) = N_{S_5}(P) \cap A_5$, by Exercise 3(c). The permutation $\sigma$ is a $4$-cycle, hence odd, so $N_{S_5}(P)$ is not inside $A_5$, and its even elements form a subgroup of index $2$ in it: order $10$. It contains $P$ and $\sigma^2 = (2\,5)(3\,4)$, which together generate a subgroup of order divisible by $10$; so they generate $N_{A_5}(P)$. By [[grp.actions.number-of-conjugates]] the number of conjugates of $P$ in $A_5$ is $60/10 = 6$: the same six subgroups.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]], [[tech.conjugate-by-relabelling]], [[tech.compute-order-by-orbit-and-stabiliser]], [[tech.restrict-the-action-to-a-subgroup]].

**Where else.** The group $N_{S_5}(P)$ of order $20$ is [[grp.zoo.f20]]. That $A_5$ has six subgroups of order $5$, all conjugate, is a step of [[grp.permutations.a5-simple]] and of [[grp.sylow.simple-of-order-60]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.05 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 5.** The following argument claims that a subgroup $H$ of a finite group $G$ has exactly $[G:H]$ conjugates. Exactly one step is wrong. Which, and why?

> Let $\mathcal{C}$ be the set of left cosets of $H$ and $\mathcal{K}$ the set of conjugates of $H$. Define $\varphi(aH) = aHa^{-1}$.
> (1) $\varphi$ is well defined: if $aH = bH$ then $a = bh$ for some $h \in H$, so $aHa^{-1} = b(hHh^{-1})b^{-1} = bHb^{-1}$.
> (2) $\varphi$ is surjective: every conjugate is $aHa^{-1} = \varphi(aH)$ for some $a$.
> (3) $\varphi$ is injective: if $aHa^{-1} = bHb^{-1}$ then $(b^{-1}a)H(b^{-1}a)^{-1} = H$, so $b^{-1}a \in H$, so $aH = bH$.
> (4) So $|\mathcal{K}| = |\mathcal{C}| = [G:H]$.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

From $(b^{-1}a)H(b^{-1}a)^{-1} = H$ it follows that $b^{-1}a \in N_G(H)$, not that $b^{-1}a \in H$. The normaliser can be larger than $H$. In $D_4$, with $H = \langle s \rangle$, $a = r^2$ and $b = e$: $r^2$ commutes with $s$, so $r^2 H r^{-2} = H$, but $r^2 \notin H$, so $r^2 H \ne H$. Step (1) is correct, since $hHh^{-1} = H$ for $h \in H$; step (2) is correct by definition.

Repaired, step (3) shows that $\varphi(aH) = \varphi(bH)$ exactly when $aN = bN$ for $N = N_G(H)$, so the number of conjugates is $[G:N]$, which is [[grp.actions.number-of-conjugates]] by Proof B.

**Techniques.** None from the registry. Each step is checked against the definitions of a coset and of the normaliser.

**Where else.** The same slip, putting an element in $H$ when it is only known to normalise $H$, is what [[grp.actions.false-number-of-conjugates-is-index]] records. The correct version of step (3) is the chain of equivalences in [[grp.actions.number-of-conjugates.proof-cosets-of-the-normaliser-directly]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** True or false? Let $H \le K \le G$.

(a) If $H$ is normal in $K$ and $K$ is normal in $G$, then $H$ is normal in $G$.
(b) If two subgroups of $K$ are conjugate in $G$, they are conjugate in $K$.
(c) If $K$ is normal in $G$, $H$ is finite, and $H$ is the only subgroup of $K$ of order $|H|$, then $H$ is normal in $G$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True.

(a) Take $G = D_4$, $K = \lbrace e, r^2, s, r^2 s \rbrace$, $H = \langle s \rangle$. $K$ has index $2$ in $D_4$, so it is normal ([[grp.cosets.index-two-normal]]). $K$ is abelian: $r^2$ commutes with $s$ because $s r^2 s^{-1} = r^{-2} = r^2$. So every subgroup of $K$ is normal in $K$, $H$ among them. But $r s r^{-1} = r^2 s$, so $r H r^{-1} = \langle r^2 s \rangle \ne H$, and $H$ is not normal in $D_4$.

(b) The same groups: $\langle s \rangle$ and $\langle r^2 s \rangle$ are subgroups of $K$, conjugate in $D_4$ by $r$. In the abelian group $K$ conjugation fixes every subgroup, so they are not conjugate in $K$.

(c) Let $g \in G$. Then $gHg^{-1} \le gKg^{-1} = K$, since $K$ is normal, and $|gHg^{-1}| = |H|$ by [[grp.actions.conjugation-on-subgroups]]. So $gHg^{-1}$ is a subgroup of $K$ of order $|H|$, hence equal to $H$. So $H$ is normal in $G$. $\blacksquare$

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]], [[tech.search-the-small-groups-first]].

**Where else.** Part (b) is the reason the Frattini argument [[grp.sylow.frattini-argument]] needs the Sylow theorem inside the normal subgroup: conjugacy in $G$ has to be brought down to conjugacy in $N$. Part (c) is the idea behind [[grp.homs.characteristic-subgroup]]: a subgroup that every automorphism of $K$ fixes is normal in any group in which $K$ is normal.

</details>

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.07 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 7.** Let $H$ be a subgroup of a group $G$.

(a) Suppose $H$ has exactly two conjugates. Show that $G$ has a normal subgroup of index $2$ containing $H$.
(b) Suppose $H$ has exactly $n$ conjugates, $n$ finite, and let $N = N_G(H)$. Show that $G$ has a homomorphism to $S_n$ whose kernel is $\bigcap_{g \in G} gNg^{-1}$, and deduce that the index of this kernel in $G$ divides $n!$.
(c) Deduce that if $G$ is a finite simple group with a subgroup that has exactly $n \ge 2$ conjugates, then $|G|$ divides $n!$. Check this against $A_5$.

<details>
<summary>Solution</summary>

(a) By [[grp.actions.number-of-conjugates]], $[G : N_G(H)] = 2$. A subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]), and $H \le N_G(H)$.

(b) Let $X$ be the set of the $n$ conjugates of $H$. It is an orbit of the action of $G$ on its subgroups by conjugation, so $G$ acts on $X$ by $a \cdot L = aLa^{-1}$. Number the elements of $X$ as $1, \dots, n$; the second form of an action ([[grp.actions.action]]) gives a homomorphism $\rho : G \to S_n$. Its kernel is the set of $a$ with $aLa^{-1} = L$ for every $L \in X$, that is

$$\ker \rho = \bigcap_{g \in G} N_G(gHg^{-1}) = \bigcap_{g \in G} g N g^{-1},$$

using $N_G(gHg^{-1}) = gNg^{-1}$ from part 4 of [[grp.actions.conjugation-on-subgroups]]. The kernel of an action of $G$ on a set of $n$ points has index dividing $n!$ ([[grp.actions.quotient-acts-faithfully]]: $G/\ker\rho$ is isomorphic to the image of $\rho$, a subgroup of $S_n$, whose order divides $n!$ by Lagrange's theorem). So $[G : \ker\rho]$ divides $n!$.

(c) The kernel $\bigcap_g gNg^{-1}$ is normal, being a kernel. It lies in $N$, and $N \ne G$ because $H$ has $n \ge 2$ conjugates. A simple group has no normal subgroups other than $\lbrace e \rbrace$ and $G$, so the kernel is trivial and $|G| = [G : \lbrace e \rbrace]$ divides $n!$ by (b). In $A_5$, a subgroup of order $5$ has $6$ conjugates (Exercise 4), and $60$ divides $6! = 720$. With $n = 2$, (a) already gives more, with no finiteness: no simple group, finite or infinite, has a subgroup with exactly two conjugates. For by (a) such a group would have a normal subgroup $M$ of index $2$. $M \ne G$, so simplicity makes $M = \lbrace e \rbrace$ and $|G| = 2$; but then $G$ is abelian and every subgroup has one conjugate.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]], [[tech.combine-all-conjugates]].

**Where else.** The action on the conjugates of $H$ is the action on the left cosets of $N_G(H)$, by [[grp.actions.number-of-conjugates.proof-cosets-of-the-normaliser-directly]], so (b) is [[grp.actions.n-factorial]] for the subgroup $N_G(H)$ of index $n$; the kernel is the core of $N_G(H)$ ([[grp.cosets.core]]). With $H$ a Sylow subgroup, (c) is the usual way to rule out simple groups of a given order ([[grp.sylow.no-simple-below-60]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** The lines below, put in the right order, prove that $N_G(H)$ contains $H$, that $H$ is normal in $N_G(H)$, and that every subgroup $K$ of $G$ that contains $H$ and in which $H$ is normal lies inside $N_G(H)$. Two lines do not belong. Give the order and name the two lines.

- **A.** Next, let $K$ be a subgroup of $G$ that contains $H$ and in which $H$ is normal, and let $k \in K$.
- **B.** For the $k$ of the line before, normality of $H$ in $K$ gives $kHk^{-1} = H$.
- **C.** Finally, that equation says $k \in N_G(H)$; as $k$ was any element of $K$, $K \le N_G(H)$. So $N_G(H)$ is the largest subgroup of $G$ in which $H$ is normal.
- **D.** First, for $h \in H$ the set $hHh^{-1}$ lies in $H$ by closure, and every $x \in H$ equals $h(h^{-1}xh)h^{-1}$ with $h^{-1}xh \in H$; so $hHh^{-1} = H$, and $H \le N_G(H)$.
- **E.** For $n \in N_G(H)$, $nHn^{-1} = H$ by the definition of the normaliser; with $H \le N_G(H)$ from the line before, this says $H$ is a normal subgroup of $N_G(H)$.
- **F.** Since $N_G(H)$ is normal in $G$, every conjugate of $H$ lies in $N_G(H)$.
- **G.** Since $[G : N_G(H)]$ divides $[G : H]$, the subgroup $K$ has finite index.

<details>
<summary>Solution</summary>

**Answer.** D, E, A, B, C. Lines F and G do not belong.

D opens with "First" and C with "Finally". E uses "the line before" for $H \le N_G(H)$, which is D, so E follows D directly. A opens with "Next" and introduces $K$ and $k$; B uses "the $k$ of the line before", so it follows A directly; C uses the equation of B and finishes. So D, E come first and A, B, C after.

Line F is false in general: $N_G(H)$ need not be normal ([[grp.actions.false-normaliser-is-normal]]). Line G is irrelevant, and nothing in the statement makes any index finite.

**Techniques.** [[tech.measure-the-failure-with-a-subgroup]].

**Where else.** The normaliser as the largest subgroup in which $H$ is normal is how it enters [[grp.sylow.normaliser-self-normalising]] and [[grp.pgroups.normalisers-grow]]. The same kind of extremal description holds for the core, the largest normal subgroup of $G$ inside $H$ ([[grp.cosets.core]]), and the normal closure, the smallest normal subgroup containing $H$ ([[grp.cosets.normal-closure]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $S$ be a finite non-empty subset of a group $G$, and let $K$ be its stabiliser under left translation.

(a) Show that $|K| = |S|$ if and only if $S = Ks$ for some $s \in S$, and that then $S = Ks$ for every $s \in S$.
(b) Show that if $S = Lx$ for some subgroup $L$ and some $x \in G$, then $L = K$.
(c) Deduce that a finite subset of $G$ is a right coset of at most one subgroup.

<details>
<summary>Solution</summary>

(a) By [[grp.actions.stabiliser-of-subset-under-translation]], $S$ is the disjoint union of the right cosets $Ks$ with $s \in S$, each of size $|K|$. If $|K| = |S|$ there is room for exactly one, so $S = Ks$ for any $s \in S$. Conversely, if $S = Ks$ then $|S| = |Ks| = |K|$, because $k \mapsto ks$ is a bijection from $K$ to $Ks$. And once $|K| = |S|$, the first argument applies to every $s \in S$.

(b) For $g \in G$: $gS = S$ means $gLx = Lx$, which on multiplying by $x^{-1}$ on the right (and back by $x$) is $gL = L$, which holds exactly when $g \in L$. So $K = L$.

(c) If $S = Lx = L'x'$ for subgroups $L$ and $L'$, then by (b) both are the stabiliser of $S$, so $L = L'$. $\blacksquare$

**Techniques.** None from the registry. The solution applies [[grp.actions.stabiliser-of-subset-under-translation]] and the criterion $gL = L \iff g \in L$.

**Where else.** In Wielandt's proof of [[grp.sylow.existence]], a subset of size $p^k$ whose stabiliser has order $p^k$ is found by counting; by (a) the subset is then a right coset of a subgroup of order $p^k$. By (b) and Exercise 2, a left coset $gH$ is also the right coset $(gHg^{-1})g$ of the conjugate subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.10 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 10.** (a) Let $p$ be a prime and $0 < k < p$. Prove that $p$ divides $\binom{p}{k}$ by letting a group of order $p$ act on a suitable set.
(b) Let $n \ge 2$ and $0 < k < n$ with $\gcd(n, k) = 1$. Prove that $n$ divides $\binom{n}{k}$.
(c) Show that the hypothesis $\gcd(n,k) = 1$ in (b) cannot be dropped.

<details>
<summary>Solution</summary>

(b) first, since (a) is the case $n = p$: for $0 < k < p$, $\gcd(p, k) = 1$.

Let $G$ be any group of order $n$, say $C_n$, and let it act by left translation on the set $\mathcal{P}_k(G)$ of its $k$-element subsets, which has $\binom{n}{k}$ elements ([[grp.actions.action-on-subsets]]). Let $S$ be a $k$-element subset and $K$ its stabiliser. By [[grp.actions.stabiliser-of-subset-under-translation]], $|K|$ divides $|S| = k$, and by Lagrange's theorem $|K|$ divides $n$. So $|K|$ divides $\gcd(n, k) = 1$, and $K$ is trivial. By [[grp.actions.orbit-stabiliser]] every orbit has $n$ elements. The orbits partition $\mathcal{P}_k(G)$ ([[grp.actions.orbits-partition]]), so $\binom{n}{k}$ is $n$ times the number of orbits. $\blacksquare$

(c) $n = 4$, $k = 2$: $\binom{4}{2} = 6$, which $4$ does not divide. In the action above with $G = \mathbb{Z}/4$, the subset $\lbrace 0, 2 \rbrace$ is the subgroup of order $2$, its stabiliser is itself, and its orbit has only $2$ elements, $\lbrace 0, 2 \rbrace$ and $\lbrace 1, 3 \rbrace$.

**Techniques.** [[tech.act-on-subsets-of-fixed-size]].

**Where else.** With $k = p^a$ and $n = p^a m$, the same action is Wielandt's proof of [[grp.sylow.existence]], where the stabiliser need not be trivial and the count is made modulo $p$. A prime $p$ dividing $\binom{p}{k}$ is what makes $(x+y)^p = x^p + y^p$ in characteristic $p$, and the cyclic shift of $p$-tuples in [[grp.actions.cauchy]] is the same kind of action of a group of order $p$ without fixed points off a known set.

</details>

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.11 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 11.** True or false? Let $G$ act on $\mathrm{Sub}(G)$ by conjugation.

(a) If $G$ is abelian, every subgroup is a fixed point.
(b) If every subgroup is a fixed point, $G$ is abelian.
(c) If every cyclic subgroup is a fixed point, every subgroup is a fixed point.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) In an abelian group $aha^{-1} = h$ for all $a, h$, so $aHa^{-1} = H$.

(b) The quaternion group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ ([[grp.zoo.q8]]) is not abelian: $ij = k$ and $ji = -k$. Its subgroups have order $1$, $2$, $4$ or $8$. The trivial subgroup and $Q_8$ are normal. The only element of order $2$ is $-1$, so the only subgroup of order $2$ is $\lbrace \pm 1 \rbrace$, which is central and so normal. A subgroup of order $4$ has index $2$ and so is normal ([[grp.cosets.index-two-normal]]). By part 5 of [[grp.actions.conjugation-on-subgroups]], every subgroup is a fixed point.

(c) Let $H \le G$, $a \in G$ and $h \in H$. The cyclic subgroup $\langle h \rangle$ is fixed, so $aha^{-1} \in a\langle h \rangle a^{-1} = \langle h \rangle \subseteq H$. So $aHa^{-1} \subseteq H$ for every $a$; applied to $a^{-1}$ and conjugated by $a$, this gives $H \subseteq aHa^{-1}$. So $aHa^{-1} = H$.

**Techniques.** [[tech.interpret-the-fixed-points]], [[tech.search-the-small-groups-first]].

**Where else.** Groups in which every subgroup is normal are the subject of [[grp.cosets.dedekind-group]]; $Q_8$ is the smallest non-abelian one. Reading a fixed point of a conjugation action as a normality or a commuting relation is also the step from the class equation to the centre in [[grp.pgroups.centre-nontrivial]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.12 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 12.** In $S_4$ let $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ and $W = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$. For each of $V$ and $W$ find its normaliser and its centraliser in $S_4$, the order of the quotient of the first by the second, and which automorphisms of the subgroup are obtained by conjugating by elements of the normaliser.

<details>
<summary>Solution</summary>

**Answer.** $N_{S_4}(V) = S_4$, $C_{S_4}(V) = V$, quotient of order $6$; every one of the $6$ automorphisms of $V$ is obtained. $N_{S_4}(W)$ is the group of order $8$ with elements $e$, $(1\,2)$, $(3\,4)$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$, $(1\,3\,2\,4)$, $(1\,4\,2\,3)$; $C_{S_4}(W) = W$; quotient of order $2$; the automorphisms obtained are the identity and the one swapping $(1\,2)$ and $(3\,4)$ and fixing $(1\,2)(3\,4)$.

*$V$.* $V$ is the identity together with all three elements of cycle type $(2,2)$, and conjugation preserves cycle type ([[grp.permutations.conjugacy-is-cycle-type]]), so $V$ is normal and $N_{S_4}(V) = S_4$. The class of $(1\,2)(3\,4)$ has $3$ elements, so its centraliser has $24/3 = 8$ elements; it is the set of permutations preserving the splitting of $1,2,3,4$ into $\lbrace 1, 2 \rbrace$ and $\lbrace 3, 4 \rbrace$. Likewise the centraliser of $(1\,3)(2\,4)$ is the set of permutations preserving the splitting into $\lbrace 1, 3 \rbrace$ and $\lbrace 2, 4 \rbrace$. An element commuting with every element of $V$ preserves both splittings. Of the $8$ permutations preserving $\lbrace 1, 2 \rbrace$, $\lbrace 3, 4 \rbrace$, listed in the answer for $N_{S_4}(W)$ below, exactly $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$ also preserve $\lbrace 1, 3 \rbrace$, $\lbrace 2, 4 \rbrace$: the transpositions $(1\,2)$ and $(3\,4)$ send $\lbrace 1, 3 \rbrace$ to $\lbrace 2, 3 \rbrace$ and $\lbrace 1, 4 \rbrace$, and the $4$-cycles $(1\,3\,2\,4)$ and $(1\,4\,2\,3)$ send it to $\lbrace 3, 2 \rbrace$ and $\lbrace 4, 1 \rbrace$. So $C_{S_4}(V) \subseteq V$, and $V$ is abelian, so $C_{S_4}(V) = V$. The quotient has order $24/4 = 6$.

By [[grp.homs.n-over-c]], $N/C$ embeds in $\mathrm{Aut}(V)$. An automorphism of $V$ fixes $e$ and permutes the three other elements, and it is determined by that permutation, so $\mathrm{Aut}(V)$ has at most $3! = 6$ elements. The embedded copy of $N/C$ already has $6$. So $\mathrm{Aut}(V)$ has exactly $6$ elements and every one of them is conjugation by some permutation.

*$W$.* Conjugating $W$ by $\sigma$ gives $\lbrace e, (\sigma 1\, \sigma 2), (\sigma 3\, \sigma 4), (\sigma 1\, \sigma 2)(\sigma 3\, \sigma 4) \rbrace$, which is $W$ exactly when $\sigma$ preserves the splitting $\lbrace 1, 2 \rbrace$, $\lbrace 3, 4 \rbrace$. Those are the $8$ permutations listed. An element commuting with $(1\,2)$ maps $\lbrace 1, 2 \rbrace$ to itself, so its centraliser has the $4$ elements of $W$ ($24/6 = 4$, as the class of $(1\,2)$ has $6$ elements); $W$ is abelian, so $C_{S_4}(W) = W$, and the quotient has order $2$. Conjugation by $(1\,3)(2\,4)$ sends $(1\,2) \mapsto (3\,4)$, $(3\,4) \mapsto (1\,2)$ and $(1\,2)(3\,4)$ to itself. No element can move $(1\,2)(3\,4)$ to $(1\,2)$, because conjugation keeps cycle type. So only $2$ of the $6$ automorphisms of $W$ are obtained.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.conjugate-by-relabelling]].

**Where else.** The same map to $\mathrm{Aut}(V)$ gives the homomorphism $S_4 \to S_3$ with kernel $V$, so $S_4/V \cong S_3$. The bound by $|\mathrm{Aut}(H)|$ can force a normal subgroup to be central: if $H$ is normal of order $2$, then $N_G(H) = G$ and $\mathrm{Aut}(H)$ is trivial, so $G/C_G(H)$ is trivial and $H$ lies in the centre. In [[grp.sylow.order-pq]] the same map, from a subgroup of order $p$ to the automorphisms of a normal subgroup of order $q$, can be non-trivial only when $p$ divides $q - 1$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.13 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 13.** Let $D = \langle (1\,2\,3\,4), (1\,3) \rangle$, the subgroup of $S_4$ of order $8$ with elements $e$, $(1\,2\,3\,4)$, $(1\,3)(2\,4)$, $(1\,4\,3\,2)$, $(1\,3)$, $(2\,4)$, $(1\,2)(3\,4)$, $(1\,4)(2\,3)$. Find every subgroup $H$ of $S_4$ with $N_{S_4}(H) = D$.

<details>
<summary>Solution</summary>

**Answer.** Four subgroups: $\langle (1\,3)(2\,4) \rangle$, $\langle (1\,2\,3\,4) \rangle$, $\lbrace e, (1\,3), (2\,4), (1\,3)(2\,4) \rbrace$ and $D$ itself.

*Narrowing down.* If $N_{S_4}(H) = D$ then $H \le D$ and $H$ is normal in $D$ (Exercise 8). So only the normal subgroups of $D$ are candidates. Write $r = (1\,2\,3\,4)$ and $s = (1\,3)$; then $D$ is a dihedral group of order $8$, with $r^2 = (1\,3)(2\,4)$, $r^2 s = (2\,4)$, $rs = (1\,4)(2\,3)$ and $r^3 s = (1\,2)(3\,4)$. Its normal subgroups are $\lbrace e \rbrace$, $\langle r^2 \rangle$ (its centre), the three subgroups of index $2$, namely $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$, and $D$ itself, as on the data sheet [[grp.zoo.d4]]. To see that the list is complete, find every subgroup of $D$. Its elements are the rotations $e, r, r^2, r^3$ and the four reflections $r^i s$, each of order $2$; and $r^i s \cdot r^j s = r^i (s r^j s^{-1}) = r^{i-j}$, since $s = s^{-1}$.

- *Order $2$.* Generated by an element of order $2$: $r^2$ or a reflection. $\langle r^2 \rangle$ is normal, because $r^2$ commutes with $r$ and with $s$ ($s r^2 s^{-1} = r^{-2} = r^2$). A subgroup generated by a reflection has $2$ conjugates in $D$, by [[grp.actions.eg-reflection-subgroups-of-dihedral]] with $n = 4$, so it is not normal.
- *Order $4$.* Each has index $2$ and so is normal ([[grp.cosets.index-two-normal]]). One containing $r$ or $r^3 = r^{-1}$ is $\langle r \rangle$. One containing neither has its three non-identity elements among $r^2$ and the reflections, so it holds at least two reflections $r^i s \ne r^j s$, and with them their product $r^{i-j}$, a rotation other than $e$, which must be $r^2$. So $j = i + 2$, and the subgroup is $\lbrace e, r^2, r^i s, r^{i+2} s \rbrace$: for $i$ even, $\lbrace e, r^2, s, r^2 s \rbrace$; for $i$ odd, $\lbrace e, r^2, rs, r^3 s \rbrace$. Both sets are closed under products, by the same formula.
- *Orders $1$ and $8$.* $\lbrace e \rbrace$ and $D$.

*Testing each candidate.* The normaliser of each candidate contains $D$, so it has order $8$ or $24$, and it is $D$ exactly when the candidate is not normal in $S_4$.

- $\lbrace e \rbrace$: normal in $S_4$. Rejected.
- $\lbrace e, r^2, rs, r^3 s \rbrace = V$, the identity with the three elements of cycle type $(2,2)$: normal in $S_4$. Rejected.
- $\langle (1\,3)(2\,4) \rangle$: conjugation by $(1\,2)$ gives $\langle (2\,3)(1\,4) \rangle$, a different subgroup. Kept.
- $\langle (1\,2\,3\,4) \rangle$: conjugation by $(1\,2)$ gives $\langle (2\,1\,3\,4) \rangle = \langle (1\,3\,4\,2) \rangle$, and $(1\,3\,4\,2) \notin D$. Kept.
- $\lbrace e, (1\,3), (2\,4), (1\,3)(2\,4) \rbrace$: conjugation by $(1\,2)$ gives $\lbrace e, (2\,3), (1\,4), (1\,4)(2\,3) \rbrace$, a different subgroup. Kept.
- $D$: conjugation by $(1\,2)$ sends $r$ to $(1\,3\,4\,2) \notin D$. Kept.

**Techniques.** [[tech.interpret-the-fixed-points]], [[tech.conjugate-by-relabelling]].

**Where else.** That $D$ is its own normaliser comes from a count: $D$ is a Sylow $2$-subgroup of $S_4$ with $3$ conjugates (Exercise 15), so $|N_{S_4}(D)| = 24/3 = 8 = |D|$; counting the Sylow subgroups by the index of a normaliser is [[grp.sylow.counting]]. It is consistent with [[grp.sylow.normaliser-self-normalising]], but not an instance of it: that theorem says $N_G(N_G(P)) = N_G(P)$, not $N_G(P) = P$. The list of normal subgroups of $D_4$ is on the data sheet [[grp.zoo.d4]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.14 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 14.** Let $H \le G$ and $g \in G$ with $gHg^{-1} \subseteq H$. Prove that $gHg^{-1} = H$ in each of the following cases.

(a) $H$ is finite.
(b) $g$ has finite order.
(c) $[G : H]$ is finite.

(d) Find a witness, with $G$ a group of invertible $2 \times 2$ rational matrices, that the conclusion can fail when none of (a), (b), (c) holds.

<details>
<summary>Solution</summary>

(a) By part 1 of [[grp.actions.conjugation-on-subgroups]], $|gHg^{-1}| = |H|$. A subset of a finite set with as many elements as the set is the whole set.

(b) Let $g^m = e$ with $m \ge 1$. Conjugation by $g$ keeps inclusions: if $A \subseteq B$ then $gAg^{-1} \subseteq gBg^{-1}$. Applying this to $gHg^{-1} \subseteq H$ again and again gives

$$H = g^m H g^{-m} \subseteq g^{m-1} H g^{-(m-1)} \subseteq \cdots \subseteq gHg^{-1} \subseteq H ,$$

where the second axiom of the action of [[grp.actions.conjugation-on-subgroups]] identifies $g(g^jHg^{-j})g^{-1}$ with $g^{j+1}Hg^{-(j+1)}$. The chain begins and ends with $H$, so every inclusion is an equality.

(c) Conjugation by $g$ is an automorphism of $G$, so it carries the left cosets of $H$ bijectively to the left cosets of $gHg^{-1}$: $aH \mapsto gaHg^{-1} = (gag^{-1})(gHg^{-1})$. So $[G : gHg^{-1}] = [G : H]$, which is finite. Since $gHg^{-1} \le H \le G$, the index is multiplicative ([[grp.cosets.index-multiplicative]]): $[G : gHg^{-1}] = [G : H]\,[H : gHg^{-1}]$. So $[H : gHg^{-1}] = 1$ and $gHg^{-1} = H$.

(d) Let $G$ be the group of invertible $2 \times 2$ rational matrices, $H$ the set of matrices with rows $(1, m)$ and $(0, 1)$ for $m \in \mathbb{Z}$, and $g$ the diagonal matrix with entries $2, 1$. Multiplying out, $g$ times the matrix with rows $(1, m)$, $(0, 1)$ times $g^{-1}$ is the matrix with rows $(1, 2m)$, $(0, 1)$. So $gHg^{-1}$ is the set of such matrices with even upper right entry, a proper part of $H$. Here $H$ is infinite, $g$ has infinite order, and $H$ has infinite index (its cosets $aH$ for $a$ diagonal with entries $q, 1$, $q$ a positive rational, are all distinct).

**Techniques.** [[tech.compare-sizes-to-force-equality]], [[tech.test-against-infinite-groups]], [[tech.realise-inside-a-concrete-group]].

**Where else.** Part (d) is [[grp.actions.false-conjugate-inside-means-normalises]] in matrix form; the group of affine maps used there is the group of these matrices with second row $(0, 1)$. One inclusion suffices in the definition of a normal subgroup ([[grp.cosets.normal-subgroup]]) for a different reason, which works for infinite $H$ too: there the inclusion is assumed for $g^{-1}$ as well, and $g^{-1}Hg \subseteq H$, conjugated by $g$, gives $H \subseteq gHg^{-1}$ (see [[grp.actions.false-conjugate-inside-means-normalises]]). The argument of (a) works one element $g$ at a time, and only for finite $H$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.15 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 15.** Take as known that $S_4$ has exactly $30$ subgroups: one of order $1$, nine of order $2$, four of order $3$, seven of order $4$, four of order $6$, three of order $8$, one of order $12$ and one of order $24$. Sort them into conjugacy classes of subgroups. For each class give a representative, the number of subgroups in it and the order of their normaliser.

<details>
<summary>Solution</summary>

**Answer.** Eleven classes.

| Order | Representative | Subgroups in the class | Order of the normaliser |
|---|---|---|---|
| $1$ | $\lbrace e \rbrace$ | $1$ | $24$ |
| $2$ | $\langle (1\,2) \rangle$ | $6$ | $4$ |
| $2$ | $\langle (1\,2)(3\,4) \rangle$ | $3$ | $8$ |
| $3$ | $\langle (1\,2\,3) \rangle$ | $4$ | $6$ |
| $4$ | $\langle (1\,2\,3\,4) \rangle$ | $3$ | $8$ |
| $4$ | $V$, the identity and the three elements of type $(2,2)$ | $1$ | $24$ |
| $4$ | $W = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$ | $3$ | $8$ |
| $6$ | the permutations fixing $4$ | $4$ | $6$ |
| $8$ | $D = \langle (1\,2\,3\,4), (1\,3) \rangle$ | $3$ | $8$ |
| $12$ | $A_4$ | $1$ | $24$ |
| $24$ | $S_4$ | $1$ | $24$ |

In each row the normaliser's order is $24$ divided by the number of subgroups in the class ([[grp.actions.number-of-conjugates]]); so it suffices to find the classes. Conjugation keeps the order of a subgroup and the cycle types of its elements ([[grp.permutations.conjugacy-is-cycle-type]]), and conjugating a generator conjugates the subgroup it generates.

- *Orders $1$, $12$, $24$.* One subgroup of each order, so each is fixed.
- *Order $2$.* Generated by an element of order $2$: one of $6$ transpositions or one of $3$ elements of type $(2,2)$. Elements of one type are all conjugate and elements of different types are not, so there are two classes, of $6$ and $3$.
- *Order $3$.* Generated by $3$-cycles, all conjugate: one class of $4$ (Exercise 1).
- *Order $4$.* The $6$ four-cycles give $3$ cyclic subgroups (each holds a $4$-cycle and its inverse), all conjugate. The other $4$ subgroups have no element of order $4$. $V$ is one of them and is normal. Conjugating $W$ by $\sigma$ gives $\lbrace e, (\sigma 1\,\sigma 2), (\sigma 3\,\sigma 4), (\sigma 1\,\sigma 2)(\sigma 3\,\sigma 4) \rbrace$, one for each of the $3$ ways of splitting the four points into two pairs. That accounts for $1 + 3 = 4$. Cyclic and non-cyclic subgroups are not conjugate, and $V$, having no transposition, is not conjugate to $W$. So three classes, of $3$, $1$ and $3$.
- *Order $6$.* The permutations fixing a point $d$ form a subgroup of order $6$, and the four points give four different ones; that is all four. They are the stabilisers of the four points under the natural action, which is transitive, so they are conjugate ([[grp.actions.stabilisers-conjugate]]): one class of $4$.
- *Order $8$.* $D$ is one. Conjugating by $(1\,2)$ sends $(1\,2\,3\,4)$ to $(1\,3\,4\,2) \notin D$, so $D$ has more than one conjugate; the number of conjugates divides $[S_4 : D] = 3$, so it is $3$, and all three subgroups of order $8$ form one class.

Eleven classes, with $1 + 6 + 3 + 4 + 3 + 1 + 3 + 4 + 3 + 1 + 1 = 30$.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]], [[tech.conjugate-by-relabelling]].

**Where else.** The three subgroups of order $8$ are the Sylow $2$-subgroups of $S_4$, and their being conjugate is an instance of [[grp.sylow.conjugacy]]. The pair $V$, $W$ is [[grp.actions.false-isomorphic-subgroups-are-conjugate]]. The data sheet [[grp.zoo.s4]] lists the same classes.

</details>

<!-- unit: kind=exercise id=x.grp.actions.subgroups-and-subsets.16 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 16.** For $n \ge 3$ number the points acted on by $S_n$ as $0, 1, \dots, n-1$, read as residues modulo $n$, and let $c = (0\,1\,2\,\cdots\,n-1)$, so that $c(i) = i + 1$.

(a) Find the order of $N_{S_n}(\langle c \rangle)$ for $n = 3, 4, 5, 6, 7$.
(b) Guess a formula for the order in terms of $n$.
(c) Prove it, and describe the elements of the normaliser.

<details>
<summary>Solution</summary>

(a) The orders are $6, 8, 20, 12, 42$. For example, for $n = 5$ this is Exercise 4: the normaliser of a subgroup of order $5$ in $S_5$ has order $20$.

(b) The numbers are $3 \cdot 2$, $4 \cdot 2$, $5 \cdot 4$, $6 \cdot 2$, $7 \cdot 6$: the order is $n\,\varphi(n)$, where $\varphi(n)$ is the number of residues modulo $n$ prime to $n$.

(c) *By counting conjugates.* The power $c^j$ sends $i$ to $i + j$. It is an $n$-cycle exactly when $\gcd(j, n) = 1$: then repeatedly adding $j$ reaches every residue, and otherwise its order $n / \gcd(j,n)$ is less than $n$. So $\langle c \rangle$ contains exactly $\varphi(n)$ of the $(n-1)!$ $n$-cycles of $S_n$. The same holds for $\langle d \rangle$ for every $n$-cycle $d$: $d = \tau c \tau^{-1}$ for some $\tau$, since all $n$-cycles are conjugate ([[grp.permutations.conjugacy-is-cycle-type]]), so $\langle d \rangle = \tau \langle c \rangle \tau^{-1}$, and conjugation by $\tau$ is a bijection of $S_n$ that keeps cycle types. Two such subgroups that share an $n$-cycle $d'$ both equal $\langle d' \rangle$, since each contains it and all three have order $n$. So the $(n-1)!$ $n$-cycles fall into disjoint groups of $\varphi(n)$, one for each subgroup, and the subgroups generated by $n$-cycles number $(n-1)!/\varphi(n)$. They are all conjugate, since all $n$-cycles are ([[grp.permutations.conjugacy-is-cycle-type]]). By [[grp.actions.number-of-conjugates]],

$$|N_{S_n}(\langle c \rangle)| = \frac{n!}{(n-1)!/\varphi(n)} = n\,\varphi(n) .$$

*By describing the elements.* A permutation $\sigma$ normalises $\langle c \rangle$ exactly when $\sigma c \sigma^{-1}$ lies in $\langle c \rangle$: the conjugate $\sigma \langle c \rangle \sigma^{-1}$ is $\langle \sigma c \sigma^{-1} \rangle$, because conjugation by $\sigma$ is a homomorphism, and it has order $n$ like $\langle c \rangle$, so it equals $\langle c \rangle$ exactly when it lies inside, that is when $\sigma c \sigma^{-1} \in \langle c \rangle$. The element $\sigma c \sigma^{-1}$ is an $n$-cycle, so it is $c^a$ with $\gcd(a, n) = 1$. Now $\sigma c \sigma^{-1} = c^a$ means $\sigma(i + 1) = \sigma(i) + a$ for every $i$, and by induction on $i$ that says $\sigma(i) = ai + b$ with $b = \sigma(0)$. Conversely, for $a$ prime to $n$ and any $b$, the map $i \mapsto ai + b$ is a bijection of the residues (its inverse is $i \mapsto a'(i - b)$ with $aa' \equiv 1$) and it satisfies $\sigma(i+1) = \sigma(i) + a$. So the normaliser is the group of maps $i \mapsto ai + b$ with $a$ prime to $n$: $\varphi(n)$ choices of $a$ and $n$ of $b$, again $n\varphi(n)$. The stabiliser of the point $0$ in it is the set of maps $i \mapsto ai$, of order $\varphi(n)$, and the orbit of $0$ is everything, which is a third count: $n \cdot \varphi(n)$.

*What else a reader might find.* For $n = 3$ the normaliser is all of $S_3$, and for $n = 4$ it is a dihedral group of order $8$. The centraliser of $c$ is $\langle c \rangle$ itself (the class of $c$ has $(n-1)!$ elements, so the centraliser has order $n$), so [[grp.homs.n-over-c]] gives an embedding of the quotient, of order $\varphi(n)$, into $\mathrm{Aut}(C_n)$, which has order $\varphi(n)$: every automorphism of $C_n$ is realised by conjugation in $S_n$. For $n = p$ prime the normaliser has order $p(p-1)$; for $p = 5$ it is the group of order $20$ of Exercise 4.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]], [[tech.compute-order-by-orbit-and-stabiliser]], [[tech.realise-inside-a-concrete-group]].

**Where else.** The maps $i \mapsto ai + b$ modulo $n$ are the residue-class version of the affine maps of the line in [[grp.actions.false-conjugate-inside-means-normalises]]. That $\mathrm{Aut}(C_n)$ has order $\varphi(n)$ is [[grp.homs.aut-of-cyclic]], and the groups $(\mathbb{Z}/n)^{\times}$ are on the data sheet [[grp.zoo.units-mod-n]].

</details>

## Techniques in this lesson

**[[tech.act-by-conjugation-on-subgroups]]: let the group act by conjugation on a family of its subgroups.** The stabiliser of $H$ is $N_G(H)$, so the number of conjugates is $[G : N_G(H)]$. Used in both proofs of [[grp.actions.number-of-conjugates]] and in Exercises 1, 4, 7, 15 and 16. Where else: [[grp.sylow.counting]] (the Sylow subgroups as one orbit), [[grp.pgroups.counting-subgroups]], [[grp.sylow.no-simple-below-60]].

**[[tech.act-on-subsets-of-fixed-size]]: let the group act by left translation on its subsets of one size.** The stabiliser of a subset has order dividing its size. Used in Exercise 10, where the stabilisers are forced to be trivial. Where else: Wielandt's proof of [[grp.sylow.existence]].

**[[tech.act-on-itself-by-translation]]: let a group act on itself by left multiplication, which is free.** Used in Proof B of [[grp.actions.stabiliser-of-subset-under-translation]]: the stabiliser $K$ acts on $S$ by left multiplication with trivial stabilisers, and its orbits are the right cosets $Ks$. Where else: [[grp.permutations.cayley]]; [[grp.actions.coset-action]].

**[[tech.interpret-the-fixed-points]]: say what a fixed point means.** A subgroup fixed by conjugation is a normal subgroup (part 5 of [[grp.actions.conjugation-on-subgroups]]). Used in Exercise 11, where every subgroup of $Q_8$ is a fixed point, and in Exercise 13, where a subgroup of $D$ is a candidate exactly when $D$ fixes it. Where else: [[grp.actions.class-equation]] (an element fixed by conjugation is central); [[grp.pgroups.normalisers-grow]].

**[[tech.restrict-the-action-to-a-subgroup]]: let only a subgroup act.** Used in Exercise 4(b), where the stabiliser of $P$ in $A_5$ is $A_5 \cap N_{S_5}(P)$, and in Exercise 6(b), where an orbit of $D_4$ on subgroups breaks into two orbits of an abelian subgroup. Where else: [[grp.sylow.conjugacy]]; [[grp.permutations.class-splitting-in-an]].

**[[tech.measure-the-failure-with-a-subgroup]]: record how far a property fails by a subgroup.** The normaliser measures how far $H$ is from normal: it is the largest subgroup in which $H$ is normal (Exercise 8), it is $G$ exactly when $H$ is normal, and its index counts the conjugates. Where else: the centre and the centraliser for commutativity ([[grp.cosets.centre]]); the core of a subgroup ([[grp.cosets.core]]).

**[[tech.compute-order-by-orbit-and-stabiliser]]: find a transitive action, count the points and one stabiliser.** Used in Exercise 4, where the normaliser of a subgroup of order $5$ acts transitively on the five points with a stabiliser of order $4$, and in Exercise 16 for the normaliser of $\langle c \rangle$. Where else: the rotations of the cube in [[grp.actions.eg-cube-rotations]]; [[grp.linear.order-of-gl]].

**[[tech.test-against-infinite-groups]]: check a statement proved by counting in an infinite group.** Used in [[grp.actions.false-conjugate-inside-means-normalises]] and Exercise 14(d), where one inclusion of a subgroup in its conjugate fails to give equality. Where else: [[grp.actions.eg-translations-of-the-line]]; the remark on $GL_n(\mathbb{C})$ in [[x.grp.actions.orbit-stabiliser.09]].

**[[tech.conjugate-by-relabelling]]: conjugate a cycle by applying the permutation to its entries.** Used in Exercises 1, 4, 12, 13 and 15, and in the pair. Where else: [[grp.permutations.conjugacy-is-cycle-type]]; [[x.grp.actions.orbit-stabiliser.13]].

**[[tech.act-on-normal-subgroup-by-automorphisms]]: map the normaliser of $H$ to $\mathrm{Aut}(H)$ by conjugation.** Used in Exercise 12. Where else: [[grp.homs.n-over-c]]; [[grp.sylow.order-pq]].

**[[tech.combine-all-conjugates]]: intersect all the conjugates of a subgroup.** Used in Exercise 7, where the kernel of the action on conjugates is the intersection of the conjugates of the normaliser. Where else: [[grp.cosets.core]]; [[grp.actions.n-factorial]].

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion and let the count give equality.** Used in Exercise 1 (six elements of a normaliser of order six) and Exercise 14(a). Where else: [[x.grp.actions.orbit-stabiliser.03]]; [[grp.cosets.index-two-normal]].

**[[tech.search-the-small-groups-first]]: test a statement on $S_3$, $D_4$, $Q_8$ and the other small groups.** Used in Exercises 3, 6 and 11. Where else: [[grp.zoo.counterexamples]].

**[[tech.realise-inside-a-concrete-group]]: model a group by matrices or affine maps.** Used in [[grp.actions.false-conjugate-inside-means-normalises]], Exercise 14(d) and Exercise 16. Where else: [[grp.zoo.f20]]; [[grp.zoo.euclidean-plane]].

Exercises 2, 5 and 9 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the results use.** The theorem on conjugation of subgroups is the general theory of an action ([[grp.actions.action]], [[grp.actions.stabilisers-conjugate]]) read off for one action, together with the fact that conjugation by a fixed element is an automorphism. The count of conjugates is statement 1 of [[grp.actions.orbit-stabiliser]] for that action, and its divisibility statements come from [[grp.cosets.lagrange]] and [[grp.cosets.index-multiplicative]] applied to the chain $H \le N_G(H) \le G$. The theorem on translation uses only the partition of $G$ into right cosets, or, in Proof B, the orbit–stabiliser theorem for a free action.
- **What they are the same idea as.** The size of a conjugacy class of elements is the index of a centraliser; the number of conjugates of a subgroup is the index of a normaliser. Both are orbit–stabiliser for a conjugation action, the first on elements and the second on subgroups, and the action on subsets by conjugation contains both ([[grp.actions.class-equation]]). The stabiliser of a coset $gH$ under translation being $gHg^{-1}$ (Exercise 2) is the same fact as in the action on cosets ([[grp.actions.coset-action]]).
- **What uses them.** The Sylow theorems: the number of Sylow $p$-subgroups is the index of the normaliser of one of them ([[grp.sylow.counting]]), and Wielandt's proof of [[grp.sylow.existence]] lets $G$ act by translation on its subsets of size $p^k$ and uses the theorem on translation. The embedding $N_G(H)/C_G(H) \to \mathrm{Aut}(H)$ ([[grp.homs.n-over-c]]) is defined on $N_G(H)$ because that is the stabiliser of $H$. That the conjugates of a proper subgroup cannot cover a finite group ([[grp.actions.union-of-conjugates]], first met as [[x.grp.actions.orbit-stabiliser.09]]) starts from the count of conjugates proved here. The cosets of $H$ fixed by $H$ are those inside $N_G(H)$ ([[grp.actions.cosets-fixed-by-a-subgroup]]), which is how normalisers enter the fixed-point congruence for groups of prime power order ([[grp.actions.fixed-point-congruence]], [[grp.pgroups.normalisers-grow]]).
- **What they are easily confused with.** The number of conjugates is the index of the normaliser, not of $H$; the normaliser need not be normal; isomorphic subgroups need not be conjugate; one inclusion $gHg^{-1} \subseteq H$ is not normalising when $H$ is infinite; an infinite group can be the union of the conjugates of a proper subgroup; the stabiliser of a subset under translation need not have the subset's size; and the divisibility of the theorem on translation fails for conjugation. Each is a false statement above with a witness. Normality is not transitive (Exercise 6).
- **What generalises them.** Any action of $G$ on a set $X$ induces actions on the subsets of $X$ of each size, $g \cdot S = \lbrace g \cdot x : x \in S \rbrace$; the action on subsets of $G$ by translation is the case of the action of $G$ on itself. No connection was looked for outside group theory.

## Check record

**Round 1.** On 5 December 2026 one attacker, given only this file, read every unit and re-derived every proof, every solution, the pair, the example on $D_n$ and the witnesses of all seven false statements by hand. With its own brute-force script it recomputed all $30$ subgroups of $S_4$ and the $11$ classes of Exercise 15 with their sizes and normalisers; the answer of Exercise 13; $N_{S_4}(W)$, $C_{S_4}(W)$ and $C_{S_4}(V)$; the orders $n\varphi(n)$ for $n = 3$ to $8$; the normalisers, generators and conjugation of Exercise 4; the orbit sizes $3, 3, 3, 6$ and the two products of the example on $S_3$; and the divisibility of Exercise 10 for $n < 60$. It found no false step in any main proof. It raised 19 objections: 2 errors, 2 gaps, 3 unclear, 12 nits. Both errors were in commentary, one in the *Where else* of an exercise and one in the section on techniques; no statement, proof, witness or stated answer was found wrong. All 19 were checked against the text and the mathematics, found correct, and accepted; each is fixed or answered below. None is open and no unit is disputed.

**The objections of round 1, and what was done about each.**

1. [[x.grp.actions.subgroups-and-subsets.14]], *Where else*, error. It said that the argument of (a), which compares the sizes of $gHg^{-1}$ and $H$, is why one inclusion suffices in the definition of a normal subgroup. That argument needs $H$ finite, while one inclusion suffices for every $H$: the inclusion is assumed for $g^{-1}$ too, and $g^{-1}Hg \subseteq H$ conjugated by $g$ gives $H \subseteq gHg^{-1}$. The sentence contradicted [[grp.actions.false-conjugate-inside-means-normalises]], which gives the right reason. Fixed: the sentence now gives that reason, cites the false statement, and says that the argument of (a) works one element at a time and only for finite $H$.
2. Section "Techniques in this lesson", the entry [[tech.interpret-the-fixed-points]], about [[x.grp.actions.subgroups-and-subsets.13]], error (minor). "A subgroup is a candidate exactly when $D$ fixes it" is false: $D$ fixes $V$, $A_4$ and $S_4$ under conjugation, and $A_4$ and $S_4$ are not candidates. The candidates are the subgroups of $D$ that $D$ fixes. Fixed: "a subgroup of $D$ is a candidate exactly when $D$ fixes it".
3. [[x.grp.actions.subgroups-and-subsets.13]], gap. The list of the normal subgroups of $D \cong D_4$ was cited from [[grp.zoo.d4]], which was not in `assumes`, and the text showed only that the reflection subgroups are not normal; the completeness of the list, and so the answer "exactly four", rested on it. Fixed both ways: the solution now finds every subgroup of $D$ from the formula $r^i s \cdot r^j s = r^{i-j}$ (order $2$: $\langle r^2 \rangle$, central, and four reflection subgroups, each with $2$ conjugates; order $4$: $\langle r \rangle$, or a subgroup with two reflections whose product must be $r^2$, which gives the two Klein subgroups; every subgroup of order $4$ normal by index $2$), and [[grp.zoo.d4]] is in `assumes` with a reason. The script asserts the product formula, the ten subgroups of $D$ by order, the normal ones of order $2$, the conjugates of each reflection subgroup and the three subgroups of order $4$.
4. [[x.grp.actions.subgroups-and-subsets.07]], part (b), gap. It used the first isomorphism theorem and cited [[grp.actions.quotient-acts-faithfully]], neither in `assumes`. Fixed: [[grp.actions.quotient-acts-faithfully]] is now in `assumes` with the reason "Exercise 7(b)", and (b) cites it as the fact that the kernel of an action on $n$ points has index dividing $n!$, with the isomorphism to the image named as that unit's reason; the reason for [[grp.cosets.lagrange]] in `assumes` now mentions Exercise 7(b).
5. [[x.grp.actions.subgroups-and-subsets.07]], part (c), last sentence, unclear. It said that with $n = 2$ a non-abelian simple group never has a subgroup with exactly two conjugates, "which is also (a)"; but (c) needs $G$ finite, and (a) proves more. Fixed: the sentence now says that (a) shows that no simple group, finite or infinite, has such a subgroup, and gives the reason: the normal subgroup of index $2$ would be trivial, so $|G| = 2$, and then every subgroup has one conjugate.
6. [[x.grp.actions.subgroups-and-subsets.12]], the part on $V$, unclear. "A permutation preserving both splittings is in $V$, as the listed elements show" pointed to no list of the permutations preserving the second splitting. Fixed: the solution now says that of the $8$ permutations preserving $\lbrace 1,2 \rbrace$, $\lbrace 3,4 \rbrace$ (the answer for $N_{S_4}(W)$), exactly the four elements of $V$ also preserve $\lbrace 1,3 \rbrace$, $\lbrace 2,4 \rbrace$, and gives where the other four send $\lbrace 1, 3 \rbrace$. The script asserts both centralisers as sets preserving a splitting, the intersection, and the four images.
7. [[x.grp.actions.subgroups-and-subsets.12]], *Where else*, unclear. It credited [[grp.actions.class-equation]] with using the bound by $|\mathrm{Aut}(H)|$, which it does not. Fixed: the citation is dropped; the sentence now proves its one example (a normal subgroup of order $2$ is central, since its automorphism group is trivial) and describes truly what [[grp.sylow.order-pq]] does with the same map: the action of a subgroup of order $p$ on a normal subgroup of order $q$ can be non-trivial only when $p$ divides $q - 1$.
8. Front matter, `assumes` entry [[grp.cosets.centraliser]], nit. Its reason said that Exercise 12 uses that the normaliser of a subgroup of order $2$ is a centraliser, which it does not. Fixed: the reason now names the example on dihedral groups for that fact, and Exercises 12 and 16 for centralisers of subgroups and elements.
9. Front matter, `assumes` entry [[grp.cosets.index-two-normal]], nit. Exercise 11(b) used it without citing it. Fixed: 11(b) cites it, and the reason names Exercises 6, 7, 11 and 13 (Exercise 13 uses it in the new argument of objection 3).
10. Front matter, nit. [[grp.actions.orbit]] and [[grp.actions.stabiliser]] were cited by proofs but were not in `assumes`. Fixed: both are added, with the proof that uses each.
11. [[grp.actions.pair-s3-and-a4-on-subgroups]], Case 2, nit. The row "the $3$ elements of the subgroup itself" had no reason, and the bound "no more than $12/3 = 4$" used the orbit–stabiliser relation that the prompt asks the reader to find. Fixed: both rows now have direct reasons. For $\langle (1\,2\,3) \rangle$, an element carries it to itself exactly when it fixes $4$, and the elements of $A_4$ fixing $4$ are the three of the subgroup. For $\langle (1\,2)(3\,4) \rangle$, the elements of $V$ carry it to itself because $V$ is abelian, $A_4$ is the disjoint union of $V$, $tV$ and $t^2 V$, and the elements of $tV$ and $t^2 V$ carry $(1\,2)(3\,4)$ to $(1\,4)(2\,3)$ and $(1\,3)(2\,4)$. The script asserts each of these.
12. [[grp.actions.action-on-subsets]], nit. "Right translation $S \mapsto Sa$ is not a left action" is false for abelian $G$. Fixed: it is now a left action only when $G$ is abelian; [[grp.actions.action-on-subsets.proof-check-the-axioms]] now proves both directions (take $S = \lbrace e \rbrace$ when $ab \ne ba$).
13. [[x.grp.actions.subgroups-and-subsets.02]], closing paragraph, nit. "The largest size allowed by" the theorem on translation applies only to finite $H$. Fixed: the paragraph begins "If $H$ is finite".
14. [[x.grp.actions.subgroups-and-subsets.16]], part (c), nit. Two steps were unstated: that every subgroup generated by an $n$-cycle holds exactly $\varphi(n)$ $n$-cycles, and two such subgroups sharing one are equal; and that $\sigma\langle c \rangle\sigma^{-1} = \langle \sigma c \sigma^{-1} \rangle$, which with equal orders gives the criterion for normalising. Fixed: both are now stated with reasons (the first by conjugacy of $n$-cycles, the second because conjugation is a homomorphism). The script asserts, for $n = 3$ to $7$, that the $n$-cycles fall into blocks of $\varphi(n)$, one block per subgroup, and the criterion.
15. [[x.grp.actions.subgroups-and-subsets.13]], *Where else*, nit. "That $D$ is its own normaliser is the case of [[grp.sylow.normaliser-self-normalising]]" was wrong: that theorem says $N(N(P)) = N(P)$, not $N(P) = P$. Fixed: the sentence now derives $N_{S_4}(D) = D$ from the count of $3$ conjugates, cites [[grp.sylow.counting]] for counting Sylow subgroups that way, and says the fact is consistent with the other theorem but not an instance of it.
16. [[x.grp.actions.subgroups-and-subsets.03]], *Where else*, nit. The formula $H \cap G_x$ reused the letter $H$ for the restricting subgroup. Fixed: in the exercise's letters, $N_K(H) = K \cap G_H$.
17. The `script` marks on [[x.grp.actions.subgroups-and-subsets.10]] and [[x.grp.actions.subgroups-and-subsets.14]], both of form `prove`, nit. The marks could suggest that the proofs were checked. Answered: by section 8 of FORMAT.md, `script` says that every concrete claim of a unit is asserted, not that its proof is, and the format has no finer mark; the proofs of both rest on the attack. To make the mark true for every concrete claim, the script now also asserts, for Exercise 10(c), the stabiliser and orbit of $\lbrace 0, 2 \rbrace$ in $\mathbb{Z}/4$, and, for Exercise 14(d), that $g^k = \mathrm{diag}(2^k, 1) \ne I$ for $1 \le k < 20$ and that $\mathrm{diag}(q,1)^{-1}\mathrm{diag}(q',1) = \mathrm{diag}(q'/q, 1)$, which lies in $H$ only when $q' = q$. The paragraph on the script below says which parts are proofs.
18. [[grp.actions.false-isomorphic-subgroups-are-conjugate]], nit. An abelian witness is simpler than $D_4$. Fixed: the unit now adds it, the three subgroups of order $2$ of $V$ taken as a group on its own, which are isomorphic and, $V$ being abelian, not conjugate; the script asserts this and the $D_4$ witness.
19. [[grp.actions.false-no-group-is-a-union-of-conjugates]], nit. "$B$ has infinitely many conjugates" was asserted without reason and is not needed. Fixed: the claim is dropped; the sentence now says only that $B$ and its conjugates are infinite, so the count gives no bound.

**Round 2.** After round 1 the text of thirteen units changed: [[grp.actions.pair-s3-and-a4-on-subgroups]], [[grp.actions.action-on-subsets]], [[grp.actions.action-on-subsets.proof-check-the-axioms]], [[grp.actions.false-isomorphic-subgroups-are-conjugate]], [[grp.actions.false-no-group-is-a-union-of-conjugates]] and Exercises 2, 3, 7, 11, 12, 13, 14 and 16; so did the front matter and the section "Techniques in this lesson". On 5 December 2026 a second attacker, not the first, examined those thirteen units, the entry [[tech.interpret-the-fixed-points]] in that section and this Check record. It re-derived each proof and solution by hand, and with its own brute-force script recomputed the subgroups of $S_3$, $A_4$ and $S_4$ with their orbits and normalisers, the conjugations and stabilisers named in the changed units, $N$ and $C$ of $V$ and $W$, the elements of $D$ and the four subgroups of $S_4$ with normaliser $D$, and $n\varphi(n)$ for $n = 3$ to $7$; every result agreed with the text. It found every fix recorded for round 1 present in the text and each recorded answer correct, except that it was not allowed to open the script, so the answer to objection 17, which rests on assertions in the script, was not verified by it. It found no error and no gap, and raised 4 nits. All 4 were checked against the text and the mathematics, found correct, accepted and fixed. None is open and no unit is disputed.

**The objections of round 2, and what was done about each.** The attacker numbered them 1 to 4; they are numbered 20 to 23 here, after those of round 1.

20. [[grp.actions.pair-s3-and-a4-on-subgroups]], Case 1, last sentence, nit (unclear). "$(1\,3)$, $(2\,3)$ and the two $3$-cycles each send $(1\,2)$ to a different transposition" could be read as four different transpositions, while only two transpositions other than $(1\,2)$ exist. Fixed: the sentence now says that each of the four sends $(1\,2)$ to a transposition other than $(1\,2)$, and names the images: $(1\,3)$ and $(1\,2\,3)$ send it to $(2\,3)$, $(2\,3)$ and $(1\,3\,2)$ to $(1\,3)$. The script asserts all four images.
21. [[grp.actions.false-isomorphic-subgroups-are-conjugate]], nit. "$W$ has three conjugates" was stated without a reason, though the witness needs only that $W$ is not conjugate to the normal subgroup $V$. Fixed: the unit now gives the reason, that conjugating $W$ relabels the splitting $\lbrace 1, 2 \rbrace$, $\lbrace 3, 4 \rbrace$ it is built from, so its conjugates are the three subgroups built from the three splittings of $\lbrace 1, 2, 3, 4 \rbrace$ into two pairs, and points to Exercise 12 for the same count as $24/8$. The script asserts the three conjugates by name.
22. [[grp.actions.false-no-group-is-a-union-of-conjugates]], witness, nit. It took as known that every complex square matrix is conjugate to an upper triangular one, but the construction given proves this only for $2 \times 2$ matrices; for $n \times n$ an induction is needed. Fixed: the unit now claims it only for the elements of $GL_2(\mathbb{C})$, which is all the witness uses, and the construction is a full proof that takes as known only that a complex polynomial of positive degree has a root. It now also says why $P^{-1}MP$ has first column $(\lambda, 0)$ and why it is invertible, so lies in $B$.
23. [[grp.actions.false-no-group-is-a-union-of-conjugates]], "Where the argument fails", nit (unclear). Blaming the failure on $B$ being infinite could suggest that an infinite $H$ is enough to break the theorem; it is not, since the conclusion still holds when $[G:H]$ is finite. Fixed: a paragraph now says that the witness needs infinite index; proves that $[G:B]$ is infinite, since the left cosets of $B$ match the lines through $0$ in $\mathbb{C}^2$; and proves that for $[G:H] = n$ finite and $H \ne G$ some element lies in no conjugate of $H$, by mapping $G$ to $S_n$ through the action on the cosets of $H$, checking that the image of $H$ is a proper subgroup of the image of $G$, and applying [[grp.actions.union-of-conjugates]] to the image. The attacker suggested the same argument through the core of $H$ and the quotient by it; the image in $S_n$ is used instead so that no quotient group is needed. [[grp.actions.coset-action]] is added to `assumes`, and the reason for [[grp.actions.action]] now names this unit.

**Changed after round 2, and not re-examined.** The text of three units changed in round 2: [[grp.actions.pair-s3-and-a4-on-subgroups]], [[grp.actions.false-isomorphic-subgroups-are-conjugate]] and [[grp.actions.false-no-group-is-a-union-of-conjugates]]; so did the `assumes` list and this Check record. No attacker has read these changes. Every unit was examined by the round-1 attacker, and the units changed after round 1 by the round-2 attacker; every unit is marked `attacked`.

**Script.** `checks/subgroups_and_subsets.py` asserts, with the lesson's convention for products, the concrete claims of the units marked `script`:

- [[grp.actions.pair-s3-and-a4-on-subgroups]]: the six subgroups of $S_3$ and the ten of $A_4$, their orbits under conjugation, the conjugates computed in the text, every normaliser named, the elements of $A_4$ fixing $4$, the cosets $V$, $tV$, $t^2 V$ and where their elements send $(1\,2)(3\,4)$.
- [[grp.actions.eg-reflection-subgroups-of-dihedral]], for $n = 3$ to $12$: the two conjugation formulas, the orbit sizes, the normaliser of $\langle s \rangle$, and the case $n = 4$.
- [[grp.actions.eg-two-element-subsets-of-s3]]: orbit sizes $3, 3, 3, 6$, the stabilisers, the orbit written out and the two products.
- Six of the seven false statements: each witness, the affine maps symbolically in $m$. The witness in $GL_2(\mathbb{C})$, the infinite index of $B$ and the argument for subgroups of finite index are proofs about infinite groups, with no finite computation to assert, so [[grp.actions.false-no-group-is-a-union-of-conjugates]] is marked `attacked` only.
- Exercises 1 to 7 and 10 to 16: every answer, witness and finite computation. That includes, for Exercise 7, the check against $A_5$; for Exercise 10, primes up to $13$, $n < 40$, the orbits of $C_5$ and $C_4$ on their $2$-subsets, and part (c); for Exercise 11, $Q_8$ as complex matrices with all its subgroups normal; for Exercise 13, every subgroup of $D$ and the answer by brute force over $S_4$; for Exercise 14, part (d) symbolically; for Exercise 15, all $30$ subgroups of $S_4$ sorted into $11$ classes; for Exercise 16, $n = 3$ to $7$, with the normaliser equal to the set of affine maps. The proofs are not checked by the script: Exercise 7(a)–(c), 10(a)–(b), 14(a)–(c) and 16(c) for general $n$, and the universal parts 3(c), 6(c) and 11(c), rest on the written arguments and the attack.

It also tests, without earning the mark `script`, the statements of the theorems on conjugation of subgroups and on the number of conjugates on every subgroup of $S_3$, $A_4$ and $S_4$; the theorem on unions of conjugates and the proposition on fixed cosets on every pair of subgroups of $S_3$, $A_4$ and $S_4$; the theorem on translation on every subset of $S_3$ and every subset of $A_4$ of size $3$ or $4$; part (c) of Exercise 3 on $S_3$ and $S_4$; and part (c) of Exercise 6 on every chain in $S_4$ and $D_4$. Exercises 8 and 9 have no concrete claims to assert and are marked `attacked` only.
