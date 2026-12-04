---
id: lesson.grp.actions.transitive-and-regular
title: Transitive, free and regular actions, and the orbit equation
cluster: grp.actions
state: draft
assumes:
  - id: grp.actions.action
    reason: Every statement is about an action, and every proof uses its two axioms, e·x = x and (gh)·x = g·(h·x).
  - id: grp.actions.fixed-points
    reason: The orbit equation counts the set X^G of fixed points of the action defined there.
  - id: grp.actions.kernel-is-intersection-of-stabilisers
    reason: Faithfulness is a condition on the kernel; Proof A of the abelian theorem writes the kernel as the intersection of the stabilisers, and several false statements and exercises compute a kernel that way.
  - id: grp.actions.orbit
    reason: Transitivity is defined there as having a single orbit; this lesson restates it with its consequences.
  - id: grp.actions.orbits-partition
    reason: The proof of the orbit equation and the proof that every action is a disjoint union of transitive ones both start from the fact that the orbits partition the set.
  - id: grp.actions.stabiliser
    reason: Free and regular actions are defined by their stabilisers, and a fixed point is a point whose stabiliser is the whole group.
  - id: grp.actions.transporter-is-coset
    reason: Proof B of the criteria for regularity reads the fibres of the orbit map off this lemma.
  - id: grp.actions.orbit-stabiliser
    reason: The count for transitive actions, the orbit equation and Proof B of the theorem on normal subgroups each replace the size of an orbit by the index of a stabiliser.
  - id: grp.actions.stabilisers-conjugate
    reason: The stabilisers of a transitive action form one conjugacy class of subgroups because of it; Proof A of the criteria and Proof A of the abelian theorem use it.
  - id: grp.cosets.index
    reason: The count for transitive actions and the orbit equation are stated with indices of stabilisers.
  - id: grp.cosets.lagrange
    reason: The finite forms of the count for transitive actions and of the orbit equation turn an index into a quotient of orders through the orbit–stabiliser theorem, which uses it.
  - id: grp.cosets.normal-subgroup
    reason: The theorem on the orbits of a normal subgroup uses gNg^{-1} = N in both proofs, and Proof A of the abelian theorem uses that a normal stabiliser equals each of its conjugates.
  - id: grp.zoo.d4
    reason: The worked example and Exercises 1 and 9 use the eight symmetries of a square, written as permutations of its corners.
techniques: [tech.restrict-the-action-to-a-subgroup, tech.use-orbits-of-a-normal-subgroup-as-blocks, tech.compare-sizes-to-force-equality, tech.act-on-itself-by-translation, tech.fibres-are-cosets, tech.orbit-sizes-divide-the-order]
connections:
  - from: grp.actions.class-equation
    rel: specialises
    to: grp.actions.orbit-equation
    reason: The class equation is the orbit equation for a group acting on itself by conjugation, where the fixed points are the central elements and each index is that of a centraliser.
  - from: grp.actions.fixed-point-congruence
    rel: uses
    to: grp.actions.orbit-equation
    reason: When a p-group acts, every index in the second sum of the orbit equation is a positive power of p, so reducing the equation modulo p gives the congruence.
  - from: grp.actions.eg-left-regular-action
    rel: illuminates
    to: grp.permutations.cayley
    reason: Cayley's embedding of G in the symmetric group on G is the permutation representation of the action of G on itself by left multiplication, and it is injective because that action is free.
  - from: grp.actions.regular-criteria
    rel: specialises
    to: grp.actions.transitive-is-coset-action
    reason: A regular action is a transitive action whose stabiliser is trivial, so it is equivalent to the action of G on the cosets of the trivial subgroup, that is on G by left multiplication; the orbit map of criterion (c) is the bijection that realises this.
  - from: grp.actions.false-faithful-transitive-is-regular
    rel: contrasts-with
    to: grp.actions.abelian-faithful-transitive-is-regular
    reason: S_3 acting on three points is faithful and transitive and not regular, so the hypothesis that the group is abelian cannot be dropped.
  - from: grp.actions.normal-subgroup-orbits-equal-size
    rel: illuminates
    to: grp.permutations.primitive-group
    reason: Proof A shows that a transitive group permutes the orbits of a normal subgroup among themselves, so those orbits form a system of blocks; in a primitive group they must be single points or the whole set.
  - from: grp.actions.orbit-equation
    rel: uses
    to: grp.actions.orbit-stabiliser
    reason: The orbit equation is the partition of the set into orbits, with the size of each orbit written as the index of a stabiliser.
checks:
  scripts: [checks/transitive_and_regular.py]
  attack: {date: 2026-12-04, objections: 13, open: 0}
---

# Transitive, free and regular actions, and the orbit equation

Throughout, $G$ is a group with identity $e$ acting on a set $X$ on the left, so that $e \cdot x = x$ and $(gh) \cdot x = g \cdot (h \cdot x)$ for all $g, h \in G$ and $x \in X$ ([[grp.actions.action]]). The orbit of $x$ is $G \cdot x$ and its stabiliser is $G_x$ ([[grp.actions.orbit]], [[grp.actions.stabiliser]]). As in [[grp.actions.permutation-representation]], the *kernel* of the action is the set of elements of $G$ that fix every point of $X$, which is the intersection of all the stabilisers $G_x$ ([[grp.actions.kernel-is-intersection-of-stabilisers]]); and the action is *faithful* if its kernel is $\lbrace e \rbrace$.

The square is labelled as in the lesson on orbit–stabiliser: its corners are $1, 2, 3, 4$ anticlockwise, $r = (1\,2\,3\,4)$ is the quarter turn anticlockwise and $s = (2\,4)$ is the reflection in the diagonal through corners $1$ and $3$. The eight symmetries are

$$e,\quad r,\quad r^2 = (1\,3)(2\,4),\quad r^3 = (1\,4\,3\,2),\quad s = (2\,4),\quad rs = (1\,2)(3\,4),\quad r^2 s = (1\,3),\quad r^3 s = (1\,4)(2\,3).$$

The reflections $s$ and $r^2 s$ are in the two diagonals; $rs$ and $r^3 s$ are in the two lines through midpoints of opposite sides. Permutations compose from right to left.

## Two cases first

<!-- unit: kind=pair id=grp.actions.pair-rotations-and-four-group check=attacked,script -->
**Two groups of order four on the corners of a square.**

*Case 1: the four rotations.* Let $C_4 = \lbrace e, r, r^2, r^3 \rbrace$ act on the corners. The table says which rotation carries the corner of each row to the corner of each column.

| from \ to | $1$ | $2$ | $3$ | $4$ |
|---|---|---|---|---|
| $1$ | $e$ | $r$ | $r^2$ | $r^3$ |
| $2$ | $r^3$ | $e$ | $r$ | $r^2$ |
| $3$ | $r^2$ | $r^3$ | $e$ | $r$ |
| $4$ | $r$ | $r^2$ | $r^3$ | $e$ |

*Case 2: the half turn and the two reflections in lines through midpoints of sides.* Let $V = \lbrace e, a, b, c \rbrace$ with $a = rs = (1\,2)(3\,4)$, $b = r^2 = (1\,3)(2\,4)$ and $c = r^3 s = (1\,4)(2\,3)$. These four form a group: each of $a, b, c$ is its own inverse, and the product of any two distinct ones among them is the third (for instance $ab = (1\,2)(3\,4)(1\,3)(2\,4) = (1\,4)(2\,3) = c$). The same table for $V$:

| from \ to | $1$ | $2$ | $3$ | $4$ |
|---|---|---|---|---|
| $1$ | $e$ | $a$ | $b$ | $c$ |
| $2$ | $a$ | $e$ | $c$ | $b$ |
| $3$ | $b$ | $c$ | $e$ | $a$ |
| $4$ | $c$ | $b$ | $a$ | $e$ |

The two groups are not isomorphic: $r$ has order $4$, and every element of $V$ has order at most $2$.

**Prompt.** Look at one row of each table, and then at the diagonal. In how many ways can one corner be carried to another? Which elements leave a corner where it is? Compare the number of corners with the order of the group. What does the first row of each table let you do with the corners?

<details>
<summary>What the two cases share</summary>

In each table every element of the group appears exactly once in every row. So for any two corners $x$ and $y$ there is exactly one element of the group carrying $x$ to $y$: at least one, so the action has a single orbit, and at most one, so no element other than $e$ fixes any corner (the diagonal holds only $e$). The group has as many elements as there are corners.

The first row is a bijection from the group to the corners: send $g$ to the corner $g \cdot 1$. Naming each corner by the element that carries $1$ there turns the action into the group acting on itself by left multiplication. This happens for two groups that are not isomorphic, so it is a property of the action, not of the group. The next section names it: both actions are *regular*. The full group $D_4$ of eight symmetries also has a single orbit on the corners, but each corner is fixed by a reflection, so in its table each entry would hold two elements.

</details>

## Statements

<!-- unit: kind=definition id=grp.actions.transitive-action check=attacked -->
**Definition (transitive action).** The action of $G$ on $X$ is *transitive* if $X$ is not empty and has a single orbit. Equivalently: $X$ is not empty and for all $x, y \in X$ there is $g \in G$ with $g \cdot x = y$; or again, $G \cdot x = X$ for some point $x$, and then for every point $x$. One also says that $G$ is transitive on $X$. This restates the definition in [[grp.actions.orbit]]; the three forms say the same thing because the orbits are the classes of the relation "$y = g \cdot x$ for some $g$" ([[grp.actions.orbits-partition]]).

<!-- unit: kind=theorem id=grp.actions.transitive-orbit-stabiliser check=attacked -->
**Proposition (what orbit–stabiliser says for a transitive action).** Let $G$ act transitively on $X$.

1. For every $x \in X$, $|X| = [G : G_x]$. If $G$ is finite, then $|X| \cdot |G_x| = |G|$; in particular $X$ is finite and $|X|$ divides $|G|$.
2. The stabilisers of the points of $X$ are exactly the conjugates of any one of them: for each $x \in X$,
$$\lbrace G_y : y \in X \rbrace = \lbrace g G_x g^{-1} : g \in G \rbrace .$$
So they form one conjugacy class of subgroups, and they all have the same order.
3. If $X$ is finite, the orbit equation below has a single term: for any $x \in X$ it reads $|X| = [G : G_x]$, and there is no fixed point unless $X$ has exactly one point.

<!-- unit: kind=definition id=grp.actions.free-action check=attacked -->
**Definition (free action).** The action is *free* if every stabiliser is trivial: for all $x \in X$ and $g \in G$, $g \cdot x = x$ implies $g = e$. (A free action is also called *semiregular*.) Part 1 of [[grp.actions.regular-criteria]] gives the equivalent form: distinct elements of $G$ send each point to distinct points.

<!-- unit: kind=definition id=grp.actions.regular-action check=attacked -->
**Definition (regular action).** The action is *regular* if it is transitive and free: there is a single orbit and every stabiliser is trivial. (A regular action is also called *simply transitive*, and a group of permutations acting regularly is a *regular permutation group*.)

<!-- unit: kind=theorem id=grp.actions.regular-criteria check=attacked -->
**Theorem (criteria for a regular action).** Let $G$ act on $X$. For $x \in X$ write $\omega_x : G \to X$ for the *orbit map* $g \mapsto g \cdot x$.

1. The action is free if and only if, for every $x \in X$, distinct elements send $x$ to distinct points: $g \cdot x = h \cdot x$ implies $g = h$. That is, every orbit map is injective.
2. Suppose the action is transitive and let $x \in X$. The following are equivalent:
   (a) the action is regular;
   (b) $G_x = \lbrace e \rbrace$ for this one point $x$;
   (c) the orbit map $\omega_x$ is a bijection from $G$ to $X$.
3. Suppose $G$ is finite and the action is transitive. Then the action is regular if and only if $|G| = |X|$.

Transitivity is used in 2 and 3. Without it, (b) does not give (a): $C_2 = \lbrace e, (1\,2) \rbrace$ acting on the set with elements $1, 2, 3$ has $G_1 = \lbrace e \rbrace$ but $G_3 = C_2$ (the witness of [[grp.actions.false-abelian-faithful-is-free]]). And $|G| = |X|$ does not give regularity ([[grp.actions.false-equal-sizes-means-regular]]). Finiteness is used in 3: Exercise 11 shows the count fails for infinite groups.

<!-- unit: kind=definition id=grp.actions.orbit-representatives check=attacked -->
**Definition (orbit representatives).** A *set of orbit representatives* is a subset $R \subseteq X$ that contains exactly one point of each orbit. A *set of representatives of the non-trivial orbits* is a subset $R' \subseteq X$ that contains exactly one point of each orbit with more than one point, and no other point.

A point $x$ is a *fixed point* of the action when $G_x = G$, which is the same as $G \cdot x = \lbrace x \rbrace$: both say that $g \cdot x = x$ for every $g \in G$. As in [[grp.actions.fixed-points]], $X^G$ is the set of fixed points. Each fixed point is an orbit by itself, so a set of orbit representatives contains every fixed point; and for any $R'$, the set $X^G \cup R'$ is a set of orbit representatives. When there are infinitely many orbits, choosing one point from each may need the axiom of choice; every set of representatives in this lesson is written down explicitly.

<!-- unit: kind=theorem id=grp.actions.orbit-equation check=attacked -->
**Theorem (the orbit equation).** Let $G$ act on a finite set $X$ (the group $G$ may be infinite). Let $R$ be a set of orbit representatives and $R'$ a set of representatives of the non-trivial orbits. Then

$$|X| = \sum_{x \in R} [G : G_x] = |X^G| + \sum_{x \in R'} [G : G_x] .$$

Every index in the second sum is at least $2$. If $G$ is finite, every index in either sum divides $|G|$.

<!-- unit: kind=theorem id=grp.actions.decomposition-into-transitive-actions check=attacked -->
**Proposition (every action is a disjoint union of transitive actions).** Let $G$ act on $X$.

1. Each orbit $O$ is carried to itself: $g \cdot O = O$ for every $g \in G$, where $g \cdot O = \lbrace g \cdot y : y \in O \rbrace$.
2. So the rule $(g, y) \mapsto g \cdot y$, for $y \in O$, is an action of $G$ on $O$, and that action is transitive.
3. $X$ is the disjoint union of its orbits, and the action on $X$ is made of these transitive actions side by side: to know where $g$ sends $y$, it is enough to know the action on the orbit of $y$.
4. Conversely, if $G$ acts transitively on each of a family of pairwise disjoint sets $X_i$, then defining $g \cdot y$ by the action on the $X_i$ that contains $y$ gives an action of $G$ on the union, and its orbits are exactly the sets $X_i$.

So transitive actions are the building blocks: questions about an action can be asked orbit by orbit.

<!-- unit: kind=theorem id=grp.actions.abelian-faithful-transitive-is-regular check=attacked -->
**Theorem (a faithful transitive action of an abelian group is regular).** Let an abelian group $G$ act on $X$ transitively and faithfully. Then the action is regular. If $G$ is finite, $|X| = |G|$.

All three hypotheses are needed: see [[grp.actions.false-faithful-transitive-is-regular]] (abelian dropped) and [[grp.actions.false-abelian-faithful-is-free]] (transitive dropped, and faithful dropped).

<!-- unit: kind=theorem id=grp.actions.normal-subgroup-orbits-equal-size check=attacked -->
**Theorem (the orbits of a normal subgroup).** Let $G$ act transitively on $X$, let $N \trianglelefteq G$, and let $N$ act on $X$ by the same rule. Then:

1. For $g \in G$ and $x \in X$, $g \cdot (N \cdot x) = N \cdot (g \cdot x)$. So each $g \in G$ carries orbits of $N$ to orbits of $N$, and this is an action of $G$ on the set of orbits of $N$; it is transitive.
2. Any two orbits of $N$ have the same size; there is a bijection between them.
3. That common size is $[N : N_x]$ for every $x \in X$, where $N_x = N \cap G_x$ is the stabiliser of $x$ in $N$. If $X$ is finite, the common size divides $|X|$; if $N$ is finite, it divides $|N|$.

Normality is needed: [[grp.actions.false-subgroup-orbits-equal-size]]. Equal sizes do not mean a single orbit: [[grp.actions.false-normal-subgroup-of-transitive-is-transitive]].

## Proofs

<!-- unit: kind=proof id=grp.actions.transitive-orbit-stabiliser.proof-one-orbit of=grp.actions.transitive-orbit-stabiliser check=attacked -->
**Proof of the proposition on transitive actions.**

*Idea.* A transitive action has one orbit, the whole of $X$, so the orbit–stabiliser theorem and the conjugacy of stabilisers along an orbit say everything at once.

Fix $x \in X$. By transitivity $G \cdot x = X$.

*Statement 1.* By [[grp.actions.orbit-stabiliser]], $|X| = |G \cdot x| = [G : G_x]$, and if $G$ is finite, $|G| = |G \cdot x| \cdot |G_x| = |X| \cdot |G_x|$. Then $|X| \le |G|$ is finite and divides $|G|$.

*Statement 2.* Let $y \in X$. By transitivity $y = g \cdot x$ for some $g \in G$, and by [[grp.actions.stabilisers-conjugate]] $G_y = g G_x g^{-1}$. So every stabiliser is a conjugate of $G_x$. Conversely, for $g \in G$ the same proposition gives $g G_x g^{-1} = G_{g \cdot x}$, a stabiliser. The map $k \mapsto g k g^{-1}$ is a bijection from $G_x$ to $g G_x g^{-1}$, with inverse $m \mapsto g^{-1} m g$, so all stabilisers have the same order.

*Statement 3.* $X$ is the only orbit, so $\lbrace x \rbrace$ is a set of orbit representatives and the first sum in [[grp.actions.orbit-equation]] has the single term $[G : G_x]$. A fixed point $y$ would form an orbit $\lbrace y \rbrace$; the only orbit is $X$, so this happens only when $X = \lbrace y \rbrace$. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]], [[grp.actions.stabilisers-conjugate]], [[grp.actions.orbit-representatives]], [[grp.actions.orbit-equation]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.regular-criteria.proof-conjugate-stabilisers of=grp.actions.regular-criteria check=attacked -->
**Proof A of the criteria: move the stabiliser round the orbit.**

*Idea.* In a transitive action every stabiliser is a conjugate of $G_x$, so if one is trivial all are; and the count $|X| \cdot |G_x| = |G|$ says that $|G_x| = 1$ exactly when $|X| = |G|$.

*Part 1.* For $g, h \in G$ and $x \in X$, acting by $h^{-1}$ on both sides of $g \cdot x = h \cdot x$ gives $(h^{-1} g) \cdot x = x$ by the two axioms, and acting by $h$ on both sides of the second equation gives back the first. So

$$g \cdot x = h \cdot x \iff h^{-1} g \in G_x . \qquad (\ast)$$

If every stabiliser is trivial, $(\ast)$ turns $g \cdot x = h \cdot x$ into $h^{-1} g = e$, that is $g = h$. Conversely, suppose distinct elements send each point to distinct points, and let $g \in G_x$. Then $g \cdot x = x = e \cdot x$, so $g = e$. Hence every stabiliser is trivial.

*Part 2.* (a) implies (b) because a regular action is free. (b) implies (a): let $y \in X$; by transitivity $y = g \cdot x$ for some $g$, and by [[grp.actions.stabilisers-conjugate]] $G_y = g G_x g^{-1} = g \lbrace e \rbrace g^{-1} = \lbrace e \rbrace$. So the action is free, and it is transitive by hypothesis. (b) implies (c): $\omega_x$ is surjective because the action is transitive, and injective by $(\ast)$, since $g \cdot x = h \cdot x$ gives $h^{-1} g \in G_x = \lbrace e \rbrace$. (c) implies (b): if $g \in G_x$ then $\omega_x(g) = x = \omega_x(e)$, so $g = e$ by injectivity.

*Part 3.* By [[grp.actions.transitive-orbit-stabiliser]], $|X| \cdot |G_x| = |G|$. So $|X| = |G|$ if and only if $|G_x| = 1$, which by part 2 holds if and only if the action is regular. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.actions.stabilisers-conjugate]], [[grp.actions.transitive-orbit-stabiliser]] and, through it, [[grp.actions.orbit-stabiliser]].
*Packaging.* Direct; part 2 is a cycle of implications.

<!-- unit: kind=proof id=grp.actions.regular-criteria.proof-orbit-map-is-a-bijection of=grp.actions.regular-criteria check=attacked -->
**Proof B of the criteria: everything is in the orbit map.**

*Idea.* The image of $\omega_x$ is the orbit of $x$ and its fibres are the left cosets of $G_x$. So $\omega_x$ is surjective exactly when the action is transitive and injective exactly when $G_x$ is trivial; for finite sets of the same size, surjective already means bijective.

Fix $x \in X$. The image of $\omega_x$ is $\lbrace g \cdot x : g \in G \rbrace = G \cdot x$. For a point $h \cdot x$ of the orbit, the fibre of $\omega_x$ over it is $\lbrace g : g \cdot x = h \cdot x \rbrace = h G_x$ by [[grp.actions.transporter-is-coset]], and $k \mapsto hk$ is a bijection from $G_x$ to $h G_x$ (its inverse is multiplication by $h^{-1}$). So every non-empty fibre is in bijection with $G_x$, and

$$\omega_x \text{ is injective} \iff G_x = \lbrace e \rbrace . \qquad (\dagger)$$

*Part 1.* The action is free when $G_x = \lbrace e \rbrace$ for every $x$, which by $(\dagger)$ says that every orbit map is injective; and "$\omega_x$ is injective" is the statement that $g \cdot x = h \cdot x$ implies $g = h$.

*Part 2.* The action is transitive, so $\omega_x$ is surjective. By $(\dagger)$, (b) and (c) are equivalent. (a) implies (b) because a regular action is free. (c) implies (a): let $y \in X$ and $g \in G_y$. By surjectivity $y = h \cdot x$ for some $h$, and $g \cdot y = y$ reads $(gh) \cdot x = h \cdot x$, that is $\omega_x(gh) = \omega_x(h)$. By injectivity $gh = h$, so $g = e$. So every stabiliser is trivial and the action is regular.

*Part 3.* $\omega_x : G \to X$ is surjective. If the action is regular, $\omega_x$ is a bijection by part 2, so $|G| = |X|$. If $|G| = |X|$, then $\omega_x$ is a surjection between two finite sets of the same size, so it is injective, hence a bijection, and the action is regular by part 2. $\blacksquare$

*Uses.* [[grp.actions.transporter-is-coset]] and the definition of an orbit; not [[grp.actions.stabilisers-conjugate]], not the orbit–stabiliser count and not Lagrange's theorem.
*Packaging.* Direct: properties of one map.

**Comparing the two proofs.** Both rest on the equivalence $g \cdot x = h \cdot x \iff h^{-1} g \in G_x$, so they are not independent, but they organise it round different objects. Proof A works on the acting side: it moves the stabiliser round the orbit by conjugation and compares orders through $|X| \cdot |G_x| = |G|$. It uses that the stabilisers are the conjugates of one of them, so that triviality of one spreads to all. Proof B works with one map from $G$ to $X$ and never mentions conjugation; for part 3 it only compares sizes. It gives more: when the action is regular, $\omega_x$ is a bijection with $\omega_x(kg) = k \cdot \omega_x(g)$ for all $k, g \in G$, so the action on $X$ is the action of $G$ on itself by left multiplication, transported along $\omega_x$. That is the regular case of [[grp.actions.transitive-is-coset-action]], and it explains the prompt of the opening pair. Parts 1 and 2 of either proof hold for infinite groups; part 3 of either needs $G$ finite.

<!-- unit: kind=proof id=grp.actions.orbit-equation.proof-sum-over-orbits of=grp.actions.orbit-equation check=attacked -->
**Proof of the orbit equation.**

*Idea.* Add up the sizes of the orbits, naming each orbit by its representative; then put the orbits of size one, the fixed points, in a sum of their own.

The orbits partition $X$ ([[grp.actions.orbits-partition]]), and $X$ is finite, so $|X|$ is the sum of the sizes of the orbits. Each orbit contains exactly one point of $R$, so $x \mapsto G \cdot x$ is a bijection from $R$ to the set of orbits. Hence

$$|X| = \sum_{x \in R} |G \cdot x| = \sum_{x \in R} [G : G_x] ,$$

where the second equality is [[grp.actions.orbit-stabiliser]] for each $x$. The orbits of size one are exactly the sets $\lbrace x \rbrace$ with $x$ a fixed point ([[grp.actions.orbit-representatives]]), and each contributes $[G : G] = 1$; there are $|X^G|$ of them. The other orbits have at least two points each, and $x \mapsto G \cdot x$ is a bijection from $R'$ to the set of them. So

$$|X| = |X^G| + \sum_{x \in R'} |G \cdot x| = |X^G| + \sum_{x \in R'} [G : G_x] ,$$

and each index in the last sum is the size of an orbit with at least two points. If $G$ is finite, each index $[G : G_x] = |G| / |G_x|$ divides $|G|$, by statement 2 of [[grp.actions.orbit-stabiliser]]. The value of each sum does not depend on which representatives were chosen, since each term is the size of an orbit. $\blacksquare$

*Uses.* [[grp.actions.orbits-partition]], [[grp.actions.orbit-stabiliser]], [[grp.actions.orbit-representatives]].
*Packaging.* Direct: one finite set, counted orbit by orbit.

<!-- unit: kind=proof id=grp.actions.decomposition-into-transitive-actions.proof-restrict-to-an-orbit of=grp.actions.decomposition-into-transitive-actions check=attacked -->
**Proof that every action is a disjoint union of transitive ones.**

*Idea.* An element of $G$ moves a point only to places the point could already reach, so the action never leaves an orbit; inside an orbit any point reaches any other through the base point.

*Statement 1.* Let $O = G \cdot x$, let $g \in G$ and let $y \in O$, say $y = h \cdot x$. Then $g \cdot y = g \cdot (h \cdot x) = (gh) \cdot x \in O$. So $g \cdot O \subseteq O$ for every $g$. Applying this to $g^{-1}$, for $y \in O$ the point $g^{-1} \cdot y$ lies in $O$, and $y = (g g^{-1}) \cdot y = g \cdot (g^{-1} \cdot y) \in g \cdot O$. So $O \subseteq g \cdot O$, and $g \cdot O = O$.

*Statement 2.* By statement 1 the rule sends $G \times O$ into $O$. The two axioms of an action hold for points of $O$ because they hold for all points of $X$. The orbit $O$ is not empty, since $x = e \cdot x \in O$. For $y, z \in O$, write $y = h \cdot x$ and $z = k \cdot x$; then $(k h^{-1}) \cdot y = (k h^{-1} h) \cdot x = k \cdot x = z$. So the action on $O$ is transitive.

*Statement 3.* The orbits partition $X$ ([[grp.actions.orbits-partition]]), and by statement 1 each $g$ sends the orbit of $y$ into itself, so $g \cdot y$ is determined by the action on that orbit.

*Statement 4.* Each $y$ in the union lies in exactly one $X_i$, so $g \cdot y$ is well defined, and it lies in that $X_i$. The first axiom holds at $y$ because it holds for the action on $X_i$. For the second, $h \cdot y$ lies in $X_i$, so $g \cdot (h \cdot y)$ is also computed by the action on $X_i$, and there it equals $(gh) \cdot y$. The orbit of $y$ is contained in its $X_i$, since that action keeps $y$ inside $X_i$, and it is all of $X_i$ because that action is transitive. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.actions.orbit]], [[grp.actions.orbits-partition]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.abelian-faithful-transitive-is-regular.proof-stabiliser-equals-kernel of=grp.actions.abelian-faithful-transitive-is-regular check=attacked -->
**Proof A of the abelian theorem: the stabiliser is the kernel.**

*Idea.* In a transitive action the kernel is the intersection of the conjugates of one stabiliser. In an abelian group every subgroup equals its conjugates, so the kernel is the stabiliser itself, and faithfulness makes it trivial.

Fix $x \in X$. The kernel $K$ is the set of elements fixing every point, which is $\bigcap_{y \in X} G_y$ by [[grp.actions.kernel-is-intersection-of-stabilisers]]. By [[grp.actions.transitive-orbit-stabiliser]] (statement 2) the stabilisers $G_y$ are exactly the subgroups $g G_x g^{-1}$ with $g \in G$, so

$$K = \bigcap_{g \in G} g G_x g^{-1} .$$

Since $G$ is abelian, $g k g^{-1} = k$ for all $g$ and $k$, so $g G_x g^{-1} = G_x$ for every $g$, and $K = G_x$. The action is faithful, so $K = \lbrace e \rbrace$; hence $G_x = \lbrace e \rbrace$. By [[grp.actions.regular-criteria]] (part 2, (b) implies (a)) the action is regular, and if $G$ is finite then $|X| = |G|$ by part 3. $\blacksquare$

*Uses.* [[grp.actions.kernel-is-intersection-of-stabilisers]], [[grp.actions.transitive-orbit-stabiliser]], [[grp.actions.regular-criteria]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.abelian-faithful-transitive-is-regular.proof-commute-and-move of=grp.actions.abelian-faithful-transitive-is-regular check=attacked -->
**Proof B of the abelian theorem: an element fixing one point fixes them all.**

*Idea.* If $g$ fixes $x$, and $h$ carries $x$ to $y$, then $g$ fixes $y$, because $g$ can be moved past $h$.

Let $x \in X$ and $g \in G_x$. Let $y \in X$; by transitivity $y = h \cdot x$ for some $h \in G$. Then

$$g \cdot y = g \cdot (h \cdot x) = (gh) \cdot x = (hg) \cdot x = h \cdot (g \cdot x) = h \cdot x = y ,$$

using the second axiom, then $gh = hg$, then the second axiom again, then $g \in G_x$. So $g$ fixes every point of $X$, and since the action is faithful, $g = e$. This holds for every $x$, so the action is free; it is transitive by hypothesis, so it is regular. If $G$ is finite, $|X| = |G|$ by part 3 of [[grp.actions.regular-criteria]]. $\blacksquare$

*Uses.* [[grp.actions.action]], and part 3 of [[grp.actions.regular-criteria]] for the count.
*Packaging.* Direct.

**Comparing the two proofs.** They are one idea in two packagings: Proof B is Proof A written out for one element, since $g \cdot (h \cdot x) = h \cdot ((h^{-1} g h) \cdot x)$ is the computation behind $G_{h \cdot x} = h G_x h^{-1}$. The packagings show different generalisations. Proof A uses only that $G_x$ is normal: whenever a stabiliser of a transitive action is a normal subgroup, it is the kernel. So a faithful transitive action of any group in which every subgroup is normal, such as $Q_8$, is regular (Exercise 14; [[grp.cosets.dedekind-group]]). Proof B, as written, uses that $g$ commutes with every $h$, so it reaches only stabilisers inside the centre. The theorem appeared first as part (b) of [[x.grp.actions.orbit-stabiliser.15]], proved there in the manner of Proof A.

<!-- unit: kind=proof id=grp.actions.normal-subgroup-orbits-equal-size.proof-translate-an-orbit of=grp.actions.normal-subgroup-orbits-equal-size check=attacked -->
**Proof A of the theorem on normal subgroups: translate an orbit.**

*Idea.* Moving the whole orbit $N \cdot x$ by $g$ gives the orbit of $g \cdot x$ under $g N g^{-1}$, and that subgroup is $N$ again. A transitive group can move any point to any other, so it can move any orbit of $N$ onto any other.

*Statement 1.* Let $g \in G$ and $x \in X$. For $n \in N$, $g \cdot (n \cdot x) = (gn) \cdot x = (g n g^{-1}) \cdot (g \cdot x)$ by the second axiom. As $n$ runs through $N$, $g n g^{-1}$ runs through $g N g^{-1}$, which is $N$ because $N$ is normal ([[grp.cosets.normal-subgroup]]). Hence

$$g \cdot (N \cdot x) = \lbrace (g n g^{-1}) \cdot (g \cdot x) : n \in N \rbrace = \lbrace m \cdot (g \cdot x) : m \in N \rbrace = N \cdot (g \cdot x) .$$

So $g$ sends each orbit of $N$ onto an orbit of $N$. The rule $g \cdot (N \cdot x) = N \cdot (g \cdot x)$ is an action on the set of orbits of $N$: it is the image of a set under the map $y \mapsto g \cdot y$, so it depends only on the orbit and not on the point $x$ naming it, and the two axioms hold because they hold for points. Given two orbits $N \cdot x$ and $N \cdot y$, transitivity gives $g$ with $g \cdot x = y$, so $g$ carries the first orbit to the second; the action on orbits is transitive.

*Statement 2.* The map $y \mapsto g \cdot y$ is a bijection of $X$, with inverse $y \mapsto g^{-1} \cdot y$, so it restricts to a bijection from $N \cdot x$ onto its image $N \cdot (g \cdot x)$. With $g$ chosen as above, any two orbits of $N$ are in bijection.

*Statement 3.* By [[grp.actions.orbit-stabiliser]] applied to the action of $N$, the orbit $N \cdot x$ has $[N : N_x]$ points, and $N_x$ is the set of elements of $N$ fixing $x$, which is $N \cap G_x$. If $X$ is finite, the orbits of $N$ partition $X$ ([[grp.actions.orbits-partition]]) into, say, $m$ orbits of a common size $k$, so $|X| = mk$ and $k$ divides $|X|$. If $N$ is finite, $k = |N \cdot x|$ divides $|N|$ by the same theorem. $\blacksquare$

*Uses.* [[grp.cosets.normal-subgroup]], [[grp.actions.orbit-stabiliser]], [[grp.actions.orbits-partition]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.normal-subgroup-orbits-equal-size.proof-conjugate-stabilisers-inside-n of=grp.actions.normal-subgroup-orbits-equal-size check=attacked -->
**Proof B of statements 2 and 3: compare the stabilisers in $N$.**

*Idea.* Conjugation by $g$ is an automorphism of $N$ that carries the stabiliser in $N$ of $x$ to the stabiliser in $N$ of $g \cdot x$. An automorphism preserves indices, so the orbits of $N$ through $x$ and through $g \cdot x$ have the same size.

Let $x \in X$ and $g \in G$, and put $y = g \cdot x$. The stabiliser of $y$ in $N$ is $N_y = N \cap G_y = N \cap g G_x g^{-1}$, by [[grp.actions.stabilisers-conjugate]]. This equals $g N_x g^{-1}$. If $m \in N \cap g G_x g^{-1}$, write $m = g k g^{-1}$ with $k \in G_x$; then $k = g^{-1} m g$ lies in $N$ because $N$ is normal, so $k \in N_x$. Conversely, for $k \in N_x$ the element $g k g^{-1}$ lies in $N$ by normality and in $g G_x g^{-1}$, so in $N_y$.

Let $c : N \to N$ be $n \mapsto g n g^{-1}$. It maps $N$ into $N$ by normality, it is a homomorphism, and $n \mapsto g^{-1} n g$ is its inverse, so it is an automorphism of $N$; and $c(N_x) = N_y$. It carries the left coset $n N_x$ onto $c(n) N_y$, so it induces a bijection from the left cosets of $N_x$ in $N$ to the left cosets of $N_y$ in $N$, and $[N : N_x] = [N : N_y]$. By [[grp.actions.orbit-stabiliser]] applied to $N$, $|N \cdot x| = [N : N_x]$ and $|N \cdot y| = [N : N_y]$. Every point of $X$ is $g \cdot x$ for some $g$, by transitivity, so every orbit of $N$ has $[N : N_x]$ points. The divisibility claims follow as in Proof A. $\blacksquare$

*Uses.* [[grp.actions.stabilisers-conjugate]], [[grp.cosets.normal-subgroup]], [[grp.actions.orbit-stabiliser]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof A works on the side acted on: it moves a whole orbit of $N$ and sees another orbit. Proof B works on the acting side: it moves a stabiliser in $N$ and sees another stabiliser. Proof A gives more, statement 1: the orbits of $N$ are permuted transitively by $G$, so they form a system of blocks for $G$ ([[grp.permutations.primitive-group]]). Proof B shows instead that the stabilisers in $N$ of the points form a single class under conjugation by $G$, though not necessarily under conjugation by $N$ alone: for $D_4$ on the corners and its normal subgroup $N = \lbrace e, r^2, s, r^2 s \rbrace$, the stabilisers in $N$ of corners $1$ and $2$ are $\lbrace e, s \rbrace$ and $\lbrace e, r^2 s \rbrace$, which are not conjugate in $N$ because $N$ is abelian. Proof B compares indices, so it needs no finiteness, which is why it uses an automorphism of $N$ and not a count. The two ideas are different: one moves points, the other moves subgroups.

## Examples and false neighbours

<!-- unit: kind=example id=grp.actions.eg-six-questions-about-one-action check=attacked,script -->
**Example (six questions to put to an action).** Faced with an action, ask in turn: (1) what are the orbits; (2) what are the stabilisers, and which points are fixed; (3) what is the kernel; (4) what does orbit–stabiliser give; (5) what is the orbit equation; (6) how are the stabilisers related by conjugation. Usually only some of the answers carry information, and part of the skill is to see which. Keep two sides apart: orbits and fixed points are subsets of $X$, the side acted on; stabilisers and the kernel are subgroups of $G$, the acting side. When $X$ is $G$ itself, or a set built from $G$, the two sides are easily confused.

Here are the six answers for $D_4$ acting on the corners of the square.

1. *Orbits.* The quarter turn $r$ sends $1 \mapsto 2 \mapsto 3 \mapsto 4$, so the orbit of $1$ is all four corners. The action is transitive, with one orbit.
2. *Stabilisers and fixed points.* A symmetry fixing corner $1$ fixes the diagonal through $1$ and $3$; besides $e$, the only one is the reflection $s = (2\,4)$ in that diagonal. So $G_1 = \lbrace e, s \rbrace$. Likewise $G_3 = \lbrace e, s \rbrace$ and $G_2 = G_4 = \lbrace e, r^2 s \rbrace$ with $r^2 s = (1\,3)$. No corner is fixed by the whole group.
3. *Kernel.* $G_1 \cap G_2 = \lbrace e \rbrace$, so the kernel is trivial and the action is faithful: a symmetry of the square is determined by what it does to the corners.
4. *Orbit–stabiliser.* $4 \times 2 = 8 = |D_4|$.
5. *Orbit equation.* One representative, corner $1$, and no fixed points: $4 = [D_4 : G_1]$.
6. *Conjugacy.* $r G_1 r^{-1} = \lbrace e, r s r^{-1} \rbrace$, and $r s r^{-1} = (r(2)\ r(4)) = (3\,1)$, so $r G_1 r^{-1} = G_2$, as [[grp.actions.stabilisers-conjugate]] requires for $2 = r \cdot 1$. The stabilisers are not all equal, so $G_1$ is not normal. Corners $1$ and $3$ are different points with the same stabiliser.

The answers to (2) and (3) together show that the action is faithful and transitive but not regular: each stabiliser has order $2$. In [[grp.actions.pair-rotations-and-four-group]] the subgroups $C_4$ and $V$ of $D_4$ act regularly on the same corners. Exercise 1 asks the first question for the other subgroups of $D_4$.

<!-- unit: kind=example id=grp.actions.eg-left-regular-action check=attacked,script -->
**Example (a group acting on itself is regular).** Let $G$ act on the set $G$ by left multiplication, $g \cdot x = gx$. It is an action, since $ex = x$ and $(gh)x = g(hx)$. It is transitive: $y x^{-1}$ carries $x$ to $y$. It is free: $gx = x$ gives $g = e$ on multiplying by $x^{-1}$ on the right. So it is regular, and the orbit map at $e$ is the identity map of $G$. By Proof B of [[grp.actions.regular-criteria]], every regular action is this one in disguise. Its permutation representation sends $g$ to the permutation $x \mapsto gx$ of $G$; it is injective because the action is free, and that is Cayley's theorem ([[grp.permutations.cayley]]). For $S_3$ acting on its own six elements, each of the five elements other than $e$ acts as a permutation of the six-element set $S_3$ with no fixed point.

Other regular actions: the $n$ rotations of a regular $n$-gon on its vertices, the two groups of the opening pair, and the translations of $\mathbb{R}^n$ on $\mathbb{R}^n$, where exactly one translation, by $y - x$, carries $x$ to $y$.

<!-- unit: kind=example id=grp.actions.eg-free-not-transitive check=attacked -->
**Example (a free action that is not transitive, and a set of representatives).** Let $\mathbb{Z}$ act on $\mathbb{R}$ by $n \cdot t = t + n$, as in [[grp.actions.eg-translations-of-the-line]]. If $t + n = t$ then $n = 0$, so the action is free. The orbit of $t$ is $t + \mathbb{Z}$, so $0$ and $\tfrac12$ lie in different orbits and the action is not transitive. The interval $[0, 1)$ is a set of orbit representatives: each real number $t$ is $\lfloor t \rfloor + (t - \lfloor t \rfloor)$ with $t - \lfloor t \rfloor \in [0, 1)$, so its orbit meets $[0, 1)$; and two points of $[0, 1)$ differ by less than $1$, so they differ by an integer only if they are equal. There are no fixed points, so $[0,1)$ is also a set of representatives of the non-trivial orbits. The orbit equation does not apply, since $\mathbb{R}$ is infinite.

<!-- unit: kind=example id=grp.actions.eg-pairs-of-corners check=attacked,script -->
**Example (an orbit equation with fixed points).** $D_4$ acts on the six two-element sets of corners, $g$ sending the set with elements $i, j$ to the set with elements $g(i), g(j)$. There are two orbits: the four sides, with representative the set with elements $1, 2$, and the two diagonals, with representative the set with elements $1, 3$. The stabiliser of the side $\lbrace 1, 2 \rbrace$ is $\lbrace e, rs \rbrace$, since $rs = (1\,2)(3\,4)$ swaps $1$ and $2$ and no other non-identity symmetry keeps the pair; its index is $4$. The stabiliser of the diagonal $\lbrace 1, 3 \rbrace$ is $\lbrace e, r^2, s, r^2 s \rbrace$, of index $2$. There are no fixed points, and the orbit equation reads $6 = 0 + 4 + 2$.

Now let only the subgroup $\langle r^2 \rangle = \lbrace e, r^2 \rbrace$ act. The half turn $r^2 = (1\,3)(2\,4)$ keeps each diagonal and swaps opposite sides: $\lbrace 1, 2 \rbrace$ with $\lbrace 3, 4 \rbrace$, and $\lbrace 2, 3 \rbrace$ with $\lbrace 1, 4 \rbrace$. So the two diagonals are fixed points, a set of representatives of the non-trivial orbits is the pair of sides $\lbrace 1, 2 \rbrace$, $\lbrace 2, 3 \rbrace$, each with trivial stabiliser, and the orbit equation reads $6 = 2 + 2 + 2$.

<!-- unit: kind=false-statement id=grp.actions.false-faithful-transitive-is-regular check=attacked,script -->
**False: "a faithful transitive action is regular."**

*Why it is tempting.* It holds for abelian groups ([[grp.actions.abelian-faithful-transitive-is-regular]]), and every regular action is faithful and transitive, so it looks like a converse.

*Witness.* $S_3$ acting on the set with elements $1, 2, 3$. It is faithful, since only the identity permutation fixes all three points, and transitive, since $(1\,2)$ and $(1\,3)$ carry $1$ to $2$ and to $3$. But $G_1 = \lbrace e, (2\,3) \rbrace$ is not trivial. No group of smaller order is a witness: a group of order less than $6$ has order $1$, $2$, $3$ or $5$, and is then cyclic, or order $4$, and is then abelian ([[grp.pgroups.order-p-squared]]); in each case the theorem applies. A witness of order $8$ is $D_4$ acting on the corners of the square, in the worked example above.

*Where the argument fails.* Proof A of the abelian theorem uses $g G_x g^{-1} = G_x$. Here the conjugates of $G_1$ are the three subgroups $\lbrace e, (2\,3) \rbrace$, $\lbrace e, (1\,3) \rbrace$, $\lbrace e, (1\,2) \rbrace$, whose intersection, the kernel, is trivial although each of them has order $2$.

<!-- unit: kind=false-statement id=grp.actions.false-abelian-faithful-is-free check=attacked,script -->
**False: "a faithful action of an abelian group is free" (transitivity dropped).**

*Why it is tempting.* It is the abelian theorem with one hypothesis fewer, and Proof B never seems to use transitivity in its displayed line.

*Witness.* $C_2 = \lbrace e, t \rbrace$ acting on the set with elements $1, 2, 3$, with $t = (1\,2)$. The action is faithful, since $t$ moves $1$, and the group is abelian, but $t$ fixes $3$, so $G_3 = C_2$.

*Where the argument fails.* Proof B writes the point $y$ as $h \cdot x$, which needs $y$ to be in the orbit of $x$. Here $t$ fixes $3$, and $1$ is not of the form $h \cdot 3$.

*Faithfulness dropped.* $C_2$ acting on a set with one point is transitive, and the group is abelian, but the stabiliser of the point is $C_2$. Proof A fails at the last step: the kernel equals the stabiliser, but nothing makes it trivial.

<!-- unit: kind=false-statement id=grp.actions.false-normal-subgroup-of-transitive-is-transitive check=attacked,script -->
**False: "a non-trivial normal subgroup of a faithful transitive group is transitive."**

*Why it is tempting.* By [[grp.actions.normal-subgroup-orbits-equal-size]] the orbits of a normal subgroup all have the same size and are permuted transitively, so there seems no room for more than one. And for a set of prime size it is true (Exercise 13).

*Witness.* $C_4 = \langle r \rangle$ acting on the corners of the square, which is regular, hence faithful and transitive. Its subgroup $\langle r^2 \rangle = \lbrace e, (1\,3)(2\,4) \rbrace$ is normal, because $C_4$ is abelian, and it is not trivial. Its orbits are $\lbrace 1, 3 \rbrace$ and $\lbrace 2, 4 \rbrace$.

*Where the argument fails.* The theorem gives orbits of a common size $k$ with $mk = |X|$, where $m$ is the number of orbits. Nothing forces $m = 1$: here $k = m = 2$. The orbits of $N$ form blocks. In a primitive action the only blocks are single points and the whole set, so the statement holds for every primitive action: an orbit of $N$ that is a single point would make every orbit a single point, so that $N$ would lie in the kernel, which is trivial. The statement can also hold for an action that is not primitive. For instance $A_5$ acting on itself by left multiplication is regular, hence faithful and transitive; its only normal subgroup other than $\lbrace e \rbrace$ is $A_5$ itself ([[grp.permutations.a5-simple]]), which is transitive; yet the left cosets $x H$ of a subgroup $H$ of order $2$ form $30$ blocks of size $2$, since $g$ carries $x H$ to $(gx) H$, so the action is not primitive.

<!-- unit: kind=false-statement id=grp.actions.false-equal-sizes-means-regular check=attacked,script -->
**False: "a faithful action of a finite group $G$ on a set $X$ with $|X| = |G|$ is regular."**

*Why it is tempting.* Part 3 of [[grp.actions.regular-criteria]] says $|X| = |G|$ forces regularity, and faithfulness looks like a substitute for its hypothesis.

*Witness.* The subgroup $H = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$ of $S_4$, acting on the set with elements $1, 2, 3, 4$. It is faithful because its elements are distinct permutations of these points, and $|H| = 4 = |X|$. Its orbits are $\lbrace 1, 2 \rbrace$ and $\lbrace 3, 4 \rbrace$, so it is not transitive, and $(3\,4)$ fixes $1$, so it is not free. No smaller group is a witness. A faithful action of a group of order $1$, $2$ or $3$ on a set of the same size makes the group isomorphic to a subgroup of $S_1$, $S_2$ or $S_3$ of that order, and these are $S_1$, $S_2$ and $A_3$, each transitive, so regular by part 3. For order $4$ with $G = C_4$, a generator acts as a permutation of four points of order $4$, which is a $4$-cycle, so again the action is transitive and regular. So a witness has order $4$ and is not cyclic: it is a copy of $V_4$, and the three subgroups of $S_4$ generated by two disjoint transpositions are the only ones.

*Where the argument fails.* Part 3 needs transitivity: its proof uses that $\omega_x$ is surjective. Here $\omega_1$ has image $\lbrace 1, 2 \rbrace$.

<!-- unit: kind=false-statement id=grp.actions.false-subgroup-orbits-equal-size check=attacked,script -->
**False: "if $G$ acts transitively on $X$, the orbits of any subgroup all have the same size" (normality dropped).**

*Why it is tempting.* The theorem on normal subgroups proves it with no visible use of normality in statement 2 beyond "$g$ carries an orbit to an orbit".

*Witness.* $S_3$ acting on the set with elements $1, 2, 3$, and $H = \lbrace e, (1\,2) \rbrace$. The orbits of $H$ are $\lbrace 1, 2 \rbrace$ and $\lbrace 3 \rbrace$.

*Where the argument fails.* In Proof A, $g \cdot (H \cdot x) = (g H g^{-1}) \cdot (g \cdot x)$ is an orbit of the conjugate subgroup $g H g^{-1}$, which need not be $H$. Here $g = (1\,3)$ carries the orbit $\lbrace 1, 2 \rbrace$ to $\lbrace 3, 2 \rbrace$, which is an orbit of $g H g^{-1} = \lbrace e, (2\,3) \rbrace$ and not an orbit of $H$.

## Exercises

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** $D_4$ acts on the corners of the square, labelled as above. For each subgroup below, list its orbits on the corners and say whether it acts transitively.

(a) $\lbrace e, r^2 \rbrace$, the half turn.
(b) $\lbrace e, s \rbrace$, a reflection in a diagonal.
(c) $\lbrace e, rs \rbrace$, a reflection in a line through the midpoints of two opposite sides.
(d) The trivial subgroup $\lbrace e \rbrace$.
(e) Which subgroups of $D_4$ act transitively on the corners?

<details>
<summary>Solution</summary>

**Answer.** (a) $\lbrace 1, 3 \rbrace$, $\lbrace 2, 4 \rbrace$; not transitive. (b) $\lbrace 1 \rbrace$, $\lbrace 3 \rbrace$, $\lbrace 2, 4 \rbrace$; not transitive. (c) $\lbrace 1, 2 \rbrace$, $\lbrace 3, 4 \rbrace$; not transitive. (d) Four orbits, $\lbrace 1 \rbrace, \lbrace 2 \rbrace, \lbrace 3 \rbrace, \lbrace 4 \rbrace$; not transitive. (e) Exactly three: $\langle r \rangle$, the group $V = \lbrace e, r^2, rs, r^3 s \rbrace$, and $D_4$.

For a subgroup $H$, the orbit of a corner $x$ under $H$ is the set of its images under the elements of $H$, and the stabiliser of $x$ in $H$ is $H \cap G_x$, where $G_x$ is its stabiliser in $D_4$. From the worked example, $G_1 = G_3 = \lbrace e, s \rbrace$ and $G_2 = G_4 = \lbrace e, r^2 s \rbrace$.

(a) $r^2 = (1\,3)(2\,4)$ swaps $1$ with $3$ and $2$ with $4$.
(b) $s = (2\,4)$ fixes $1$ and $3$ and swaps $2$ and $4$. Here $H \cap G_1 = H$, so $1$ is a fixed point of $H$.
(c) $rs = (1\,2)(3\,4)$.
(d) The identity moves nothing, so each corner is an orbit by itself. This is the most extreme failure of transitivity, and the action is still free.

In (a) to (d) the orbits have sizes dividing $|H|$, and a subgroup of order $1$ or $2$ cannot have an orbit of size $4$, so none is transitive. This also settles the other two subgroups of order $2$, $\lbrace e, r^2 s \rbrace$ and $\lbrace e, r^3 s \rbrace$.

(e) A transitive subgroup has an orbit of size $4$, so its order is divisible by $4$: it has order $4$ or $8$. The subgroups of order $4$ are $\langle r \rangle$, $V = \lbrace e, r^2, rs, r^3 s \rbrace$ and $W = \lbrace e, r^2, s, r^2 s \rbrace$. The first two are transitive by the opening pair. In $W$, every element sends $1$ into $\lbrace 1, 3 \rbrace$: $e$ and $s$ fix $1$, and $r^2$ and $r^2 s = (1\,3)$ send it to $3$. So $W$ has orbits $\lbrace 1, 3 \rbrace$ and $\lbrace 2, 4 \rbrace$. The whole group $D_4$ is transitive.

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]].

**Where else.** Restricting the action to a subgroup and watching one orbit break up is the method of [[grp.sylow.conjugacy]]; in [[x.grp.actions.orbit-stabiliser.05]] it gives a witness that orbit sizes of a subgroup need not divide those of the group.

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.02 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 2.** Supply the missing expression, and its reason, in this proof that an element of $G$ never carries a point out of its orbit.

> Let $O = G \cdot x$, let $g \in G$ and let $y \in O$, say $y = h \cdot x$ with $h \in G$. Then $g \cdot y = g \cdot (h \cdot x) = \underline{\qquad}$, which lies in $O$. So $g \cdot O \subseteq O$.

Then say how to get the reverse inclusion $O \subseteq g \cdot O$.

<details>
<summary>Solution</summary>

**Answer.** The missing expression is $(gh) \cdot x$.

The equality $g \cdot (h \cdot x) = (gh) \cdot x$ is the second axiom of an action. The point $(gh) \cdot x$ lies in $O$ because $gh \in G$ and $O$ is the set of all points $k \cdot x$ with $k \in G$.

For the reverse inclusion, apply what was proved to $g^{-1}$: for $y \in O$ the point $g^{-1} \cdot y$ lies in $O$. Then $y = e \cdot y = (g g^{-1}) \cdot y = g \cdot (g^{-1} \cdot y)$, which lies in $g \cdot O$.

**Techniques.** None from the registry. The step is the second axiom of an action, applied to $g$ and $h$.

**Where else.** This is statement 1 of [[grp.actions.decomposition-into-transitive-actions]]. Using the inverse to turn an inclusion into an equality is the same step as in the proof that conjugation preserves a normal subgroup ([[grp.cosets.normal-subgroup]]), where $g N g^{-1} \subseteq N$ for all $g$ already gives equality.

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.03 form=compute marking=rule level=2 check=attacked -->
**Exercise 3.** The orthogonal group $O_2$ is the group of real $2 \times 2$ matrices $M$ with $M^{\mathsf T} M = I$. It acts on $\mathbb{R}^2$, written as columns, by $M \cdot v = Mv$.

(a) Describe the orbits, and give a set of orbit representatives.
(b) Find the stabiliser of the vector $e_1$ with entries $1, 0$.

<details>
<summary>Solution</summary>

**Answer.** (a) The orbits are the set $\lbrace 0 \rbrace$ and, for each real $\rho > 0$, the circle $S_\rho$ of vectors of length $\rho$. The vectors $\rho e_1$ with $\rho \ge 0$ form a set of orbit representatives. (b) The stabiliser of $e_1$ has two elements, the identity and the reflection $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$.

(a) *Lengths are kept.* For $M \in O_2$ and $v \in \mathbb{R}^2$, the squared length of $Mv$ is $(Mv)^{\mathsf T}(Mv) = v^{\mathsf T} M^{\mathsf T} M v = v^{\mathsf T} v$, the squared length of $v$. So the orbit of $v$ lies inside the set of vectors of the same length as $v$. In particular $M \cdot 0 = 0$, so $\lbrace 0 \rbrace$ is an orbit.

*Any two vectors of the same positive length are in one orbit.* Let $\rho > 0$ and let $v$ have entries $a, b$ with $a^2 + b^2 = \rho^2$. The matrix

$$M = \frac{1}{\rho} \begin{pmatrix} a & -b \\ b & a \end{pmatrix}$$

satisfies $M^{\mathsf T} M = \frac{1}{\rho^2}\begin{pmatrix} a^2 + b^2 & 0 \\ 0 & a^2 + b^2 \end{pmatrix} = I$, so $M \in O_2$, and $M (\rho e_1) = v$. So every vector of length $\rho$ is in the orbit of $\rho e_1$, and the orbit of $\rho e_1$ is $S_\rho$.

So the orbits are $\lbrace 0 \rbrace$ and the circles $S_\rho$. Each orbit contains exactly one vector $\rho e_1$ with $\rho \ge 0$, namely the one with $\rho$ equal to the common length, so these vectors form a set of orbit representatives. The only fixed point is $0$. The action is not transitive, but by [[grp.actions.decomposition-into-transitive-actions]] it is transitive on each circle.

(b) $M e_1 = e_1$ says that the first column of $M$ is $e_1$. The condition $M^{\mathsf T} M = I$ says that the columns of $M$ have length $1$ and are perpendicular. A unit vector perpendicular to $e_1$ is $e_2$ or $-e_2$, where $e_2$ has entries $0, 1$. So $M$ is the identity or the reflection with columns $e_1$ and $-e_2$, and both lie in $O_2$.

**Techniques.** None from the registry. The orbits are found by an invariant (the length) and an explicit matrix for each point.

**Where else.** The same pattern, an invariant that separates orbits and an explicit element joining any two points with equal invariant, finds the conjugacy classes of $S_n$ by cycle type ([[grp.permutations.conjugacy-is-cycle-type]]). The rotations alone, the matrices above with $\rho = 1$, act regularly on each circle; compare [[grp.zoo.circle]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.04 form=compute marking=rule level=2 check=attacked -->
**Exercise 4.** The group $GL_2(\mathbb{R})$ of invertible real $2 \times 2$ matrices acts on $\mathbb{R}^2$ by $M \cdot v = Mv$.

(a) Show that the action is not transitive, and find its orbits.
(b) Find a subset of $\mathbb{R}^2$ on which the same rule gives a transitive action of $GL_2(\mathbb{R})$, as large as possible.
(c) Is the action in (b) regular?
(d) Find a subgroup of $GL_2(\mathbb{R})$ that acts regularly on the set of (b).

<details>
<summary>Solution</summary>

**Answer.** (a) The orbits are $\lbrace 0 \rbrace$ and the set of non-zero vectors. (b) The set $\mathbb{R}^2 \setminus \lbrace 0 \rbrace$. (c) No: the stabiliser of $e_1$ is the set of matrices with first row $1, b$ and second row $0, d$ with $d \ne 0$. (d) The matrices with first row $a, -b$ and second row $b, a$, with $a, b$ not both zero.

(a) $M \cdot 0 = 0$ for every $M$, so the orbit of $0$ is $\lbrace 0 \rbrace$, and since $\mathbb{R}^2$ has other points the action is not transitive. An invertible matrix sends a non-zero vector to a non-zero vector, so the non-zero vectors form a union of orbits. Let $v \ne 0$ have entries $v_1, v_2$, and let $M_v$ be the matrix with first column $v$ and second column with entries $-v_2, v_1$. Its determinant is $v_1^2 + v_2^2 \ne 0$, so $M_v \in GL_2(\mathbb{R})$, and $M_v e_1 = v$. So every non-zero vector is in the orbit of $e_1$, and the non-zero vectors form one orbit.

(b) By [[grp.actions.decomposition-into-transitive-actions]] the rule acts on each orbit, transitively. These are the only possible sets: if the rule gives a transitive action on a subset $Y$, then $M \cdot y \in Y$ for all $M$ and all $y \in Y$, so for any $y \in Y$ the orbit $GL_2(\mathbb{R}) \cdot y$ lies in $Y$, and transitivity on $Y$ says that it is all of $Y$. So $Y$ is an orbit, and the largest is $\mathbb{R}^2 \setminus \lbrace 0 \rbrace$.

(c) $M e_1 = e_1$ says that the first column of $M$ is $e_1$. Then $M$ has first row $1, b$ and second row $0, d$, with determinant $d$, so $M$ is invertible exactly when $d \ne 0$. The stabiliser is infinite, so the action is not free and not regular.

(d) Let $C$ be the set of the matrices $M_v$ of (a), one for each $v \ne 0$. Writing $v_1 = a$ and $v_2 = b$, these are the matrices with first row $a, -b$ and second row $b, a$; multiplying two of them gives another of the same shape, with $(a, b)$ multiplied like the complex numbers $a + bi$, and the inverse of one is another of that shape. So $C$ is a subgroup, a copy of the group of non-zero complex numbers. An element of $C$ is determined by its first column, which is its image of $e_1$, so exactly one element of $C$ carries $e_1$ to each non-zero vector: $C$ acts transitively, and the stabiliser of $e_1$ in $C$ is $\lbrace I \rbrace$. By [[grp.actions.regular-criteria]] (part 2, (b) implies (a)), the action of $C$ is regular.

**Techniques.** None from the registry. The orbits are read off from an invariant (being zero or not) and an explicit matrix; regularity in (d) is read off from criterion (b).

**Where else.** The same action is shown to be faithful in [[grp.actions.eg-general-linear-on-vectors]]. Over a finite field the same orbit and stabiliser give the order of $GL_2(\mathbb{F}_p)$, in [[x.grp.actions.orbit-stabiliser.14]]. The subgroup $C$ is the group of non-zero complex numbers acting on $\mathbb{C} \setminus \lbrace 0 \rbrace$ by multiplication, the action of a group on itself of [[grp.actions.eg-left-regular-action]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.05 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 5.** True or false? Give a proof or a witness for each.

(a) Whenever a group of order $55$ acts on a set with $39$ elements, some point is fixed by the whole group.
(b) Whenever a group of order $35$ acts on a set with $19$ elements, some point is fixed by the whole group.
(c) Whenever a group of order $35$ acts on a set with $19$ elements and no point is fixed by the whole group, there are exactly three orbits.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

By [[grp.actions.orbit-equation]], the size of the set is the number of fixed points plus a sum of indices, each at least $2$ and dividing the order of the group.

(a) The divisors of $55$ that are at least $2$ are $5$, $11$ and $55$, and $55 > 39$. If there were no fixed point, $39 = 5a + 11b$ for whole numbers $a, b \ge 0$. Then $11b \le 39$ gives $b \le 3$, and $39 - 11b$ is $39, 28, 17, 6$ for $b = 0, 1, 2, 3$, none a multiple of $5$. So there is a fixed point.

(b) Let $g = (1\,2\,3\,4\,5)(6\,7\,8\,9\,10\,11\,12)(13\,14\,15\,16\,17\,18\,19)$ in $S_{19}$. Its order is the least common multiple of $5$, $7$ and $7$, which is $35$, so $\langle g \rangle$ has order $35$. Its orbits on the set with elements $1, \dots, 19$ are the three cycles, of sizes $5$, $7$ and $7$, and there is no fixed point.

(c) Without fixed points, $19 = 5a + 7b$ with whole numbers $a, b \ge 0$, since $35 > 19$. Then $b \le 2$, and $19 - 7b$ is $19, 12, 5$ for $b = 0, 1, 2$; only $5$ is a multiple of $5$. So $a = 1$ and $b = 2$: one orbit of size $5$ and two of size $7$, three in all.

**Techniques.** [[tech.orbit-sizes-divide-the-order]].

**Where else.** [[x.grp.actions.orbit-stabiliser.04]] is the same argument for a group of order $15$. Exercise 17 asks for every size of set on which a group of order $pq$ must have a fixed point. With $p$-groups the same argument gives [[grp.actions.fixed-point-congruence]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.06 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 6.** Let $G$ act transitively on $X$. The lines below, put in the right order, prove that the action is regular if and only if, for all distinct $g, h \in G$ and all $x \in X$, $g \cdot x \ne h \cdot x$. Two lines do not belong. Give the order and name the two lines that do not belong.

- **A.** Then $g \cdot x = x = e \cdot x$, so $g$ and $e$ send $x$ to the same point; by hypothesis they are not distinct, that is $g = e$.
- **B.** By orbit–stabiliser $|X| = |G|$, so the map $k \mapsto k \cdot x$ is a bijection.
- **C.** First suppose the action is regular, and let $g, h \in G$ and $x \in X$ with $g \cdot x = h \cdot x$.
- **D.** The stabiliser $G_x$ is trivial because the action is regular, so $h^{-1} g = e$, that is $g = h$. This proves the first direction.
- **E.** Conversely, suppose distinct elements send every point to distinct points, and let $x \in X$ and $g \in G_x$.
- **F.** Since the action is transitive, there is $k \in G$ with $k \cdot x = h \cdot x$.
- **G.** Acting by $h^{-1}$ on both sides of that equation gives $(h^{-1} g) \cdot x = x$, so $h^{-1} g \in G_x$.
- **H.** So every stabiliser is trivial; the action is transitive by hypothesis, so it is regular.

<details>
<summary>Solution</summary>

**Answer.** C, G, D, E, A, H. Lines B and F do not belong.

C introduces $g$, $h$ and $x$ and the equation $g \cdot x = h \cdot x$ for the first direction. G starts from "that equation" and reaches $h^{-1} g \in G_x$, which is where D starts. D ends the first direction. E opens the converse and introduces $g \in G_x$, which A uses; A shows the stabiliser is trivial, and H concludes.

Line F is true, by transitivity, but nothing uses the element $k$ it introduces. Line B does not belong for two reasons: a count of elements needs $G$ finite, which is not assumed, and no line of the proof uses the orbit map.

The transitivity of the action is used only in H: the equivalence of "free" with "distinct elements send each point to distinct points" holds for every action, which is part 1 of [[grp.actions.regular-criteria]].

**Techniques.** None from the registry. The proof acts by an inverse to move from an equation between two images to a statement about a stabiliser.

**Where else.** The same equivalence, $g \cdot x = h \cdot x$ if and only if $h^{-1} g \in G_x$, is [[grp.actions.transporter-is-coset]] and the heart of [[grp.actions.orbit-stabiliser.proof-coset-bijection]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.07 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 7.** The following argument claims to show that a free action of a finite group $G$ on a finite set $X$ has $|X| = |G|$. Exactly one step is wrong. Which, and why? What is true instead?

> (1) Let $x \in X$.
> (2) The action is free, so $G_x = \lbrace e \rbrace$.
> (3) By orbit–stabiliser, $|G \cdot x| = |G| / |G_x| = |G|$.
> (4) The orbit $G \cdot x$ is a subset of $X$.
> (5) Hence $|X| = |G \cdot x| = |G|$.

<details>
<summary>Solution</summary>

**Answer.** Step (5).

From (4), $G \cdot x \subseteq X$ gives only $|X| \ge |G \cdot x|$. Equality needs $G \cdot x = X$, that is, transitivity, which is not assumed. Steps (1) to (4) are correct.

*Witness that the claim is false.* Let $C_2 = \lbrace e, t \rbrace$ act on the set with elements $1, 2, 3, 4$ with $t = (1\,2)(3\,4)$. The element $t$ fixes no point, so the action is free, but $|X| = 4 \ne 2$.

*What is true.* By (1) to (3), every orbit of a free action of a finite group has exactly $|G|$ points. The orbits partition $X$, so $|X|$ is $|G|$ times the number of orbits, and $|G|$ divides $|X|$. The action is regular exactly when there is one orbit, that is, when $|X| = |G|$.

**Techniques.** None from the registry. Each step is tested against what it claims to follow from.

**Where else.** The true statement, applied to a subgroup $H$ acting on $G$ by left multiplication, is Lagrange's theorem ([[grp.cosets.lagrange]]); see Exercise 10. The same slip, an inclusion read as an equality, is the flaw in [[grp.actions.false-orbit-size-divides-set]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.08 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 8.** Let $G$ be a finite group acting on a set $X$ with $|X| = |G|$. For each of the following, find an example, or show that none exists.

(a) The action is free but not transitive.
(b) The action is transitive but not free.
(c) The action is faithful, but neither free nor transitive.

<details>
<summary>Solution</summary>

**Answer.** (a) None exists. (b) None exists. (c) The subgroup $\lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$ of $S_4$ acting on the set with elements $1, 2, 3, 4$.

(a) $X$ is not empty, since $|X| = |G| \ge 1$. Let $x \in X$. Since the action is free, $G_x = \lbrace e \rbrace$, so by [[grp.actions.orbit-stabiliser]] the orbit $G \cdot x$ has $|G|$ points. It is a subset of $X$, which also has $|G|$ points, so it is all of $X$. Hence the action is transitive.

(b) Let the action be transitive and let $x \in X$. By [[grp.actions.transitive-orbit-stabiliser]], $|X| \cdot |G_x| = |G|$, and $|X| = |G|$, so $|G_x| = 1$: the stabiliser of $x$ is trivial, and by [[grp.actions.regular-criteria]] (part 2) the action is regular, hence free.

(c) This is the witness of [[grp.actions.false-equal-sizes-means-regular]]: the group has order $4$, it is faithful because its elements are distinct permutations of the four points, its orbits are $\lbrace 1, 2 \rbrace$ and $\lbrace 3, 4 \rbrace$, and $(3\,4)$ fixes $1$.

So, when $|X| = |G|$, free, transitive and regular are the same; faithful is weaker than all three.

**Techniques.** [[tech.compare-sizes-to-force-equality]].

**Where else.** The same squeeze, an orbit as large as the set, proves transitivity in [[x.grp.actions.orbit-stabiliser.03]] and in Exercise 12. It also proves part 3 of [[grp.actions.regular-criteria]] in Proof B.

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.09 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 9.** $D_4$ acts on the $16$ subsets of the set of corners of the square (think of each subset as the corners painted black), $g$ sending a subset $B$ to $g(B) = \lbrace g(b) : b \in B \rbrace$. Find the fixed points, a set of representatives of the non-trivial orbits, the stabiliser of each representative, and the orbit equation.

<details>
<summary>Solution</summary>

**Answer.** The fixed points are the empty set and the set of all four corners. Representatives of the non-trivial orbits, with their stabilisers and the sizes of their orbits:

- $\lbrace 1 \rbrace$: stabiliser $\lbrace e, s \rbrace$, orbit of size $4$ (the single corners);
- $\lbrace 2, 3, 4 \rbrace$: stabiliser $\lbrace e, s \rbrace$, orbit of size $4$ (the sets of three corners);
- $\lbrace 1, 2 \rbrace$: stabiliser $\lbrace e, rs \rbrace$, orbit of size $4$ (the sides);
- $\lbrace 1, 3 \rbrace$: stabiliser $\lbrace e, r^2, s, r^2 s \rbrace$, orbit of size $2$ (the diagonals).

The orbit equation is $16 = 2 + 4 + 4 + 4 + 2$.

*The rule is an action.* $e(B) = B$, and $(gh)(B) = g(h(B))$ because $(gh)(b) = g(h(b))$ for each corner $b$.

*Size is kept.* Each $g$ is a bijection of the corners, so $g(B)$ has as many elements as $B$. So the orbits lie inside the sets of subsets of a given size: one of size $0$, four of size $1$, six of size $2$, four of size $3$, one of size $4$. The empty set and the whole set are therefore fixed points, and no other subset is fixed, because $r$ moves every other subset: a set fixed by $r$ contains, with one corner, all four.

*Size $1$.* The action on single corners is the action on corners, which is transitive with $G_1 = \lbrace e, s \rbrace$ (the worked example). *Size $3$.* Taking complements, $g(X \setminus B) = X \setminus g(B)$, so the action on sets of three corners is the action on their complements: transitive, and $\lbrace 2, 3, 4 \rbrace$, the complement of $\lbrace 1 \rbrace$, has the same stabiliser $\lbrace e, s \rbrace$. *Size $2$.* This is [[grp.actions.eg-pairs-of-corners]]: the four sides form one orbit, with $\lbrace 1, 2 \rbrace$ stabilised by $\lbrace e, rs \rbrace$, and the two diagonals another, with $\lbrace 1, 3 \rbrace$ stabilised by $\lbrace e, r^2, s, r^2 s \rbrace$.

Each orbit size is $8$ divided by the order of the stabiliser, as [[grp.actions.orbit-stabiliser]] requires, and $2 + 4 + 4 + 4 + 2 = 16$ is [[grp.actions.orbit-equation]].

**Techniques.** None from the registry. The action is given, and the orbits are found by an invariant (the size of the subset) and the actions already known on corners and on pairs.

**Where else.** The number of orbits found here, six, is what [[grp.actions.orbit-counting]] computes from the fixed points of each element without finding the orbits. Splitting a set by an invariant that the group keeps, and then working size by size, is how the conjugacy classes of a group are found in [[grp.actions.class-equation]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** Let $H$ be a subgroup of a group $G$, and let $H$ act on the set $G$ by $h \cdot g = hg$.

(a) Show that this is an action and that it is free.
(b) Describe its orbits.
(c) When is it transitive?
(d) Deduce that if $G$ is finite then $|H|$ divides $|G|$.

<details>
<summary>Solution</summary>

(a) $e \cdot g = eg = g$, and $(h h') \cdot g = h h' g = h \cdot (h' \cdot g)$ by associativity, so it is an action. If $hg = g$, multiplying on the right by $g^{-1}$ gives $h = e$; so every stabiliser is trivial and the action is free.

(b) The orbit of $g$ is $\lbrace hg : h \in H \rbrace = Hg$, the right coset of $H$ containing $g$.

(c) It is transitive when $Hg = G$ for some $g$. Then $H = (Hg) g^{-1} = G g^{-1} = G$, because right multiplication by $g^{-1}$ is a bijection of $G$. Conversely, if $H = G$ then $Hg = G$. So the action is transitive exactly when $H = G$, and then it is the regular action of [[grp.actions.eg-left-regular-action]].

(d) Let $G$ be finite. The action is free, so by [[grp.actions.orbit-stabiliser]] each orbit has $[H : \lbrace e \rbrace] = |H|$ points. The orbits partition $G$ ([[grp.actions.orbits-partition]]), so $|G|$ is $|H|$ times the number of right cosets of $H$, and $|H|$ divides $|G|$. $\blacksquare$

As a by-product, the right cosets of $H$ partition $G$ and each has $|H|$ elements, with no separate argument needed.

**Techniques.** [[tech.act-on-itself-by-translation]].

**Where else.** This is Lagrange's theorem ([[grp.cosets.lagrange]]) recovered from an action. Letting $G$ act on itself by left multiplication gives Cayley's theorem ([[grp.permutations.cayley]]). Letting $H$ act on the left cosets of another subgroup $K$ gives the product formula in [[x.grp.actions.orbit-stabiliser.08]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.11 form=true-false marking=rule level=2 check=attacked -->
**Exercise 11.** True or false? Give a proof or a witness for each.

(a) If a group $G$ acts transitively on a set $X$ and there is a bijection between $G$ and $X$, then the action is regular.
(b) A faithful action of a group of prime order is free.
(c) A transitive action of a group of prime order $p$ on a set with at least two points is regular.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True.

(a) Let $G = \mathbb{Z} \times \mathbb{Z}$ act on $X = \mathbb{Z}$ by $(a, b) \cdot n = n + a$. This is an action: $(0, 0) \cdot n = n$, and $((a, b) + (a', b')) \cdot n = n + a + a' = (a, b) \cdot ((a', b') \cdot n)$. It is transitive, since $(m - n, 0)$ carries $n$ to $m$. Both sets are countably infinite, so there is a bijection between them: $\mathbb{Z}$ is in bijection with the set $\mathbb{N}$ of whole numbers $m \ge 0$ (send $n \ge 0$ to $2n$ and $n < 0$ to $-2n - 1$), so $\mathbb{Z} \times \mathbb{Z}$ is in bijection with $\mathbb{N} \times \mathbb{N}$, and $(m, m') \mapsto (m + m')(m + m' + 1)/2 + m'$ is a bijection from $\mathbb{N} \times \mathbb{N}$ to $\mathbb{N}$. But the stabiliser of $0$ is $\lbrace (0, b) : b \in \mathbb{Z} \rbrace$, which is infinite. Part 3 of [[grp.actions.regular-criteria]] needs $G$ finite: for infinite sets, a surjection between sets of the same size need not be injective, as $\omega_0 : (a, b) \mapsto a$ shows.

(b) $C_2 = \lbrace e, t \rbrace$ acting on the set with elements $1, 2, 3$ with $t = (1\,2)$: faithful, since $t$ moves $1$, but $t$ fixes $3$, so the action is not free.

(c) Let $|G| = p$, prime, act transitively on $X$ with $|X| \ge 2$. By [[grp.actions.transitive-orbit-stabiliser]], $|X|$ divides $p$, and $|X| \ge 2$, so $|X| = p = |G|$. By part 3 of [[grp.actions.regular-criteria]] the action is regular.

**Techniques.** [[tech.compare-sizes-to-force-equality]].

**Where else.** Part (a) is one instance of the general fact that counting arguments need finite sets; compare [[grp.actions.eg-translations-of-the-line]], where orbit–stabiliser holds as an equality of cardinals but gives no divisibility. Part (b) is [[grp.actions.false-abelian-faithful-is-free]]. In the proof of [[grp.actions.cauchy]] a group of order $p$ acts on a set, so every orbit has $1$ or $p$ points; by (c) the group acts regularly on each orbit of $p$ points.

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.12 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 12.** Let $G$ be the group of $24$ rotations of a cube ([[grp.actions.eg-cube-rotations]]). A *vertex–edge pair* is a pair $(v, E)$ with $v$ a vertex of the cube and $E$ an edge of the cube with $v$ as one of its ends. $G$ acts on the vertex–edge pairs by $g \cdot (v, E) = (g(v), g(E))$. How many vertex–edge pairs are there? Is the action transitive? Is it regular?

<details>
<summary>Solution</summary>

**Answer.** There are $24$ vertex–edge pairs, and the action is regular, so transitive.

*Count.* Each of the $8$ vertices is an end of $3$ edges, so there are $8 \times 3 = 24$ vertex–edge pairs.

*It is an action on vertex–edge pairs.* A rotation in $G$ sends vertices to vertices and edges to edges, and if $v$ is an end of $E$ then $g(v)$ is an end of $g(E)$; so $g \cdot (v, E)$ is a vertex–edge pair. The two axioms hold in each coordinate.

*Stabilisers.* Let $(v, E)$ be a vertex–edge pair, and let $g$ fix it. Then $g$ fixes $v$. By the cube example, the stabiliser of $v$ has three elements: the identity and the two rotations by a third of a turn about the long diagonal through $v$. Those two rotations permute the three edges at $v$ cyclically, each edge moving to another, because the three edges are spaced a third of a turn apart round that diagonal. So only the identity fixes $E$ as well, and the stabiliser of $(v, E)$ is trivial. The action is free.

*Transitive.* By [[grp.actions.orbit-stabiliser]] the orbit of any vertex–edge pair has $24 / 1 = 24$ points, which is all the vertex–edge pairs. So the action is transitive, and being free it is regular. Equivalently, $|G| = 24$ is the number of vertex–edge pairs, and part 3 of [[grp.actions.regular-criteria]] applies once transitivity is known; here transitivity itself came from the count.

So a rotation of the cube is determined by where it sends one vertex–edge pair, and any vertex–edge pair can be sent to any other.

**Techniques.** [[tech.compare-sizes-to-force-equality]].

**Where else.** The same squeeze proves that the rotations act transitively on vertices and on edges in [[grp.actions.eg-cube-rotations]]. The rotation group of each Platonic solid acts regularly on its vertex–edge pairs; for the other Platonic solids, see the lesson on them in this cluster and [[grp.linear.finite-subgroups-of-so3]]. With faces added, the full group of symmetries, reflections included, acts regularly on the triples (vertex, edge, face) with the vertex on the edge and the edge on the face; such a triple is what is usually called a *flag*. A polyhedron is usually called regular when its symmetry group is transitive on flags; the action on flags is then free automatically, since a symmetry that fixes a flag fixes a vertex, the midpoint of an edge, the centre of a face and the centre of the solid, four points not in one plane, and so is the identity.

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.13 form=prove marking=judged level=2 check=attacked -->
**Exercise 13.** Let $G$ act transitively on a set $X$ with $p$ elements, $p$ prime. Let $N \trianglelefteq G$, and suppose that some element of $N$ moves some point of $X$. Prove that $N$ acts transitively on $X$. Deduce that $p$ divides $|N|$ if $N$ is finite.

<details>
<summary>Solution</summary>

Let $N$ act on $X$ by the same rule. By [[grp.actions.normal-subgroup-orbits-equal-size]] all orbits of $N$ have the same size $k$, and if there are $m$ of them then $mk = p$. Since $p$ is prime, $k = 1$ or $k = p$.

If $k = 1$, every orbit of $N$ is a single point, so every element of $N$ fixes every point; but some element of $N$ moves some point. Hence $k = p$ and $m = 1$: there is one orbit, and $N$ is transitive. If $N$ is finite, the size $p$ of that orbit divides $|N|$ by [[grp.actions.orbit-stabiliser]]. $\blacksquare$

So in a faithful transitive action on a set of prime size, every normal subgroup other than $\lbrace e \rbrace$ is transitive. The hypothesis that $|X|$ is prime cannot be dropped: [[grp.actions.false-normal-subgroup-of-transitive-is-transitive]].

**Techniques.** [[tech.use-orbits-of-a-normal-subgroup-as-blocks]].

**Where else.** A transitive action on a set of prime size is primitive, and the statement is the case of [[grp.permutations.primitive-group]] that every normal subgroup of a primitive group that moves a point is transitive. The same step is used in proving that $PSL_n(F)$ is simple ([[grp.linear.iwasawa]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.14 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 14.** The quaternion group $Q_8$ has the eight elements $\pm 1, \pm i, \pm j, \pm k$, where $-1$ commutes with every element, $(-1)^2 = 1$, $i^2 = j^2 = k^2 = -1$, and $ij = k$, $ji = -k$.

(a) Show that every subgroup of $Q_8$ other than $\lbrace 1 \rbrace$ contains $-1$.
(b) Show that every faithful transitive action of $Q_8$ is regular, although $Q_8$ is not abelian.
(c) Show that $Q_8$ has no faithful action on a set with fewer than $8$ elements.

<details>
<summary>Solution</summary>

(a) Let $H$ be a subgroup with an element $h \ne 1$. If $h = -1$ we are done. Otherwise $h$ is one of $\pm i, \pm j, \pm k$, and $h^2 = (\pm 1)^2 \cdot i^2$ (or $j^2$, $k^2$) $= -1$, using that $-1$ commutes with everything. So $-1 = h^2 \in H$.

(b) $Q_8$ is not abelian because $ij = k \ne -k = ji$. Let $Q_8$ act faithfully and transitively on $X$, and let $x \in X$. Suppose $G_x \ne \lbrace 1 \rbrace$. By (a), $-1 \in G_x$. For any $y \in X$, transitivity gives $g$ with $y = g \cdot x$, and $G_y = g G_x g^{-1}$ by [[grp.actions.stabilisers-conjugate]], which contains $g (-1) g^{-1} = -1$. So $-1$ fixes every point, against faithfulness. Hence $G_x = \lbrace 1 \rbrace$, and the action is regular by [[grp.actions.regular-criteria]] (part 2, (b) implies (a)).

(c) Let $Q_8$ act faithfully on $X$. If every stabiliser were different from $\lbrace 1 \rbrace$, each would contain $-1$ by (a), and $-1$ would fix every point, against faithfulness. So some point $x$ has $G_x = \lbrace 1 \rbrace$, and by [[grp.actions.orbit-stabiliser]] its orbit has $8$ points. Hence $|X| \ge 8$. $\blacksquare$

So although $Q_8$ is isomorphic to a subgroup of $S_8$ (by its action on itself), it is not isomorphic to a subgroup of $S_n$ for any $n < 8$.

**Techniques.** None from the registry. The solution finds one element that lies in every non-trivial subgroup, so in every non-trivial stabiliser, and that element is in the kernel.

**Where else.** In $Q_8$ every subgroup is normal ([[grp.zoo.q8]], [[grp.cosets.dedekind-group]]), so Proof A of [[grp.actions.abelian-faithful-transitive-is-regular]] gives (b) directly. A faithful action on $n$ points is an embedding into $S_n$, which is the use made of actions in [[grp.actions.n-factorial]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.15 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 15.** Let $G$ act on a set $X$ with at least two elements, and let $X^{(2)}$ be the set of ordered pairs $(y, z)$ of distinct points of $X$. Define $g \cdot (y, z) = (g \cdot y, g \cdot z)$.

(a) Show that this is an action of $G$ on $X^{(2)}$.
(b) Prove that $G$ is transitive on $X^{(2)}$ if and only if $G$ is transitive on $X$ and, for some $x \in X$, the stabiliser $G_x$ is transitive on $X \setminus \lbrace x \rbrace$.
(c) Show that if $G$ is finite and transitive on $X^{(2)}$, then $|X|(|X| - 1)$ divides $|G|$.
(d) Decide for $S_4$, $A_4$ and $D_4$ acting on four points whether each is transitive on $X^{(2)}$, and for which the action on $X^{(2)}$ is regular.

<details>
<summary>Solution</summary>

(a) If $y \ne z$ then $g \cdot y \ne g \cdot z$, since acting by $g^{-1}$ on an equation $g \cdot y = g \cdot z$ gives $y = z$. So $g \cdot (y, z) \in X^{(2)}$. The two axioms hold in each coordinate.

(b) *First, $G_x$ acts on $X \setminus \lbrace x \rbrace$.* If $g \in G_x$ and $y \ne x$ then $g \cdot y \ne g \cdot x = x$, by the step in (a).

*Only if.* Suppose $G$ is transitive on $X^{(2)}$. Let $y, z \in X$. Choose $y' \ne y$ and $z' \ne z$, possible since $|X| \ge 2$. Some $g$ carries $(y, y')$ to $(z, z')$, so $g \cdot y = z$: $G$ is transitive on $X$. Now let $x \in X$ and $y, z \in X \setminus \lbrace x \rbrace$. Some $g$ carries $(x, y)$ to $(x, z)$; then $g \in G_x$ and $g \cdot y = z$. So $G_x$ is transitive on $X \setminus \lbrace x \rbrace$, for every $x$.

*If.* Suppose $G$ is transitive on $X$ and $G_x$ is transitive on $X \setminus \lbrace x \rbrace$ for a point $x$. Let $(y_1, z_1)$ and $(y_2, z_2)$ be in $X^{(2)}$. By transitivity on $X$ choose $a, b \in G$ with $a \cdot y_1 = x$ and $b \cdot y_2 = x$. By (a), $a \cdot z_1 \ne x$ and $b \cdot z_2 \ne x$, so there is $c \in G_x$ with $c \cdot (a \cdot z_1) = b \cdot z_2$. Put $g = b^{-1} c a$. Then

$$g \cdot y_1 = b^{-1} \cdot (c \cdot x) = b^{-1} \cdot x = y_2 , \qquad g \cdot z_1 = b^{-1} \cdot (c \cdot (a \cdot z_1)) = b^{-1} \cdot (b \cdot z_2) = z_2 ,$$

using $c \in G_x$ and $b^{-1} \cdot x = y_2$. So $G$ is transitive on $X^{(2)}$.

(c) $X^{(2)}$ has $|X|(|X| - 1)$ elements, and it is a single orbit, so its size divides $|G|$ by [[grp.actions.transitive-orbit-stabiliser]].

(d) *$S_4$.* Transitive on four points, and the stabiliser of $4$ is the group of all permutations of $1, 2, 3$, transitive on them; so $S_4$ is transitive on the $12$ ordered pairs. The stabiliser of the pair $(3, 4)$ is $\lbrace e, (1\,2) \rbrace$, so the action on pairs is not regular.

*$A_4$.* Transitive on four points, since $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$ carry $1$ to $2$, $3$ and $4$. The stabiliser of $4$ in $A_4$ contains $(1\,2\,3)$ and so is transitive on $1, 2, 3$. So $A_4$ is transitive on the $12$ ordered pairs. Since $|A_4| = 12$, the action on pairs is regular by part 3 of [[grp.actions.regular-criteria]].

*$D_4$.* $12$ does not divide $8$, so by (c) $D_4$ is not transitive on ordered pairs of corners. Concretely, $G_1 = \lbrace e, s \rbrace$ has orbits $\lbrace 3 \rbrace$ and $\lbrace 2, 4 \rbrace$ on the other corners: a symmetry fixing a corner cannot send an adjacent corner to the opposite one.

**Techniques.** None from the registry. Part (b) builds the required element as a product $b^{-1} c a$ that moves the first pair to a standard position, adjusts it there, and moves it back.

**Where else.** An action transitive on ordered pairs of distinct points is called *doubly transitive*; such actions are primitive, and they are the setting of [[grp.linear.iwasawa]]. Counting the ordered pairs as an orbit is the first step of [[x.grp.actions.orbit-stabiliser.01]]. Moving to a standard position and back is also how [[grp.actions.stabilisers-conjugate]] is proved.

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.16 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 16.** Let $G$ act transitively on $X$, let $N$ be a subgroup of $G$ that acts regularly on $X$ by the same rule, and let $x \in X$.

(a) Show that every $g \in G$ can be written in exactly one way as $g = nh$ with $n \in N$ and $h \in G_x$.
(b) Suppose now that $N \trianglelefteq G$. Show that for $h \in G_x$ and $n \in N$, $(h n h^{-1}) \cdot x = h \cdot (n \cdot x)$. So the bijection $n \mapsto n \cdot x$ from $N$ to $X$ carries the action of $G_x$ on $N$ by conjugation to the action of $G_x$ on $X$.
(c) Work this out for $S_4$ acting on $1, 2, 3, 4$, with $N = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ and $x = 4$. Which element of $N$ corresponds to each point? How does the stabiliser of $4$ act on the three elements of $N$ other than $e$?

<details>
<summary>Solution</summary>

(a) The action of $N$ is regular, so by [[grp.actions.regular-criteria]] (part 2) the map $n \mapsto n \cdot x$ is a bijection from $N$ to $X$. Let $g \in G$. The point $g \cdot x$ is $n \cdot x$ for exactly one $n \in N$. Put $h = n^{-1} g$; then $h \cdot x = n^{-1} \cdot (g \cdot x) = n^{-1} \cdot (n \cdot x) = x$, so $h \in G_x$ and $g = nh$. If also $g = n' h'$ with $n' \in N$ and $h' \in G_x$, then $n' \cdot x = n' \cdot (h' \cdot x) = g \cdot x = n \cdot x$, so $n' = n$ by injectivity, and then $h' = h$. Normality was not used: (a) holds for any subgroup acting regularly. The uniqueness is the statement $N \cap G_x = \lbrace e \rbrace$: the stabiliser of $x$ in $N$ is $N \cap G_x$, and it is trivial because $N$ acts regularly.

(b) Since $N$ is normal, $h n h^{-1} \in N$. Since $h^{-1} \in G_x$, $(h n h^{-1}) \cdot x = h \cdot (n \cdot (h^{-1} \cdot x)) = h \cdot (n \cdot x)$. Writing $\omega(n) = n \cdot x$, this says $\omega(h n h^{-1}) = h \cdot \omega(n)$.

(c) *$N$ is normal and regular.* $N$ consists of $e$ and all three products of two disjoint transpositions in $S_4$, a full conjugacy class with $e$ added ([[grp.permutations.conjugacy-is-cycle-type]]), so it is normal. Its elements carry $4$ to $4, 3, 2, 1$ respectively, so it is transitive, and $|N| = 4$ is the number of points, so it is regular by part 3 of [[grp.actions.regular-criteria]].

*The correspondence.* $n \mapsto n(4)$ sends $e \mapsto 4$, $(1\,4)(2\,3) \mapsto 1$, $(1\,3)(2\,4) \mapsto 2$, $(1\,2)(3\,4) \mapsto 3$. The stabiliser of $4$ is the group $S_3$ of all permutations of $1, 2, 3$. By (a), each of the $24$ elements of $S_4$ is $nh$ for exactly one $n \in N$ and $h \in S_3$, and $4 \times 6 = 24$.

*The action by conjugation.* By (b), conjugation by $h \in S_3$ permutes the three non-identity elements of $N$ exactly as $h$ permutes their labels $1, 2, 3$. For instance $h = (1\,2)$ conjugates $(1\,4)(2\,3)$, the element labelled $1$, to $(h(1)\ h(4))(h(2)\ h(3)) = (2\,4)(1\,3)$, the element labelled $2$.

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]].

**Where else.** Parts (a) and (b) say that $G$ is the internal semidirect product of $N$ by $G_x$ ([[grp.products.internal-semidirect-product]]); for $S_4$ this is $S_4 = V_4 \rtimes S_3$. Part (a) without normality is the factorisation through a transitive subgroup studied in the lesson on actions on cosets, after [[grp.actions.transitive-is-coset-action]]. If the action of $G$ is faithful, part (b) identifies $G$ with a subgroup of the holomorph of $N$ ([[grp.products.holomorph]]), through $nh \mapsto (n, \text{conjugation by } h)$. Faithfulness enters at one step: if $h \in G_x$ commutes with every element of $N$, then by (b) $h \cdot (n \cdot x) = n \cdot x$ for every $n$, so $h$ fixes every point and lies in the kernel; faithfulness gives $h = e$, so $G_x$ embeds in the automorphism group of $N$. In general it does so only for the image of $G$ in the group of permutations of $X$. Without faithfulness the identification of $G$ itself fails: $G = C_2 \times C_2$ acting on two points through its first factor, with $N = C_2 \times \lbrace e \rbrace$, satisfies the hypotheses, but $G$ has order $4$ and the holomorph of $C_2$ has order $2$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.transitive-and-regular.17 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 17.** Let $p < q$ be primes and let $G$ be a group of order $pq$.

(a) For which positive whole numbers $n$ does $G$ have an action on a set of $n$ points with no fixed point?
(b) Find the largest $n$ such that every action of every group of order $pq$ on $n$ points has a fixed point. Test the answer on $pq = 15$, $35$ and $55$.
(c) How many $n$ are there for which a fixed point is forced?

<details>
<summary>Solution</summary>

(a) *Answer: exactly the $n$ of the form $ap + bq$ with whole numbers $a, b \ge 0$.*

*Necessary.* By [[grp.actions.orbit-equation]], with no fixed point $n$ is a sum of indices that divide $pq$ and are at least $2$, so each is $p$, $q$ or $pq$. Since $pq = q \cdot p$, any orbit of size $pq$ can be counted as $q$ orbits of size $p$ in the sum, and $n = ap + bq$.

*Sufficient.* Because $p$ and $q$ divide $|G|$, the group $G$ has an element of order $q$ and one of order $p$ ([[grp.actions.cauchy]]); let $Q$ and $P$ be the subgroups they generate. $G$ acts transitively on the left cosets of $Q$ by $g \cdot yQ = gyQ$ ([[grp.actions.coset-action]]), a set of $[G : Q] = p$ points, so with no fixed point, since $p \ge 2$; likewise on the $q$ left cosets of $P$. By statement 4 of [[grp.actions.decomposition-into-transitive-actions]], $a$ disjoint copies of the first and $b$ of the second give an action on $ap + bq$ points with no fixed point.

(b) *Conjecture from small cases.* For $p = 3$, $q = 5$ the numbers that are not of the form $3a + 5b$ are $1, 2, 4, 7$; for $5$ and $7$ they end at $23$; for $5$ and $11$ at $39$. The largest is $pq - p - q$ in each case: $7$, $23$ and $39$. (The case $39$ is part (a) of Exercise 5.)

*Proof that $pq - p - q$ is not of the form $ap + bq$.* If $ap + bq = pq - p - q$, then $(a + 1) p + (b + 1) q = pq$. Then $q$ divides $(a + 1) p$, and $q$ does not divide $p$, so $q$ divides $a + 1$; likewise $p$ divides $b + 1$. So $a + 1 \ge q$ and $b + 1 \ge p$, and the left side is at least $qp + pq = 2pq > pq$, a contradiction.

*Proof that every $n > pq - p - q$ is of that form.* Since $p$ is invertible modulo $q$, there is $a$ with $0 \le a \le q - 1$ and $ap \equiv n$ modulo $q$. Then $n - ap$ is a multiple of $q$, and $n - ap \ge n - (q - 1) p > pq - p - q - pq + p = -q$. A multiple of $q$ greater than $-q$ is at least $0$, so $n - ap = bq$ with $b \ge 0$.

So the answer is $n = pq - p - q$: by (a), every action of a group of order $pq$ on that many points has a fixed point, and for every larger $n$ every group of order $pq$ has an action on $n$ points with none.

(c) *Answer: $(p - 1)(q - 1)/2$.* Pair each $n$ with $0 \le n \le pq - p - q$ with $pq - p - q - n$. Exactly one of each pair is of the form $ap + bq$: not both, since the sum of two such numbers would be such a number, and $pq - p - q$ is not; and at least one, by an argument like the one in (b): write $n \equiv ap$ modulo $q$ with $0 \le a \le q - 1$; if $n - ap \ge 0$ then $n$ is of the form, and if $n - ap < 0$ then $n - ap \le -q$, so $pq - p - q - n = (q - 1 - a) p + (- (n - ap) - q)$, and the last bracket is a non-negative multiple of $q$. The numbers $0, 1, \dots, pq - p - q$ are $pq - p - q + 1 = (p - 1)(q - 1)$ in number. This is even, because $q$ is an odd prime (it is larger than $p \ge 2$), so no number is paired with itself, and there are $(p - 1)(q - 1)/2$ pairs. So exactly $(p - 1)(q - 1)/2$ of the numbers $0, 1, \dots, pq - p - q$ are not of the form. None of them is $0$, which is of the form, and every number larger than $pq - p - q$ is of the form by (b). So the positive $n$ for which a fixed point is forced number $(p - 1)(q - 1)/2$. For $15$, $35$, $55$ that is $4$, $12$, $20$.

*What else a reader might find.* For a group whose order has more prime factors, the same question asks which $n$ are sums of indices of proper subgroups, and the answer depends on which subgroups exist, not only on the order: a group of order $12$ acting without fixed points can have orbits of size $2$, $3$, $4$ or $6$, and $A_4$, which has no subgroup of order $6$, has no orbit of size $2$. The largest number that is not a combination of two coprime numbers $p$ and $q$ is a classical result on coins, due to Sylvester.

**Techniques.** [[tech.orbit-sizes-divide-the-order]].

**Where else.** [[x.grp.actions.orbit-stabiliser.04]] and Exercise 5 are single cases. Building an action with given orbit sizes from actions on cosets is the content of [[grp.actions.transitive-is-coset-action]]; for groups of prime power order the analogous question is governed by [[grp.actions.fixed-point-congruence]].

</details>

## Techniques in this lesson

**[[tech.restrict-the-action-to-a-subgroup]]: let only a subgroup act.** Each orbit of $G$ breaks into orbits of $H$, and the stabiliser of $x$ in $H$ is $H \cap G_x$. Used here in both proofs of [[grp.actions.normal-subgroup-orbits-equal-size]] (the subgroup $N$ acting, with $N_x = N \cap G_x$), in the worked example on pairs of corners (the subgroup $\langle r^2 \rangle$), in Exercise 1 (the subgroups of $D_4$ on corners) and in Exercise 16 (the stabiliser of $x$ in $N$ is $N \cap G_x = \lbrace e \rbrace$). Where else: [[grp.sylow.conjugacy]]; [[grp.permutations.class-splitting-in-an]]; [[grp.sylow.counting]].

**[[tech.use-orbits-of-a-normal-subgroup-as-blocks]]: the orbits of a normal subgroup are permuted.** For a transitive group, the orbits of a normal subgroup are carried to one another, so they all have one size and form blocks. Used here in Proof A of [[grp.actions.normal-subgroup-orbits-equal-size]] and in Exercise 13 (a set of prime size has no blocks but points and the whole set). Where else: [[grp.permutations.primitive-group]]; [[grp.linear.iwasawa]]; [[grp.products.wreath-product]].

**[[tech.compare-sizes-to-force-equality]]: prove half and let the count give the rest.** Used here in Proof B of [[grp.actions.regular-criteria]] (a surjection between finite sets of equal size is a bijection), in Exercise 8 (an orbit of $|G|$ points in a set of $|G|$ points), in Exercise 11(c) (a size that divides $p$ and is at least $2$) and in Exercise 12 (an orbit of $24$ vertex–edge pairs among $24$). Where else: [[grp.products.internal-direct-product]]; [[grp.sylow.order-pq]]; [[x.grp.actions.orbit-stabiliser.03]].

**[[tech.act-on-itself-by-translation]]: let the group, or a subgroup, act on its own elements by left multiplication.** The action is free and the orbits of a subgroup are its right cosets. Used here in [[grp.actions.eg-left-regular-action]] and Exercise 10. Where else: [[grp.permutations.cayley]]; [[grp.cosets.lagrange]]; [[grp.sylow.existence]].

**[[tech.fibres-are-cosets]]: the elements with a given effect form a coset.** Used here in Proof B of [[grp.actions.regular-criteria]], where the fibres of the orbit map are the cosets $h G_x$, so the map is injective exactly when $G_x$ is trivial. Where else: [[grp.actions.orbit-stabiliser]]; [[grp.homs.first-isomorphism]]; [[grp.linear.projective-groups]].

**[[tech.orbit-sizes-divide-the-order]]: write the set as a sum of divisors of the group order.** Used here in Exercises 5 and 17, where the orbit equation and arithmetic force or forbid a fixed point. Where else: [[grp.actions.fixed-point-congruence]]; [[grp.actions.class-equation]]; [[grp.sylow.counting]].

Exercises 2, 3, 4, 6, 7, 9, 14 and 15 use none of these techniques. Each says so in its solution, with what it uses in their place. [[tech.let-the-group-act]] is not used in this lesson: in every exercise the action is given in the statement, except Exercise 17, where actions on cosets are built only to realise orbit sizes.

## Connections

- **What this lesson uses.** The orbit–stabiliser theorem and the conjugacy of stabilisers along an orbit ([[grp.actions.orbit-stabiliser]], [[grp.actions.stabilisers-conjugate]]), the lemma that the elements carrying $x$ to $y$ form a coset ([[grp.actions.transporter-is-coset]]), and the notion of a normal subgroup ([[grp.cosets.normal-subgroup]]).
- **What uses it.** The orbit equation is the frame of the class equation ([[grp.actions.class-equation]]), which is the orbit equation for conjugation, and of the fixed-point congruence for $p$-groups ([[grp.actions.fixed-point-congruence]]), which is the orbit equation read modulo $p$. The decomposition into transitive actions reduces the study of all actions to transitive ones, and [[grp.actions.transitive-is-coset-action]] then identifies each transitive action with an action on cosets.
- **What it specialises.** A regular action is the transitive action whose stabiliser is trivial; by Proof B of [[grp.actions.regular-criteria]] it is the action of $G$ on itself by left multiplication, which is the action behind Cayley's theorem ([[grp.permutations.cayley]]).
- **What it generalises.** The abelian theorem generalises, by Proof A, to any transitive action whose stabiliser is normal, and so to groups in which every subgroup is normal ([[grp.cosets.dedekind-group]], Exercise 14).
- **What it illuminates.** The theorem on normal subgroups says that their orbits form blocks, the starting point of [[grp.permutations.primitive-group]].
- **What it is easily confused with.** Faithful and transitive is not regular ($S_3$ on three points); a normal subgroup of a transitive group need not be transitive (a half turn among rotations of the square); $|X| = |G|$ forces regularity only for transitive actions of finite groups; an abelian group need not act freely unless it acts transitively; the orbits of a subgroup that is not normal can have different sizes. Each is a false statement above or an exercise with a witness.

No connection was looked for outside group theory.

## Check record

**Attack, round 1.** On 4 December 2026 one attacker, running on the same model as the writer because the stronger attacker model was unavailable, worked from this file and the mathematics only. It re-derived every proof and every solution, and recomputed the concrete claims by hand and with sympy: the tables of the opening pair, the stabilisers and conjugations of the worked example, both orbit equations on pairs of corners, the transitive subgroups of $D_4$, the orbit equation on the $16$ subsets, the ordered pairs for $A_4$ and $D_4$, and the non-representable numbers of Exercise 17. It examined every unit. It raised 10 objections: 2 errors, 1 gap, 2 unclear, 5 nits. It found every statement, every proof and every stated answer correct; both errors were in commentary. All 10 were accepted and fixed. None is open and no unit is disputed.

**The objections, and what was done about each.**

1. [[grp.actions.false-normal-subgroup-of-transitive-is-transitive]], error. "Where the argument fails" said that the statement holds only for primitive actions; primitivity is sufficient, not necessary. Fixed: the paragraph now proves that the statement holds for every primitive action, and gives an action that is not primitive for which it also holds, $A_5$ acting on itself by left multiplication, with $30$ blocks of size $2$. The script asserts that action, the simplicity of $A_5$ by normal closures, and the blocks.
2. [[x.grp.actions.transitive-and-regular.16]], error. "Where else" said that part (b) identifies $G$ with a subgroup of the holomorph of $N$, which needs the action to be faithful. Fixed: the sentence now assumes faithfulness, says that in general only the image of $G$ in the group of permutations of $X$ is so identified, and gives the witness $C_2 \times C_2$ acting on two points through its first factor. The script asserts the witness.
3. [[grp.actions.normal-subgroup-orbits-equal-size.proof-conjugate-stabilisers-inside-n]], unclear. The comparison of the two proofs said that the stabilisers in $N$ are not one class under conjugation by $N$, which read as "never". Fixed: "not necessarily", with the witness $N = \lbrace e, r^2, s, r^2 s \rbrace$ in $D_4$ on the corners; the script asserts it as an instance.
4. [[x.grp.actions.transitive-and-regular.12]], unclear. The exercise called a pair (vertex, edge) a *flag*, while a flag of a polyhedron is usually a triple (vertex, edge, face), and "Where else" mixed the two. Fixed: the pairs are now called vertex–edge pairs throughout the exercise and in "Techniques in this lesson", and "Where else" says that the rotation group of each Platonic solid acts regularly on its vertex–edge pairs and that the full symmetry group acts regularly on flags, the usual definition of a regular polyhedron. The answer and the script are unchanged.
5. [[grp.actions.decomposition-into-transitive-actions.proof-restrict-to-an-orbit]], gap. Statement 4 did not say why the second axiom at $y$ is computed inside one $X_i$. Fixed: the proof now notes that $h \cdot y$ lies in $X_i$, so $g \cdot (h \cdot y)$ is computed by the action on $X_i$.
6. [[grp.actions.regular-criteria]], nit. The remark after the statement cited one witness for two claims, and it covers only the second. Fixed: the remark now gives a witness for the first, $C_2 = \lbrace e, (1\,2) \rbrace$ on three points, with $G_1$ trivial and $G_3 = C_2$; the script asserts it as an instance.
7. [[grp.actions.pair-rotations-and-four-group]], nit. "The product of any two of them is the third" fails for an element times itself. Fixed: "any two distinct ones".
8. [[grp.actions.transitive-orbit-stabiliser.proof-one-orbit]], nit. Statement 3 cites the orbit equation and the *Uses* line omitted it. Fixed: added.
9. [[grp.actions.regular-criteria.proof-orbit-map-is-a-bijection]] (the comparison of the two proofs), nit. "Proof A shows which subgroups occur as stabilisers" overstated what Proof A does. Fixed: it now says that Proof A uses that the stabilisers are the conjugates of one of them, so that triviality of one spreads to all.
10. [[x.grp.actions.transitive-and-regular.14]], nit. "$Q_8$ is a subgroup of $S_8$" should be "isomorphic to a subgroup". Fixed, and the same wording was corrected in [[grp.actions.false-equal-sizes-means-regular]].

**Changed after the attack.** The text of eleven units changed: [[grp.actions.pair-rotations-and-four-group]], [[grp.actions.regular-criteria]], [[grp.actions.transitive-orbit-stabiliser.proof-one-orbit]], [[grp.actions.regular-criteria.proof-orbit-map-is-a-bijection]], [[grp.actions.decomposition-into-transitive-actions.proof-restrict-to-an-orbit]], [[grp.actions.normal-subgroup-orbits-equal-size.proof-conjugate-stabilisers-inside-n]], [[grp.actions.false-normal-subgroup-of-transitive-is-transitive]], [[grp.actions.false-equal-sizes-means-regular]] and Exercises 12, 14 and 16; so did the section "Techniques in this lesson". The changed text was re-examined in round 2.

**Attack, round 2.** On 4 December 2026 a second attacker, a fresh agent given this file, the round-1 objections and the list of changed units, worked from the mathematics only. It re-derived every changed unit and recomputed their concrete claims, by hand and with a script: the permutations $rs$, $r^2 s$, $r^3 s$; the normality of $\lbrace e, r^2, s, r^2 s \rbrace$ in $D_4$ and its stabilisers at corners $1$ and $2$; the blocks of $A_5$; the witness $C_2 \times C_2$; the counts of vertex–edge pairs and of flags; the labelling and conjugation of Exercise 16(c). It confirmed that all ten round-1 fixes do what this record says. It raised 3 objections, all nits. All 3 were accepted and fixed. None is open and no unit is disputed.

1. The record of round 1 ("Changed after the attack"), nit. It said "ten units" and listed eleven. Fixed: "eleven".
2. [[x.grp.actions.transitive-and-regular.12]], nit. "Where else" made regularity of the action on flags the definition of a regular polyhedron; the usual definition asks only for transitivity on flags, and freeness follows. Fixed: the sentence now states the definition with transitivity and gives the reason the action is then free (a symmetry fixing a flag fixes four points not in one plane).
3. [[x.grp.actions.transitive-and-regular.16]], nit. "Where else" did not show where faithfulness is used in embedding $G$ in the holomorph of $N$. Fixed: it now names the map and shows that an element of $G_x$ centralising $N$ fixes every point by (b), so faithfulness makes it $e$. The script is unchanged; the new step is argued in the text.

**Changed in round 2.** The text of two units changed: Exercises 12 and 16 (both in "Where else"), and this record. The script did not change.

**Script.** `checks/transitive_and_regular.py` asserts the concrete claims of every unit marked `script`:

- the opening pair (the two tables, the group laws of $V$, the element orders that tell $C_4$ from $V$);
- the worked example on $D_4$ and the corners (orbit, stabilisers of all four corners, kernel, the count, the conjugation $r G_1 r^{-1} = G_2$);
- the example of $S_3$ acting on itself (regular; no non-identity element has a fixed point);
- the example on pairs of corners (both orbit equations, with the stabilisers);
- the witnesses of the five false statements, and the claims of minimality: every faithful transitive action of a group of order less than $6$ is regular (checked over all transitive subgroups of $S_n$ of order less than $6$, $n \le 5$), and the subgroups of $S_n$ of order $n$ that are not regular, for $n \le 4$, are exactly the three generated by two disjoint transpositions; and, for the false statement on normal subgroups, that $A_5$ acting on itself is regular, that the normal closure of each of its elements other than $e$ is all of $A_5$, and that the left cosets of a subgroup of order $2$ form $30$ blocks of size $2$;
- the answers to Exercises 1, 5, 7, 8 (the witness of part (c)), 9, 12 (the cube in coordinates), 14, 15(d), 16 (part (c), and the witness $C_2 \times C_2$ in "Where else") and 17 (for all pairs of primes $p < q$ below $30$, and the remark on $A_4$).

It also asserts instances only, which do not earn the mark `script`: for Exercises 3 and 4, the symbolic identities that the matrices given are orthogonal or invertible, send $e_1$ (or $\rho e_1$) to the given vector, multiply like complex numbers, and have the stated stabilisers; for Exercise 8(a) and (b), that every subgroup of $S_n$ of order $n$, $n \le 4$, is free exactly when it is transitive; for Exercise 10, the orbits of $\lbrace e, (1\,2) \rbrace$ acting on $S_3$; for Exercise 11, the witness of (b), the bijections of (a) on a finite range, and (c) for the subgroups of order $p$ of $S_p$, $p = 2, 3, 5$; for Exercise 13, the case of $D_5$ on five points; for the remark after [[grp.actions.regular-criteria]], its witness on three points; for the comparison after Proof B of [[grp.actions.normal-subgroup-orbits-equal-size]], the witness in $D_4$. The infinite parts of Exercises 3, 4 and 11(a) are argued in the text only.
