---
id: lesson.grp.actions.class-equation
title: The conjugation action, conjugacy classes and the class equation
cluster: grp.actions
state: draft
assumes:
  - id: grp.actions.action
    reason: The proof that conjugation is an action checks the two axioms of an action; the kernel of an action is used in the same unit.
  - id: grp.actions.orbits-partition
    reason: The proof that conjugacy is an equivalence relation, and the proof of the class equation, use that the orbits of an action partition the set.
  - id: grp.actions.orbit-stabiliser
    reason: Proof A of the class-size theorem is the orbit–stabiliser theorem applied to conjugation.
  - id: grp.cosets.centre
    reason: The centre Z(G) and the fact that it is a subgroup are used from the first statement on.
  - id: grp.cosets.centraliser
    reason: The centraliser C_G(a) and the fact that it is a subgroup are used in the class-size theorem and in every class equation.
  - id: grp.cosets.coset
    reason: Proof B of the class-size theorem uses the criterion that xH = yH exactly when y^{-1}x lies in H.
  - id: grp.cosets.index
    reason: The class-size theorem and the class equation are stated with indices of centralisers.
  - id: grp.cosets.index-multiplicative
    reason: The class equation's remark that each term divides [G:Z(G)], and Exercise 14, use [G:Z] = [G:C][C:Z] for Z ≤ C ≤ G.
  - id: grp.cosets.lagrange
    reason: Turns indices into quotients of orders for finite groups throughout; Proof B of the smallest-prime theorem uses that the order of a subgroup of Aut(N) divides |Aut(N)|.
  - id: grp.cosets.normal-subgroup
    reason: The theorem that a normal subgroup is a union of classes uses the definition of a normal subgroup by conjugation.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: Exercises 8, 14 and 15 use that a group whose quotient by its centre is cyclic is abelian.
  - id: grp.cosets.index-two-normal
    reason: Exercise 9 uses that a subgroup of index 2 is normal.
  - id: grp.homs.aut-of-cyclic
    reason: Proof B of the smallest-prime theorem and Exercise 16 use that a cyclic group of prime order p has p - 1 automorphisms.
  - id: grp.homs.first-isomorphism
    reason: Proof B of the smallest-prime theorem uses that the image of a homomorphism out of G has order dividing |G|; the remark on inner automorphisms uses the theorem itself.
  - id: grp.homs.inner-automorphisms
    reason: The remark after the conjugation action identifies its image with the group of inner automorphisms.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: Exercises 6, 12 and 13 and the false statement on elements of equal order find classes in symmetric groups by cycle type.
  - id: grp.classification.order-up-to-7
    reason: The false statement on the number of classes and Exercise 13 need the list of groups of order at most 7.
  - id: grp.zoo.s3
    reason: The first case of the pair, and several witnesses.
  - id: grp.zoo.d4
    reason: The second case of the pair, and the false statement on class equations.
  - id: grp.zoo.q8
    reason: Exercise 1 and the false statement on class equations.
  - id: grp.actions.orbit
    reason: Item 1 of the conjugation action, and its proof, read the class of x off the definition of an orbit.
  - id: grp.actions.stabiliser
    reason: Item 2 of the conjugation action, and its proof, read the centraliser off the definition of a stabiliser.
  - id: grp.actions.stabilisers-conjugate
    reason: Exercise 4 uses that the stabilisers of two points of one orbit are conjugate, to show the index form does not depend on the representatives.
  - id: grp.zoo.a4
    reason: The example on A_4 and Exercise 13 take A_4 and its elements from the data sheet.
  - id: grp.zoo.dic3
    reason: Exercise 13 gives C_3 ⋊ C_4 as a second example of order 12.
  - id: grp.zoo.heisenberg-p
    reason: Exercise 15 uses the group of upper unitriangular 3 x 3 matrices over F_p as a non-abelian group of order p^3, in the remark on p = 3 and in part (d).
  - id: grp.classification.order-8
    reason: Exercise 13 uses that the non-abelian groups of order 8 are D_4 and Q_8.
  - id: grp.classification.order-2p
    reason: Exercise 13 uses that the only non-abelian group of order 10 is D_5.
  - id: grp.products.semidirect-product
    reason: Exercise 16(c) builds C_7 ⋊ C_3, and Exercise 15(d) builds F_p^3 ⋊ C_p, as semidirect products.
  - id: grp.permutations.sign
    reason: Exercise 12(a) takes the even part of a centraliser in S_5 as the kernel of the sign map restricted to it.
  - id: grp.permutations.alternating-group
    reason: The example on A_4 and Exercises 6 and 12 use A_n as the group of even permutations.
techniques: [tech.act-by-conjugation-on-elements, tech.orbit-sizes-divide-the-order, tech.interpret-the-fixed-points, tech.build-normal-subgroups-from-classes, tech.use-the-smallest-prime-divisor, tech.act-on-normal-subgroup-by-automorphisms, tech.conjugate-by-relabelling, tech.rule-out-cyclic-central-quotient, tech.search-the-small-groups-first]
connections:
  - from: grp.actions.class-equation
    rel: uses
    to: grp.actions.orbit-stabiliser
    reason: The class equation is the partition of G into the orbits of the conjugation action, with each orbit's size written as the index of its stabiliser, a centraliser.
  - from: grp.pgroups.centre-nontrivial
    rel: uses
    to: grp.actions.class-equation
    reason: In a group of order p^n every term of the class equation other than |Z(G)| is a power of p greater than 1, so p divides |Z(G)|; this lesson writes out that proof.
  - from: grp.actions.normal-of-smallest-prime-order-is-central
    rel: same-idea-as
    to: grp.actions.smallest-prime-index
    reason: Both map G into a group whose order has no prime factor at least p other than p itself (Aut(N) of order p - 1 here, S_p there), and both conclude because no prime factor of |G| is smaller than p.
  - from: grp.actions.conjugation-action
    rel: illuminates
    to: grp.homs.inner-automorphisms
    reason: The permutation representation of the conjugation action has kernel Z(G) and image the inner automorphisms, so the first isomorphism theorem gives Inn(G) isomorphic to G/Z(G).
  - from: grp.actions.normal-subgroup-is-union-of-classes
    rel: illuminates
    to: grp.permutations.a5-simple
    reason: Exercise 12 proves A_5 simple from its class sizes 1, 12, 12, 15, 20 alone, since no sum of 1 and some of the others divides 60 except 1 and 60.
  - from: grp.actions.class-equation
    rel: contrasts-with
    to: grp.actions.orbit-counting
    reason: The class equation adds up the sizes of the classes; the orbit-counting lemma applied to conjugation counts the classes, and the number of classes need not divide |G| (the false statement on the number of classes).
checks:
  scripts: [checks/class_equation.py]
  attack: {date: 2026-12-04, objections: 10, open: 0, note: "two attacks, each by one attacker on the same model as the writer, given only this file; first: 0 errors, 0 gaps, 4 unclear, 6 nits, 9 fixed and 1 rejected with a reason; second, on the changed units: 0 errors, 0 gaps, 3 nits, all fixed; the three units changed in the second round are not re-examined"}
---

# The conjugation action, conjugacy classes and the class equation

Throughout, $G$ is a group with identity $e$. Products are written $gh$; for permutations, $gh$ means "apply $h$, then $g$". The centre of $G$ is $Z(G) = \lbrace z \in G : zg = gz \text{ for all } g \in G \rbrace$ ([[grp.cosets.centre]]) and the centraliser of $a \in G$ is $C_G(a) = \lbrace g \in G : ga = ag \rbrace$ ([[grp.cosets.centraliser]]); both are subgroups. In this lesson $G$ plays two parts at once: it is the group that acts, and it is the set that is acted on. Keeping the two parts apart is most of the work.

## Two cases first

<!-- unit: kind=pair id=grp.actions.pair-s3-and-d4-under-conjugation check=attacked,script -->
**Two groups, each sorted by conjugation.**

*Case 1: $S_3$.* For $g, x \in S_3$, the element $g x g^{-1}$ is $x$ with its entries renamed by $g$: if $x$ sends $i$ to $j$, then $g x g^{-1}$ sends $g(i)$ to $g(j)$. For instance, conjugating $(1\,2)$ by $(1\,3)$ renames $1$ as $3$ and gives $(3\,2)$, and conjugating $(1\,2\,3)$ by $(1\,2)$ gives $(2\,1\,3) = (1\,3\,2)$. Collect each element with all its conjugates $g x g^{-1}$, and beside each collection write the set of elements that commute with one member of it:

| Collection | Size | Elements commuting with the first member | How many |
|---|---|---|---|
| $e$ | $1$ | all of $S_3$ | $6$ |
| $(1\,2),\ (1\,3),\ (2\,3)$ | $3$ | $e,\ (1\,2)$ | $2$ |
| $(1\,2\,3),\ (1\,3\,2)$ | $2$ | $e,\ (1\,2\,3),\ (1\,3\,2)$ | $3$ |

*Case 2: $D_4$.* Label the corners of a square $1, 2, 3, 4$ anticlockwise, let $r = (1\,2\,3\,4)$ be the quarter turn and $s = (2\,4)$ the reflection in the diagonal through corners $1$ and $3$. Then $s r s^{-1} = r^{-1} = r^3$, and so $s r^k = r^{-k} s$ for every $k$. From that rule: $s r s^{-1} = r^3$, $r s r^{-1} = r \cdot r s = r^2 s$, and $r (rs) r^{-1} = r^3 s$. Collecting conjugates as before:

| Collection | Size | Elements commuting with the first member | How many |
|---|---|---|---|
| $e$ | $1$ | all of $D_4$ | $8$ |
| $r^2$ | $1$ | all of $D_4$ | $8$ |
| $r,\ r^3$ | $2$ | $e,\ r,\ r^2,\ r^3$ | $4$ |
| $s,\ r^2 s$ | $2$ | $e,\ r^2,\ s,\ r^2 s$ | $4$ |
| $rs,\ r^3 s$ | $2$ | $e,\ r^2,\ rs,\ r^3 s$ | $4$ |

**Prompt.** In each case, multiply the size of each collection by the number in its last column. What do you get? Which elements sit alone in their collection, and what do they have in common? Add up the sizes in each case. Which numbers occur as sizes of collections?

<details>
<summary>What the two cases share</summary>

Each product is the order of the group: $1 \times 6 = 3 \times 2 = 2 \times 3 = 6$ in $S_3$, and $1 \times 8 = 2 \times 4 = 8$ in $D_4$. So every collection has a size dividing the order of the group.

The elements alone in their collection are exactly those that commute with every element: $e$ in $S_3$, and $e$ and $r^2$ in $D_4$. Those are the centres. An element $x$ is alone exactly when $g x g^{-1} = x$ for all $g$, that is $gx = xg$ for all $g$.

The collections do not overlap and cover the group, so the sizes add up to the order: $6 = 1 + 3 + 2$ and $8 = 1 + 1 + 2 + 2 + 2$. Every size is $1$ (for a central element) or a divisor of the order bigger than $1$.

All three facts come from one source: $g \cdot x = g x g^{-1}$ is an action of the group on itself. The collections are its orbits and the last columns are its stabilisers, so the products are the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]) and the sums are the partition of a set into orbits ([[grp.actions.orbits-partition]]).

</details>

## Statements

<!-- unit: kind=definition id=grp.actions.conjugation-action check=attacked -->
**Definition and proposition (the conjugation action).** For $g, x \in G$ put

$$g \cdot x = g x g^{-1} .$$

This is an action of $G$ on the set $G$, called the *conjugation action*. For it:

1. the orbit of $x$ is $\lbrace g x g^{-1} : g \in G \rbrace$, the *conjugacy class* of $x$ ([[grp.actions.conjugacy-class]]);
2. the stabiliser of $x$ is the centraliser $C_G(x)$;
3. $x$ is a fixed point exactly when $x \in Z(G)$, so the set of fixed points is $Z(G)$;
4. the kernel of the action, the set of $g \in G$ with $g \cdot x = x$ for every $x \in G$, is also $Z(G)$. So the action is faithful exactly when $Z(G) = \lbrace e \rbrace$.

In items 2 and 3 the element $x$ is a point of the set; in item 4 the element $g$ is a member of the acting group. Items 3 and 4 name the same subset of $G$, in its two parts.

*Remark.* Each map $x \mapsto g x g^{-1}$ is an automorphism of $G$, an *inner automorphism* ([[grp.homs.inner-automorphisms]]). The homomorphism $G \to \mathrm{Sym}(G)$ sending $g$ to this map has kernel $Z(G)$ by item 4, so by [[grp.homs.first-isomorphism]] the inner automorphisms form a group isomorphic to $G / Z(G)$.

<!-- unit: kind=definition id=grp.actions.conjugacy-class check=attacked -->
**Definition and proposition (conjugacy classes).** Elements $x, y \in G$ are *conjugate in $G$* if $y = g x g^{-1}$ for some $g \in G$. Conjugacy is an equivalence relation on $G$. Its classes are the *conjugacy classes*; the class of $a$ is

$$\mathrm{cl}(a) = \lbrace g a g^{-1} : g \in G \rbrace ,$$

written $\mathrm{cl}_G(a)$ when the group must be named. The class of $a$ is the one-element set $\lbrace a \rbrace$ if and only if $a \in Z(G)$. Conjugate elements have the same order.

<!-- unit: kind=theorem id=grp.actions.class-size-is-centraliser-index check=attacked -->
**Theorem (the size of a class).** Let $a \in G$ and write $C = C_G(a)$. For $x, y \in G$,

$$x a x^{-1} = y a y^{-1} \iff y^{-1} x \in C \iff xC = yC .$$

So the rule $xC \mapsto x a x^{-1}$ is a well-defined bijection from the set of left cosets of $C$ onto $\mathrm{cl}(a)$, and

$$|\mathrm{cl}(a)| = [G : C_G(a)] .$$

If $G$ is finite, $|\mathrm{cl}(a)| = |G| / |C_G(a)|$, which divides $|G|$. Nothing is assumed about $G$ for the first two statements: for an infinite group they hold as statements about sets and cardinals.

<!-- unit: kind=theorem id=grp.actions.class-equation check=attacked -->
**Theorem (the class equation).** Let $G$ be finite. The centre $Z(G)$ is the union of the conjugacy classes with one element. Let $a_1, \dots, a_k$ be one element from each conjugacy class with more than one element ($k = 0$ exactly when $G$ is abelian). Then

$$|G| = |Z(G)| + \sum_{i=1}^{k} [G : C_G(a_i)] .$$

Each term $[G : C_G(a_i)]$ is greater than $1$ and divides $|G|$; it also divides $[G : Z(G)]$. Written with class sizes, the same equation reads $|G| = |Z(G)| + \sum_{i=1}^{k} |\mathrm{cl}(a_i)|$.

The class equation is also written as the list of the sizes of all the classes, with a term $1$ for each central element: for $D_4$, $8 = 1 + 1 + 2 + 2 + 2$ in place of $8 = 2 + 2 + 2 + 2$. The two forms carry the same information, because the one-element classes are exactly the central elements, so the number of terms equal to $1$ in the second form is $|Z(G)|$. This lesson uses both.

<!-- unit: kind=theorem id=grp.actions.normal-subgroup-is-union-of-classes check=attacked -->
**Theorem (normal subgroups are unions of classes).** Let $N$ be a subgroup of $G$. Then $N$ is normal in $G$ if and only if $N$ is a union of conjugacy classes of $G$. When $N$ is normal:

1. $G$ acts on the set $N$ by conjugation; its orbits are the conjugacy classes of $G$ that lie in $N$, and its fixed points are the elements of $N \cap Z(G)$;
2. if $G$ is finite, then, with $b_1, \dots, b_m$ one element from each conjugacy class of $G$ that lies in $N$ and has more than one element,

$$|N| = |N \cap Z(G)| + \sum_{j=1}^{m} [G : C_G(b_j)] ;$$

3. each term $[G : C_G(b_j)]$ divides $|G|$ and is greater than $1$, so it is at least $p$, where $p$ is the smallest prime dividing $|G|$.

The terms divide $|G|$, the order of the group that acts. They need not divide $|N|$, the size of the set acted on.

<!-- unit: kind=theorem id=grp.actions.normal-of-smallest-prime-order-is-central check=attacked -->
**Theorem (a normal subgroup of smallest prime order is central).** Let $G$ be a finite group and $p$ the smallest prime dividing $|G|$. Every normal subgroup of $G$ of order $p$ is contained in $Z(G)$.

Both hypotheses are needed: see the two false statements at the end of the section on examples.

<!-- unit: kind=theorem id=grp.actions.inverse-of-class-is-class check=attacked -->
**Proposition (the inverses of a class form a class).** Let $K$ be a conjugacy class of $G$ and $K^{-1} = \lbrace x^{-1} : x \in K \rbrace$. Then $K^{-1}$ is a conjugacy class: if $K = \mathrm{cl}(a)$ then $K^{-1} = \mathrm{cl}(a^{-1})$. In particular $|\mathrm{cl}(a^{-1})| = |\mathrm{cl}(a)|$, and either $K^{-1} = K$ or the two classes are disjoint.

## Proofs

<!-- unit: kind=proof id=grp.actions.conjugation-action.proof-check-the-axioms of=grp.actions.conjugation-action check=attacked -->
**Proof that conjugation is an action, and of items 1 to 4.**

*Idea.* Check the two axioms by multiplying out. Then each item is the definition of orbit, stabiliser, fixed point or kernel with $g \cdot x = g x g^{-1}$ written in, and the equation $g x g^{-1} = x$ rewritten as $gx = xg$.

*The axioms.* For $x \in G$, $e \cdot x = e x e^{-1} = x$. For $g, h, x \in G$,

$$(gh) \cdot x = (gh) x (gh)^{-1} = g (h x h^{-1}) g^{-1} = g \cdot (h \cdot x),$$

using $(gh)^{-1} = h^{-1} g^{-1}$ and associativity. So the rule is an action ([[grp.actions.action]]).

*Item 1.* The orbit of $x$ is $\lbrace g \cdot x : g \in G \rbrace$ by its definition ([[grp.actions.orbit]]), which is $\lbrace g x g^{-1} : g \in G \rbrace$.

*Item 2.* Multiplying on the right by $g$, or by $g^{-1}$ to go back, shows $g x g^{-1} = x \iff gx = xg$. So the stabiliser $\lbrace g : g \cdot x = x \rbrace$ ([[grp.actions.stabiliser]]) is $\lbrace g : gx = xg \rbrace = C_G(x)$.

*Item 3.* A fixed point is a point whose stabiliser is all of $G$. By item 2 that says $C_G(x) = G$, that is $gx = xg$ for every $g$, that is $x \in Z(G)$.

*Item 4.* $g$ lies in the kernel when $g x g^{-1} = x$, that is $gx = xg$, for every $x \in G$; that says $g \in Z(G)$. An action is faithful when its kernel is trivial, so this one is faithful exactly when $Z(G) = \lbrace e \rbrace$. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.actions.orbit]], [[grp.actions.stabiliser]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.conjugacy-class.proof-orbits-of-conjugation of=grp.actions.conjugacy-class check=attacked -->
**Proof of the facts about conjugacy classes.**

*Idea.* "$y$ is conjugate to $x$" says "$y$ is in the orbit of $x$" for the conjugation action, and orbits partition any set acted on.

By [[grp.actions.conjugation-action]], $y = g x g^{-1}$ for some $g$ exactly when $y$ lies in the orbit of $x$. The relation "$y$ lies in the orbit of $x$" is an equivalence relation whose classes are the orbits ([[grp.actions.orbits-partition]]). So conjugacy is an equivalence relation, and the class of $a$ is its orbit $\lbrace g a g^{-1} : g \in G \rbrace$.

The class of $a$ always contains $a = e a e^{-1}$. It is $\lbrace a \rbrace$ exactly when $g a g^{-1} = a$ for every $g$, which is item 3 of [[grp.actions.conjugation-action]]: $a \in Z(G)$.

For the orders: the map $x \mapsto g x g^{-1}$ preserves products, since $(g x g^{-1})(g y g^{-1}) = g xy g^{-1}$, and sends $e$ to $e$. So $(g x g^{-1})^n = g x^n g^{-1}$ for every $n \ge 1$, and $g x^n g^{-1} = e$ exactly when $x^n = e$. Hence $x$ and $g x g^{-1}$ have the same order, finite or infinite. $\blacksquare$

*Uses.* [[grp.actions.conjugation-action]], [[grp.actions.orbits-partition]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.class-size-is-centraliser-index.proof-orbit-stabiliser-for-conjugation of=grp.actions.class-size-is-centraliser-index check=attacked -->
**Proof A of the class-size theorem: orbit–stabiliser for conjugation.**

*Idea.* A class is an orbit and a centraliser is a stabiliser, so the orbit–stabiliser theorem says it all.

By [[grp.actions.conjugation-action]], under the conjugation action the orbit of $a$ is $\mathrm{cl}(a)$ and the stabiliser of $a$ is $C = C_G(a)$. The orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]) says that $xC \mapsto x \cdot a = x a x^{-1}$ is a well-defined bijection from the left cosets of $C$ onto the orbit, so $|\mathrm{cl}(a)| = [G : C]$; and if $G$ is finite, $|G| = |\mathrm{cl}(a)| \cdot |C|$. The bijection being well defined and injective says exactly $xC = yC \iff x a x^{-1} = y a y^{-1}$; the middle condition $y^{-1} x \in C$ is equivalent to $xC = yC$ by the criterion for equal cosets ([[grp.cosets.coset]]). $\blacksquare$

*Uses.* [[grp.actions.conjugation-action]], [[grp.actions.orbit-stabiliser]], [[grp.cosets.coset]].
*Packaging.* Direct: a special case.

<!-- unit: kind=proof id=grp.actions.class-size-is-centraliser-index.proof-cosets-of-the-centraliser-directly of=grp.actions.class-size-is-centraliser-index check=attacked -->
**Proof B of the class-size theorem: the chain of equivalences, by hand.**

*Idea.* Two elements conjugate $a$ to the same place exactly when one followed by the inverse of the other commutes with $a$.

Let $x, y \in G$. Multiply the equation $x a x^{-1} = y a y^{-1}$ on the left by $y^{-1}$ and on the right by $x$; multiply the result on the left by $y$ and on the right by $x^{-1}$ to go back. So

$$x a x^{-1} = y a y^{-1} \iff y^{-1} x a = a y^{-1} x \iff y^{-1} x \in C_G(a) .$$

Two left cosets $xC$ and $yC$ of a subgroup $C$ are equal exactly when $y^{-1} x \in C$ ([[grp.cosets.coset]]). That completes the chain.

Now define $\psi(xC) = x a x^{-1}$ on left cosets of $C = C_G(a)$. Read from right to left, the chain says that $xC = yC$ forces $x a x^{-1} = y a y^{-1}$, so $\psi$ does not depend on the element chosen to name the coset. Read from left to right, it says $\psi$ is injective. Every element of $\mathrm{cl}(a)$ is $x a x^{-1} = \psi(xC)$ for some $x$, so $\psi$ is surjective. The number of left cosets of $C$ is $[G : C]$ by definition ([[grp.cosets.index]]), so $|\mathrm{cl}(a)| = [G : C]$. If $G$ is finite, Lagrange's theorem ([[grp.cosets.lagrange]]) gives $[G : C] = |G| / |C|$, a divisor of $|G|$. $\blacksquare$

*Uses.* [[grp.cosets.coset]], [[grp.cosets.index]], [[grp.cosets.lagrange]].
*Packaging.* Direct: an explicit bijection.

**Comparing the two proofs.** They are one idea. Proof B is Proof A of the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser.proof-coset-bijection]]) rewritten for this one action, with the lemma that the elements carrying $a$ to a given point form a coset of the stabiliser ([[grp.actions.transporter-is-coset]]) worked out by multiplying equations. Proof A is shorter and shows where the result comes from; Proof B shows the coset condition $y^{-1} x \in C_G(a)$ in the open, which is the form used when a centraliser is found by hand. Neither generalises the other.

<!-- unit: kind=proof id=grp.actions.class-equation.proof-orbit-equation-for-conjugation of=grp.actions.class-equation check=attacked -->
**Proof of the class equation: sort $G$ into orbits under conjugation.**

*Idea.* The classes partition $G$. Count the one-element classes together, as the centre, and the others one by one, each as the index of a centraliser.

Let $G$ be finite. The conjugacy classes are the orbits of the conjugation action, so they partition $G$ ([[grp.actions.orbits-partition]]), and $|G|$ is the sum of their sizes. By [[grp.actions.conjugacy-class]], a class has one element exactly when it is $\lbrace z \rbrace$ with $z \in Z(G)$, and every $z \in Z(G)$ gives such a class. So the one-element classes are disjoint, their union is $Z(G)$, and together they contribute $|Z(G)|$. The other classes are $\mathrm{cl}(a_1), \dots, \mathrm{cl}(a_k)$, each listed once, and $|\mathrm{cl}(a_i)| = [G : C_G(a_i)]$ by [[grp.actions.class-size-is-centraliser-index]]. Adding up gives the equation.

Each term is the size of a class with more than one element, so it is greater than $1$; it divides $|G|$ by the same theorem. For the last claim: $Z(G) \le C_G(a_i)$, because a central element commutes with $a_i$. So $[G : Z(G)] = [G : C_G(a_i)] \cdot [C_G(a_i) : Z(G)]$ ([[grp.cosets.index-multiplicative]]), and $[G : C_G(a_i)]$ divides $[G : Z(G)]$. $\blacksquare$

*Uses.* [[grp.actions.orbits-partition]], [[grp.actions.conjugacy-class]], [[grp.actions.class-size-is-centraliser-index]], [[grp.cosets.index-multiplicative]].
*Packaging.* Direct: one finite set, counted in pieces.

The class equation has one idea, and this is it. Other derivations found in the literature write the same partition in other words.

<!-- unit: kind=proof id=grp.actions.normal-subgroup-is-union-of-classes.proof-closed-under-conjugation of=grp.actions.normal-subgroup-is-union-of-classes check=attacked -->
**Proof that normal subgroups are the subgroups that are unions of classes.**

*Idea.* "Normal" says that $N$ is closed under conjugation, and a set closed under conjugation is a union of orbits of conjugation.

A subgroup $N$ is normal when $g n g^{-1} \in N$ for every $g \in G$ and $n \in N$ ([[grp.cosets.normal-subgroup]]). If $N$ is normal and $n \in N$, then every element $g n g^{-1}$ of $\mathrm{cl}(n)$ lies in $N$, so $\mathrm{cl}(n) \subseteq N$. Every $n \in N$ lies in its own class, so $N$ is the union of the classes $\mathrm{cl}(n)$ with $n \in N$. Conversely, if $N$ is a union of classes and $n \in N$, then the class of $n$ is one of them, because classes are disjoint or equal; so $g n g^{-1} \in \mathrm{cl}(n) \subseteq N$ for every $g$, and $N$ is normal.

*Item 1.* When $N$ is normal, $g \cdot n = g n g^{-1}$ lies in $N$ for $n \in N$, and the two axioms hold because they hold on all of $G$ ([[grp.actions.conjugation-action]]). So $G$ acts on $N$. The orbit of $n$ is still $\mathrm{cl}(n)$, which lies in $N$, and $n$ is fixed exactly when $n \in Z(G)$, by item 3 of [[grp.actions.conjugation-action]]. So the fixed points are the elements of $N \cap Z(G)$.

*Item 2.* The orbits partition $N$ ([[grp.actions.orbits-partition]]). The one-element orbits are the sets $\lbrace z \rbrace$ with $z \in N \cap Z(G)$, and together they contribute $|N \cap Z(G)|$. Each other orbit is $\mathrm{cl}(b_j)$ for exactly one $j$, of size $[G : C_G(b_j)]$ by [[grp.actions.class-size-is-centraliser-index]].

*Item 3.* Each term divides $|G|$ by the same theorem and is greater than $1$. A divisor $d > 1$ of $|G|$ has a prime factor $q$, which divides $|G|$, so $q \ge p$ and $d \ge q \ge p$. $\blacksquare$

*Uses.* [[grp.cosets.normal-subgroup]], [[grp.actions.conjugation-action]], [[grp.actions.orbits-partition]], [[grp.actions.class-size-is-centraliser-index]].
*Packaging.* Direct; two inclusions for the "if and only if".

<!-- unit: kind=proof id=grp.actions.normal-of-smallest-prime-order-is-central.proof-classes-too-small-to-be-proper of=grp.actions.normal-of-smallest-prime-order-is-central check=attacked -->
**Proof A: there is no room in $N$ for a class of size at least $p$.**

*Idea.* Write the class equation of $G$ acting on $N$. Any non-central class in $N$ has at least $p$ elements, and $N$ has only $p$ elements, one of which is $e$.

Let $N$ be normal of order $p$. By [[grp.actions.normal-subgroup-is-union-of-classes]],

$$p = |N| = |N \cap Z(G)| + \sum_{j=1}^{m} [G : C_G(b_j)],$$

where each term of the sum is at least $p$, because $p$ is the smallest prime dividing $|G|$. Also $e \in N \cap Z(G)$, so $|N \cap Z(G)| \ge 1$. If $m \ge 1$ the right side would be at least $1 + p$, more than the left side. So $m = 0$, $|N \cap Z(G)| = p = |N|$, and $N = N \cap Z(G) \subseteq Z(G)$. $\blacksquare$

*Uses.* [[grp.actions.normal-subgroup-is-union-of-classes]].
*Packaging.* Contradiction, on the assumption that some class in $N$ has more than one element.

<!-- unit: kind=proof id=grp.actions.normal-of-smallest-prime-order-is-central.proof-map-to-the-automorphism-group of=grp.actions.normal-of-smallest-prime-order-is-central check=attacked -->
**Proof B: $G$ has no room to act on $N$ except as the identity.**

*Idea.* Conjugation gives a homomorphism from $G$ to the automorphism group of $N$, a group of order $p - 1$. Its image has order dividing both $|G|$ and $p - 1$, and those have no common prime factor.

Let $N$ be normal of order $p$. For $g \in G$, the map $\gamma_g : n \mapsto g n g^{-1}$ sends $N$ into $N$, preserves products, and has inverse $\gamma_{g^{-1}}$, so it is an automorphism of $N$. Since $\gamma_{gh} = \gamma_g \circ \gamma_h$, the rule $g \mapsto \gamma_g$ is a homomorphism $\gamma : G \to \mathrm{Aut}(N)$. A group of prime order $p$ is cyclic, generated by any element other than $e$ (by [[grp.cosets.lagrange]] that element's order divides $p$ and is not $1$), so $|\mathrm{Aut}(N)| = p - 1$ ([[grp.homs.aut-of-cyclic]]).

Let $I$ be the image of $\gamma$. By [[grp.homs.first-isomorphism]], $I \cong G / \ker \gamma$, so $|I|$ divides $|G|$; and $I \le \mathrm{Aut}(N)$, so $|I|$ divides $p - 1$ by [[grp.cosets.lagrange]]. Suppose $|I| > 1$ and let $q$ be a prime dividing $|I|$. Then $q$ divides $|G|$, so $q \ge p$, and $q$ divides $p - 1$, so $q \le p - 1$. That is impossible, so $|I| = 1$. Hence $\gamma_g$ is the identity of $N$ for every $g$: $g n g^{-1} = n$, that is $gn = ng$, for all $g \in G$ and $n \in N$. So $N \subseteq Z(G)$. $\blacksquare$

*Uses.* [[grp.homs.aut-of-cyclic]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]].
*Packaging.* Direct, with one step by contradiction (a prime factor of $|I|$ cannot exist).

**Comparing the two proofs.** They are two ideas. Proof A counts elements and needs only the class equation; it uses nothing about $N$ beyond its size, and it would fail for $|N| > p$, where a class of size $p$ fits. Proof B never looks at a single class: it uses the structure of $N$, through $\mathrm{Aut}(N)$, and the only arithmetic is that $|G|$ and $p - 1$ are coprime. Proof B is the one that generalises: the same argument shows that a normal subgroup $N$ with $|G|$ and $|\mathrm{Aut}(N)|$ coprime lies in the centre (Exercise 16), whatever the order of $N$. Proof B is also the same idea as the proof that a subgroup of index $p$ is normal ([[grp.actions.smallest-prime-index]]), with $\mathrm{Aut}(N)$ of order $p - 1$ in place of $S_p$ of order $p!$.

<!-- unit: kind=proof id=grp.actions.inverse-of-class-is-class.proof-invert-a-conjugate of=grp.actions.inverse-of-class-is-class check=attacked -->
**Proof that the inverses of a class form a class.**

*Idea.* The inverse of a conjugate is the conjugate of the inverse.

Let $K = \mathrm{cl}(a)$. For $g \in G$,

$$(g a g^{-1})^{-1} = (g^{-1})^{-1} a^{-1} g^{-1} = g a^{-1} g^{-1},$$

using $(xyz)^{-1} = z^{-1} y^{-1} x^{-1}$. So inverting the elements $g a g^{-1}$ of $K$, as $g$ runs over $G$, gives exactly the elements $g a^{-1} g^{-1}$ of $\mathrm{cl}(a^{-1})$, as $g$ runs over $G$. Hence $K^{-1} = \mathrm{cl}(a^{-1})$, a conjugacy class. Inversion is a bijection of $G$, being its own inverse, so $|K^{-1}| = |K|$. Two classes are equal or disjoint ([[grp.actions.conjugacy-class]]), so $K^{-1} = K$ or $K^{-1} \cap K$ is empty. $\blacksquare$

*Uses.* [[grp.actions.conjugacy-class]].
*Packaging.* Direct.

<!-- unit: kind=example id=grp.actions.eg-centre-of-a-p-group check=attacked -->
**Example (the centre of a $p$-group, from the class equation).** This is the proof of [[grp.pgroups.centre-nontrivial]] that the $p$-groups cluster gives as [[grp.pgroups.centre-nontrivial.proof-class-equation]], worked here as an application of the class equation.

*Idea.* In a group of order $p^n$, every term of the class equation except $|Z(G)|$ is divisible by $p$, and so is $|G|$. So $p$ divides $|Z(G)|$, which is at least $1$.

Let $p$ be a prime and $G$ a group of order $p^n$ with $n \ge 1$. Write the class equation ([[grp.actions.class-equation]]):

$$p^n = |Z(G)| + \sum_{i=1}^{k} [G : C_G(a_i)] .$$

Each term $[G : C_G(a_i)]$ divides $p^n$ and is greater than $1$, so it is a power $p^{t}$ with $t \ge 1$, and $p$ divides it. Also $p$ divides $p^n$, because $n \ge 1$. So $p$ divides $|Z(G)| = p^n - \sum_i [G : C_G(a_i)]$. Since $e \in Z(G)$, $|Z(G)| \ge 1$, and a positive multiple of $p$ is at least $p$. So $Z(G)$ has at least $p$ elements, and in particular an element other than $e$. $\blacksquare$

*Uses.* [[grp.actions.class-equation]].
*Packaging.* Direct: a divisibility read off a sum.

The fixed points of the conjugation action are the central elements, so this proof is a case of the fixed-point congruence ([[grp.actions.fixed-point-congruence]]): $|Z(G)| \equiv |G| \equiv 0$ modulo $p$.

## Examples and false neighbours

<!-- unit: kind=example id=grp.actions.eg-class-equation-of-a4 check=attacked,script -->
**Example (the class equation of $A_4$, and its normal subgroups).** $A_4$ is the group of the twelve even permutations of four points: $e$, the three products of two disjoint transpositions, and the eight $3$-cycles ([[grp.zoo.a4]]).

*Centralisers.* For a permutation $g$, the conjugate $g x g^{-1}$ is $x$ with its entries renamed by $g$, so $g$ commutes with $x$ exactly when the renaming gives $x$ back. Take $x = (1\,2)(3\,4)$. Renaming by $g$ gives $(g(1)\,g(2))(g(3)\,g(4))$, which equals $x$ exactly when $g$ carries the pairs $\lbrace 1, 2 \rbrace$ and $\lbrace 3, 4 \rbrace$ to pairs of the same split. The four elements $e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3)$ of $V_4$ do. A $3$-cycle does not: it fixes one point $d$ and moves the partner of $d$ to another point, so the pair containing $d$ is not carried to a pair of the split. So $C_{A_4}((1\,2)(3\,4)) = V_4$, of order $4$, and the class of $(1\,2)(3\,4)$ has $12 / 4 = 3$ elements: the three products of two transpositions. Now take $x = (1\,2\,3)$, which fixes only the point $4$. The renamed cycle $g x g^{-1}$ fixes only $g(4)$, so if $g$ commutes with $x$ then $g(4) = 4$. The elements of $A_4$ fixing $4$ are $e, (1\,2\,3), (1\,3\,2)$, and all three commute with $x$, being its powers. So $C_{A_4}((1\,2\,3))$ has order $3$, and the class of $(1\,2\,3)$ has $12 / 3 = 4$ elements:

$$\mathrm{cl}_{A_4}((1\,2\,3)) = \lbrace (1\,2\,3),\ (1\,3\,4),\ (1\,4\,2),\ (2\,4\,3) \rbrace .$$

The remaining four $3$-cycles, $(1\,3\,2), (1\,2\,4), (1\,4\,3), (2\,3\,4)$, form one more class of size $4$, by the same count for $(1\,3\,2)$. The centre is $\lbrace e \rbrace$. So

$$12 = 1 + 3 + 4 + 4 .$$

In $S_4$ the eight $3$-cycles form one class ([[grp.permutations.conjugacy-is-cycle-type]]); in the subgroup $A_4$ they split into two. Fewer elements are available to conjugate by.

*Normal subgroups from the class sizes.* By [[grp.actions.normal-subgroup-is-union-of-classes]], a normal subgroup of $A_4$ is a union of classes containing $\lbrace e \rbrace$, and its order divides $12$ ([[grp.cosets.lagrange]]). The possible sums are $1$, $1 + 3 = 4$, $1 + 4 = 5$, $1 + 3 + 4 = 8$, $1 + 4 + 4 = 9$ and $1 + 3 + 4 + 4 = 12$. Of these only $1$, $4$ and $12$ divide $12$. Each of those is reached by exactly one union, and each union is a subgroup: $\lbrace e \rbrace$, $V_4$ and $A_4$. So these are the normal subgroups of $A_4$.

<!-- unit: kind=example id=grp.actions.eg-affine-maps-of-the-line check=attacked,script -->
**Example (an infinite group: the affine maps of the line).** Let $G$ be the group, under composition, of the maps $f_{a,c}(x) = ax + c$ of the real line, with $a \ne 0$ and $c$ real; write $t_b = f_{1,b}$ for the translation by $b$. The inverse of $f_{a,c}$ is $x \mapsto (x - c)/a$.

*A class.* For $b$ real,

$$f_{a,c}\, t_b\, f_{a,c}^{-1}(x) = a \left( \frac{x - c}{a} + b \right) + c = x + ab ,$$

so conjugating $t_b$ gives $t_{ab}$. Hence the class of $t_1$ is the set of all translations $t_b$ with $b \ne 0$: every non-zero $b$ is $a \cdot 1$ for $a = b$.

*Its centraliser.* $f_{a,c}$ commutes with $t_1$ exactly when $t_a = t_1$, that is $a = 1$. So $C_G(t_1)$ is the subgroup $T$ of translations. Two maps $f_{a,c}$ and $f_{a',c'}$ lie in the same left coset of $T$ exactly when $f_{a,c}^{-1} f_{a',c'} \in T$; that composite is $x \mapsto (a'x + c' - c)/a$, which is a translation exactly when $a' = a$. So the left cosets of $T$ correspond to the non-zero reals $a$, and [[grp.actions.class-size-is-centraliser-index]] matches the class $\lbrace t_b : b \ne 0 \rbrace$ with them by $f_{a,c} T \mapsto t_a$. Both are infinite.

*Its centre.* An element commuting with $t_1$ is a translation $t_c$, and $f_{2,0} t_c f_{2,0}^{-1} = t_{2c}$, so $t_c$ commutes with $f_{2,0}$ only when $c = 0$. So $Z(G) = \lbrace e \rbrace$. The class equation does not apply, because $G$ is infinite; the class-size theorem still does.

<!-- unit: kind=false-statement id=grp.actions.false-class-equation-determines-group check=attacked,script -->
**False: "two finite groups with the same class equation are isomorphic."**

*Why it is tempting.* The class equation looks like a fingerprint: it records the centre and the size of every class, and small groups with different structure usually have different equations.

*Witness.* $C_4$ and $V_4$ are abelian, so each has the equation $4 = 1 + 1 + 1 + 1$; but $C_4$ has an element of order $4$ and $V_4$ has none. For non-abelian groups: $D_4$ has the equation $8 = 1 + 1 + 2 + 2 + 2$ (the pair above), and so has $Q_8$, with centre $\lbrace 1, -1 \rbrace$ and classes $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$, $\lbrace \pm k \rbrace$ (Exercise 1). But $D_4$ has five elements of order $2$ ($r^2$ and the four reflections) and $Q_8$ has one ($-1$), so they are not isomorphic.

*Where the argument fails.* The class equation records how many elements commute with each element, not how the elements multiply. Two groups can agree on every centraliser order and still differ in the orders of their elements.

<!-- unit: kind=false-statement id=grp.actions.false-number-of-classes-divides-order check=attacked,script -->
**False: "the number of conjugacy classes of a finite group divides its order."**

*Why it is tempting.* The size of every class divides $|G|$, and in every abelian group the number of classes is $|G|$ itself. In $S_3$ there are $3$ classes and $3$ divides $6$.

*Witness.* $D_4$ has $5$ classes (the pair above) and $5$ does not divide $8$. No smaller group will do: a group of order at most $7$ is abelian, with as many classes as elements, or is $S_3$ ([[grp.classification.order-up-to-7]]), with $3$ classes. $Q_8$, also of order $8$, is a second witness.

*Where the argument fails.* Divisibility holds for the sizes of the orbits of an action, not for their number. Nothing in the orbit–stabiliser theorem controls how many orbits there are.

<!-- unit: kind=false-statement id=grp.actions.false-same-order-means-conjugate check=attacked,script -->
**False: "two elements of the same order are conjugate."**

*Why it is tempting.* The converse is true: conjugate elements have the same order ([[grp.actions.conjugacy-class]]). And in $S_3$ and $D_4$, elements of the same order are often conjugate.

*Witness.* In $C_3 = \lbrace e, g, g^2 \rbrace$, the elements $g$ and $g^2$ both have order $3$. The group is abelian, so every class has one element, and $g$ is not conjugate to $g^2$. A non-abelian witness: in $S_4$, $(1\,2)$ and $(1\,2)(3\,4)$ both have order $2$, but they have different cycle types, so they are not conjugate ([[grp.permutations.conjugacy-is-cycle-type]]).

*Where the argument fails.* Conjugation is an automorphism, and automorphisms preserve order; but order is one invariant among several, and conjugation is only one kind of automorphism. In $C_3$ the map $x \mapsto x^2$ is an automorphism carrying $g$ to $g^2$, but it is not conjugation by any element.

<!-- unit: kind=false-statement id=grp.actions.false-normal-of-prime-order-is-central check=attacked,script -->
**False: "every normal subgroup of prime order lies in the centre" (the hypothesis that the prime is the smallest one dividing $|G|$, dropped).**

*Why it is tempting.* A group of prime order is cyclic and so abelian, and normality says $G$ carries it to itself; it seems there is nothing for $G$ to do to it but fix it.

*Witness.* In $S_3$, $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ is normal of order $3$, and $(1\,2)$ conjugates $(1\,2\,3)$ to $(1\,3\,2)$, so $A_3 \not\subseteq Z(S_3)$. Here $3$ is not the smallest prime dividing $6$.

*Where the argument fails.* In Proof A, at the step "each term is at least $p$": the class $\lbrace (1\,2\,3), (1\,3\,2) \rbrace$ inside $A_3$ has size $2 < 3$, and $3 = 1 + 2$. In Proof B, at "$|G|$ and $p - 1$ are coprime": $\mathrm{Aut}(A_3)$ has order $2$, which divides $6$, and conjugation by $(1\,2)$ is the automorphism of $A_3$ that is not the identity.

<!-- unit: kind=false-statement id=grp.actions.false-subgroup-of-smallest-prime-order-is-central check=attacked,script -->
**False: "every subgroup of order $p$, for $p$ the smallest prime dividing $|G|$, lies in the centre" (the hypothesis of normality, dropped).**

*Why it is tempting.* It is the theorem with one word fewer, and for abelian groups it is true.

*Witness.* In $S_3$ the subgroup $\lbrace e, (1\,2) \rbrace$ has order $2$, the smallest prime dividing $6$, and $(1\,2)$ is not central: $(1\,3)$ conjugates it to $(2\,3)$.

*Where the argument fails.* Both proofs begin by letting $G$ act on $N$ by conjugation, and that needs $N$ to be carried to itself. Here the class of $(1\,2)$ is the set of the three transpositions, which leaves the subgroup.

## Exercises

<!-- unit: kind=exercise id=x.grp.actions.class-equation.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** The quaternion group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ has $-1$ central, $(-1)^2 = 1$, $i^2 = j^2 = k^2 = -1$, $ij = k = -ji$, $jk = i = -kj$ and $ki = j = -ik$. Find its centre, its conjugacy classes, the centraliser of $i$, and its class equation.

<details>
<summary>Solution</summary>

**Answer.** $Z(Q_8) = \lbrace 1, -1 \rbrace$. The classes are $\lbrace 1 \rbrace$, $\lbrace -1 \rbrace$, $\lbrace i, -i \rbrace$, $\lbrace j, -j \rbrace$, $\lbrace k, -k \rbrace$. $C_{Q_8}(i) = \lbrace 1, -1, i, -i \rbrace$. The class equation is $8 = 2 + 2 + 2 + 2$, with $|Z(Q_8)| = 2$ as one term and three classes of size $2$; written as the list of all class sizes, it is $8 = 1 + 1 + 2 + 2 + 2$. Either form is a correct answer.

*Centraliser of $i$.* The elements $\pm 1$ commute with everything and $\pm i$ commute with $i$. But $ji = -k \ne k = ij$, so $j$ does not commute with $i$. The centraliser is a subgroup containing the four elements $\pm 1, \pm i$ and not $j$, so its order is a multiple of $4$ dividing $8$ and less than $8$: it is $\lbrace \pm 1, \pm i \rbrace$.

*Classes.* By [[grp.actions.class-size-is-centraliser-index]], $|\mathrm{cl}(i)| = 8 / 4 = 2$. The class contains $i$, and $j i j^{-1} = j i (-j) = -jij = -(-k)j = kj = -i$; so $\mathrm{cl}(i) = \lbrace i, -i \rbrace$. The same argument with $j$ and $k$ in place of $i$ (the relations are unchanged when $i, j, k$ are permuted cyclically) gives $\lbrace \pm j \rbrace$ and $\lbrace \pm k \rbrace$. Since $i$ is not central, neither is $-i$, nor by symmetry $\pm j$, $\pm k$; so the centre is $\lbrace \pm 1 \rbrace$. The classes account for $1 + 1 + 2 + 2 + 2 = 8$ elements.

**Techniques.** None from the registry. The statement asks for the classes and a centraliser; the solution finds the centraliser by hand and reads the class size off [[grp.actions.class-size-is-centraliser-index]].

**Where else.** The same class equation as $D_4$, in either form; see [[grp.actions.false-class-equation-determines-group]]. The data sheet is [[grp.zoo.q8]], and $Q_8$ is one of the two non-abelian groups of order $8$ ([[grp.classification.order-8]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.class-equation.02 form=prove marking=judged level=1 check=attacked -->
**Exercise 2.** (a) Show that the centre $Z(G)$ of a group $G$ is exactly the union of the conjugacy classes of $G$ that have one element.
(b) Deduce that $Z(G)$ is a normal subgroup of $G$.

<details>
<summary>Solution</summary>

(a) Let $z \in Z(G)$. Then $g z g^{-1} = z g g^{-1} = z$ for every $g$, so $\mathrm{cl}(z) = \lbrace z \rbrace$: $z$ lies in a one-element class. Conversely, let $\lbrace a \rbrace$ be a one-element class. Then $g a g^{-1} = a$ for every $g$, so $ga = ag$ for every $g$, and $a \in Z(G)$. So every element of $Z(G)$ lies in a one-element class and every one-element class lies in $Z(G)$, which is the claim.

(b) $Z(G)$ is a subgroup ([[grp.cosets.centre]]), and by (a) it is a union of classes. By [[grp.actions.normal-subgroup-is-union-of-classes]] it is normal. (Directly: $g z g^{-1} = z \in Z(G)$ for every $g \in G$ and $z \in Z(G)$.) $\blacksquare$

**Techniques.** None from the registry. Part (a) unwinds the definitions of centre and class; part (b) applies a theorem of this lesson.

**Where else.** The same reasoning shows that any subgroup fixed by every automorphism of $G$, a characteristic subgroup ([[grp.homs.characteristic-subgroup]]), is normal; the centre is one. Item 3 of [[grp.actions.conjugation-action]] is part (a) in the language of fixed points.

</details>

<!-- unit: kind=exercise id=x.grp.actions.class-equation.03 form=true-false marking=rule level=1 check=attacked -->
**Exercise 3.** Let $G$ be a group with more than one element, finite or infinite. True or false?

(a) The action of $G$ on itself by conjugation, $g \cdot x = g x g^{-1}$, is transitive.
(b) The action of $G$ on itself by left multiplication, $g \cdot x = gx$, is transitive.

<details>
<summary>Solution</summary>

**Answer.** (a) False, for every such $G$. (b) True.

(a) For every $g$, $g e g^{-1} = e$, so the orbit of $e$ under conjugation is $\lbrace e \rbrace$. $G$ has an element other than $e$, which is not in that orbit. So there are at least two orbits, and the action is not transitive.

(b) For $x, y \in G$, the element $g = y x^{-1}$ satisfies $g \cdot x = y x^{-1} x = y$. So every point is in the orbit of every other point.

The two actions have the same set and the same group; they differ in what $e$ is. Under left multiplication $e$ is one point among many; under conjugation it is a fixed point, as is every central element.

**Techniques.** None from the registry. Each part computes one orbit from the definition of the action.

**Where else.** Left multiplication is the action behind Cayley's theorem ([[grp.permutations.cayley]]). The number of orbits of conjugation, the number of classes, is counted in [[grp.actions.orbit-counting]]; for finite groups of order at least $3$ there are at least three (Exercise 16 of [[lesson.grp.actions.orbit-stabiliser]], [[x.grp.actions.orbit-stabiliser.16]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.class-equation.04 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 4.** Supply the missing step (3) in this proof of the class equation, and say why the two forms of the equation, one with indices and one with class sizes, are the same equation.

> Let $G$ be finite.
> (1) The conjugacy classes partition $G$, so $|G|$ is the sum of the sizes of all the classes.
> (2) A class has one element exactly when its element is central, so the one-element classes are the sets $\lbrace z \rbrace$ with $z \in Z(G)$, and together they contribute $|Z(G)|$. Hence $|G| = |Z(G)| + \sum_K |K|$, the sum taken over the classes $K$ with more than one element.
> (3) $\underline{\qquad\qquad}$
> (4) Hence $|G| = |Z(G)| + \sum_{i=1}^{k} [G : C_G(a_i)]$, where $a_1, \dots, a_k$ are chosen one from each class with more than one element.

<details>
<summary>Solution</summary>

**Answer.** (3) *Each class $K$ with more than one element is $\mathrm{cl}(a_i)$ for exactly one $i$, and $|\mathrm{cl}(a_i)| = [G : C_G(a_i)]$; so $\sum_K |K| = \sum_{i=1}^{k} [G : C_G(a_i)]$.*

The first part of the step holds because a class is the class of each of its elements, so $K = \mathrm{cl}(a_i)$ for the $a_i$ chosen from $K$, and distinct classes give distinct $i$. The second part is [[grp.actions.class-size-is-centraliser-index]].

*The two forms.* Line (2) ends with the form $|G| = |Z(G)| + \sum_K |K|$, a sum of class sizes over the non-central classes; line (4) is the form with indices. Step (3) says they are the same sum, term by term. The form with indices does not depend on which $a_i$ is chosen from each class: two choices $a$ and $b = g a g^{-1}$ from one class have conjugate centralisers, $C_G(b) = g C_G(a) g^{-1}$ ([[grp.actions.stabilisers-conjugate]]), which have the same order and hence, when $G$ is finite, the same index.

**Techniques.** None from the registry. The step applies the class-size theorem to each term.

**Where else.** The same passage from a sum over orbits to a sum of indices over representatives is made for any action in the orbit equation, and in [[grp.actions.fixed-point-congruence]]. Changing the representative and replacing its stabiliser by a conjugate is [[grp.actions.stabilisers-conjugate]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.class-equation.05 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 5.** True or false, in every group $G$?

(a) Every element $x$ is conjugate to its inverse $x^{-1}$.
(b) For all $x, y \in G$, the elements $xy$ and $yx$ are conjugate.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True.

(a) *Witness.* Let $C_3 = \lbrace e, g, g^2 \rbrace$ with $g^3 = e$. Then $g^{-1} = g^2 \ne g$. The group is abelian, so the class of $g$ is $\lbrace g \rbrace$, and $g^{-1}$ is not in it.

(b) *Proof.* $x^{-1} (xy) x = (x^{-1} x) y x = yx$. So $yx$ is the conjugate of $xy$ by $x^{-1}$: in the notation $g \cdot z = g z g^{-1}$, take $g = x^{-1}$. $\blacksquare$

In (a), the classes of $x$ and $x^{-1}$ always have the same size ([[grp.actions.inverse-of-class-is-class]]), but they need not be the same class. In a symmetric group they always are: $x$ and $x^{-1}$ have the same cycle type.

**Techniques.** None from the registry. (a) is settled by the smallest group with an element different from its inverse; (b) by one line of algebra.

**Where else.** Which elements are conjugate to their inverses is studied in the lesson on classes and subgroups; the smallest non-abelian group with an element not conjugate to its inverse is found in Exercise 13. Part (b) shows that $xy$ and $yx$ always have the same order, by [[grp.actions.conjugacy-class]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.class-equation.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** (a) Find the class equation of $S_4$, with the order of the centraliser of one element in each class.
(b) Find every normal subgroup of $S_4$, and show that there are no others.

<details>
<summary>Solution</summary>

**Answer.** (a) $24 = 1 + 3 + 6 + 6 + 8$. The classes are those of $e$, of $(1\,2)(3\,4)$, of $(1\,2)$, of $(1\,2\,3\,4)$ and of $(1\,2\,3)$, with centralisers of orders $24, 8, 4, 4, 3$. (b) $\lbrace e \rbrace$, $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, $A_4$ and $S_4$.

(a) Two permutations are conjugate in $S_4$ exactly when they have the same cycle type ([[grp.permutations.conjugacy-is-cycle-type]]), so there is one class for each cycle type. Counting: products of two disjoint transpositions, $3$ (the ways to split four points into two pairs); transpositions, $\binom{4}{2} = 6$; $4$-cycles, $3! = 6$ (fix the entry $1$ first and order the other three); $3$-cycles, $4 \times 2 = 8$ (choose the fixed point, then one of two cyclic orders). With $e$ that is $1 + 3 + 6 + 6 + 8 = 24$. The centre is $\lbrace e \rbrace$, the only class of size $1$. The centraliser orders are $24$ divided by the class sizes ([[grp.actions.class-size-is-centraliser-index]]).

(b) A normal subgroup is a union of classes including $\lbrace e \rbrace$ ([[grp.actions.normal-subgroup-is-union-of-classes]]), and its order divides $24$ ([[grp.cosets.lagrange]]). The sums $1 + $ (a sub-collection of $3, 6, 6, 8$) are

$$1,\ 4,\ 7,\ 9,\ 10,\ 12,\ 13,\ 15,\ 16,\ 18,\ 21,\ 24,$$

where $7$ and $9$ are the sums with one class of size $6$ or with the class of size $8$, and so on. The divisors of $24$ among them are $1, 4, 12, 24$. Each is reached by one union only: $4 = 1 + 3$, $12 = 1 + 3 + 8$, $24$ by all the classes. The union of size $4$ is $V_4$, which is a subgroup (each non-identity element is its own inverse and the product of two of them is the third). The union of size $12$ consists of $e$, the double transpositions and the $3$-cycles, which are the even permutations, so it is $A_4$. So the normal subgroups are $\lbrace e \rbrace$, $V_4$, $A_4$ and $S_4$. $\blacksquare$

A union of classes of suitable size must still be checked to be a subgroup; here each one was.

**Techniques.** [[tech.build-normal-subgroups-from-classes]].

**Where else.** The normal subgroups of every $S_n$ are found this way in [[grp.permutations.normal-subgroups-of-sn]]; the same method shows $A_5$ simple (Exercise 12). The data sheet is [[grp.zoo.s4]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.class-equation.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** Let $n \ge 3$ and let $D_n = \lbrace e, r, \dots, r^{n-1}, s, rs, \dots, r^{n-1} s \rbrace$ be the dihedral group of order $2n$, with $r^n = e$, $s^2 = e$ and $s r s^{-1} = r^{-1}$. Find its conjugacy classes, its centre and its class equation, separately for $n$ odd and $n$ even. How many classes are there?

<details>
<summary>Solution</summary>

**Answer.** For $n$ odd: classes $\lbrace e \rbrace$, the $(n-1)/2$ pairs $\lbrace r^k, r^{-k} \rbrace$ ($1 \le k \le (n-1)/2$), and all $n$ reflections in one class; centre $\lbrace e \rbrace$;

$$2n = 1 + \underbrace{2 + \dots + 2}_{(n-1)/2} + n ,$$

with $(n+3)/2$ classes. For $n$ even, $n = 2m$: classes $\lbrace e \rbrace$, $\lbrace r^m \rbrace$, the $m - 1$ pairs $\lbrace r^k, r^{-k} \rbrace$ ($1 \le k \le m - 1$), and two classes of $m$ reflections each, $\lbrace r^{2j} s \rbrace$ and $\lbrace r^{2j+1} s \rbrace$; centre $\lbrace e, r^m \rbrace$;

$$2n = 1 + 1 + \underbrace{2 + \dots + 2}_{m-1} + m + m ,$$

with $m + 3 = (n + 6)/2$ classes.

From $s r s^{-1} = r^{-1}$ we get $s r^k s^{-1} = r^{-k}$ and hence $s r^k = r^{-k} s$ for all $k$; also $s^{-1} = s$, and $(r^j s)^{-1} = r^j s$ because $r^j s r^j s = r^j r^{-j} s s = e$.

*Rotations.* Conjugating $r^k$ by $r^j$ gives $r^k$, since powers of $r$ commute; conjugating by $r^j s$ gives $r^j s r^k s r^{-j} = r^j r^{-k} r^{-j} = r^{-k}$. So $\mathrm{cl}(r^k) = \lbrace r^k, r^{-k} \rbrace$. This has one element exactly when $r^{2k} = e$, that is when $n$ divides $2k$; for $0 \le k < n$ that means $k = 0$, or $k = n/2$ when $n$ is even. The pairs listed in the answer are distinct: if $1 \le k < k'$ and both are at most $(n-1)/2$ (for $n$ odd) or at most $m - 1$ (for $n = 2m$), then $0 < k' - k < k' + k < n$, so neither $k' - k$ nor $k' + k$ is divisible by $n$, and $r^{k'}$ is neither $r^k$ nor $r^{-k}$. Each listed pair has two elements, since $r^{2k} \ne e$ for those $k$. Together with $e$, and $r^m$ when $n = 2m$, the pairs take up all $n$ rotations: $1 + 2 \cdot \tfrac{n-1}{2} = n$, and $2 + 2(m - 1) = n$.

*Reflections.* Conjugating $r^k s$ by $r^j$ gives $r^j r^k s r^{-j} = r^{k+2j} s$; by $r^j s$ it gives $(r^j s)(r^k s)(r^j s) = r^j r^{-k} s s r^j s = r^{2j - k} s$. So $\mathrm{cl}(r^k s) = \lbrace r^{k + 2j} s,\ r^{2j - k} s : 0 \le j < n \rbrace$, with exponents taken modulo $n$. If $n$ is odd, $2j$ runs over all residues modulo $n$ as $j$ does ($2$ is invertible modulo $n$), so every reflection is in the class. If $n$ is even, $k + 2j$ and $2j - k$ have the same parity as $k$ and between them run over all exponents of that parity, so there are two classes of $n/2$ reflections, by the parity of the exponent.

*Centre.* No reflection is central, since its class has more than one element ($n \ge 3$). So the centre consists of the rotations in one-element classes: $\lbrace e \rbrace$ for $n$ odd and $\lbrace e, r^{n/2} \rbrace$ for $n$ even. The equations follow by adding up, and the classes add to $2n$ in both cases.

**Techniques.** None from the registry. Each conjugate is computed from the relation $s r^k = r^{-k} s$.

**Where else.** For $n = 3$ and $n = 4$ this is the pair at the start of the lesson ($D_3$ is $S_3$). The data sheet is [[grp.zoo.dn]]. The rotations form a normal subgroup of index $2$, and how the classes of $D_n$ meet it is the subject of the lesson on classes and subgroups.

</details>

<!-- unit: kind=exercise id=x.grp.actions.class-equation.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** Let $p$ be a prime. Prove that every group of order $p^2$ is abelian.

<details>
<summary>Solution</summary>

Let $|G| = p^2$. By [[grp.pgroups.centre-nontrivial]], proved above from the class equation, $Z(G) \ne \lbrace e \rbrace$. By Lagrange's theorem $|Z(G)|$ divides $p^2$, so it is $p$ or $p^2$.

Suppose $|Z(G)| = p$. Then $Z(G)$ is a normal subgroup (Exercise 2) and $G / Z(G)$ has order $p^2 / p = p$, so it is cyclic. A group whose quotient by its centre is cyclic is abelian ([[grp.cosets.quotient-by-centre-cyclic]]). Then $Z(G) = G$, which has $p^2 \ne p$ elements: a contradiction. So $|Z(G)| = p^2$, that is $Z(G) = G$, and $G$ is abelian. $\blacksquare$

*Packaging.* Contradiction, after the centre's order is narrowed to two values.

*A second route, without quotients.* Suppose some $a \in G$ is not central. Its centraliser $C_G(a)$ contains $Z(G)$ and also $a \notin Z(G)$, so $|C_G(a)| > |Z(G)| \ge p$; it divides $p^2$, so it is $p^2$, which says $a$ commutes with everything. That contradicts the choice of $a$.

**Techniques.** [[tech.rule-out-cyclic-central-quotient]].

**Where else.** This is [[grp.pgroups.order-p-squared]]. The same squeeze on the centre gives $|Z(G)| = p$ for a non-abelian group of order $p^3$ (Exercise 15; [[grp.pgroups.order-p-cubed]]), and Exercise 14 bounds $|Z(G)|$ for any non-abelian group.

</details>

<!-- unit: kind=exercise id=x.grp.actions.class-equation.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $G$ be a group, not necessarily finite, with a conjugacy class of exactly two elements. Show that $G$ has a normal subgroup of index $2$.

<details>
<summary>Solution</summary>

Let $\mathrm{cl}(a)$ have two elements. By [[grp.actions.class-size-is-centraliser-index]], which needs no finiteness, $[G : C_G(a)] = |\mathrm{cl}(a)| = 2$. The centraliser $C_G(a)$ is a subgroup ([[grp.cosets.centraliser]]), and a subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]). So $C_G(a)$ is a normal subgroup of index $2$. $\blacksquare$

For example, in $S_3$ the class $\lbrace (1\,2\,3), (1\,3\,2) \rbrace$ gives the centraliser $A_3$, and in $D_4$ the class $\lbrace r, r^3 \rbrace$ gives the rotations $\langle r \rangle$.

**Techniques.** None from the registry. The solution applies the class-size theorem to turn the class into a subgroup of index $2$, then the fact that a subgroup of index $2$ is normal.

**Where else.** The same step, from a class size to the index of a centraliser and then to a subgroup of known index, recurs in [[grp.sylow.counting]] (with normalisers in place of centralisers). A group with a class of exactly $2$ elements need not have a centre of index $2$: in $S_3$ the centre is trivial.

</details>

<!-- unit: kind=exercise id=x.grp.actions.class-equation.10 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 10.** The following argument claims to show that every normal subgroup of prime order $p$ of a finite group $G$ lies in the centre. Exactly one step is wrong. Which, and why? Give a group in which the conclusion fails.

> Let $N$ be normal in $G$ with $|N| = p$.
> (1) Since $N$ is normal, $G$ acts on $N$ by conjugation, and the orbits are the conjugacy classes of $G$ that lie in $N$.
> (2) The fixed points of this action are the elements of $N \cap Z(G)$, and $e$ is one of them.
> (3) Sorting $N$ into orbits gives $p = |N| = |N \cap Z(G)| + s$, where $s$ is the sum of the sizes of the orbits with more than one element.
> (4) Each orbit is an orbit of an action on the set $N$, so its size divides $|N| = p$; an orbit with more than one element therefore has exactly $p$ elements.
> (5) If $s > 0$ then $|N| \ge 1 + p > p$, which is impossible. So $s = 0$, every element of $N$ is a fixed point, and $N \subseteq Z(G)$.

<details>
<summary>Solution</summary>

**Answer.** Step (4).

The size of an orbit divides the order of the group that acts, here $|G|$, not the size of the set it acts on, here $|N|$ ([[grp.actions.orbit-stabiliser]]; the confusion is [[grp.actions.false-orbit-size-divides-set]]). Steps (1), (2) and (3) are items 1 and 2 of [[grp.actions.normal-subgroup-is-union-of-classes]], and step (5) is correct arithmetic once (4) is granted.

*Witness.* $G = S_3$, $N = A_3$, $p = 3$. The class $\lbrace (1\,2\,3), (1\,3\,2) \rbrace$ lies in $N$ and has $2$ elements, and $2$ does not divide $3$. The equation of step (3) reads $3 = 1 + 2$.

*Repair.* Each orbit size divides $|G|$ and exceeds $1$, so it is at least the smallest prime dividing $|G|$. If $p$ is that prime, step (4) can be replaced by "each orbit with more than one element has at least $p$ elements", and the argument becomes Proof A of [[grp.actions.normal-of-smallest-prime-order-is-central]].

**Techniques.** [[tech.orbit-sizes-divide-the-order]], [[tech.use-the-smallest-prime-divisor]]. The answer turns on what the orbit sizes divide, $|G|$ and not $|N|$; the repair writes $|N|$ as a sum of divisors of $|G|$ and uses that each divisor greater than $1$ is at least the smallest prime factor of $|G|$.

**Where else.** The same slip, dividing by the size of the set instead of the order of the group, is [[grp.actions.false-orbit-size-divides-set]]. The witness is the one of [[grp.actions.false-normal-of-prime-order-is-central]], where the same failure is located in both proofs of the true theorem.

</details>

<!-- unit: kind=exercise id=x.grp.actions.class-equation.11 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 11.** Let $p$ be a prime, $G$ a group of order $p^n$, and $N$ a normal subgroup of $G$ with $N \ne \lbrace e \rbrace$. The lines below, in the right order, prove that $N$ contains a central element other than $e$. Two lines do not belong. Give the order and name the two lines that do not belong.

- **A.** Also $p$ divides $|N|$, because $|N|$ divides $p^n$ and $|N| > 1$. Together with the previous line, $p$ divides $|N| - s = |N \cap Z(G)|$.
- **B.** Each such orbit is a conjugacy class of $G$, so its size divides $p^n$; being greater than $1$, it is divisible by $p$. Hence $p$ divides $s$.
- **C.** Since $N$ is normal, $G$ acts on $N$ by conjugation, and the orbits are the conjugacy classes of $G$ that lie in $N$.
- **D.** Since $G$ has prime power order it is abelian, so $N \subseteq Z(G)$.
- **E.** Since $e \in N \cap Z(G)$, this number is at least $1$; being a multiple of $p$, it is at least $p$. So $N \cap Z(G)$ has an element other than $e$.
- **F.** The fixed points of that action are the elements of $N$ that commute with every element of $G$, that is the elements of $N \cap Z(G)$.
- **G.** Each such orbit is a subgroup of $N$, so its size divides $|N|$ by Lagrange's theorem.
- **H.** Sorting $N$ into orbits, with the fixed points first, gives $|N| = |N \cap Z(G)| + s$, where $s$ is the sum of the sizes of the orbits with more than one element.

<details>
<summary>Solution</summary>

**Answer.** C, F, H, B, A, E. Lines D and G do not belong.

C sets up the action that F's "that action" refers to. H needs the fixed points named in F and defines $s$. B is about "such orbits", the orbits with more than one element introduced in H, and ends with $p \mid s$; A uses "the previous line" to subtract $s$, so it follows B; E uses "this number", $|N \cap Z(G)|$, from A.

Line D is false: $D_4$ has order $2^3$ and is not abelian. Line G is false: an orbit with more than one element is a class that does not contain $e$ (the class of $e$ is $\lbrace e \rbrace$), so it is not a subgroup. Its size divides $|G|$, as line B says, and need not divide $|N|$: in $S_3$ the normal subgroup $A_3$ of order $3$ contains a class of size $2$.

**Techniques.** [[tech.act-by-conjugation-on-elements]], [[tech.interpret-the-fixed-points]], [[tech.orbit-sizes-divide-the-order]]. Line C sets up the conjugation action of $G$ on $N$, and line F reads its fixed points as central elements.

**Where else.** This is [[grp.pgroups.normal-meets-centre]]; with $N = G$ it is [[grp.pgroups.centre-nontrivial]]. The same count, with fixed points read as central elements, is the fixed-point congruence of [[grp.actions.fixed-point-congruence]] applied to $G$ acting on $N$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.class-equation.12 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 12.** (a) Find the orders of the centralisers in $A_5$ of $(1\,2\,3)$, of $(1\,2)(3\,4)$ and of $(1\,2\,3\,4\,5)$.
(b) Deduce the class equation of $A_5$.
(c) Deduce that the only normal subgroups of $A_5$ are $\lbrace e \rbrace$ and $A_5$.

<details>
<summary>Solution</summary>

**Answer.** (a) $3$, $4$ and $5$. (b) $60 = 1 + 15 + 20 + 12 + 12$. (c) As stated.

(a) First find the centralisers in $S_5$. By cycle type ([[grp.permutations.conjugacy-is-cycle-type]]), the class of $(1\,2\,3)$ in $S_5$ is the set of $3$-cycles, of which there are $\binom{5}{3} \times 2 = 20$; the class of $(1\,2)(3\,4)$ has $15$ elements (choose the fixed point in $5$ ways, then split the other four into two pairs in $3$ ways); the class of $(1\,2\,3\,4\,5)$ is the set of $5$-cycles, of which there are $4! = 24$. So the centralisers in $S_5$ have orders $120/20 = 6$, $120/15 = 8$ and $120/24 = 5$ ([[grp.actions.class-size-is-centraliser-index]]). For each $x \in A_5$, $C_{A_5}(x) = C_{S_5}(x) \cap A_5$, the even elements of $C_{S_5}(x)$.

- $x = (1\,2\,3)$. The six elements $(1\,2\,3)^i (4\,5)^j$, $0 \le i \le 2$, $0 \le j \le 1$, are distinct and commute with $x$ (the factors are powers of $x$ or disjoint from it), so they are the whole centraliser in $S_5$. The even ones are those with $j = 0$: $e, (1\,2\,3), (1\,3\,2)$. Order $3$.
- $x = (1\,2)(3\,4)$. The centraliser in $S_5$ has order $8$ and contains the odd permutation $(1\,2)$. The even elements of a subgroup containing an odd permutation form a subgroup of index $2$ in it (the kernel of the sign map restricted to it), so there are $4$ ([[grp.permutations.sign]]). The four even permutations $e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3)$ commute with $x$, because they form the abelian group $V_4$, which contains $x$; so they are the four. Order $4$.
- $x = (1\,2\,3\,4\,5)$. The centraliser in $S_5$ has order $5$ and contains the five powers of $x$, so it is $\langle x \rangle$; all of these are even. Order $5$.

(b) An $A_5$-class lies inside one $S_5$-class, since elements conjugate in $A_5$ are conjugate in $S_5$; so it consists of elements of one cycle type. The even cycle types in $S_5$ are: the identity ($1$ element), $3$-cycles ($20$), double transpositions ($15$) and $5$-cycles ($24$); and $1 + 20 + 15 + 24 = 60$. By (a) the $A_5$-class of $(1\,2\,3)$ has $60/3 = 20$ elements, so it is all the $3$-cycles; the class of $(1\,2)(3\,4)$ has $60/4 = 15$ elements, all the double transpositions. Every $5$-cycle $y$ has a centraliser in $S_5$ of order $5$, by the same count, so its $A_5$-class has $60/5 = 12$ elements; the $24$ five-cycles therefore fall into exactly two classes of $12$. So

$$60 = 1 + 15 + 20 + 12 + 12 .$$

(c) A normal subgroup $N$ is a union of classes containing $\lbrace e \rbrace$ ([[grp.actions.normal-subgroup-is-union-of-classes]]), and $|N|$ divides $60$. The possible orders are $1$ plus a sum of some of $12, 12, 15, 20$:

$$1,\ 13,\ 16,\ 21,\ 25,\ 28,\ 33,\ 36,\ 40,\ 45,\ 48,\ 60 .$$

The only divisors of $60$ in this list are $1$ and $60$. So $N$ is $\lbrace e \rbrace$ or $A_5$. $\blacksquare$

**Techniques.** [[tech.build-normal-subgroups-from-classes]].

**Where else.** This is [[grp.permutations.a5-simple]], by counting. The splitting of the $5$-cycles is the case $n = 5$ of [[grp.permutations.class-splitting-in-an]]. The centraliser of $(1\,2)(3\,4)$ in $S_5$ was found in [[x.grp.actions.orbit-stabiliser.13]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.class-equation.13 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 13.** Find a non-abelian finite group of the smallest possible order that contains an element not conjugate to its own inverse. Show that no non-abelian group of smaller order will do.

<details>
<summary>Solution</summary>

**Answer.** The smallest order is $12$. $A_4$ is an example: $(1\,2\,3)$ is not conjugate in $A_4$ to $(1\,2\,3)^{-1} = (1\,3\,2)$.

*An example of order $12$.* By the example on $A_4$ above, $\mathrm{cl}_{A_4}((1\,2\,3)) = \lbrace (1\,2\,3), (1\,3\,4), (1\,4\,2), (2\,4\,3) \rbrace$, which does not contain $(1\,3\,2)$.

*No smaller non-abelian group.* The non-abelian groups of order less than $12$ are: $S_3$ (order $6$; [[grp.classification.order-up-to-7]]), $D_4$ and $Q_8$ (order $8$; [[grp.classification.order-8]]), and $D_5$ (order $10$; [[grp.classification.order-2p]]). Orders $9$ and $11$ give only abelian groups: order $9 = 3^2$ by Exercise 8 ([[grp.pgroups.order-p-squared]]), and order $11$ because a group of prime order is cyclic, by Lagrange's theorem. Check each:

- $S_3$: $x^{-1}$ has the same cycle type as $x$, so they are conjugate ([[grp.permutations.conjugacy-is-cycle-type]]).
- $D_4$: by the pair, the classes are $\lbrace e \rbrace$, $\lbrace r^2 \rbrace$, $\lbrace r, r^3 \rbrace$, $\lbrace s, r^2 s \rbrace$, $\lbrace rs, r^3 s \rbrace$. $r^{-1} = r^3$, and $r^2$ and every reflection are their own inverses. Each class is closed under inverses.
- $Q_8$: the classes are $\lbrace 1 \rbrace$, $\lbrace -1 \rbrace$, $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$, $\lbrace \pm k \rbrace$ (Exercise 1), and $i^{-1} = -i$, and so on. Closed.
- $D_5$: $s r^k s^{-1} = r^{-k}$, so each rotation is conjugate to its inverse, and each reflection is its own inverse (Exercise 7).

So every element of these groups is conjugate to its inverse. $\blacksquare$

*Another example.* The group $C_3 \rtimes C_4$ of order $12$, in which a generator of $C_4$ inverts $C_3$ ([[grp.zoo.dic3]]), also works: an element $x$ of order $4$ has class $\lbrace x, ax, a^2 x \rbrace$, where $a$ generates $C_3$, and $x^{-1}$ is not in it. The third non-abelian group of order $12$, $D_6$, does not: every element of a dihedral group is conjugate to its inverse.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The abelian witness $C_3$ is Exercise 5. In groups of odd order the only element conjugate to its inverse is $e$, which is studied in the lesson on classes and subgroups. The classification of small groups used here is [[grp.classification.order-up-to-15]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.class-equation.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $G$ be a finite non-abelian group.

(a) Show that $[G : Z(G)] \ge 4$.
(b) Show that no conjugacy class of $G$ has more than $[G : Z(G)]/2$ elements.
(c) Give a group in which some class has exactly $[G : Z(G)]/2$ elements.

<details>
<summary>Solution</summary>

(a) If $[G : Z(G)]$ were $1$, $G$ would equal its centre and be abelian. If it were a prime $q$ (in particular $2$ or $3$), then $G / Z(G)$, which is a group because $Z(G)$ is normal (Exercise 2), would have prime order and so be cyclic, and $G$ would be abelian by [[grp.cosets.quotient-by-centre-cyclic]]. Both contradict the hypothesis. So $[G : Z(G)]$ is neither $1$ nor prime, and in particular is at least $4$.

(b) Let $a \in G$. If $a \in Z(G)$ its class has $1$ element, and $1 \le 4/2 \le [G : Z(G)]/2$ by (a). If $a \notin Z(G)$: the centraliser $C_G(a)$ contains $Z(G)$ (central elements commute with $a$) and also contains $a$, which is not in $Z(G)$. So $Z(G)$ is a proper subgroup of $C_G(a)$, and $[C_G(a) : Z(G)] \ge 2$. By [[grp.actions.class-size-is-centraliser-index]] and [[grp.cosets.index-multiplicative]],

$$|\mathrm{cl}(a)| = [G : C_G(a)] = \frac{[G : Z(G)]}{[C_G(a) : Z(G)]} \le \frac{[G : Z(G)]}{2} . \qquad \blacksquare$$

(c) $S_3$: the centre is trivial, so $[G : Z(G)]/2 = 3$, and the class of transpositions has $3$ elements. The bound is attained exactly when some non-central $a$ has $[C_G(a) : Z(G)] = 2$.

**Techniques.** [[tech.rule-out-cyclic-central-quotient]], in (a). Part (b) applies the class-size theorem directly and sets up no action.

**Where else.** Part (a) also shows that $|Z(G)| \le |G|/4$ in a non-abelian group, which is the first step of the bound on the number of classes of a non-abelian group in the lesson on classes and subgroups. The fact that $Z(G) \le C_G(a)$, with equality impossible for non-central $a$, is the second route of Exercise 8.

</details>

<!-- unit: kind=exercise id=x.grp.actions.class-equation.15 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 15.** (a) Write down the centre and the class equation of $D_4$ and of $Q_8$.
(b) Both are non-abelian groups of order $2^3$. For a prime $p$ and a non-abelian group $G$ of order $p^3$, guess the order of $Z(G)$, the sizes of the classes, and the number of classes.
(c) Prove your guesses.
(d) Let $p$ be any prime. Do all non-abelian groups of order $p^4$ have the same class equation?

<details>
<summary>Solution</summary>

(a) Both have centre of order $2$ and the class equation $8 = 1 + 1 + 2 + 2 + 2$ (the pair, and Exercise 1). Both have $5$ classes.

(b) *Guess.* $|Z(G)| = p$; every non-central class has $p$ elements; so the class equation is $p^3 = p + p \cdot (p^2 - 1)$, with $p$ classes of size $1$ and $p^2 - 1$ classes of size $p$, and $p^2 + p - 1$ classes in all. For $p = 2$ that is $8 = 2 + 2 \cdot 3$ and $5$ classes, matching (a).

(c) *Centre.* By [[grp.pgroups.centre-nontrivial]], $|Z(G)| \ne 1$, and it divides $p^3$. It is not $p^3$, since $G$ is not abelian. If it were $p^2$, then $G / Z(G)$ would have order $p$ and be cyclic, so $G$ would be abelian ([[grp.cosets.quotient-by-centre-cyclic]]). So $|Z(G)| = p$.

*Classes.* Let $a \notin Z(G)$. Then $C_G(a)$ contains $Z(G)$ and $a$, so $|C_G(a)| > p$; and $C_G(a) \ne G$ because $a$ is not central. Its order divides $p^3$, so it is $p^2$, and $|\mathrm{cl}(a)| = p^3 / p^2 = p$ ([[grp.actions.class-size-is-centraliser-index]]).

*Count.* The $p^3 - p$ non-central elements fall into classes of size $p$, so there are $(p^3 - p)/p = p^2 - 1$ of them; with the $p$ central elements, each a class, that gives $p^2 + p - 1$ classes. $\blacksquare$

For $p = 3$ there are two non-abelian groups of order $27$, the upper unitriangular $3 \times 3$ matrices over the field with three elements ([[grp.zoo.heisenberg-p]]) and $C_9 \rtimes C_3$; each has centre of order $3$ and $11$ classes, as predicted.

(d) No, for every prime $p$: there are non-abelian groups of order $p^4$ with centre of order $p^2$ and others with centre of order $p$, and the order of the centre is part of the class equation.

*Centre of order $p^2$.* Let $H$ be a non-abelian group of order $p^3$, for instance the group of upper unitriangular $3 \times 3$ matrices over the field with $p$ elements ([[grp.zoo.heisenberg-p]]), and let $G = H \times C_p$, with componentwise product. It has order $p^4$ and is not abelian, since $H$ is not. An element $(h, c)$ commutes with every $(h', c')$ exactly when $h$ commutes with every $h'$, because $C_p$ is abelian; so $Z(G) = Z(H) \times C_p$, which has order $p \cdot p = p^2$ by (c). For a non-central $(h, c)$ the same reasoning gives $C_G((h, c)) = C_H(h) \times C_p$, of order $p^2 \cdot p = p^3$ by (c), so every non-central class has $p$ elements and the class equation is $p^4 = p^2 + p \cdot (p^3 - p)$. For $p = 2$, take $H = D_4$ (the unitriangular group over the field with two elements is isomorphic to $D_4$; $H = Q_8$ would do as well and gives the same class sizes); the list of all class sizes of $D_4 \times C_2$ is $16 = 1 + 1 + 1 + 1 + 2 + 2 + 2 + 2 + 2 + 2$, with $10$ classes: each class of $D_4 \times C_2$ is a class of $D_4$ paired with one element of $C_2$.

*Centre of order $p$, for $p = 2$.* $D_8$, of order $16$, has centre $\lbrace e, r^4 \rbrace$ and class equation $16 = 1 + 1 + 2 + 2 + 2 + 4 + 4$ (Exercise 7 with $n = 8$), with $7$ classes. It also shows that classes of size $p^2$ can occur.

*Centre of order $p$, for odd $p$.* Write elements of $\mathbb{F}_p^3$ as columns, let $J$ be the $3 \times 3$ matrix with $1$ on the diagonal and just above it and $0$ elsewhere, and write $J = I + M$, so that $M e_1 = 0$, $M e_2 = e_1$, $M e_3 = e_2$ and $M^3 = 0$. For an integer $t \ge 0$ the binomial theorem (valid because $I$ and $M$ commute) gives $J^t = I + tM + \binom{t}{2} M^2$. For $t = p$ odd, $p$ divides both $p$ and $\binom{p}{2} = p(p-1)/2$, so $J^p = I$; and for $0 < t < p$, $J^t e_2 = e_2 + t e_1 \ne e_2$, so $J^t \ne I$. Let $G$ be the set of pairs $(v, t)$ with $v \in \mathbb{F}_p^3$ and $t$ an integer modulo $p$, with product $(v, t)(w, u) = (v + J^t w, t + u)$. Since $J$ has order $p$, this is the semidirect product $\mathbb{F}_p^3 \rtimes C_p$ ([[grp.products.semidirect-product]]), a group of order $p^4$. Its centre:

- If $(v, t)$ is central with $t \ne 0$, compare $(v, t)(w, 0) = (v + J^t w, t)$ with $(w, 0)(v, t) = (w + v, t)$: then $J^t w = w$ for every $w$, so $J^t = I$, which fails for $0 < t < p$. So central elements have $t = 0$.
- $(v, 0)$ commutes with $(w, u)$ exactly when $v + w = w + J^u v$, that is $J^u v = v$. This holds for every $u$ exactly when $Jv = v$, that is $Mv = 0$, that is $v$ is a multiple of $e_1$.

So $Z(G) = \lbrace (c e_1, 0) : c \in \mathbb{F}_p \rbrace$ has order $p$, and $G$ is not abelian. Its class equation begins $p^4 = p + \dots$, while that of $H \times C_p$ begins $p^4 = p^2 + \dots$. (For $p = 2$ this construction fails, since $J^2 = I + M^2 \ne I$ over $\mathbb{F}_2$; $D_8$ takes its place.)

*What else a reader might find.* For order $p^3$ the class sizes $1$ and $p$ forced the number of classes. For larger $p$-groups something weaker survives: every class size is a power of $p$, and every power of $p$ is $1$ more than a multiple of $p - 1$, so the number of classes is congruent to $|G|$ modulo $p - 1$. The argument of (c) also shows that in any group, a centraliser of a non-central element strictly contains the centre.

**Techniques.** [[tech.rule-out-cyclic-central-quotient]], in (c). The count of classes in (c) applies the class-size theorem directly and sets up no action.

**Where else.** The groups of order $p^3$ are classified in [[grp.pgroups.order-p-cubed]]. The squeeze on $|Z(G)|$ is Exercise 8 one order up. Counting classes by centraliser orders is the subject of [[grp.actions.orbit-counting]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.class-equation.16 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 16.** (a) Let $N$ be a normal subgroup of a finite group $G$ such that $|G|$ and $|\mathrm{Aut}(N)|$ have no common prime factor. Show that $N \subseteq Z(G)$.
(b) Let $G$ have order $35$ and let $N$ be a normal subgroup of order $7$. Show that $N \subseteq Z(G)$, although $7$ is not the smallest prime dividing $35$.
(c) Show that in (a) the hypothesis on $|\mathrm{Aut}(N)|$ cannot be dropped, even when $|N|$ is prime and $|G|$ is odd.

<details>
<summary>Solution</summary>

(a) For $g \in G$ let $\gamma_g(n) = g n g^{-1}$ for $n \in N$. Since $N$ is normal, $\gamma_g$ maps $N$ to $N$; it preserves products and has inverse $\gamma_{g^{-1}}$, so it is an automorphism of $N$; and $\gamma_{gh} = \gamma_g \circ \gamma_h$. So $\gamma : G \to \mathrm{Aut}(N)$ is a homomorphism. Its image $I$ is isomorphic to $G / \ker \gamma$ ([[grp.homs.first-isomorphism]]), so $|I|$ divides $|G|$, and $I \le \mathrm{Aut}(N)$, so $|I|$ divides $|\mathrm{Aut}(N)|$ ([[grp.cosets.lagrange]]). A prime factor of $|I|$ would be a common prime factor of $|G|$ and $|\mathrm{Aut}(N)|$; there is none, so $|I| = 1$. Then $\gamma_g$ is the identity for every $g$: $g n g^{-1} = n$ for all $g \in G$, $n \in N$, which says $N \subseteq Z(G)$. $\blacksquare$

(b) $N$ has prime order $7$, so it is cyclic and $|\mathrm{Aut}(N)| = 6$ ([[grp.homs.aut-of-cyclic]]). The prime factors of $6$ are $2$ and $3$, and those of $35$ are $5$ and $7$: none in common. By (a), $N \subseteq Z(G)$. The theorem of this lesson on smallest primes does not apply, since $5 < 7$.

(c) Let $G$ be the set of pairs $(x, y)$ with $x$ an integer modulo $7$ and $y$ an integer modulo $3$, with product $(x, y)(x', y') = (x + 2^y x', y + y')$. Since $2^3 = 8 \equiv 1$ modulo $7$, multiplication by $2$ is an automorphism of order $3$ of the integers modulo $7$, and this is the semidirect product $C_7 \rtimes C_3$ of order $21$ ([[grp.products.semidirect-product]]). The map $(x, y) \mapsto y$ is a homomorphism onto the integers modulo $3$, and its kernel $N = \lbrace (x, 0) \rbrace$ is normal of order $7$. But $(0, 1)(1, 0) = (2, 1)$ and $(1, 0)(0, 1) = (1, 1)$, so $(1, 0) \in N$ is not central. Here $|G| = 21$ is odd and $|N| = 7$ is prime, but $|\mathrm{Aut}(N)| = 6$ shares the prime $3$ with $21$.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]].

**Where else.** Proof B of [[grp.actions.normal-of-smallest-prime-order-is-central]] is the case $|N| = p$. The kernel of $\gamma$ is the centraliser of $N$, and the image is the quotient of the normaliser by the centraliser in [[grp.homs.n-over-c]]. The same argument is used to show that a group of order $pq$ with $q \not\equiv 1$ modulo $p$ is cyclic ([[grp.sylow.order-pq]]).

</details>

## Techniques in this lesson

**[[tech.act-by-conjugation-on-elements]]: let the group act on its own elements by conjugation.** The orbits are the classes, the stabilisers the centralisers and the fixed points the centre, so a question about commuting becomes a question about orbit sizes. Used here where an action is set up and its orbits, stabilisers or fixed points are named: in Proof A of the class-size theorem, the proof of the class equation and the proof that normal subgroups are unions of classes; in Proof A of the smallest-prime theorem, which writes the class equation of $G$ acting on $N$; and in Exercise 11 (lines C and F). Conjugation restricted to a normal subgroup counts. It is not counted where a solution passes between a class and a centraliser only by applying the class-size theorem, a statement of this lesson, and sets up no action of its own: for instance Exercises 1, 6, 9, 12, 13, 14 and 15. Where else: [[grp.pgroups.centre-nontrivial]]; the count of classes in [[grp.actions.orbit-counting]]; [[grp.solvable.burnside-paqb]], whose proof starts from a class of prime power size.

**[[tech.orbit-sizes-divide-the-order]]: the set is a sum of divisors of the group order.** Here the set is $G$ or a normal subgroup $N$, and the divisors are class sizes. Used in Proof A of the smallest-prime theorem (every non-central term is at least $p$), in the proof that $p$-groups have non-trivial centre, and in Exercises 10 and 11; in Exercise 10 the flaw is to take the divisors of $|N|$ in place of those of $|G|$. Where else: [[grp.actions.fixed-point-congruence]]; [[grp.sylow.counting]]; [[x.grp.actions.orbit-stabiliser.04]].

**[[tech.interpret-the-fixed-points]]: say what a fixed point means.** A fixed point of conjugation is a central element. Used in the proof that $p$-groups have non-trivial centre and in Exercise 11, where a count produces fixed points and the conclusion is about the centre. Where else: [[grp.pgroups.normal-meets-centre]]; [[grp.sylow.conjugacy]], where a fixed coset gives a containment; [[grp.pgroups.normalisers-grow]].

**[[tech.build-normal-subgroups-from-classes]]: a normal subgroup is a union of classes.** Used in the example on $A_4$ and in Exercises 6 ($S_4$) and 12 ($A_5$). Where else: [[grp.permutations.normal-subgroups-of-sn]]; [[grp.permutations.a5-simple]]; [[grp.sylow.simple-of-order-60]].

**[[tech.use-the-smallest-prime-divisor]]: no prime factor of the order is smaller than $p$.** Used in both proofs of [[grp.actions.normal-of-smallest-prime-order-is-central]]: in Proof A to make every non-central class too big for $N$, in Proof B to make $|G|$ and $p - 1$ coprime. Also in the repair in Exercise 10, which turns the flawed argument into Proof A. Exercise 16(b) shows the second use reaching further than the hypothesis. Where else: [[grp.actions.smallest-prime-index]]; [[grp.sylow.order-pq]].

**[[tech.act-on-normal-subgroup-by-automorphisms]]: conjugation on a normal subgroup lands in its automorphism group.** Used in Proof B of the smallest-prime theorem and in Exercise 16. Where else: [[grp.homs.n-over-c]]; [[grp.sylow.order-pq]]; [[grp.products.semidirect-product]], where the action is given instead of found.

**[[tech.conjugate-by-relabelling]]: conjugate a permutation by renaming its entries.** Used in the pair (Case 1) and in the example on $A_4$, where renaming entries shows which permutations commute with a double transposition and with a $3$-cycle. Exercises 6, 12 and 13 cite the theorem that classes in a symmetric group are cycle types instead of relabelling by hand. Where else: [[grp.permutations.conjugacy-is-cycle-type]]; [[grp.permutations.class-splitting-in-an]].

**[[tech.rule-out-cyclic-central-quotient]]: the quotient by the centre is never cyclic and non-trivial.** Used in Exercises 8, 14 and 15. Where else: [[grp.pgroups.order-p-squared]]; [[grp.pgroups.order-p-cubed]]; [[grp.classification.order-8]].

**[[tech.search-the-small-groups-first]]: test the standard small groups in turn.** Used in Exercise 13, and in finding the smallest witnesses of the false statements on the number of classes and on class equations. Where else: [[grp.zoo.counterexamples]]; [[x.grp.actions.orbit-stabiliser.06]].

Exercises 1, 2, 3, 4, 5, 7 and 9 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the lesson uses.** The orbit–stabiliser theorem and the partition into orbits ([[grp.actions.orbit-stabiliser]], [[grp.actions.orbits-partition]]), applied to one action; centres and centralisers as subgroups ([[grp.cosets.centre]], [[grp.cosets.centraliser]]); and, for the smallest-prime theorem's Proof B, the automorphisms of a cyclic group ([[grp.homs.aut-of-cyclic]]) and the first isomorphism theorem.
- **What uses it.** The class equation is the first step of [[grp.pgroups.centre-nontrivial]], proved above, and through it of the structure of $p$-groups ([[grp.pgroups.order-p-squared]], [[grp.pgroups.order-p-cubed]]) and of the Sylow theorems. The description of normal subgroups as unions of classes is how [[grp.permutations.a5-simple]] and [[grp.permutations.normal-subgroups-of-sn]] are proved by counting.
- **What it is the same idea as.** Proof B of the smallest-prime theorem is the idea of [[grp.actions.smallest-prime-index]]: map $G$ into a group whose order shares no prime with $|G|$ except possibly $p$, and conclude that the map is trivial or nearly so. The conjugation action's kernel and image are the centre and the inner automorphisms ([[grp.homs.inner-automorphisms]]).
- **What it is easily confused with.** The class sizes divide $|G|$; their number need not. Class sizes of $G$ inside a normal subgroup $N$ divide $|G|$, not $|N|$. Equal class equations do not make groups isomorphic, and equal orders do not make elements conjugate. Each is a false statement or an exercise above with a witness.
- **What it contrasts with.** The class equation adds up class sizes; the orbit-counting lemma ([[grp.actions.orbit-counting]]) counts classes, as the average order of a centraliser. No connection was looked for outside group theory.

## Check record

**Attack.** On 4 December 2026 one attacker, given only this file, re-derived every proof and every solution and recomputed the concrete claims (the tables of $S_3$ and $D_4$, the classes and centralisers of $A_4$, the class sizes of $S_4$, $A_5$ and $D_8$, the sums of Exercises 6 and 12, the products in $C_7 \rtimes C_3$, and the class of an element of order $4$ in $C_3 \rtimes C_4$). The attacker ran on the same model as the writer, because the stronger model was not available; an attack by a different model has not been made. It found no mathematical error and raised 10 objections: 0 errors, 0 gaps, 4 unclear, 6 nits. Nine were fixed and one was rejected with a reason. None is open and no unit is disputed. Every unit was examined, so every unit is now marked `attacked`, and those whose concrete claims the script asserts are marked `attacked,script`.

**The objections, and what was done about each.**

1. [[x.grp.actions.class-equation.01]], with [[grp.actions.false-class-equation-determines-group]], [[x.grp.actions.class-equation.07]] and [[x.grp.actions.class-equation.15]], unclear. The lesson wrote "the class equation" in two forms, with $|Z(G)|$ as one term (the theorem, Exercise 1's answer) and as the list of all class sizes (the pair, the false statement, Exercises 7 and 15), and Exercise 1, marked by rule, expected only the first. Fixed: a paragraph after [[grp.actions.class-equation]] now names both forms and says why they carry the same information; Exercise 1's answer prints both and says either is correct; its "Where else" now says "the same class equation as $D_4$, in either form".
2. [[x.grp.actions.class-equation.06]], part (b), unclear. "Using only the class sizes found in (a)" all but named the method, and was inaccurate, since the solution also needs to know which elements make up each class. Fixed: (b) now reads "Find every normal subgroup of $S_4$, and show that there are no others." The solution is unchanged.
3. [[x.grp.actions.class-equation.09]] and the section "Techniques in this lesson", unclear. Exercise 9 was tagged [[tech.act-by-conjugation-on-elements]] though its solution sets up no action and applies the class-size theorem, as Exercise 1 does untagged; Exercises 14 and 15 had the same tag on the same grounds. Fixed: the tag is removed from Exercises 9, 14 and 15, each of which now says what its solution does instead; the section now counts the technique only where an action is set up (Proof A of the class-size theorem, the proof of the class equation) and says why Exercises 1, 9, 12, 14 and 15 are not counted. The closing list of exercises with no technique now names Exercise 9 in place of Exercise 10.
4. [[x.grp.actions.class-equation.10]], nit. The tag "None from the registry" missed that the answer turns on [[tech.orbit-sizes-divide-the-order]] and that the repair makes the move of [[tech.use-the-smallest-prime-divisor]]. Fixed: both are tagged, with a sentence saying where each move is made, and both entries of the techniques section now list Exercise 10.
5. [[x.grp.actions.class-equation.15]], part (d), unclear. The question did not say whether $p$ was fixed, arbitrary or some prime, and the solution answered only for $p = 2$. Fixed: (d) now asks about every prime $p$, and the solution gives, for every $p$, the group $H \times C_p$ with $H$ non-abelian of order $p^3$ (centre of order $p^2$, with its class equation proved), and a group with centre of order $p$: $D_8$ for $p = 2$, and for odd $p$ the semidirect product $\mathbb{F}_p^3 \rtimes C_p$ with $C_p$ acting by a unipotent $3 \times 3$ Jordan block, whose centre is computed in full. The script asserts both families for $p = 3$ and $p = 5$ and the case $p = 2$.
6. [[x.grp.actions.class-equation.07]], nit. Nothing showed that the listed pairs $\lbrace r^k, r^{-k} \rbrace$ are distinct, on which the counts of classes rest. Fixed: one sentence shows that for $1 \le k < k'$ in the range, neither $k' - k$ nor $k' + k$ is divisible by $n$, and checks that the pairs with $e$ (and $r^m$) account for all $n$ rotations.
7. [[x.grp.actions.class-equation.12]], part (a), nit. The solution listed the four even elements of $C_{S_5}((1\,2)(3\,4))$ without saying they commute with $x$. Fixed: it now says they form the abelian group $V_4$, which contains $x$.
8. [[grp.actions.class-equation]], nit. "($k = 0$ if $G$ is abelian)" stated only one direction. Fixed: "($k = 0$ exactly when $G$ is abelian)".
9. Front matter `assumes`, nit. Units used by proofs, the example on $A_4$ and Exercises 4, 13, 15 and 16 were not listed. Fixed: added [[grp.actions.orbit]], [[grp.actions.stabiliser]], [[grp.actions.stabilisers-conjugate]], [[grp.zoo.a4]], [[grp.zoo.dic3]], [[grp.zoo.heisenberg-p]], [[grp.classification.order-8]], [[grp.classification.order-2p]] and [[grp.products.semidirect-product]], each with the unit that uses it. For [[grp.pgroups.order-p-squared]], which the attacker also named, no entry was added: it is proved in this lesson as Exercise 8, and Exercise 13 now cites Exercise 8 for it.
10. [[x.grp.actions.class-equation.02]], nit (the attacker marked its fix optional). Part (a) repeats what the conjugacy-class proposition and the class equation already state. Rejected: the exercise is a level-1 exercise in unwinding the two definitions, and Exercises 8 and 14 cite part (b) for the normality of $Z(G)$; the suggested replacement, a class of two elements giving a centraliser of index $2$, is the first step of Exercise 9 and would duplicate it.

**Changed after the attack.** The text of these units changed: [[grp.actions.class-equation]] and Exercises 1, 6, 7, 9, 10, 12, 13, 14 and 15; so did the front matter and the section "Techniques in this lesson". The second attack, below, re-examined them.

**Second attack.** On 4 December 2026 a fresh attacker, given only this file, re-derived the units changed after the first attack, the front matter and the section "Techniques in this lesson", and checked the answer to each of the ten objections above. It recomputed the construction of Exercise 15(d) for $p = 3$ and $p = 5$ (centre of order $p$; class sizes $1$, $p$ and $p^2$, with $17$ and $49$ classes), the identity $p^4 = p^2 + p(p^3 - p)$, the class lists of $D_4 \times C_2$ and $D_8$, the sums of Exercises 6(b) and 12(c), and the distinctness argument of Exercise 7. Every number agreed. It found no error and no gap, judged the ten earlier answers correct, and raised 3 nits. All 3 were fixed. None is open and no unit is disputed.

1. [[x.grp.actions.class-equation.15]], part (d), nit. "For $p = 2$, $H$ is $D_4$" read as if $H$ were forced, though $H = Q_8$ is also a non-abelian group of order $8$. Fixed: the sentence now takes $H = D_4$, says the unitriangular group over the field with two elements is $D_4$, and notes that $Q_8$ would do and gives the same class sizes.
2. "Techniques in this lesson", the entry for [[tech.act-by-conjugation-on-elements]], with [[x.grp.actions.class-equation.11]], nit. Exercise 11 sets up the conjugation action of $G$ on $N$ (line C) and reads its fixed points as central elements (line F), so it met the entry's own criterion but was neither counted nor excluded; Proof A of the smallest-prime theorem likewise; and the exclusion list omitted Exercises 6 and 13. Fixed: Exercise 11 is tagged with the technique, with a sentence naming lines C and F; the entry now counts Exercise 11, Proof A of the smallest-prime theorem and the proof that normal subgroups are unions of classes, says that conjugation restricted to a normal subgroup counts, and gives the excluded exercises as examples, now including 6 and 13.
3. Front matter `assumes`, for [[x.grp.actions.class-equation.12]], [[x.grp.actions.class-equation.06]] and [[grp.actions.eg-class-equation-of-a4]], nit. Nothing covered the sign homomorphism or $A_n$ as the even permutations. Fixed: [[grp.permutations.sign]] and [[grp.permutations.alternating-group]] are added with reasons, and Exercise 12(a) now cites [[grp.permutations.sign]] where it takes the kernel of the sign map.

**Changed after the second attack.** [[x.grp.actions.class-equation.11]], [[x.grp.actions.class-equation.12]] and [[x.grp.actions.class-equation.15]] (one sentence or link each), the front matter and the technique entry above. These changes have not been re-examined by an attacker; no concrete claim changed, so the script is unchanged.

**Script.** `checks/class_equation.py` asserts, with the lesson's convention for products, the concrete claims of: the pair (the classes and centralisers of $S_3$ and $D_4$, the conjugates computed in the text, the centres); the example on $A_4$ (the classes as listed, the centralisers, that the unions of classes of size dividing $12$ have sizes $1, 4, 12$ and are normal subgroups, and that the $3$-cycles form one class of $8$ in $S_4$); the example on affine maps (the three identities, symbolically); the witnesses of all five false statements (including that $D_4$ and $Q_8$ have $5$ and $1$ elements of order $2$, and the class counts of the groups of order at most $7$); and the answers to Exercises 1 (both forms of the class equation), 5, 6, 7 (for $n = 3$ to $12$), 10, 12, 13, 15 (for $p = 2$ with $D_4$ and $Q_8$, for $p = 3$ with both non-abelian groups of order $27$, and part (d), where it builds $H \times C_p$ and $\mathbb{F}_p^3 \rtimes C_p$ for $p = 3$ and $p = 5$ and checks their centres, and the class sizes of $H \times C_p$) and 16. For Exercise 6 it also finds the normal subgroups of $S_4$ by brute force over all subgroups. It also tests, without earning a mark, the general statements of the Statements section on ten small groups, the claim of Exercise 9 on six groups, the claim of Exercise 11 on five groups of prime power order, and the bound of Exercise 14 on ten groups.

**Id change after merge.** The unit that proved that a non-trivial finite $p$-group has non-trivial centre from the class equation was first written as a proof with the id of the $p$-groups cluster. That cluster owns that id, so the unit is now the example `grp.actions.eg-centre-of-a-p-group`; its text is unchanged apart from the heading, and it remains `attacked`.
