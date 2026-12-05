---
id: lesson.grp.actions.actions
title: "Group actions: the two definitions, kernels and fixed points"
cluster: grp.actions
state: draft
assumes:
  - id: grp.foundations.group
    reason: The proof that the two forms of an action agree inverts the map by which g acts, using the inverse of g and the identity of the group.
  - id: grp.homs.homomorphism
    reason: The second form of an action is a homomorphism to a symmetric group. The proof that the two forms agree uses that a homomorphism sends e to the identity, and faithfulness is defined as injectivity, which holds exactly when the kernel is trivial.
  - id: grp.homs.kernel-normal
    reason: Proof A that the kernel of an action is normal reads it as the kernel of the permutation representation. Proof B does not use it.
  - id: grp.cosets.normal-subgroup
    reason: Proof B that the kernel is normal checks that it contains each of its conjugates.
  - id: grp.cosets.quotient-group
    reason: The theorem on the quotient acting faithfully is stated for the group G/K, and Proof B uses the rule (gK)(hK) = ghK.
  - id: grp.homs.first-isomorphism
    reason: Proof A of the theorem on the quotient acting faithfully is the first isomorphism theorem applied to the permutation representation. The solution of Exercise 9 uses it again.
  - id: grp.cosets.lagrange
    reason: The divisibility by n! in the theorem on the quotient comes from Lagrange's theorem in a symmetric group of order n!. The minimality argument after the false statement about the kernel and a stabiliser uses it to list the possible orders of subgroups of a group of order at most 4 and the possible orders of elements of a group of order 4. The solution of Exercise 6 uses it to list the possible orders of subgroups of S4.
  - id: grp.foundations.order-of-element
    reason: The solution of Exercise 1(b) uses that c^m = c^m' exactly when the order n of c divides m - m'. The minimality argument after the false statement about the kernel and a stabiliser uses that a group of order 4 with an element of order 4 is cyclic, and that an element of order 2 is its own inverse.
  - id: grp.permutations.order-from-cycle-type
    reason: The solutions of Exercises 2, 5(c), 8 and 14 find the orders of permutations as the least common multiples of their cycle lengths.
  - id: grp.cosets.centre
    reason: The solution of Exercise 3(c) identifies the kernel of the action by conjugation as the centre.
  - id: grp.zoo.v4
    reason: Exercise 8 asks for the least degree of a faithful action of the Klein four-group, and its solution writes the group as permutations of four points. The minimality argument after the false statement about the kernel and a stabiliser names the group of order 4 it reaches.
  - id: grp.zoo.q8
    reason: Exercise 8 asks for the least degree of a faithful action of the quaternion group, and its solution uses its elements and their squares.
  - id: grp.zoo.dn
    reason: The example of the dihedral group acting on the vertices of a polygon uses its elements written as rotations and reflections.
techniques: [tech.show-normal-as-a-kernel, tech.measure-the-failure-with-a-subgroup, tech.check-well-definedness, tech.act-on-lines, tech.pin-down-a-map-by-generator-images, tech.list-the-possible-kernels, tech.compare-the-order-with-n-factorial, tech.average-over-the-group, tech.act-on-itself-by-translation, tech.identify-a-quotient-by-a-surjection, tech.identify-by-a-faithful-action-and-order, tech.tabulate-and-guess, tech.transport-structure-along-an-isomorphism]
connections:
  - from: grp.actions.kernel-is-intersection-of-stabilisers
    rel: uses
    to: grp.homs.kernel-normal
    reason: Proof A gets the normality of the kernel of an action from its being the kernel of the permutation representation.
  - from: grp.actions.quotient-acts-faithfully
    rel: uses
    to: grp.homs.first-isomorphism
    reason: Proof A applies the first isomorphism theorem to the permutation representation G -> Sym(X), whose kernel is the kernel of the action.
  - from: grp.permutations.cayley
    rel: specialises
    to: grp.actions.quotient-acts-faithfully
    reason: Cayley's theorem is the faithful case of the theorem for the action of a group on itself by left translation, whose kernel is trivial (Exercise 3).
  - from: grp.actions.n-factorial
    rel: specialises
    to: grp.actions.quotient-acts-faithfully
    reason: The n! theorem is the theorem applied to the action of G on the n left cosets of a subgroup H, whose kernel is the core of H.
  - from: grp.actions.orbit-counting
    rel: uses
    to: grp.actions.fixed-points
    reason: The number of orbits is the average over the group of the sizes of the sets Fix(g) defined here.
  - from: grp.actions.kernel-is-intersection-of-stabilisers
    rel: contrasts-with
    to: grp.actions.stabilisers-conjugate
    reason: A single stabiliser is carried to another by conjugation and need not be normal; the intersection of all of them is carried to itself, and that is why the kernel is normal (Proof B).
checks:
  scripts: [checks/actions.py]
  attack: {date: 2026-12-05, objections: 18, open: 0, note: "three rounds, each by a fresh attacker. Round 1, on every unit: 2 gaps, 3 unclear, 6 nits (first recorded as 2 unclear, 7 nits; the total of 11 was right and the split was corrected in round 3), all accepted and answered. Round 2, on the nine units changed in round 1: 1 gap, 2 nits, all accepted and fixed. Round 3, on the two units changed in round 2 (grp.actions.false-kernel-is-some-stabiliser, x.grp.actions.actions.08), the front-matter reason for grp.zoo.v4 and the Check record: 2 errors in the Check record's bookkeeping, 2 nits, all accepted and fixed. The text changed in round 3 is not yet re-examined: the name of the witness in grp.actions.false-kernel-is-some-stabiliser, the front-matter reasons for grp.foundations.order-of-element and grp.cosets.lagrange, and the Check record"}
---

# Group actions: the two definitions, kernels and fixed points

Throughout, $G$ is a group with identity $e$ and $X$ is a set. Permutations compose right to left, $(\sigma\tau)(i) = \sigma(\tau(i))$, and $D_n$ is the dihedral group of order $2n$, with $r$ a rotation of order $n$ and $s$ a reflection ([[grp.zoo.dn]]).

## Two cases first

<!-- unit: kind=pair id=grp.actions.pair-diagonals-and-turning-the-plane check=attacked,script -->
**Two groups that act, and the elements that do nothing.**

*Case 1: the symmetries of a square, acting on its two diagonals.* Label the corners of a square $1, 2, 3, 4$ anticlockwise, let $r = (1\,2\,3\,4)$ be the quarter turn anticlockwise and $s = (2\,4)$ the reflection in the diagonal through corners $1$ and $3$. Call the diagonals $d$, joining $1$ and $3$, and $d'$, joining $2$ and $4$. A symmetry carries a diagonal to a diagonal, so each of the eight symmetries either keeps both diagonals where they are or swaps them:

| Symmetry | As a permutation of the corners | Effect on the diagonals |
|---|---|---|
| $e$ | $e$ | keeps both |
| $r^2$ | $(1\,3)(2\,4)$ | keeps both |
| $s$ | $(2\,4)$ | keeps both |
| $r^2 s$ | $(1\,3)$ | keeps both |
| $r$ | $(1\,2\,3\,4)$ | swaps |
| $r^3$ | $(1\,4\,3\,2)$ | swaps |
| $rs$ | $(1\,2)(3\,4)$ | swaps |
| $r^3 s$ | $(1\,4)(2\,3)$ | swaps |

Doing one symmetry after another, the effects combine as they should: two swaps give "keeps both", a swap and a keep give a swap. So eight symmetries produce only two permutations of the diagonals, and four of them, $e, r^2, s, r^2 s$, do nothing at all to the diagonals.

*Case 2: the real numbers, turning the plane.* The real numbers under addition form a group. Let the number $t$ turn the plane about the origin anticlockwise through the angle $t$ (in radians), which is multiplication of column vectors by the matrix $R_t$ with rows $\cos t, -\sin t$ and $\sin t, \cos t$. Turning through $u$ and then through $t$ is turning through $t + u$: by the formulas for the cosine and sine of a sum, $R_t R_u = R_{t + u}$. So sums of numbers go to composites of turnings. The number $t$ does nothing to the plane exactly when $\cos t = 1$ and $\sin t = 0$, that is, when $t$ is a whole multiple of $2\pi$.

**Prompt.** In each case each element of a group gives a permutation of a set. What happens to a product (in Case 2, a sum)? What kind of subset of the group do the elements that do nothing form? When do two elements of the group give the same permutation?

<details>
<summary>What the two cases share</summary>

In both cases the rule "element $\mapsto$ permutation" turns the group operation into composition: it is a homomorphism from the group to the group of all permutations of the set. The elements that do nothing are the elements sent to the identity permutation, so they form the kernel of that homomorphism, a normal subgroup: $\lbrace e, r^2, s, r^2 s \rbrace$ in Case 1 and the multiples of $2\pi$ in Case 2.

Two elements give the same permutation exactly when they lie in the same coset of that kernel. In Case 1 the two cosets are the two halves of the table, and the quotient, of order $8 / 4 = 2$, acts on the diagonals with no element other than the identity doing nothing. In Case 2 the numbers $t$ and $t'$ turn the plane in the same way exactly when $t - t'$ is a multiple of $2\pi$; the quotient is the group of angles taken modulo a full turn, and only the zero angle does nothing. In both cases, then, the group acts through a quotient that acts faithfully, and in Case 1, where the set is finite, the order of that quotient divides the number of permutations of the set: $2$ divides $2!$.

</details>

## Statements

<!-- unit: kind=definition id=grp.actions.action check=attacked -->
**Definition (action, in two forms).** For a set $X$, write $\mathrm{Sym}(X)$ for the set of all bijections from $X$ to $X$. Under composition, $(\alpha\beta)(x) = \alpha(\beta(x))$, it is a group, the *symmetric group* on $X$, with identity the identity map $\mathrm{id}_X$. If $X$ has $n$ elements then $\mathrm{Sym}(X)$ has $n!$ elements, and $\mathrm{Sym}(\lbrace 1, \dots, n \rbrace) = S_n$.

*Form 1: a map with two laws.* An *action* of $G$ on $X$ is a map $G \times X \to X$, written $(g, x) \mapsto g \cdot x$, such that for all $g, h \in G$ and $x \in X$:

$$\text{(A1)}\quad e \cdot x = x, \qquad\qquad \text{(A2)}\quad (gh) \cdot x = g \cdot (h \cdot x).$$

*Form 2: a homomorphism.* An *action* of $G$ on $X$ is a homomorphism $\rho \colon G \to \mathrm{Sym}(X)$.

The two forms carry the same information: an action in either form gives one in the other by the rule $\rho(g)(x) = g \cdot x$, and the two passages are inverse to each other ([[grp.actions.two-forms-agree]]). So the library uses whichever form is convenient and says "$G$ acts on $X$".

These are *left* actions. A *right action* is a map $X \times G \to X$, written $(x, g) \mapsto x \cdot g$, with $x \cdot e = x$ and $x \cdot (gh) = (x \cdot g) \cdot h$; in this library "action" without a qualifier means a left action. The set $X$ may be empty, and then every group acts on it in exactly one way; some authors require $X$ to be non-empty.

<!-- unit: kind=theorem id=grp.actions.two-forms-agree check=attacked -->
**Proposition (the two forms agree).**

1. Let $G$ act on $X$ in form 1. For $g \in G$ let $\rho_g \colon X \to X$ be the map $x \mapsto g \cdot x$. Then $\rho_g$ is a bijection, with inverse $\rho_{g^{-1}}$, and $g \mapsto \rho_g$ is a homomorphism from $G$ to $\mathrm{Sym}(X)$.
2. Let $\rho \colon G \to \mathrm{Sym}(X)$ be a homomorphism. Then the rule $g \cdot x = \rho(g)(x)$ satisfies (A1) and (A2).
3. The two passages are inverse to each other: from a map, part 1 and then part 2 give back the same map; from a homomorphism, part 2 and then part 1 give back the same homomorphism.

<!-- unit: kind=definition id=grp.actions.permutation-representation check=attacked -->
**Definition (permutation representation, kernel, faithful).** Let $G$ act on $X$. The homomorphism

$$\rho \colon G \to \mathrm{Sym}(X), \qquad \rho(g)(x) = g \cdot x,$$

is the *permutation representation* of the action. Its kernel,

$$K = \lbrace g \in G : g \cdot x = x \text{ for every } x \in X \rbrace ,$$

is the *kernel of the action*. The action is *faithful* if $\rho$ is injective; since a homomorphism is injective exactly when its kernel is $\lbrace e \rbrace$ ([[grp.homs.homomorphism]]), the action is faithful exactly when the only element of $G$ fixing every point of $X$ is $e$. Two elements $g, h$ act in the same way, $\rho(g) = \rho(h)$, exactly when $h^{-1} g \in K$. The action with $g \cdot x = x$ for all $g$ and $x$ is the *trivial action*; its kernel is $G$.

<!-- unit: kind=definition id=grp.actions.fixed-points check=attacked -->
**Definition (fixed points).** Let $G$ act on $X$, let $g \in G$ and $x \in X$. The element $g$ *fixes* $x$ if $g \cdot x = x$, and *moves* $x$ otherwise. The set of points fixed by $g$ is

$$\mathrm{Fix}(g) = \lbrace x \in X : g \cdot x = x \rbrace .$$

A point fixed by every element of $G$ is a *fixed point of the action*, and the set of these is

$$X^G = \lbrace x \in X : g \cdot x = x \text{ for every } g \in G \rbrace = \bigcap_{g \in G} \mathrm{Fix}(g) .$$

The words point the two ways one can read the condition $g \cdot x = x$: for one element $g$, collect the points ($\mathrm{Fix}(g)$, a subset of $X$); for one point $x$, collect the elements (the stabiliser $G_x$, a subgroup of $G$, defined in [[grp.actions.stabiliser]]). So $x \in X^G$ exactly when $G_x = G$, and $g$ lies in the kernel exactly when $\mathrm{Fix}(g) = X$.

<!-- unit: kind=theorem id=grp.actions.kernel-is-intersection-of-stabilisers check=attacked -->
**Proposition (the kernel is the intersection of the stabilisers).** Let $G$ act on $X$ with kernel $K$, and for $x \in X$ let $G_x = \lbrace g \in G : g \cdot x = x \rbrace$. Then

$$K = \bigcap_{x \in X} G_x ,$$

where the intersection over the empty set is read as $G$. The kernel $K$ is a normal subgroup of $G$.

<!-- unit: kind=theorem id=grp.actions.quotient-acts-faithfully check=attacked -->
**Theorem (the quotient by the kernel acts faithfully).** Let $G$ act on $X$ with kernel $K$, which is normal by [[grp.actions.kernel-is-intersection-of-stabilisers]].

1. The rule $(gK) \cdot x = g \cdot x$ is a well-defined action of the quotient group $G/K$ on $X$, and this action is faithful. Equivalently, $gK \mapsto \rho(g)$ is an injective homomorphism from $G/K$ to $\mathrm{Sym}(X)$, with the same image as the permutation representation $\rho$.
2. If $X$ is finite with $n$ elements, then the index $[G:K]$ is finite and divides $n!$.
3. In particular, if the action is faithful and $X$ is finite with $n$ elements, then $G$ is finite and $|G|$ divides $n!$.

Part 2 needs no finiteness of $G$: an infinite group can act on a finite set, and then $K$ has finite index. Part 1 needs nothing finite.

## Proofs

<!-- unit: kind=proof id=grp.actions.two-forms-agree.proof-inverse-element-gives-inverse-map of=grp.actions.two-forms-agree check=attacked -->
**Proof that the two forms agree.**

*Idea.* The law (A2) says that $g \mapsto \rho_g$ turns products into composites; then the inverse element $g^{-1}$ gives the inverse map, because $g g^{-1} = e$ acts as the identity by (A1).

*Part 1.* Let $g \in G$ and $x \in X$. By (A2) and then (A1),

$$\rho_g(\rho_{g^{-1}}(x)) = g \cdot (g^{-1} \cdot x) = (g g^{-1}) \cdot x = e \cdot x = x ,$$

and in the same way, with $g^{-1}$ in place of $g$ and $(g^{-1})^{-1} = g$, we get $\rho_{g^{-1}}(\rho_g(x)) = x$. So $\rho_{g^{-1}}$ is a two-sided inverse of $\rho_g$, and $\rho_g$ is a bijection, an element of $\mathrm{Sym}(X)$. For $g, h \in G$ and $x \in X$, (A2) gives $\rho_{gh}(x) = (gh) \cdot x = g \cdot (h \cdot x) = \rho_g(\rho_h(x))$, so $\rho_{gh} = \rho_g \rho_h$, and $g \mapsto \rho_g$ is a homomorphism.

*Part 2.* A homomorphism sends the identity to the identity ([[grp.homs.homomorphism]]), so $\rho(e) = \mathrm{id}_X$ and $e \cdot x = \rho(e)(x) = x$, which is (A1). For (A2): $(gh) \cdot x = \rho(gh)(x) = (\rho(g)\rho(h))(x) = \rho(g)(\rho(h)(x)) = g \cdot (h \cdot x)$, using that $\rho$ is a homomorphism and that the product in $\mathrm{Sym}(X)$ is composition.

*Part 3.* Start from a map $(g, x) \mapsto g \cdot x$, build $g \mapsto \rho_g$ by part 1 and then a map by part 2: it sends $(g, x)$ to $\rho_g(x) = g \cdot x$, the map we started with. Start from a homomorphism $\rho$, build the map $g \cdot x = \rho(g)(x)$ by part 2 and then the homomorphism of part 1: it sends $g$ to the map $x \mapsto g \cdot x = \rho(g)(x)$, which is $\rho(g)$. $\blacksquare$

*Uses.* [[grp.foundations.group]], [[grp.homs.homomorphism]].
*Packaging.* Direct.

Each law has one job here. Law (A2) makes $g \mapsto \rho_g$ compatible with products. Law (A1) is used only to show that $\rho_g$ is invertible, and it cannot be dropped: Exercise 4 gives a map satisfying (A2) alone whose maps $\rho_g$ are not bijections. No proof by a different idea is offered, since there is only one thing to check.

<!-- unit: kind=proof id=grp.actions.kernel-is-intersection-of-stabilisers.proof-unwind-the-definitions of=grp.actions.kernel-is-intersection-of-stabilisers check=attacked -->
**Proof A: unwind the definitions, then read the kernel as a kernel.**

*Idea.* "Fixes every point" is "fixes $x$" for each $x$, which is membership of each $G_x$. Normality is then free, because $K$ is the kernel of a homomorphism.

Let $g \in G$. Then

$$g \in K \iff g \cdot x = x \text{ for every } x \in X \iff g \in G_x \text{ for every } x \in X \iff g \in \bigcap_{x \in X} G_x .$$

The first equivalence is the definition of the kernel ([[grp.actions.permutation-representation]]), the second the definition of $G_x$, the third the definition of an intersection; if $X$ is empty, all three conditions hold for every $g$, which is why the empty intersection is read as $G$. The kernel $K$ is the kernel of the homomorphism $\rho \colon G \to \mathrm{Sym}(X)$, and the kernel of a homomorphism is a normal subgroup ([[grp.homs.kernel-normal]]). $\blacksquare$

*Uses.* [[grp.actions.permutation-representation]], [[grp.homs.kernel-normal]].
*Packaging.* Direct; a chain of equivalences.

<!-- unit: kind=proof id=grp.actions.kernel-is-intersection-of-stabilisers.proof-conjugate-directly of=grp.actions.kernel-is-intersection-of-stabilisers check=attacked -->
**Proof B of normality: conjugate and look at one point.**

*Idea.* The element $g k g^{-1}$ first moves $x$ to $g^{-1} \cdot x$, then lets $k$ act there, then moves back. Since $k$ fixes every point, it fixes $g^{-1} \cdot x$ in particular, and the round trip ends at $x$.

The equality $K = \bigcap_x G_x$ is the chain of equivalences of Proof A, which uses only definitions. Here normality is proved without homomorphisms.

*$K$ is a subgroup.* By (A1), $e \in K$. If $g, h \in K$ then for every $x$, $(gh) \cdot x = g \cdot (h \cdot x) = g \cdot x = x$ by (A2), so $gh \in K$. If $g \in K$ then for every $x$, $g^{-1} \cdot x = g^{-1} \cdot (g \cdot x) = (g^{-1} g) \cdot x = e \cdot x = x$, where the first step replaces $x$ by $g \cdot x$, which equals $x$; so $g^{-1} \in K$.

*$K$ contains its conjugates.* Let $k \in K$, $g \in G$ and $x \in X$. Put $y = g^{-1} \cdot x$. By (A2) twice, then because $k$ fixes the point $y$, then by (A2) and (A1):

$$(g k g^{-1}) \cdot x = g \cdot (k \cdot (g^{-1} \cdot x)) = g \cdot (k \cdot y) = g \cdot y = g \cdot (g^{-1} \cdot x) = (g g^{-1}) \cdot x = x .$$

So $g k g^{-1} \in K$. As $k$ and $g$ were arbitrary, $g K g^{-1} \subseteq K$ for every $g \in G$, which makes $K$ normal ([[grp.cosets.normal-subgroup]]). $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct.

**Comparing the two proofs.** They are two ideas. Proof A borrows normality from the theory of homomorphisms and shows nothing about why it holds. Proof B shows the mechanism: conjugating by $g$ moves the point being tested from $x$ to $g^{-1} \cdot x$, and that is harmless only because $k$ fixes every point. The same computation applied to one stabiliser gives $g G_x g^{-1} = G_{g \cdot x}$ ([[grp.actions.stabilisers-conjugate]]): a single stabiliser is carried to another stabiliser, so it need not be normal, while the intersection of all of them is carried to itself. Proof A generalises without change to anything defined as "sent to the identity by a homomorphism"; Proof B is what one writes when no homomorphism is in view.

<!-- unit: kind=proof id=grp.actions.quotient-acts-faithfully.proof-first-isomorphism of=grp.actions.quotient-acts-faithfully check=attacked -->
**Proof A: the first isomorphism theorem.**

*Idea.* The permutation representation is a homomorphism with kernel $K$; the first isomorphism theorem makes $G/K$ isomorphic to its image, which sits inside $\mathrm{Sym}(X)$.

*Part 1.* The permutation representation $\rho \colon G \to \mathrm{Sym}(X)$ is a homomorphism with kernel $K$. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), the rule $\bar\rho(gK) = \rho(g)$ is a well-defined isomorphism from $G/K$ onto the image $\rho(G)$, a subgroup of $\mathrm{Sym}(X)$. Followed by the inclusion of $\rho(G)$ in $\mathrm{Sym}(X)$, it is an injective homomorphism $G/K \to \mathrm{Sym}(X)$ with image $\rho(G)$. By part 2 of [[grp.actions.two-forms-agree]], it is an action of $G/K$ on $X$, given by $(gK) \cdot x = \bar\rho(gK)(x) = \rho(g)(x) = g \cdot x$, and it is faithful because $\bar\rho$ is injective.

*Part 2.* Let $X$ have $n$ elements. Then $\mathrm{Sym}(X)$ is a finite group of order $n!$, and $\rho(G)$ is a subgroup of it, in bijection with $G/K$ through $\bar\rho$. So $G/K$ is finite, that is, $[G:K]$ is finite, and $[G:K] = |\rho(G)|$, which divides $n!$ by Lagrange's theorem ([[grp.cosets.lagrange]]).

*Part 3.* If the action is faithful then $K = \lbrace e \rbrace$, and $g \mapsto g \lbrace e \rbrace$ is a bijection from $G$ to $G / \lbrace e \rbrace$, so $|G| = [G : \lbrace e \rbrace]$, which is finite and divides $n!$ by part 2. $\blacksquare$

*Uses.* [[grp.actions.permutation-representation]], [[grp.homs.first-isomorphism]], [[grp.actions.two-forms-agree]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.quotient-acts-faithfully.proof-let-the-quotient-act of=grp.actions.quotient-acts-faithfully check=attacked -->
**Proof B: let the quotient act, and check everything by hand.**

*Idea.* Elements in one coset of $K$ act in the same way, so a coset can act; dividing by $K$ removes exactly the elements that do nothing, so the quotient acts faithfully.

*The rule is well defined.* A coset can be named as $gK$ in many ways. Suppose $gK = hK$. Then $h = gk$ for some $k \in K$, and for every $x \in X$, $h \cdot x = (gk) \cdot x = g \cdot (k \cdot x) = g \cdot x$ by (A2) and because $k$ fixes $x$. So $(gK) \cdot x = g \cdot x$ does not depend on the element chosen to name the coset.

*The laws.* The identity of $G/K$ is $eK = K$, and $(eK) \cdot x = e \cdot x = x$ by (A1). The product in $G/K$ is $(gK)(hK) = ghK$ ([[grp.cosets.quotient-group]]; this is where the normality of $K$ is used), so $((gK)(hK)) \cdot x = (gh) \cdot x = g \cdot (h \cdot x) = (gK) \cdot ((hK) \cdot x)$ by (A2) for $G$.

*Faithful.* Suppose $gK$ fixes every point: $g \cdot x = (gK) \cdot x = x$ for every $x \in X$. Then $g \in K$, so $gK = K$, the identity of $G/K$. So the kernel of the action of $G/K$ is trivial, and its permutation representation $\bar\rho \colon G/K \to \mathrm{Sym}(X)$, which sends $gK$ to $\rho(g)$, is injective ([[grp.actions.permutation-representation]]).

*Divisibility.* If $X$ has $n$ elements, $\bar\rho$ is a bijection from $G/K$ onto its image, a subgroup of $\mathrm{Sym}(X)$, which has $n!$ elements. So $[G:K]$ is finite and divides $n!$ by [[grp.cosets.lagrange]]. Part 3 follows as in Proof A. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.actions.permutation-representation]], [[grp.cosets.quotient-group]], [[grp.actions.kernel-is-intersection-of-stabilisers]] (for the normality of $K$), [[grp.cosets.lagrange]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof B is the proof of the first isomorphism theorem carried out for this one homomorphism, so by the standard of this library the two are one idea in two forms. They differ in what they show. Proof A is two lines once the isomorphism theorem is known. Proof B shows where each hypothesis enters: well-definedness uses only that the elements of $K$ fix every point, normality of $K$ is needed only to make $G/K$ a group, and faithfulness is the statement that $K$ was all of the failure. Proof B also produces the action of $G/K$ by a formula, which is the form in which later lessons use it, for instance when $G$ acts on the cosets of a subgroup ([[grp.actions.n-factorial]]). The divisibility by $n!$ is Lagrange's theorem in both.

## Examples and false neighbours

<!-- unit: kind=example id=grp.actions.eg-dihedral-on-vertices check=attacked,script -->
**Example (a dihedral group on the vertices of a polygon).** Let $n \ge 3$ and label the vertices of a regular $n$-gon $1, 2, \dots, n$ anticlockwise. Each of the $2n$ symmetries in $D_n$ permutes the vertices, and composing symmetries composes the permutations, so this is an action of $D_n$ on the set of $n$ vertices. Let $r$ be the rotation through $2\pi/n$ anticlockwise and $s$ the reflection in the line through vertex $1$ and the centre. Reading vertex labels modulo $n$ (in the range $1$ to $n$), $r^a$ sends vertex $i$ to $i + a$, and $r^a s$ sends vertex $i$ to $2 - i + a$.

*Faithful.* The $2n$ elements $r^a$ and $r^a s$, for $0 \le a < n$, give $2n$ different permutations. Two rotations $r^a, r^b$ with $a \ne b$ send vertex $1$ to different places, and so do $r^a s$ and $r^b s$. A rotation $r^a$ and a reflection $r^b s$ that agree at vertex $1$ have $b = a$, and then they send vertex $2$ to $2 + a$ and to $a$, which differ because $n \ge 3$. So the permutation representation $D_n \to S_n$ is injective, and by [[grp.actions.quotient-acts-faithfully]] $2n$ divides $n!$. For $n = 3$ the image has $6 = 3!$ elements, so $D_3$ acts as all of $S_3$. For $n \ge 4$, $2n < n!$, and the image is a proper subgroup of $S_n$.

*Fixed points.* A rotation $r^a$ with $0 < a < n$ moves every vertex. The reflection $r^a s$ fixes vertex $i$ exactly when $2 - i + a \equiv i$, that is $2i \equiv a + 2 \pmod n$. If $n$ is odd, $2$ is invertible modulo $n$ and there is exactly one solution: every reflection fixes exactly one vertex. If $n$ is even, there are two solutions when $a$ is even and none when $a$ is odd: half the reflections fix two opposite vertices and half fix none (they pass through midpoints of sides). Since $r$ moves every vertex, no vertex is fixed by all of $D_n$. So in this faithful action many elements other than $e$ fix a vertex.

<!-- unit: kind=example id=grp.actions.eg-general-linear-on-vectors check=attacked -->
**Example (invertible matrices on vectors, and on lines).** Let $GL_n(\mathbb{R})$ be the group of invertible $n \times n$ real matrices and let it act on the column vectors $\mathbb{R}^n$ by $A \cdot v = Av$. Law (A1) is $Iv = v$ and law (A2) is $(AB)v = A(Bv)$, the associativity of matrix multiplication. The permutation representation sends $A$ to the bijection $v \mapsto Av$, whose inverse is $v \mapsto A^{-1} v$.

*Kernel.* If $Av = v$ for every $v$, then $A e_i = e_i$ for each standard basis vector $e_i$, so the $i$-th column of $A$ is $e_i$ for each $i$, and $A = I$. The action is faithful.

*Fixed points.* $\mathrm{Fix}(A) = \lbrace v : (A - I) v = 0 \rbrace$ is the null space of $A - I$, a subspace, which is not zero exactly when $1$ is an eigenvalue of $A$. The only vector fixed by the whole group is $0$: for $v \ne 0$ the matrix $2I$ sends $v$ to $2v \ne v$. So $X^G = \lbrace 0 \rbrace$.

*Lines: an action that is not faithful.* The same group acts on the set of lines through the origin, by $A \cdot L = \lbrace Av : v \in L \rbrace$, which is again a line because $A$ is invertible; the two laws follow from those on vectors. A matrix fixes every line exactly when every non-zero vector is an eigenvector of it. Then $A e_i = \lambda_i e_i$ for each $i$, and for $i \ne j$, $A(e_i + e_j) = \mu (e_i + e_j)$ for some $\mu$, while also $A(e_i + e_j) = \lambda_i e_i + \lambda_j e_j$; comparing coefficients, $\lambda_i = \mu = \lambda_j$. So $A$ is a scalar matrix $\lambda I$ with $\lambda \ne 0$, and conversely every such matrix fixes every line. The kernel is the group of non-zero scalar matrices, and by [[grp.actions.quotient-acts-faithfully]] the quotient of $GL_n(\mathbb{R})$ by it acts faithfully on the lines; that quotient is the projective linear group ([[grp.linear.projective-groups]]).

<!-- unit: kind=example id=grp.actions.eg-permuting-variables check=attacked,script -->
**Example (permuting the variables of a polynomial).** Let $S_n$ act on the polynomials in $x_1, \dots, x_n$ with rational coefficients: $\sigma \cdot f$ is the polynomial obtained from $f$ by replacing each $x_i$ by $x_{\sigma(i)}$, all at once. For instance, with $\sigma = (1\,2\,3)$ and $f = x_1^2 x_2$, $\sigma \cdot f = x_2^2 x_3$.

*This is a left action.* Law (A1) holds because $e$ replaces each $x_i$ by itself. For (A2), let $\sigma, \tau \in S_n$. The polynomial $\tau \cdot f$ has $x_{\tau(i)}$ wherever $f$ had $x_i$. Acting by $\sigma$ replaces each $x_j$ by $x_{\sigma(j)}$, so the variable $x_{\tau(i)}$ becomes $x_{\sigma(\tau(i))} = x_{(\sigma\tau)(i)}$. So $\sigma \cdot (\tau \cdot f)$ has $x_{(\sigma\tau)(i)}$ wherever $f$ had $x_i$, which is $(\sigma\tau) \cdot f$.

*The other rule is a right action.* Replacing each $x_i$ by $x_{\sigma^{-1}(i)}$ instead is $\sigma^{-1} \cdot f$ in the notation above, and $\sigma^{-1} \cdot (\tau^{-1} \cdot f) = (\sigma^{-1}\tau^{-1}) \cdot f = (\tau\sigma)^{-1} \cdot f$: the order of $\sigma$ and $\tau$ is reversed. Which rule a text uses is a convention; this library uses the first.

*Kernel and fixed points.* Since $\sigma \cdot x_i = x_{\sigma(i)}$, only $e$ fixes every polynomial, so the action is faithful. The polynomials fixed by all of $S_n$ are the symmetric polynomials, such as $x_1 + \dots + x_n$ and $x_1 x_2 \cdots x_n$. The polynomials fixed by a subgroup are the subject of Exercises 6 and 7.

<!-- unit: kind=false-statement id=grp.actions.false-right-multiplication-is-a-left-action check=attacked,script -->
**False: "for every group $G$, the rule $g \cdot x = xg$ is an action of $G$ on $G$."**

*Why it is tempting.* Left multiplication, $g \cdot x = gx$, is an action, and multiplication is associative on either side.

*Witness.* $G = S_3$, $g = (1\,2)$, $h = (1\,3)$ and $x = e$. Then $(gh) \cdot e = gh = (1\,3\,2)$, while $g \cdot (h \cdot e) = (eh) g = hg = (1\,2\,3)$.

*Where the argument fails.* At (A2): $(gh) \cdot x = xgh$ but $g \cdot (h \cdot x) = (xh) g = xhg$, so the two elements arrive in the opposite order. The rule is a right action. It is a left action exactly when $G$ is abelian: if $G$ is abelian then $xgh = xhg$; conversely, (A2) at $x = e$ says $gh = hg$ for all $g, h$. The repair is to act by the inverse: $g \cdot x = x g^{-1}$ satisfies $(gh) \cdot x = x h^{-1} g^{-1} = g \cdot (h \cdot x)$ for every group (Exercise 3).

<!-- unit: kind=false-statement id=grp.actions.false-faithful-moves-every-point check=attacked,script -->
**False: "in a faithful action, every element other than $e$ moves every point."**

*Why it is tempting.* Faithful means that no element other than $e$ fixes every point, and the quantifiers are easily slid past each other.

*Witness.* Let $C_2 = \lbrace e, t \rbrace$ act on the set with elements $1, 2, 3$, with $t$ swapping $1$ and $2$ and fixing $3$. The action is faithful, since $t$ moves $1$, but $t$ fixes $3$. The dihedral groups on the vertices of a polygon ([[grp.actions.eg-dihedral-on-vertices]]) give more witnesses: reflections fix vertices.

*Where the argument fails.* Faithful says: for each $g \ne e$ there is some point that $g$ moves. The false statement says: for each $g \ne e$, every point is moved. The second is a much stronger property of an action (every stabiliser is trivial), and it is studied in the lesson on transitive, free and regular actions.

<!-- unit: kind=false-statement id=grp.actions.false-kernel-is-some-stabiliser check=attacked,script -->
**False: "the kernel of an action on a non-empty set is the stabiliser of some point."**

*Why it is tempting.* The kernel is the intersection of the stabilisers ([[grp.actions.kernel-is-intersection-of-stabilisers]]), and in many first examples one stabiliser is contained in all the others, for instance when some point is fixed only by $e$.

*Witness.* The group $W = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$ (a different subgroup of $S_4$ from the one called $V$ in Exercise 9), acting on the set with elements $1, 2, 3, 4$. The stabilisers of $1$ and $2$ are $\lbrace e, (3\,4) \rbrace$, those of $3$ and $4$ are $\lbrace e, (1\,2) \rbrace$, and the kernel, their intersection, is $\lbrace e \rbrace$, which is neither.

No smaller group will do, and this group needs four points (a larger group can need fewer: $S_3$ acting on $\lbrace 1, 2, 3 \rbrace$ is a witness, since its stabilisers are its three subgroups of order $2$, none inside another, and its kernel is $\lbrace e \rbrace$). The kernel is the stabiliser of some point exactly when one stabiliser lies inside all the others: if $G_x \subseteq G_y$ for every $y$, the intersection of the stabilisers is $G_x$; conversely, if the kernel is $G_x$, then $G_x$ lies inside every $G_y$, because the kernel does. So a witness needs stabilisers no one of which lies inside all the others. In particular no stabiliser is $\lbrace e \rbrace$, which lies inside every subgroup, and not every stabiliser is $G$. A group of order $1$, $2$ or $3$ has no subgroups other than itself and $\lbrace e \rbrace$, by Lagrange's theorem ([[grp.cosets.lagrange]]), so it has no witness. In a group of order $4$, every stabiliser of a witness has order $2$ or $4$; if only one subgroup of order $2$ occurred among them, it would lie inside every stabiliser. So a witness needs two different stabilisers of order $2$. The cyclic group of order $4$ has only one subgroup of order $2$, so the group is not cyclic. By Lagrange's theorem the order of each element divides $4$, and no element has order $4$, since the group is not cyclic; so every element other than $e$ has order $2$. Then every element is its own inverse, and the group is abelian: $gh = (gh)^{-1} = h^{-1} g^{-1} = hg$. (It is the Klein four-group, [[grp.zoo.v4]].) Now let a point $x$ have stabiliser $S$ of order $2$, and take $g \notin S$, so that $g \cdot x \ne x$. Since the group is abelian, for every $h$ we have $h \cdot (g \cdot x) = (hg) \cdot x = (gh) \cdot x = g \cdot (h \cdot x)$, and acting by $g^{-1}$ shows that this equals $g \cdot x$ exactly when $h \cdot x = x$. So $g \cdot x$ also has stabiliser $S$. Each of the two different stabilisers of order $2$ therefore belongs to at least two points, the four points are different because a point has only one stabiliser, and the set has at least $4$ points.

*Where the argument fails.* An intersection of subgroups is one of them only when one of them lies inside all the others. Here the two stabilisers $\lbrace e, (3\,4) \rbrace$ and $\lbrace e, (1\,2) \rbrace$ are not nested.

<!-- unit: kind=false-statement id=grp.actions.false-fix-of-product check=attacked,script -->
**False: "$\mathrm{Fix}(gh) = \mathrm{Fix}(g) \cap \mathrm{Fix}(h)$ for all $g, h \in G$."**

*Why it is tempting.* One inclusion holds: if $g$ and $h$ both fix $x$ then $(gh) \cdot x = g \cdot (h \cdot x) = g \cdot x = x$, so $\mathrm{Fix}(g) \cap \mathrm{Fix}(h) \subseteq \mathrm{Fix}(gh)$.

*Witness.* Let $C_2 = \lbrace e, t \rbrace$ act on a set with two elements, $t$ swapping them, and take $g = h = t$. Then $gh = e$ and $\mathrm{Fix}(gh)$ is the whole set, while $\mathrm{Fix}(t) \cap \mathrm{Fix}(t)$ is empty.

*Where the argument fails.* A point that $h$ moves can be moved back by $g$, so it is fixed by $gh$ without being fixed by $g$ or by $h$. The true statement about intersections concerns the whole group: if $S$ generates $G$ then $X^G = \bigcap_{s \in S} \mathrm{Fix}(s)$, because the elements fixing a given point form a subgroup ([[grp.actions.stabiliser]]), and a subgroup containing $S$ is $G$.

<!-- unit: kind=false-statement id=grp.actions.false-monoid-acts-by-permutations check=attacked,script -->
**False: "if a monoid acts on a set, each of its elements acts as a bijection" (the hypothesis that $G$ has inverses, dropped).**

*Why it is tempting.* Laws (A1) and (A2) make sense for a monoid, a set with an associative product and an identity, and part 1 of [[grp.actions.two-forms-agree]] seems to use only them.

*Witness.* Let $X$ have two elements $p, q$ and let $M$ consist of the identity map and the constant map $c$ with value $p$. Since $c \circ c = c$, $M$ is a monoid under composition, and evaluation, $m \cdot x = m(x)$, satisfies (A1) and (A2). But $c$ sends both points to $p$, so it is not a bijection.

*Where the argument fails.* The proof of part 1 acts by $g^{-1}$ to undo $g$. The element $c$ has no inverse in $M$: no map composed with $c$ gives the identity, since every composite with $c$ applied first is constant. So the action is a homomorphism to the monoid of all maps $X \to X$, but not to $\mathrm{Sym}(X)$.

## Exercises

<!-- unit: kind=exercise id=x.grp.actions.actions.01 form=prove marking=judged level=2 check=attacked -->
**Exercise 1.** (a) Show that the actions of the additive group $\mathbb{Z}$ on a set $X$ correspond one to one with the elements of $\mathrm{Sym}(X)$.
(b) Let $C_n = \langle c \rangle$ be cyclic of order $n$. Show that the actions of $C_n$ on $X$ correspond one to one with the permutations $\pi \in \mathrm{Sym}(X)$ such that $\pi^n = \mathrm{id}_X$, and that the action is faithful exactly when $\pi$ has order $n$.

<details>
<summary>Solution</summary>

By [[grp.actions.two-forms-agree]], an action is the same as a homomorphism to $\mathrm{Sym}(X)$, so in both parts we count homomorphisms.

(a) Given a homomorphism $\rho \colon \mathbb{Z} \to \mathrm{Sym}(X)$, put $\pi = \rho(1)$. A homomorphism from $\mathbb{Z}$ sends $m$ to $\pi^m$ for every integer $m$: for $m \ge 0$ by induction, since $\rho(m + 1) = \rho(m)\rho(1)$, and for $m < 0$ because $\rho(m) = \rho(-m)^{-1} = (\pi^{-m})^{-1} = \pi^m$. So $\rho$ is determined by $\pi$. Conversely, for any $\pi \in \mathrm{Sym}(X)$ the rule $m \mapsto \pi^m$ is a homomorphism, by the law of exponents $\pi^{m + m'} = \pi^m \pi^{m'}$. So $\rho \mapsto \rho(1)$ is a bijection from the actions of $\mathbb{Z}$ on $X$ to $\mathrm{Sym}(X)$.

(b) Given a homomorphism $\rho \colon C_n \to \mathrm{Sym}(X)$, put $\pi = \rho(c)$. Then $\pi^n = \rho(c^n) = \rho(e) = \mathrm{id}_X$, and $\rho(c^m) = \pi^m$ for every $m$, so $\rho$ is determined by $\pi$. Conversely, let $\pi^n = \mathrm{id}_X$ and try to define $\rho(c^m) = \pi^m$. An element of $C_n$ has many names: $c^m = c^{m'}$ exactly when $n$ divides $m - m'$ ([[grp.foundations.order-of-element]]), and then $\pi^m = \pi^{m'}$ because $\pi^{m - m'}$ is a power of $\pi^n = \mathrm{id}_X$. So $\rho$ is well defined, and it is a homomorphism by the law of exponents.

The kernel of $\rho$ is $\lbrace c^m : \pi^m = \mathrm{id}_X \rbrace$. If $\pi$ has order $n$, then $\pi^m = \mathrm{id}_X$ only when $n$ divides $m$, that is when $c^m = e$, so the kernel is trivial. If $\pi$ has order $d < n$ (a divisor of $n$), then $c^d \ne e$ lies in the kernel. So the action is faithful exactly when $\pi$ has order $n$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]], [[tech.check-well-definedness]].

**Where else.** A homomorphism out of a cyclic group is fixed by the image of a generator, which must have order dividing the order of the generator; the same count of candidates gives the automorphisms of a cyclic group ([[grp.homs.aut-of-cyclic]]). Part (a) says that $\mathbb{Z}$ is the free group on one generator ([[grp.free.free-group]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** How many actions does $C_6$ have on a set with $5$ elements? How many of them are faithful?

<details>
<summary>Solution</summary>

**Answer.** $66$ actions, of which $20$ are faithful.

Let $C_6 = \langle c \rangle$. An action is a homomorphism $C_6 \to S_5$, and such a homomorphism is fixed by the image $\pi$ of $c$, which can be any permutation with $\pi^6 = e$; the action is faithful exactly when $\pi$ has order $6$ (as in Exercise 1). The condition $\pi^6 = e$ holds exactly when the order of $\pi$ divides $6$, and the order of a permutation is the least common multiple of its cycle lengths ([[grp.permutations.order-from-cycle-type]]). So we count the permutations of five points whose cycle lengths have least common multiple $1$, $2$, $3$ or $6$:

| Cycle lengths other than $1$ | Order | How many |
|---|---|---|
| none | $1$ | $1$ |
| $2$ | $2$ | $\binom{5}{2} = 10$ |
| $2, 2$ | $2$ | $5 \times 3 = 15$ |
| $3$ | $3$ | $\binom{5}{3} \times 2 = 20$ |
| $3, 2$ | $6$ | $\binom{5}{3} \times 2 \times 1 = 20$ |

For two transpositions: choose the fixed point ($5$ ways), then split the other four into two pairs ($3$ ways). For a $3$-cycle: choose its three points and one of the $2$ cyclic orders. For a $3$-cycle times a disjoint transposition: the transposition is forced by the $3$-cycle. The remaining cycle types of $S_5$, with a $4$-cycle (order $4$) or a $5$-cycle (order $5$), are excluded. The total is $1 + 10 + 15 + 20 + 20 = 66$, and the elements of order exactly $6$ number $20$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]].

**Where else.** Counting homomorphisms by counting the possible images of the generators is how [[grp.homs.aut-of-cyclic]] is computed. Exercise 14 asks for the fewest points on which a cyclic group of any order acts faithfully; here $5$ points suffice for $C_6$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions.03 form=compute marking=rule level=1 check=attacked -->
**Exercise 3.** Let $G$ be any group. For each of the following rules, show that it is an action of $G$ on the set $G$, and find its kernel.

(a) $g \cdot x = gx$.
(b) $g \cdot x = x g^{-1}$.
(c) $g \cdot x = g x g^{-1}$.

<details>
<summary>Solution</summary>

**Answer.** The kernels are (a) $\lbrace e \rbrace$, (b) $\lbrace e \rbrace$, (c) the centre $Z(G)$.

(a) $e \cdot x = ex = x$ and $(gh) \cdot x = ghx = g \cdot (hx) = g \cdot (h \cdot x)$, by associativity. If $g$ is in the kernel then $g = ge = g \cdot e = e$. So the kernel is $\lbrace e \rbrace$.

(b) $e \cdot x = x e^{-1} = x$, and $(gh) \cdot x = x (gh)^{-1} = x h^{-1} g^{-1} = (x h^{-1}) g^{-1} = g \cdot (h \cdot x)$, using $(gh)^{-1} = h^{-1} g^{-1}$. If $g$ is in the kernel then $g^{-1} = e g^{-1} = g \cdot e = e$, so $g = e$.

(c) $e \cdot x = x$, and $(gh) \cdot x = g h x h^{-1} g^{-1} = g (h x h^{-1}) g^{-1} = g \cdot (h \cdot x)$, using $(gh)^{-1} = h^{-1} g^{-1}$ again. The element $g$ is in the kernel when $g x g^{-1} = x$, that is $gx = xg$, for every $x \in G$. That is the definition of the centre ([[grp.cosets.centre]]), so the kernel is $Z(G)$.

So (a) and (b) are faithful for every group, and (c) is faithful exactly when $Z(G) = \lbrace e \rbrace$, as for $S_3$; for an abelian group (c) is the trivial action.

**Techniques.** None from the registry. The actions are given, and each kernel is read off from the definition.

**Where else.** Rule (a) being faithful is Cayley's theorem ([[grp.permutations.cayley]]): every group embeds in the symmetric group on its own elements. Rule (c) is the action whose orbits are the conjugacy classes, the subject of [[grp.actions.class-equation]]; by [[grp.actions.quotient-acts-faithfully]] it shows that $G/Z(G)$ embeds in $\mathrm{Sym}(G)$, and in fact $G/Z(G)$ is the group of inner automorphisms ([[grp.homs.inner-automorphisms]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions.04 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 4.** Let $G$ be a group, $X$ a set, and $(g, x) \mapsto g \cdot x$ a map from $G \times X$ to $X$ such that $(gh) \cdot x = g \cdot (h \cdot x)$ for all $g, h \in G$ and $x \in X$. True or false?

(a) Then $e \cdot x = x$ for every $x \in X$, so the map is an action.
(b) If in addition the map $x \mapsto e \cdot x$ is injective, then the map is an action.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True.

(a) Let $X$ have two elements $p, q$, let $G$ be any group, and put $g \cdot x = p$ for every $g$ and $x$. Both sides of $(gh) \cdot x = g \cdot (h \cdot x)$ equal $p$, so the second law holds. But $e \cdot q = p \ne q$. Here no element acts as a bijection.

(b) Write $\varepsilon(x) = e \cdot x$. By the second law with $g = h = e$, $\varepsilon(\varepsilon(x)) = e \cdot (e \cdot x) = (ee) \cdot x = e \cdot x = \varepsilon(x)$ for every $x$. Apply this to the two points $\varepsilon(x)$ and $x$: they have the same image under the injective map $\varepsilon$, so $\varepsilon(x) = x$. That is the first law.

**Techniques.** None from the registry. Part (a) tests the hypothesis on the smallest set where it can fail; part (b) cancels an injective map.

**Where else.** In [[grp.actions.two-forms-agree]] the first law is used only to show that each element acts as a bijection. For a homomorphism of groups the identity is sent to the identity automatically ([[grp.homs.homomorphism]]). Here, writing $\rho_g$ for the map $x \mapsto g \cdot x$, the second law alone says only that $\rho_{gh} = \rho_g \rho_h$ as maps $X \to X$, so it forces $\rho_e \rho_e = \rho_e$. In $\mathrm{Sym}(X)$ the only map with this property is $\mathrm{id}_X$ (compose both sides with the inverse of $\rho_e$), but among all maps $X \to X$ there are others, such as the constant map of (a). Part (b) says that an injective map with this property is $\mathrm{id}_X$. Compare [[grp.actions.false-monoid-acts-by-permutations]]: there the first law holds and the elements that act have no inverses; here $G$ is a group and the first law fails.

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions.05 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 5.** True or false? Give a proof or a witness for each.

(a) If $G$ acts faithfully on $X$ and $H$ is a subgroup of $G$, then $H$, acting by the same rule, acts faithfully on $X$.
(b) Whenever a group of order $7$ acts on a set with $5$ elements, every element of the group fixes every point.
(c) Every group of order $8$ has a faithful action on a set with $4$ elements.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False.

(a) The kernel of the action of $H$ is the set of $h \in H$ fixing every point, which is $H \cap K$, where $K$ is the kernel of the action of $G$. As $K = \lbrace e \rbrace$, so is $H \cap K$.

(b) Let $G$ have order $7$ and act on a set of $5$ points, with kernel $K$. By [[grp.actions.kernel-is-intersection-of-stabilisers]] $K$ is a subgroup, so by Lagrange's theorem its order divides $7$: it is $\lbrace e \rbrace$ or $G$. If $K = \lbrace e \rbrace$ the action is faithful, and [[grp.actions.quotient-acts-faithfully]] gives that $7$ divides $5! = 120$, which is false. So $K = G$: every element fixes every point.

(c) Let $G = C_8 = \langle c \rangle$. A faithful action on $4$ points is an injective homomorphism $C_8 \to S_4$, and it would send $c$ to an element of order $8$ in $S_4$. The cycle types of $S_4$ have lengths $1$; $2$; $2, 2$; $3$; $4$, so the orders of its elements are $1, 2, 3, 4$ ([[grp.permutations.order-from-cycle-type]]). No element has order $8$, so $C_8$ has no faithful action on $4$ points. Note that $8$ divides $4! = 24$: the divisibility in [[grp.actions.quotient-acts-faithfully]] is necessary for a faithful action, not sufficient.

**Techniques.** [[tech.list-the-possible-kernels]], [[tech.compare-the-order-with-n-factorial]].

**Where else.** The argument of (b) shows that a simple group with a non-trivial action on $n$ points has order dividing $n!$ (Exercise 11), and it is the engine of [[grp.actions.n-factorial]] and of [[grp.sylow.no-simple-below-60]]. Part (c) is one of the many ways in which the converse of a divisibility fails; compare [[grp.abelian.converse-of-lagrange]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions.06 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 6.** Let $S_4$ act on polynomials in $x_1, x_2, x_3, x_4$ with rational coefficients by permuting the variables, as in [[grp.actions.eg-permuting-variables]]. Find a polynomial that is unchanged by $(1\,2\,3\,4)$ and by $(1\,3)$ but changed by some permutation in $S_4$. Then find every permutation in $S_4$ that leaves your polynomial unchanged.

<details>
<summary>Solution</summary>

**Answer.** $f = x_1 x_3 + x_2 x_4$. The permutations leaving it unchanged are the eight elements of the group $H$ generated by $(1\,2\,3\,4)$ and $(1\,3)$, the symmetries of a square with corners $1, 2, 3, 4$ in order.

*Finding $f$.* Let $H$ be the subgroup generated by $a = (1\,2\,3\,4)$ and $b = (1\,3)$. With the labels of [[grp.actions.pair-diagonals-and-turning-the-plane]], $a = r$ and $b = r^2 s$, so $H$ is the group of eight symmetries of the square. For any polynomial $m$, the sum $F = \sum_{h \in H} h \cdot m$ is unchanged by every $k \in H$: by (A2), $k \cdot F = \sum_{h \in H} (kh) \cdot m$, and as $h$ runs over $H$ so does $kh$, each element once, so the sum is $F$ again. The work is to choose $m$ so that $F$ is not unchanged by all of $S_4$. The choice $m = x_1$ fails: each symmetry sends corner $1$ to each corner twice, so $F = 2(x_1 + x_2 + x_3 + x_4)$, which every permutation fixes. Take $m = x_1 x_3$, the product along a diagonal. Every symmetry carries the diagonal joining $1$ and $3$ to a diagonal; four keep it and four carry it to the diagonal joining $2$ and $4$. So $F = 4 x_1 x_3 + 4 x_2 x_4$, and we take $f = F / 4 = x_1 x_3 + x_2 x_4$. Directly: $a$ sends $f$ to $x_2 x_4 + x_3 x_1 = f$, and $b$ sends it to $x_3 x_1 + x_2 x_4 = f$. The transposition $(1\,2)$ sends it to $x_2 x_3 + x_1 x_4 \ne f$.

*All permutations fixing $f$.* For $\sigma \in S_4$, $\sigma \cdot f = x_{\sigma(1)} x_{\sigma(3)} + x_{\sigma(2)} x_{\sigma(4)}$. Two sums of two distinct monomials of the form $x_i x_j$ are equal exactly when they have the same two monomials, so $\sigma \cdot f = f$ exactly when $\sigma$ carries the two pairs $\lbrace 1, 3 \rbrace$ and $\lbrace 2, 4 \rbrace$ to the same two pairs, in either order. To build such a $\sigma$: choose which pair $\lbrace 1, 3 \rbrace$ goes to ($2$ ways), how it goes there ($2$ ways), and how $\lbrace 2, 4 \rbrace$ goes to the other pair ($2$ ways). So exactly $8$ permutations fix $f$. Every element of $H$ fixes $f$, because $a$ and $b$ do and the elements fixing $f$ form a subgroup ([[grp.actions.stabiliser]]). Since $H$ has $8$ elements, the permutations fixing $f$ are exactly the elements of $H$.

*Every valid polynomial gives the same answer.* Let $P$ be any polynomial unchanged by $a$ and by $b$ and changed by some permutation. The permutations fixing $P$ form a subgroup of $S_4$ ([[grp.actions.stabiliser]]) that contains $a$ and $b$, so it contains $H$. Its order is then a multiple of $8$, by Lagrange's theorem applied to $H$ inside it, and divides $24$, by Lagrange's theorem in $S_4$ ([[grp.cosets.lagrange]]); so it is $8$ or $24$. It is not $24$, because some permutation changes $P$. So the subgroup has order $8$ and contains $H$, which also has order $8$: it is $H$. This argument also gives the second part for $f$ without the count above.

**Techniques.** [[tech.average-over-the-group]].

**Where else.** Summing over a group to make something invariant is also how [[grp.extensions.maschke]] builds an invariant complement. The three polynomials $x_1 x_2 + x_3 x_4$, $x_1 x_3 + x_2 x_4$, $x_1 x_4 + x_2 x_3$ are permuted by $S_4$, which is the action of Exercise 9 written with polynomials.

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions.07 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 7.** List the permutations $\sigma \in S_4$ such that replacing each $x_i$ by $x_{\sigma(i)}$ leaves $x_1 + x_2 - x_3 - x_4$ unchanged (the coefficients are rational).

<details>
<summary>Solution</summary>

**Answer.** $e$, $(1\,2)$, $(3\,4)$ and $(1\,2)(3\,4)$.

Let $f = x_1 + x_2 - x_3 - x_4$. Then $\sigma \cdot f = x_{\sigma(1)} + x_{\sigma(2)} - x_{\sigma(3)} - x_{\sigma(4)}$. In this polynomial the coefficient of $x_j$ is $1$ if $j$ is $\sigma(1)$ or $\sigma(2)$, and $-1$ otherwise. Two polynomials are equal when their coefficients are equal, and $1 \ne -1$ in the rationals, so $\sigma \cdot f = f$ exactly when the set $\lbrace \sigma(1), \sigma(2) \rbrace$ is $\lbrace 1, 2 \rbrace$. Then $\sigma$ also maps $\lbrace 3, 4 \rbrace$ to itself. So $\sigma$ permutes $1, 2$ among themselves ($2$ ways) and $3, 4$ among themselves ($2$ ways), giving the four permutations listed.

For example $(1\,3)(2\,4)$ sends $f$ to $-f$, so it is not on the list. Over a field in which $1 + 1 = 0$ the answer changes: there $-1 = 1$, $f$ is $x_1 + x_2 + x_3 + x_4$, and every permutation fixes it.

**Techniques.** None from the registry. The condition $\sigma \cdot f = f$ is turned into a condition on $\sigma$ by comparing coefficients.

**Where else.** The answer is the set of permutations fixing the two-element subset with elements $1, 2$, found by another route in the second case of [[grp.actions.pair-square-vertices-and-two-subsets]]. Recognising a stabiliser of a polynomial as the stabiliser of a combinatorial object is the start of Galois theory, where the group acts on the roots.

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions.08 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 8.** For each of the groups $C_6$, $V_4$, $D_4$ and $Q_8$, find the smallest $n$ such that the group has a faithful action on a set with $n$ elements.

<details>
<summary>Solution</summary>

**Answer.** $C_6$: $5$. $V_4$: $4$. $D_4$: $4$. $Q_8$: $8$.

A faithful action on $n$ points is an injective homomorphism into $S_n$, so it exists exactly when $S_n$ has a subgroup isomorphic to the group.

*$C_6$.* It needs an element of order $6$ in $S_n$ (Exercise 1). The orders of elements of $S_n$ for $n \le 4$ are among $1, 2, 3, 4$ ([[grp.permutations.order-from-cycle-type]]), so $n \ge 5$, and $(1\,2\,3)(4\,5)$ has order $6$ in $S_5$.

*$V_4$ and $D_4$.* A faithful action on $n$ points needs $|G|$ to divide $n!$ ([[grp.actions.quotient-acts-faithfully]]). Neither $4$ nor $8$ divides $3! = 6$, and so neither divides $0!$, $1!$ or $2!$, which divide $3!$; so $n \ge 4$ for both. Four points suffice: $D_4$ acts faithfully on the corners of a square ([[grp.actions.eg-dihedral-on-vertices]]), and $V_4$ is isomorphic to $\lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$ in $S_4$.

*$Q_8$.* Write $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$. Every element other than $1$ has $-1$ as a power: $-1$ itself, and $(\pm i)^2 = (\pm j)^2 = (\pm k)^2 = -1$. So every subgroup other than $\lbrace 1 \rbrace$ contains $-1$. Suppose $Q_8$ acts faithfully on $X$. The kernel is the intersection of the stabilisers ([[grp.actions.kernel-is-intersection-of-stabilisers]]) and is trivial, so $-1$ is missing from some stabiliser $G_x$; then $G_x = \lbrace 1 \rbrace$. Now the map $g \mapsto g \cdot x$ is injective on $Q_8$: if $g \cdot x = h \cdot x$ then $h^{-1} g$ fixes $x$, so $h^{-1} g = 1$. So $X$ has at least $8$ points. And $Q_8$ acts faithfully on its own $8$ elements by left multiplication (Exercise 3(a)). So the answer is $8$, even though $8$ divides $4!$, $5!$, $6!$ and $7!$.

**Techniques.** [[tech.compare-the-order-with-n-factorial]], [[tech.act-on-itself-by-translation]].

**Where else.** The argument for $Q_8$ works for any group in which all subgroups other than $\lbrace e \rbrace$ share an element other than $e$, such as a cyclic group of prime power order ([[grp.pgroups.unique-subgroup-of-order-p]]); Exercise 14 finds the answer for every cyclic group. Embedding a group in a symmetric group by letting it act on itself is [[grp.permutations.cayley]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions.09 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 9.** There are three ways to split the set with elements $1, 2, 3, 4$ into two pairs: $P_1 = \lbrace 12, 34 \rbrace$, $P_2 = \lbrace 13, 24 \rbrace$, $P_3 = \lbrace 14, 23 \rbrace$, where $12$ stands for the pair with elements $1, 2$, and so on. A permutation $\sigma \in S_4$ carries a splitting to a splitting by applying $\sigma$ to each element of each pair. Find the kernel and the image of the resulting homomorphism $S_4 \to \mathrm{Sym}(\lbrace P_1, P_2, P_3 \rbrace)$, and name the quotient of $S_4$ by the kernel.

<details>
<summary>Solution</summary>

**Answer.** The kernel is $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$. The image is the whole group of the $6$ permutations of the three splittings. So $S_4 / V$ is isomorphic to $S_3$.

*The rule is an action.* A permutation carries the two pairs of a splitting to two disjoint pairs, so to a splitting, and applying $\tau$ and then $\sigma$ to each element is applying $\sigma\tau$, so the laws hold, and by [[grp.actions.two-forms-agree]] the rule is a homomorphism.

*Elements of $V$ fix every splitting.* $(1\,2)(3\,4)$ carries $12$ and $34$ to themselves, $13$ to $24$ and $24$ to $13$, and $14$ to $23$ and $23$ to $14$; so it fixes $P_1$, $P_2$ and $P_3$. The other two elements of $V$ are treated in the same way, with the roles of the splittings exchanged.

*Nothing else does.* Let $\sigma$ fix every splitting, and first suppose $\sigma(1) = 1$. In $P_1$, the pair containing $1$ is $12$; $\sigma$ carries it to the pair of $P_1$ containing $\sigma(1) = 1$, which is $12$ again, so $\sigma(2) = 2$. In the same way $P_2$ gives $\sigma(3) = 3$ and $P_3$ gives $\sigma(4) = 4$, so $\sigma = e$. In general, let $v$ be the element of $V$ sending $\sigma(1)$ to $1$ (there is exactly one, since the elements of $V$ send $1$ to $1, 2, 3, 4$). Then $v\sigma$ fixes $1$ and fixes every splitting, so $v \sigma = e$ and $\sigma = v^{-1} \in V$.

*Image.* The kernel has $4$ elements, so by [[grp.homs.first-isomorphism]] the image is isomorphic to $S_4 / V$, of order $24 / 4 = 6$. The group of permutations of three splittings also has order $3! = 6$, so the image is all of it, and $S_4/V \cong S_3$. As a check, $(1\,2)$ fixes $P_1$ and swaps $P_2$ and $P_3$, and $(1\,2\,3)$ sends $P_1 \to P_3 \to P_2 \to P_1$.

**Techniques.** [[tech.identify-a-quotient-by-a-surjection]], [[tech.identify-by-a-faithful-action-and-order]].

**Where else.** The same homomorphism shows that $V$ is normal in $S_4$ ([[grp.permutations.normal-subgroups-of-sn]]) and is the start of the identification of $S_4$ with the rotations of a cube ([[grp.zoo.s4]]), where the three splittings become the three axes through the centres of opposite faces.

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions.10 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 10.** Let $G$ act on $X$, let $Y$ be a set, and let $F$ be the set of all functions from $X$ to $Y$. Here is a "proof" that $(g \cdot f)(x) = f(g \cdot x)$ defines an action of $G$ on $F$. Find the step that is wrong, say why, and show that the claim itself is false.

> (1) For $f \in F$ and $x \in X$, $(e \cdot f)(x) = f(e \cdot x) = f(x)$, so $e \cdot f = f$.
> (2) Let $g, h \in G$, $f \in F$ and $x \in X$. By the definition, applied to $g$ and the function $h \cdot f$: $(g \cdot (h \cdot f))(x) = (h \cdot f)(g \cdot x)$.
> (3) By the definition again, applied to $h$ and $f$ at the point $g \cdot x$: $(h \cdot f)(g \cdot x) = f(h \cdot (g \cdot x))$.
> (4) By the second law of the action on $X$: $f(h \cdot (g \cdot x)) = f((gh) \cdot x)$.
> (5) By the definition: $f((gh) \cdot x) = ((gh) \cdot f)(x)$. So $g \cdot (h \cdot f) = (gh) \cdot f$.

<details>
<summary>Solution</summary>

**Answer.** Step (4).

The second law gives $h \cdot (g \cdot x) = (hg) \cdot x$, not $(gh) \cdot x$. Steps (1), (2), (3) and (5) apply the definition and the first law correctly. So the argument proves $g \cdot (h \cdot f) = (hg) \cdot f$: the rule is a right action written on the left.

*The claim is false.* Let $G = S_3$ act on $X = \lbrace 1, 2, 3 \rbrace$, let $Y = \lbrace 0, 1 \rbrace$, and let $f$ take the value $1$ at $1$ and $0$ elsewhere. Take $g = (1\,2)$ and $h = (1\,3)$, so that $hg = (1\,2\,3)$ and $gh = (1\,3\,2)$. At $x = 3$: $(g \cdot (h \cdot f))(3) = f((hg)(3)) = f(1) = 1$, while $((gh) \cdot f)(3) = f((gh)(3)) = f(2) = 0$.

The repair is $(g \cdot f)(x) = f(g^{-1} \cdot x)$, which is an action (Exercise 12).

**Techniques.** None from the registry. Each step is tested against the law it cites.

**Where else.** The same reversal is the false statement [[grp.actions.false-right-multiplication-is-a-left-action]], and the same repair by an inverse turns the rule for polynomials with $\sigma^{-1}$ into the left action of [[grp.actions.eg-permuting-variables]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions.11 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 11.** Let $G$ be a finite simple group acting on a set $X$ with $n$ elements, and suppose that some element of $G$ moves some point. The lines below, put in the right order, prove that $|G|$ divides $n!$. Two lines do not belong. Give the order and name the two lines that do not belong.

- **A.** So, $G$ being simple, $K$ is $\lbrace e \rbrace$ or $G$.
- **B.** Let $K$ be the kernel of the action.
- **C.** The second case is impossible: by hypothesis some element of $G$ moves some point, so that element is not in $K$.
- **D.** Every element of a simple group has prime order, so $K$ has prime order.
- **E.** Hence $K = \lbrace e \rbrace$, and the action is faithful.
- **F.** $K$ is a normal subgroup of $G$, being the kernel of the permutation representation $G \to \mathrm{Sym}(X)$.
- **G.** A faithful action embeds $G$ in a symmetric group of order $n!$, so $|G|$ divides $n!$ by Lagrange's theorem.
- **H.** $K$ is the stabiliser of a point, so $[G:K]$ is at most $n$.

<details>
<summary>Solution</summary>

**Answer.** B, F, A, C, E, G. Lines D and H do not belong.

B introduces $K$. F says $K$ is normal, which A needs before it can use simplicity; A begins "So". C refers to "the second case" of A. E concludes from A and C. G uses the faithfulness reached in E, and is part 3 of [[grp.actions.quotient-acts-faithfully]].

Line D is false: the identity of any group has order $1$, which is not prime, and in the simple group $A_6$ the element $(1\,2\,3\,4)(5\,6)$ has order $4$. Its conclusion is not needed either. Line H is false in general: the kernel is the intersection of the stabilisers, not one of them ([[grp.actions.false-kernel-is-some-stabiliser]]); and its conclusion is not needed.

**Techniques.** [[tech.show-normal-as-a-kernel]], [[tech.list-the-possible-kernels]].

**Where else.** The same argument gives the n! theorem for a subgroup of index $n$ ([[grp.actions.n-factorial]]), and it is how a simple group of order $60$ is shown to have no subgroup of index less than $5$ ([[grp.sylow.simple-of-order-60]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions.12 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 12.** Let $G$ act on $X$, let $Y$ be a set, and define $(g \cdot f)(x) = f(g^{-1} \cdot x)$ for functions $f \colon X \to Y$. Supply the missing expression, and the reason for the equality after it, in this proof of the second law.

> For $g, h \in G$, a function $f$ and $x \in X$:
> $(g \cdot (h \cdot f))(x) = (h \cdot f)(g^{-1} \cdot x) = \ \underline{\qquad}\ = f((gh)^{-1} \cdot x) = ((gh) \cdot f)(x)$.

<details>
<summary>Solution</summary>

**Answer.** The missing expression is $f(h^{-1} \cdot (g^{-1} \cdot x))$.

It is the definition of $h \cdot f$, applied at the point $g^{-1} \cdot x$. The equality after it holds because $h^{-1} \cdot (g^{-1} \cdot x) = (h^{-1} g^{-1}) \cdot x$ by the second law of the action on $X$, and $h^{-1} g^{-1} = (gh)^{-1}$ in any group. The inverse reverses the order of the factors a second time, and that undoes the reversal found in Exercise 10. The first law is $(e \cdot f)(x) = f(e^{-1} \cdot x) = f(x)$.

**Techniques.** None from the registry. The step is the definition, then the second law, then the rule for the inverse of a product.

**Where else.** The same inverse appears in the action of $G$ on itself by $g \cdot x = x g^{-1}$ (Exercise 3(b)). It is also behind [[grp.actions.eg-permuting-variables]]: read a polynomial $f$ as a function of the point $a = (a_1, \dots, a_n)$, and let $\sigma$ act on points by moving the entry in place $i$ to place $\sigma(i)$; then $f(\sigma^{-1} \cdot a) = f(a_{\sigma(1)}, \dots, a_{\sigma(n)})$, which is the rule that replaces each $x_i$ by $x_{\sigma(i)}$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $G$ act on a finite set $X$ with $n \ge 2$ elements and kernel $K$.

(a) Show that $g \cdot A = \lbrace g \cdot a : a \in A \rbrace$ defines an action of $G$ on the set of subsets of $X$ with $k$ elements, for each $k$ with $0 \le k \le n$.
(b) Show that for $1 \le k \le n - 1$ the kernel of the action in (a) is $K$.
(c) What is the kernel when $k = 0$ or $k = n$?

<details>
<summary>Solution</summary>

(a) Since $x \mapsto g \cdot x$ is a bijection of $X$ ([[grp.actions.two-forms-agree]]), it carries a subset with $k$ elements to a subset with $k$ elements. The laws: $e \cdot A = \lbrace e \cdot a : a \in A \rbrace = A$, and $(gh) \cdot A = \lbrace g \cdot (h \cdot a) : a \in A \rbrace = g \cdot (h \cdot A)$ by the second law on $X$.

(b) Let $K_k$ be the kernel of the action on $k$-element subsets. If $g \in K$ then $g \cdot a = a$ for each $a$, so $g \cdot A = A$ for every $A$; hence $K \subseteq K_k$.

For the converse, fix $x \in X$ and let $\mathcal{A}$ be the family of $k$-element subsets containing $x$. *The intersection of the family $\mathcal{A}$ is $\lbrace x \rbrace$.* Every member contains $x$. Let $y \ne x$. The set $X$ minus the points $x$ and $y$ has $n - 2$ elements, and $k - 1 \le n - 2$ because $k \le n - 1$, so it contains a subset $B$ with $k - 1$ elements; then $B$ together with $x$ is a member of $\mathcal{A}$ that does not contain $y$. (This also shows that $\mathcal{A}$ is not empty, since $k \ge 1$.)

Now let $g \in K_k$. For each $A \in \mathcal{A}$, $g \cdot x \in g \cdot A = A$. So $g \cdot x$ lies in the intersection of the family $\mathcal{A}$, which is $\lbrace x \rbrace$; that is, $g \cdot x = x$. As $x$ was arbitrary, $g \in K$. So $K_k = K$.

(c) For $k = 0$ the only subset is the empty set, and for $k = n$ the only subset is $X$; each is fixed by every element. So the kernel is $G$ in both cases.

**Techniques.** None from the registry. The solution recovers each point as the intersection of the subsets of a given size that contain it, so that fixing those subsets forces fixing the point.

**Where else.** The action on subsets of a fixed size is used to prove the first Sylow theorem ([[grp.sylow.existence]]). By (b), a faithful action on points gives a faithful action on $k$-element subsets for $1 \le k \le n - 1$; for $S_4$ acting on the six $2$-element subsets this embeds $S_4$ in $S_6$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions.14 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 14.** For $n \ge 2$ let $\mu(n)$ be the smallest number of points on which the cyclic group $C_n$ acts faithfully.

(a) Find $\mu(n)$ for $2 \le n \le 12$.
(b) Guess a formula for $\mu(n)$ in terms of the factorisation of $n$ into primes, and prove it.
(c) For which $n$ is $\mu(n) = n$?

<details>
<summary>Solution</summary>

A faithful action of $C_n$ on $k$ points is the same as a permutation of $k$ points of order exactly $n$ (Exercise 1). The order of a permutation is the least common multiple of its cycle lengths ([[grp.permutations.order-from-cycle-type]]), so $\mu(n)$ is the least sum of positive integers whose least common multiple is $n$.

(a) Searching the ways to write small numbers as sums gives this table.

| $n$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $\mu(n)$ | 2 | 3 | 4 | 5 | 5 | 7 | 8 | 9 | 7 | 11 | 7 |

For example $\mu(6) = 2 + 3$, $\mu(10) = 2 + 5$ and $\mu(12) = 4 + 3$, while $\mu(8) = 8$ because a cycle length divisible by $8$ is needed.

(b) *Conjecture.* If $n = q_1 q_2 \cdots q_t$ with $q_1, \dots, q_t$ powers of distinct primes, then $\mu(n) = q_1 + q_2 + \dots + q_t$.

*Proof.* Disjoint cycles of lengths $q_1, \dots, q_t$ form a permutation of $q_1 + \dots + q_t$ points of order $\mathrm{lcm}(q_1, \dots, q_t) = n$, since the $q_i$ are pairwise coprime. So $\mu(n) \le q_1 + \dots + q_t$.

For the reverse inequality, let a permutation of $k$ points have order $n$ and cycle lengths $\ell_1, \dots, \ell_r$, so $\ell_1 + \dots + \ell_r = k$ and $\mathrm{lcm}(\ell_1, \dots, \ell_r) = n$. Let $q_i = p^a$. The power of $p$ in a least common multiple is the largest power of $p$ in any of the numbers, so $p^a$ divides some $\ell_j$. Assign each $q_i$ to one such cycle $j$. For a cycle $j$, let $Q_j$ be the set of prime powers assigned to it. They are pairwise coprime and each divides $\ell_j$, so their product divides $\ell_j$, and $\ell_j \ge \prod_{q \in Q_j} q$. For whole numbers $a, b \ge 2$, $ab - a - b = (a - 1)(b - 1) - 1 \ge 0$, so $ab \ge a + b$; by induction on the number of factors, a product of numbers each at least $2$ is at least their sum. So $\ell_j \ge \sum_{q \in Q_j} q$, which also holds when $Q_j$ is empty. Adding over the cycles,

$$k = \sum_j \ell_j \ge \sum_j \sum_{q \in Q_j} q = q_1 + \dots + q_t . \qquad \blacksquare$$

(c) $\mu(n) = n$ exactly when $n$ is a power of a prime. If $n$ is a prime power, the formula gives $n$. If $n$ has at least two distinct prime factors, write $n = q_1 m$ with $m = q_2 \cdots q_t$. Both $q_1$ and $m$ are at least $2$, and they are coprime, so they are not both $2$; hence $(q_1 - 1)(m - 1) \ge 2$ and $q_1 m - q_1 - m = (q_1 - 1)(m - 1) - 1 \ge 1$. Also $m \ge q_2 + \dots + q_t$, as in (b). So $\mu(n) = q_1 + q_2 + \dots + q_t \le q_1 + m < q_1 m = n$.

*What else a reader might find.* The function $\mu$ is far from increasing: $\mu(11) = 11$ but $\mu(12) = 7$. A cyclic group of order $n$ always acts faithfully on $n$ points, by left multiplication on itself, and (c) says that this is the most economical faithful action only for prime powers. For non-cyclic groups the question is harder, as $Q_8$ in Exercise 8 shows.

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** The least common multiple of cycle lengths is also the tool for the largest order of an element of $S_n$, and the order of a product of two commuting elements whose cyclic subgroups meet only in $e$, such as two disjoint cycles or two elements of coprime orders, is the least common multiple of their orders ([[tech.compute-order-as-lcm]]); without that condition it can be smaller, as for $g$ and $g^{-1}$. Tabulating small cases before a conjecture is also the method of [[x.grp.actions.orbit-stabiliser.16]], on groups with few conjugacy classes.

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions.15 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 15.** Let $G$ act on $X$ and let $g, h \in G$. True or false? Give a proof or a witness for each.

(a) $\mathrm{Fix}(g^{-1}) = \mathrm{Fix}(g)$.
(b) $\mathrm{Fix}(g^2) = \mathrm{Fix}(g)$.
(c) $\mathrm{Fix}(h g h^{-1}) = \mathrm{Fix}(g)$.
(d) If $X$ is finite, $\mathrm{Fix}(h g h^{-1})$ and $\mathrm{Fix}(g)$ have the same number of elements.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) True.

(a) If $g \cdot x = x$, act by $g^{-1}$ on both sides: $x = g^{-1} \cdot (g \cdot x) = g^{-1} \cdot x$. So $\mathrm{Fix}(g) \subseteq \mathrm{Fix}(g^{-1})$, and the same argument with $g^{-1}$ in place of $g$ gives the reverse inclusion.

(b) Let $C_2 = \lbrace e, t \rbrace$ act on two points, $t$ swapping them. Then $\mathrm{Fix}(t^2) = \mathrm{Fix}(e)$ is both points and $\mathrm{Fix}(t)$ is empty. Only $\mathrm{Fix}(g) \subseteq \mathrm{Fix}(g^2)$ holds in general.

(c) *What is true.* For $y \in X$,

$$y \in \mathrm{Fix}(hgh^{-1}) \iff (hgh^{-1}) \cdot y = y \iff g \cdot (h^{-1} \cdot y) = h^{-1} \cdot y \iff h^{-1} \cdot y \in \mathrm{Fix}(g) \iff y \in h \cdot \mathrm{Fix}(g),$$

where the second equivalence acts by $h^{-1}$ in one direction and by $h$ in the other, and $h \cdot \mathrm{Fix}(g)$ is the set of the points $h \cdot x$ with $x \in \mathrm{Fix}(g)$. So $\mathrm{Fix}(hgh^{-1}) = h \cdot \mathrm{Fix}(g)$, which need not be $\mathrm{Fix}(g)$. *Witness.* $S_3$ acting on $\lbrace 1, 2, 3 \rbrace$, $g = (1\,2)$, $h = (1\,3)$. Then $h g h^{-1} = (2\,3)$, whose fixed set is $\lbrace 1 \rbrace$, while $\mathrm{Fix}(g) = \lbrace 3 \rbrace$; and indeed $h$ sends $3$ to $1$.

(d) The map $x \mapsto h \cdot x$ is a bijection of $X$, so it carries $\mathrm{Fix}(g)$ bijectively onto $h \cdot \mathrm{Fix}(g) = \mathrm{Fix}(hgh^{-1})$, by (c).

**Techniques.** [[tech.transport-structure-along-an-isomorphism]].

**Where else.** Part (d) is why the count of orbits by averaging fixed points can be done one conjugacy class at a time ([[grp.actions.orbit-counting]]). The computation in (c) is the one that gives $G_{h \cdot x} = h G_x h^{-1}$ ([[grp.actions.stabilisers-conjugate]]), read with the roles of points and elements exchanged.

</details>

## Techniques in this lesson

**[[tech.show-normal-as-a-kernel]]: prove a subgroup normal by exhibiting a homomorphism of which it is the kernel.** Used here in Proof A that the kernel of an action is normal, and in line F of Exercise 11. Where else: the alternating group as the kernel of the sign ([[grp.permutations.alternating-group]]); the core of a subgroup as the kernel of the action on its cosets ([[grp.cosets.core]], [[grp.actions.coset-action]]).

**[[tech.measure-the-failure-with-a-subgroup]]: define the object that records how badly a property fails.** The kernel records how far an action is from faithful, and the theorem [[grp.actions.quotient-acts-faithfully]], with Proof B, shows that the kernel is all of the failure: dividing by it leaves a faithful action. Where else: the centre for commutativity ([[grp.cosets.centre]]), whose role in Exercise 3(c) is exactly this; the core for normality ([[grp.cosets.core]]).

**[[tech.check-well-definedness]]: when an operation is defined through a representative, show that two representatives give the same result.** Used in Proof B of [[grp.actions.quotient-acts-faithfully]], where a coset acts through any of its elements, and in Exercise 1(b), where $c^m$ has many exponents. Where else: [[grp.cosets.quotient-group]]; [[grp.actions.coset-action]]; [[grp.homs.first-isomorphism]].

**[[tech.act-on-lines]]: let a linear group act on the lines through the origin; the kernel is the scalar matrices.** Used in [[grp.actions.eg-general-linear-on-vectors]]. Where else: [[grp.linear.projective-groups]]; [[grp.linear.exceptional-isomorphisms]].

**[[tech.pin-down-a-map-by-generator-images]]: a homomorphism is fixed by the images of generators, whose orders are constrained.** Used in Exercises 1 and 2, where an action of a cyclic group is one permutation of suitable order. Where else: [[grp.homs.aut-of-cyclic]]; [[grp.free.von-dyck]].

**[[tech.list-the-possible-kernels]]: the kernel is a normal subgroup, so a homomorphism out of a simple group is injective or trivial.** Used in Exercise 5(b), for a group of prime order, and in Exercise 11, for any simple group. Where else: [[grp.homs.simple-group]]; [[grp.sylow.simple-of-order-60]].

**[[tech.compare-the-order-with-n-factorial]]: a non-trivial action on $n$ points of a group whose order does not divide $n!$ has a kernel other than $\lbrace e \rbrace$.** Used in Exercise 5(b), and in Exercise 8, where it rules out a faithful action of $V_4$ or $D_4$ on fewer than $4$ points. Where else: [[grp.actions.n-factorial]]; [[grp.actions.smallest-prime-index]]; [[grp.sylow.no-simple-below-60]].

**[[tech.average-over-the-group]]: sum over all elements of a finite group to make something invariant; shifting the index shows the invariance.** Used in Exercise 6, to build a polynomial fixed by the symmetries of a square. Where else: [[grp.extensions.maschke]].

**[[tech.act-on-itself-by-translation]]: let the group act on its own elements by left multiplication.** Used in Exercise 8, to give $Q_8$ a faithful action on $8$ points, and met in Exercise 3(a), where the action is given. Where else: [[grp.permutations.cayley]]; [[grp.cosets.lagrange]].

**[[tech.identify-a-quotient-by-a-surjection]]: to identify $G/N$, build a surjective homomorphism out of $G$ with kernel $N$.** Used in Exercise 9 for $S_4 / V \cong S_3$. Where else: [[grp.homs.first-isomorphism]]; [[grp.zoo.s4]].

**[[tech.identify-by-a-faithful-action-and-order]]: embed the group in $S_n$ by a faithful action and compare orders.** Used in Exercise 9 (a group of order $6$ acting faithfully on $3$ points is all of their permutations) and in [[grp.actions.eg-dihedral-on-vertices]] for $D_3 = S_3$. Where else: [[grp.zoo.s4]]; [[grp.sylow.simple-of-order-60]].

**[[tech.tabulate-and-guess]]: compute a run of small cases, look for a pattern, state it.** Used in Exercise 14. Where else: [[grp.actions.class-equation]]; [[grp.classification.order-up-to-15]].

**[[tech.transport-structure-along-an-isomorphism]]: carry a fact across conjugation instead of proving it again.** Used in Exercise 15(c) and (d): the fixed points of a conjugate are the translates of the fixed points. Where else: [[grp.actions.stabilisers-conjugate]]; [[grp.permutations.conjugacy-is-cycle-type]].

Exercises 3, 4, 7, 10, 12 and 13 use none of these techniques. Each says so in its solution, with what it does in their place.

## Connections

- **What the lesson uses.** The definition of a group, of a homomorphism and its kernel ([[grp.homs.homomorphism]], [[grp.homs.kernel-normal]]), of a quotient group ([[grp.cosets.quotient-group]]), the first isomorphism theorem ([[grp.homs.first-isomorphism]]) for Proof A of the main theorem, and Lagrange's theorem ([[grp.cosets.lagrange]]) for the divisibility by $n!$. Proof B of normality and Proof B of the main theorem replace the theory of homomorphisms by direct computation with the two laws. The exercises also use the order of an element ([[grp.foundations.order-of-element]]), the order of a permutation read from its cycle type ([[grp.permutations.order-from-cycle-type]]), the centre ([[grp.cosets.centre]]), and the groups $V_4$ and $Q_8$ ([[grp.zoo.v4]], [[grp.zoo.q8]]).
- **What uses it.** Everything in the cluster is stated for an action. The kernel and the faithful quotient are used in the n! theorem ([[grp.actions.n-factorial]]), which is the main theorem for the action on the cosets of a subgroup, whose kernel is the core ([[grp.cosets.core]], [[grp.actions.coset-action]]). The sets $\mathrm{Fix}(g)$ are counted in [[grp.actions.orbit-counting]] and, for $p$-groups, in [[grp.actions.fixed-point-congruence]].
- **What it specialises to.** Cayley's theorem ([[grp.permutations.cayley]]) is the faithful case of the main theorem for left translation (Exercise 3(a)). The embedding of $G/Z(G)$ in a symmetric group comes from conjugation (Exercise 3(c)).
- **What it is the same idea as.** The permutation representation of an action of $G$ on a vector space by linear maps is a linear representation; the two forms of an action correspond to the two forms of a module. No connection of this kind is developed in the library yet.
- **What it is easily confused with.** Faithful (some point moved by each $g \ne e$) with free (every point moved by each $g \ne e$); the kernel (the intersection of all stabilisers, always normal) with one stabiliser (often not normal, [[grp.actions.stabilisers-conjugate]]); a left action with a right action, as in $g \cdot x = xg$; the fixed points of one element with the fixed points of the whole group. Each has a false statement or an exercise above.

## Check record

**Attack, round 1.** On 4 December 2026 one attacker, given only this file, re-derived every proof and every solution by hand and recomputed by its own script the counts of Exercises 2, 6, 9 and 14. The attacker ran on the same model as the writer, because the stronger model meant for attacks was unavailable, so this round is weaker evidence than an attack by a different model. It examined every unit, found no mathematical error in any statement, proof, witness or answer, and raised 11 objections: 2 gaps, 3 unclear, 6 nits. All 11 were accepted. (This split was first recorded as 2 unclear and 7 nits, which disagreed with the labels in the list below; round 3 found the mismatch and the split was corrected. The total of 11 was right.) None is open and no unit is disputed.

**The objections, and what was done about each.**

1. [[x.grp.actions.actions.06]], gap. The exercise lets the reader choose the polynomial, but the solution found the permutations fixing its own $f$ only, so a marker could not tell whether another valid polynomial gives another answer. Fixed: a paragraph now proves that every valid polynomial has the same stabiliser, by Lagrange's theorem (a subgroup of $S_4$ containing the group of order $8$ is that group or $S_4$). The script asserts that every subgroup of $S_4$ containing it is it or $S_4$.
2. [[x.grp.actions.actions.04]], unclear. "Where else" said the failure in (a) is possible because the maps form only a monoid; in the witness they form a one-element group, and the real point is that the identity acts as an idempotent map that need not be $\mathrm{id}_X$. The comparison with the monoid false statement was also off. Fixed: "Where else" now says that the second law forces $\rho_e \rho_e = \rho_e$, that only $\mathrm{id}_X$ has this property in $\mathrm{Sym}(X)$ but not among all maps, and that part (b) is the injective case; and it states how the case differs from [[grp.actions.false-monoid-acts-by-permutations]].
3. [[x.grp.actions.actions.14]], unclear. "Where else" could be read as saying that the order of any product of commuting elements is the least common multiple of their orders, which fails for $g$ and $g^{-1}$. Fixed: the sentence now gives the condition recorded for [[tech.compute-order-as-lcm]] (the cyclic subgroups meet only in $e$, as for disjoint cycles or coprime orders) and the example $g, g^{-1}$.
4. [[grp.actions.false-kernel-is-some-stabiliser]], gap. The minimality paragraph went from "the stabilisers are not nested" to "two different stabilisers of order $2$" without the case analysis, and it cited two later units, [[grp.actions.orbit-stabiliser]] and [[grp.actions.stabilisers-conjugate]], that are not assumed. Fixed: the paragraph now proves that the kernel is a stabiliser exactly when one stabiliser lies inside all the others, excludes $\lbrace e \rbrace$ and the case of a single subgroup of order $2$ explicitly, and shows by a direct computation in the abelian group that $g \cdot x$ has the same stabiliser as $x$, so that neither later unit is needed. The script now also checks that $C_4$ has one subgroup of order $2$ and, by exhaustion, every action of $C_4$ on at most $5$ points.
5. [[grp.actions.false-kernel-is-some-stabiliser]], unclear. "This group needs four points" could be read as saying that every witness needs four points. Fixed: a parenthesis gives $S_3$ on three points as a witness with fewer points; the script asserts its stabilisers and kernel.
6. [[x.grp.actions.actions.11]], nit. The statement did not name the set that lines F and G call $X$. Fixed: "a set $X$ with $n$ elements".
7. [[x.grp.actions.actions.08]], nit. The solution compares $|G|$ with $3!$, the move of [[tech.compare-the-order-with-n-factorial]], but did not tag it. Fixed: the tag is added, and the section "Techniques in this lesson" lists Exercise 8 under that technique. While there, the step was completed: $4$ and $8$ do not divide $1!$ or $2!$ either, as these divide $3!$.
8. [[x.grp.actions.actions.01]], nit. The solution checks well-definedness in (b), and "Techniques in this lesson" says so, but the exercise did not tag [[tech.check-well-definedness]]. Fixed: the tag is added.
9. [[grp.actions.quotient-acts-faithfully.proof-let-the-quotient-act]], nit. The proof cites [[grp.actions.permutation-representation]] but its *Uses* line left it out. Fixed: added.
10. [[grp.actions.eg-dihedral-on-vertices]], nit. "$X^G$ is empty" used symbols the example never introduced. Fixed: "no vertex is fixed by all of $D_n$".
11. Front matter `assumes`, nit. Solutions used the order of an element, the order of a permutation from its cycle type, the centre and the group $Q_8$ without assuming them. Fixed: `assumes` is read as covering the exercises as well, and now lists [[grp.foundations.order-of-element]], [[grp.permutations.order-from-cycle-type]], [[grp.cosets.centre]], [[grp.zoo.q8]] and also [[grp.zoo.v4]], each with the exercise that uses it; the reason for [[grp.cosets.lagrange]] now names its new uses. The section "Connections" says the same.

**Changed after the attack.** The text of nine units changed: [[grp.actions.false-kernel-is-some-stabiliser]], [[grp.actions.eg-dihedral-on-vertices]], [[grp.actions.quotient-acts-faithfully.proof-let-the-quotient-act]] and Exercises 1, 4, 6, 8, 11 and 14; so did the front matter and the sections "Techniques in this lesson" and "Connections". Every unit is now marked `attacked`. Round 2 re-examined these nine units.

**Attack, round 2.** On 4 December 2026 a second fresh attacker, given only this file, re-examined the nine units changed in round 1, re-derived every proof and solution in them by hand, and recomputed by its own script the table of Exercise 14, the dihedral counts, the stabilisers and kernel of $S_3$ on three points, and the order of the element in Exercise 11. It found all 11 fixes of round 1 present and correct, and raised 3 objections: 1 gap, 2 nits. All 3 were accepted. None is open and no unit is disputed.

1. [[grp.actions.false-kernel-is-some-stabiliser]], gap. The minimality paragraph concluded from "not cyclic" that a group of order $4$ is the Klein four-group, which uses an unproved classification, and the next step used that this group is abelian. Fixed: the paragraph now proves what it needs directly: by Lagrange's theorem every element other than $e$ has order $2$, so every element is its own inverse and $gh = (gh)^{-1} = h^{-1} g^{-1} = hg$; the name Klein four-group is kept as a parenthesis citing [[grp.zoo.v4]], whose reason in `assumes` now mentions this use. The script asserts these facts for the witness.
2. [[grp.actions.false-kernel-is-some-stabiliser]], nit. "A group of order $1$, $2$ or $3$ has only two subgroups" is wrong for order $1$. Fixed: "has no subgroups other than itself and $\lbrace e \rbrace$".
3. [[x.grp.actions.actions.08]], nit. The definition allows the empty set, so $n = 0$ had to be excluded too, and the step for $C_6$ spoke of $S_4$ only. Fixed: the step for $V_4$ and $D_4$ now names $0!$, and the step for $C_6$ says that the orders of elements of $S_n$ for $n \le 4$ are among $1, 2, 3, 4$. The script now asserts both for every $n$ from $0$ to $4$.

**Changed after round 2.** The text of two units changed: [[grp.actions.false-kernel-is-some-stabiliser]] and [[x.grp.actions.actions.08]]; so did the reason for [[grp.zoo.v4]] in the front matter. Round 3 re-examined them.

**Attack, round 3.** On 5 December 2026 a third fresh attacker examined the two units changed in round 2, the reason for [[grp.zoo.v4]] in the front matter, and this Check record. It re-derived the witness, the minimality argument step by step and the solution of Exercise 8 by hand, and recomputed by its own search: the stabilisers and kernel of the witness and of $S_3$ on three points; that no action of $C_1$, $C_2$, $C_3$ or $C_4$ on at most $5$ points, and none of $V_4$ on at most $3$ points, is a witness, while $V_4$ has a witness on $4$ points; the smallest faithful degrees $5$, $4$, $4$ for $C_6$, $V_4$, $D_4$ (over $S_0$ to $S_5$); and that no subgroup of $S_1$ to $S_7$ is isomorphic to $Q_8$, while $S_8$ has one. It found the mathematics of all three changed items correct, and raised 4 objections: 2 errors, both in the bookkeeping of this Check record, and 2 nits. All 4 were accepted. None is open and no unit is disputed.

1. Check record, round 1, and the note in the front matter, error. Both gave the split of the 11 round-1 objections as 2 gaps, 2 unclear, 7 nits, but the list labels objections 2, 3 and 5 unclear and 6 to 11 nits: 2 gaps, 3 unclear, 6 nits. Recounted and confirmed. Fixed in both places, with a remark that the split was corrected; the total of 11, and so the total of 14 after round 2, was right.
2. Check record, the paragraph "Changed after the attack", error. It still said that the changed text had not been re-examined and that a second attack would follow, although round 2 had re-examined exactly those nine units. Fixed: the paragraph now says that round 2 re-examined them, and the paragraph "Changed after round 2" says the same of round 3.
3. [[grp.actions.false-kernel-is-some-stabiliser]], nit. The witness was called $V$, the name Exercise 9 gives to a different subgroup of $S_4$, the one made of $e$ and the three products of two disjoint transpositions; a reader following the link from line H of Exercise 11 meets two subgroups under one name. Fixed: the witness is now $W$, and the text says that it is a different subgroup from the $V$ of Exercise 9. No concrete claim changed.
4. Front matter `assumes`, nit. The minimality argument now uses orders of elements (by Lagrange's theorem each divides $4$; an element of order $4$ would make the group cyclic; an element of order $2$ is its own inverse), but the reason for [[grp.foundations.order-of-element]] named only Exercise 1(b), and the reason for [[grp.cosets.lagrange]] spoke only of orders of subgroups. Fixed: both reasons now name these uses.

**Changed after round 3.** The text of one unit changed: [[grp.actions.false-kernel-is-some-stabiliser]], where the witness is renamed $W$ and set apart from the $V$ of Exercise 9. So did the reasons for [[grp.foundations.order-of-element]] and [[grp.cosets.lagrange]] in the front matter, the note on the attack in the front matter, and this Check record. [[x.grp.actions.actions.08]] did not change in round 3. None of the text changed in round 3 has been re-examined by an attacker.

**Script.** `checks/actions.py` asserts the concrete claims of the units marked `script`:

- the pair: the eight symmetries of the square as permutations, which keep and which swap the diagonals, that the effect on the diagonals is a homomorphism; for the turnings of the plane, the identity $R_t R_u = R_{t+u}$ (symbolically) and that $R_t$ is the identity at multiples of $2\pi$ and not at a few other values;
- the dihedral example, for $3 \le n \le 9$: that $D_n$ gives $2n$ distinct permutations of the vertices, the fixed vertices of rotations and reflections in the odd and even cases, that no vertex is fixed by the whole group, and that $D_3$ is all of $S_3$;
- the example of permuting variables: the worked instance, the second law for every pair of elements of $S_4$ on a test polynomial, and that the rule with $\sigma^{-1}$ fails it;
- the witnesses of the five false statements (for the monoid, that it is closed under composition, satisfies both laws and contains a map that is not a bijection), and for the kernel and the stabilisers, the witness $S_3$ on three points, that $C_4$ has one subgroup of order $2$, and the minimality claims by exhaustion: every action of $C_2$, $C_3$ and $C_4$ on at most $5$ points, and of $V_4$ on at most $3$ points, has its kernel among the stabilisers;
- the answers to Exercises 2, 4, 5 (the arithmetic of (b) and the element orders of $S_4$ in (c)), 6 (including that every subgroup of $S_4$ containing the symmetries of the square is that group or $S_4$), 7, 8 (including a search of $S_7$ showing that it has no subgroup isomorphic to $Q_8$), 9, 10, 14 (the formula for $\mu(n)$ against a search, for $2 \le n \le 40$) and 15 (exhaustively for the symmetric groups on at most four points).

It also checks instances only, which do not earn the mark `script`: Exercise 1 for $C_4$ acting on three points, and Exercise 13(b) for $S_4$ acting on its subsets of each size.

The units marked `attacked` alone (the statements, the proofs, the example of matrices, and Exercises 1, 3, 11, 12 and 13) contain general arguments and no concrete claim that a script could assert, apart from the instances just listed.
