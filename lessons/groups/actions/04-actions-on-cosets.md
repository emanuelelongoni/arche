---
id: lesson.grp.actions.actions-on-cosets
title: "The action on cosets, equivariant maps and the classification of transitive actions"
cluster: grp.actions
state: draft
assumes:
  - id: grp.actions.action
    reason: Every proof that a rule is an action checks the two axioms; Exercise 16 checks them for a twisted action.
  - id: grp.actions.permutation-representation
    reason: Part 2 of the theorem on the action on cosets reads the action as a homomorphism to the symmetric group of the set of cosets, and part 5 identifies the kernel of that homomorphism.
  - id: grp.actions.orbit-stabiliser
    reason: Part 4 of the proof on equivariant maps, Proof B of the factorisation through a transitive subgroup, part 2 of the proof on double cosets, the opening of the cube example and Exercise 12(c) use that an orbit has as many points as the index of a point stabiliser, for G or for a subgroup acting by restriction; Exercises 11 and 14 use that orbit sizes divide the order of the group. Proof A of the theorem that every transitive action is a coset action rebuilds the bijection of the coset proof of the orbit–stabiliser theorem from the lemma on transporters and does not cite the theorem.
  - id: grp.actions.transporter-is-coset
    reason: Proof A of the theorem that every transitive action is a coset action uses that the elements carrying x to g.x form the coset gG_x, to show that the map is well defined and injective.
  - id: grp.actions.stabilisers-conjugate
    reason: Proof B of the theorem that every transitive action is a coset action compares the stabiliser g G_x g^{-1} of g.x with that of the coset gG_x; part 2 of Proof A of the theorem on isomorphic coset spaces, the automorphisms paragraph of the cube example, Exercise 10(d) and Step 4 of Exercise 19 also use that the stabilisers along an orbit are conjugate.
  - id: grp.actions.kernel-is-intersection-of-stabilisers
    reason: Proof A of the theorem on the action on cosets finds the kernel as the intersection of the stabilisers of the cosets.
  - id: grp.actions.orbits-partition
    reason: Part 3 of the proof of the theorem on the orbits of a subgroup on a coset space adds up the sizes of the orbits of H, which partition G/K.
  - id: grp.actions.transitive-action
    reason: The classification is a statement about transitive actions, and the three equivalent forms of transitivity are used throughout.
  - id: grp.actions.decomposition-into-transitive-actions
    reason: The proof of the decomposition of an action into coset spaces starts from the decomposition of an action into its orbits.
  - id: grp.actions.action-on-subsets
    reason: Proof B of the theorem on the action on cosets obtains the action as the restriction of the action of G on its subsets by left translation.
  - id: grp.cosets.coset
    reason: Every well-definedness check uses that aH = bH exactly when b^{-1}a lies in H, and the coset space G/H is the set of left cosets, which partition G.
  - id: grp.cosets.lagrange
    reason: Proof B of the factorisation through a transitive subgroup and part 3 of the proof on double cosets count cosets with Lagrange's theorem; the cube example uses it to rule out maps from vertices to faces, and Exercises 4 and 11 use it to list the possible orders of subgroups.
  - id: grp.cosets.index-two-normal
    reason: Exercise 1 uses that the subgroups of index 2 of Q_8 are normal, and Exercise 4 that the subgroups of order 4 of D_4 are normal.
  - id: grp.cosets.core
    reason: Part 5 of the theorem on the action on cosets identifies the kernel with the core of H, which is the largest normal subgroup of G contained in H.
  - id: grp.cosets.normaliser
    reason: The theorem on automorphisms of a coset space identifies them with the quotient of the normaliser N_G(H) by H.
  - id: grp.cosets.normal-subgroup
    reason: The theorem on right cosets shows that left multiplication on right cosets is well defined exactly when H is normal; Exercise 1 uses that every subgroup of Q_8 is normal.
  - id: grp.cosets.index-multiplicative
    reason: Part 4 of the proposition on equivariant maps writes the index of a stabiliser as a product of two indices.
  - id: grp.cosets.product-formula
    reason: Proof B of the factorisation through a transitive subgroup counts HG_x with the product formula; Exercise 14 uses it again.
  - id: grp.cosets.double-coset
    reason: The theorem on the orbits of a subgroup on a coset space identifies these orbits with double cosets.
  - id: grp.foundations.subgroups-of-cyclic
    reason: Step 1 of the solution of Exercise 19 uses that every subgroup of a cyclic group is cyclic.
  - id: grp.homs.first-isomorphism
    reason: The proof of the theorem on automorphisms of a coset space passes from a surjective homomorphism with kernel H to an isomorphism with N_G(H)/H.
  - id: grp.homs.kernel-normal
    reason: Proof C of the theorem on the action on cosets uses that the kernel of a homomorphism is normal.
  - id: grp.homs.inner-automorphisms
    reason: Exercise 16 twists an action by an inner automorphism.
  - id: grp.permutations.a4-no-subgroup-of-order-6
    reason: The false statement on transitive actions of every size uses that A_4 has no subgroup of order 6.
  - id: grp.zoo.s3
    reason: Case 1 of the opening pair and most witnesses compute in S_3.
  - id: grp.zoo.dn
    reason: Case 2 of the opening pair and Exercises 4, 9 and 10 compute in D_4 with the relation s r s^{-1} = r^{-1}; Exercise 4 derives the list of subgroups of D_4 from that relation.
  - id: grp.zoo.v4
    reason: Two false statements and Exercise 16 use the three subgroups of order 2 of the Klein four-group.
  - id: grp.zoo.q8
    reason: Exercises 1 and 9 use the six subgroups of the quaternion group.
  - id: grp.zoo.s4
    reason: Exercise 14 uses that S_4 has exactly three subgroups of order 8 and only one, A_4, of order 12; its solution finds the subgroups of order 4 itself.
techniques: [tech.act-on-cosets, tech.check-well-definedness, tech.turn-coset-equality-into-membership, tech.combine-all-conjugates, tech.show-normal-as-a-kernel, tech.interpret-the-fixed-points, tech.restrict-the-action-to-a-subgroup, tech.frattini-argument, tech.transport-structure-along-an-isomorphism, tech.fibres-are-cosets, tech.compare-sizes-to-force-equality, tech.separate-existence-completeness-distinctness, tech.search-the-small-groups-first, tech.tabulate-and-guess]
connections:
  - from: grp.actions.coset-action
    rel: uses
    to: grp.cosets.core
    reason: The kernel of the action of G on G/H is the intersection of the stabilisers aHa^{-1}, which is the core of H; the cosets cluster proves separately that the core is the largest normal subgroup of G inside H.
  - from: grp.actions.n-factorial
    rel: uses
    to: grp.actions.coset-action
    reason: The n! theorem applies the first isomorphism theorem to the homomorphism from G to the symmetric group of G/H, whose kernel is the core of H by part 5.
  - from: grp.actions.coset-action
    rel: generalises
    to: grp.permutations.cayley
    reason: For H the trivial subgroup, G/H is the set G and the core is trivial, so the action is a faithful action of G on itself, which is Cayley's theorem.
  - from: grp.actions.transitive-is-coset-action
    rel: uses
    to: grp.actions.orbit-stabiliser
    reason: The isomorphism from G/G_x to X is the bijection of the coset proof of the orbit–stabiliser theorem, and the new content is only that it respects the action.
  - from: grp.actions.coset-actions-isomorphic-iff-conjugate
    rel: uses
    to: grp.actions.stabilisers-conjugate
    reason: The stabilisers of the points of G/H are the conjugates of H, and an isomorphism of actions keeps stabilisers, so isomorphic coset spaces have conjugate subgroups.
  - from: grp.actions.orbits-on-cosets-are-double-cosets
    rel: equivalent-to
    to: grp.cosets.double-coset-size
    reason: By orbit–stabiliser the orbit of gK under H has as many points as there are cosets of H ∩ gKg^{-1} in H, and the union of the cosets in it is the double coset HgK, so the formula for the size of a double coset is this orbit count multiplied by |K|.
  - from: grp.actions.transitive-subgroup-factorisation
    rel: generalises
    to: grp.sylow.frattini-argument
    reason: In the Frattini argument a normal subgroup N acts transitively by conjugation on its Sylow p-subgroups, which G permutes; the factorisation gives G = N G_P with G_P = N_G(P).
  - from: grp.actions.automorphisms-of-a-coset-space
    rel: same-idea-as
    to: grp.actions.cosets-fixed-by-a-subgroup
    reason: An automorphism of G/H is determined by the coset bH to which it sends H, and that coset must be fixed by H; when H is finite (or of finite index) the cosets fixed by H are exactly the cosets of H inside N_G(H), so both results count [N_G(H):H]. For infinite H of infinite index a coset fixed by H can lie outside N_G(H), and the automorphism theorem gets b in N_G(H) from injectivity instead.
  - from: grp.actions.decomposition-into-orbits
    rel: uses
    to: grp.actions.decomposition-into-transitive-actions
    reason: The decomposition into orbits is proved first for any action; this lesson replaces each orbit by a coset space and adds that the types of the orbits determine the action.
checks:
  scripts: [checks/actions_on_cosets.py]
  attack: {date: 2026-12-05, objections: 21, open: 0, note: "two rounds: round 1 read the whole lesson (1 error, 2 gaps, 4 unclear, 9 nits); round 2, a fresh attacker, examined the 15 units changed in round 1, the front matter and the Check record (1 unclear, 4 nits); the round-1 error was in a remark after the proof on automorphisms of a coset space and in a front-matter connection, not in a statement, proof, answer or witness; all 21 accepted and fixed; units used from the later lesson 07 are argued directly instead of assumed; the round-2 changes to 5 units (grp.actions.pair-cosets-of-s3-and-d4, grp.actions.coset-action.proof-orbit-of-the-translation-action, grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points, x.grp.actions.actions-on-cosets.04, x.grp.actions.actions-on-cosets.08), to three reasons in the front matter and to the Check record are not re-examined"}
---

# The action on cosets, equivariant maps and the classification of transitive actions

Throughout, $G$ is a group with identity $e$ and $H$, $K$ are subgroups of $G$. The set of left cosets of $H$ is written $G/H$; it is only a set, and a group only when $H$ is normal. The set of right cosets is written $H \backslash G$. Recall that $aH = bH$ exactly when $b^{-1}a \in H$, and $Ha = Hb$ exactly when $ab^{-1} \in H$ ([[grp.cosets.coset]]). The *core* of $H$ is

$$\operatorname{core}_G(H) = \bigcap_{a \in G} aHa^{-1} ,$$

the largest normal subgroup of $G$ contained in $H$ ([[grp.cosets.core]]). For an action of $G$ on a set $X$ and a subgroup $L \le G$, write $X^L = \lbrace x \in X : \ell \cdot x = x \text{ for every } \ell \in L \rbrace$ for the set of points fixed by every element of $L$. In $D_4$, the group of symmetries of a square with corners $1, 2, 3, 4$ in order round the square, $r = (1\,2\,3\,4)$ is the quarter turn and $s = (2\,4)$ is the reflection in the diagonal through corners $1$ and $3$, so that $srs^{-1} = r^{-1}$ ([[grp.zoo.dn]]). Permutations compose right to left.

## Two cases first

<!-- unit: kind=pair id=grp.actions.pair-cosets-of-s3-and-d4 check=attacked,script -->
**Two groups acting on the cosets of a subgroup of order 2.**

*Case 1: $S_3$ and $H = \langle (1\,2) \rangle$.* The subgroup $H = \lbrace e, (1\,2) \rbrace$ is the set of permutations fixing $3$. Its three left cosets are

$$H = \lbrace e, (1\,2) \rbrace, \qquad (1\,3)H = \lbrace (1\,3), (1\,2\,3) \rbrace, \qquad (2\,3)H = \lbrace (2\,3), (1\,3\,2) \rbrace ,$$

since $(1\,3)(1\,2) = (1\,2\,3)$ and $(2\,3)(1\,2) = (1\,3\,2)$. Each coset is the set of permutations that send $3$ to one given point: both elements of $(1\,3)H$ send $3$ to $1$, both elements of $(2\,3)H$ send $3$ to $2$. Label each coset by that point: $H$ by $3$, $(1\,3)H$ by $1$, $(2\,3)H$ by $2$.

Now let $g \in S_3$ act on cosets by $g \cdot aH = gaH$. If $aH$ is labelled $i = a(3)$, then every element of $gaH$ sends $3$ to $g(a(3)) = g(i)$, so $gaH$ is labelled $g(i)$. For instance $(1\,2\,3)$ sends $H$ (label $3$) to $(1\,2\,3)H = (1\,3)H$ (label $1$), as $(1\,2\,3)$ sends $3$ to $1$. So each $g$ moves the labels exactly as $g$ moves $1, 2, 3$: the action on the three cosets is the action of $S_3$ on $\lbrace 1, 2, 3 \rbrace$ under other names. Only $e$ moves no coset.

*Case 2: $D_4$ and two subgroups of order 2.* The eight elements are $e, r, r^2, r^3$ and the reflections

$$s = (2\,4), \quad rs = (1\,2)(3\,4), \quad r^2 s = (1\,3), \quad r^3 s = (1\,4)(2\,3) .$$

First take $H = \langle s \rangle = \lbrace e, s \rbrace$, the symmetries fixing corner $1$. Its four left cosets are $r^i H = \lbrace r^i, r^i s \rbrace$ for $i = 0, 1, 2, 3$, and both elements of $r^i H$ send corner $1$ to corner $1 + i$. As in Case 1, label $r^i H$ by $1 + i$; then $g \cdot r^i H$ is labelled $g(1 + i)$, so the action on the four cosets is the action on the four corners. Only $e$ moves no coset.

Next take $Z = \langle r^2 \rangle = \lbrace e, r^2 \rbrace$, also of order $2$. Its four cosets are

$$Z, \qquad rZ = \lbrace r, r^3 \rbrace, \qquad sZ = \lbrace s, r^2 s \rbrace, \qquad rsZ = \lbrace rs, r^3 s \rbrace .$$

The element $r^2$ commutes with every element of $D_4$, so $r^2 \cdot aZ = ar^2 Z = aZ$: it moves no coset. The elements that move no coset are $e$ and $r^2$. An element $g$ fixes the coset $aZ$ exactly when $gaZ = aZ$, that is when $a^{-1}ga \in Z$. Since $r^2$ commutes with every element, conjugation by $a$ fixes both elements of $Z$, so $a^{-1}ga \in Z$ exactly when $g \in Z$: an element outside $Z$ fixes no coset. And the square of every element of $D_4$ lies in $Z$, so such an element, applied twice, returns every coset to its place. So each element other than $e$ and $r^2$ swaps the cosets in two pairs; for instance $r$ sends $Z \to rZ \to r^2 Z = Z$ and $sZ \to rsZ \to r^2 s Z = sZ$.

**Prompt.** In each case, which elements fix the coset $aH$? Which elements move no coset at all? Why do $\langle s \rangle$ and $\langle r^2 \rangle$, two subgroups of the same order in the same group, behave differently? And in Cases 1 and 2 with $\langle s \rangle$, what did the labelling by points do?

<details>
<summary>What the two cases share</summary>

In both cases where the labelling worked, $H$ was the stabiliser of a point ($3$, or corner $1$), and the coset $aH$ was the set of elements carrying that point to $a$ of it. So the cosets are names for the points of the orbit, and acting on cosets is acting on points. That is the content of [[grp.actions.transitive-is-coset-action]]: every transitive action looks like this.

An element $g$ fixes $aH$ exactly when $gaH = aH$, that is $a^{-1}ga \in H$, that is $g \in aHa^{-1}$. So the stabiliser of $aH$ is the conjugate $aHa^{-1}$, and the elements moving no coset are those in every conjugate of $H$: the core of $H$. In $S_3$ the three conjugates of $\langle (1\,2) \rangle$ meet in $\lbrace e \rbrace$. In $D_4$ the conjugates of $\langle s \rangle$ are $\langle s \rangle$ and $r \langle s \rangle r^{-1} = \langle r^2 s \rangle$, which meet in $\lbrace e \rbrace$. But $\langle r^2 \rangle$ is normal, its only conjugate is itself, and its core is itself.

So the order of $H$ does not decide the action; its conjugacy class does. Two subgroups of order $2$ in $D_4$ give two actions on four points that cannot be matched up by any relabelling, since in one of them a non-identity element fixes every point. [[grp.actions.coset-actions-isomorphic-iff-conjugate]] says exactly when two coset actions match.

</details>

## Statements

<!-- unit: kind=theorem id=grp.actions.coset-action check=attacked -->
**Theorem (the action on left cosets).** Let $H \le G$ and let $G/H$ be the set of left cosets of $H$.

1. *Each element permutes the cosets.* For $a \in G$, the rule $\mu_a(xH) = axH$ is a well-defined map from $G/H$ to itself: if $xH = yH$ then $axH = ayH$. It is a permutation of $G/H$, with inverse $\mu_{a^{-1}}$.
2. *It is an action.* The map $\mu \colon G \to \mathrm{Sym}(G/H)$, $a \mapsto \mu_a$, is a homomorphism: $\mu_{ab} = \mu_a \circ \mu_b$. Equivalently, $a \cdot xH = axH$ is an action of $G$ on $G/H$, whose permutation representation is $\mu$ ([[grp.actions.permutation-representation]]).
3. *It is transitive.* Every coset is $aH = a \cdot H$, so the orbit of the coset $H$ is all of $G/H$.
4. *Stabilisers.* The stabiliser of the coset $aH$ is $aHa^{-1}$. In particular the stabiliser of the coset $H$ is $H$.
5. *Kernel.* The kernel of the action, $\ker \mu$, is $\operatorname{core}_G(H) = \bigcap_{a \in G} aHa^{-1}$, the largest normal subgroup of $G$ contained in $H$. So the action is faithful exactly when $H$ contains no normal subgroup of $G$ other than $\lbrace e \rbrace$; and when $H$ is normal the kernel is $H$ itself.

If $[G:H] = n$ is finite, $G/H$ has $n$ points and $\mu$ is a homomorphism from $G$ to a group isomorphic to $S_n$; what follows from that is the subject of [[grp.actions.n-factorial]].

<!-- unit: kind=theorem id=grp.actions.right-cosets-need-the-inverse check=attacked -->
**Theorem (right cosets need the inverse).** Let $H \le G$ and let $H \backslash G$ be the set of right cosets.

1. The rule $g \cdot Ha = Hag^{-1}$ is a well-defined action of $G$ on $H \backslash G$. It is transitive, the stabiliser of $Ha$ is $a^{-1}Ha$, and the kernel is $\operatorname{core}_G(H)$.
2. The map $\iota \colon G/H \to H \backslash G$, $\iota(aH) = Ha^{-1}$, is a well-defined bijection, and $\iota(g \cdot aH) = g \cdot \iota(aH)$ for all $g, a$, the left side computed with the action on left cosets and the right side with the action of part 1.
3. The rule $Ha \mapsto Hga$ is well defined for every $g \in G$ (that is, $Ha = Hb$ implies $Hga = Hgb$) exactly when $H$ is normal in $G$. In that case $Ha = aH$ for every $a$, and the rule is the action on left cosets.

So "left multiplication on right cosets" is not an action unless $H$ is normal; the correct action on right cosets multiplies on the right by the inverse, and it is the action on left cosets in disguise.

<!-- unit: kind=definition id=grp.actions.equivariant-map check=attacked -->
**Definition (equivariant map, isomorphism of actions).** Let $G$ act on sets $X$ and $Y$.

- A map $f \colon X \to Y$ is *equivariant* (or a *$G$-map*) if $f(g \cdot x) = g \cdot f(x)$ for every $g \in G$ and $x \in X$. In words: moving a point and then applying $f$ gives the same as applying $f$ and then moving.
- An *isomorphism of actions* is an equivariant bijection. The actions on $X$ and $Y$ are *isomorphic* (also called *equivalent*), written $X \cong Y$, if there is one. An isomorphism from $X$ to itself is an *automorphism* of the action; the automorphisms form the set $\mathrm{Aut}_G(X)$.
- For the permutation representations $\rho_X \colon G \to \mathrm{Sym}(X)$ and $\rho_Y \colon G \to \mathrm{Sym}(Y)$, the condition on $f$ reads $f \circ \rho_X(g) = \rho_Y(g) \circ f$ for every $g$. So a bijection $f$ is an isomorphism exactly when $\rho_Y(g) = f \circ \rho_X(g) \circ f^{-1}$ for every $g$: the two actions are the same up to renaming the points by $f$. When $X = Y = \lbrace 1, \dots, n \rbrace$, two homomorphisms $G \to S_n$ give isomorphic actions exactly when one is the other followed by conjugation by a single permutation $\sigma \in S_n$.
- If $G$ acts on sets $X_i$ ($i \in I$), the *disjoint union* $\bigsqcup_i X_i$ is the set of pairs $(i, x)$ with $x \in X_i$, with $g \cdot (i, x) = (i, g \cdot x)$. For a whole number $m$, $m \cdot X$ is the disjoint union of $m$ copies of $X$.

A coset space $G/H$ always means the action of [[grp.actions.coset-action]] on it.

<!-- unit: kind=theorem id=grp.actions.stabilisers-under-equivariant-maps check=attacked -->
**Proposition (what equivariant maps do).** Let $G$ act on $X$, $Y$ and $W$, and let $f \colon X \to Y$ be equivariant.

1. If $f' \colon Y \to W$ is equivariant, so is $f' \circ f$. If $f$ is a bijection, $f^{-1}$ is equivariant. So "isomorphic" is an equivalence relation on actions of $G$, and $\mathrm{Aut}_G(X)$ is a subgroup of $\mathrm{Sym}(X)$.
2. For every $x \in X$, $G_x \le G_{f(x)}$, with equality if $f$ is injective.
3. For every $x \in X$, $f(G \cdot x) = G \cdot f(x)$: $f$ maps each orbit onto an orbit. For every $L \le G$, $f$ maps $X^L$ into $Y^L$.
4. If the orbit $G \cdot x$ is finite, then $G \cdot f(x)$ is finite and its size divides $|G \cdot x|$.
5. An isomorphism $f$ preserves everything defined from the action: $G_{f(x)} = G_x$; orbits go to orbits of the same size; the kernels are equal; and $|X^L| = |Y^L|$ for every $L \le G$, in particular $X$ and $Y$ have the same number of points fixed by each $g \in G$.

<!-- unit: kind=theorem id=grp.actions.transitive-is-coset-action check=attacked -->
**Theorem (every transitive action is an action on cosets).** Let $G$ act on $X$ and let $x \in X$. The rule

$$\varphi \colon G/G_x \to X, \qquad \varphi(gG_x) = g \cdot x ,$$

is well defined and equivariant, it is injective, and its image is the orbit $G \cdot x$. So $\varphi$ is an isomorphism of actions from $G/G_x$ onto the orbit of $x$. In particular, if $G$ is transitive on $X$, then $X \cong G/G_x$: every transitive action is isomorphic to the action on the left cosets of a point stabiliser, and conversely every coset space $G/H$ is transitive and $H$ is the stabiliser of its point $H$.

<!-- unit: kind=theorem id=grp.actions.coset-actions-isomorphic-iff-conjugate check=attacked -->
**Theorem (coset spaces are isomorphic exactly when the subgroups are conjugate).** Let $H, K \le G$.

1. $G/H \cong G/K$ if and only if $K = a^{-1}Ha$ for some $a \in G$. When $K = a^{-1}Ha$, the map $gH \mapsto gaK$ is an isomorphism.
2. Two transitive actions of $G$ are isomorphic if and only if a point stabiliser of the one is conjugate to a point stabiliser of the other (and then every point stabiliser of the one is conjugate to every point stabiliser of the other).
3. So $H \mapsto G/H$ induces a bijection from the set of conjugacy classes of subgroups of $G$ to the set of isomorphism classes of transitive actions of $G$. For every $G$, finite or not, the transitive actions on $n$ points, up to isomorphism, correspond to the conjugacy classes of subgroups of index $n$.

<!-- unit: kind=theorem id=grp.actions.maps-between-coset-spaces check=attacked -->
**Theorem (maps out of a coset space).** Let $H \le G$ and let $G$ act on a set $X$.

1. For every $x \in X^H$ the rule $f_x(gH) = g \cdot x$ is a well-defined equivariant map $G/H \to X$.
2. Every equivariant map $f \colon G/H \to X$ is $f_x$ for $x = f(H)$, and $f(H)$ always lies in $X^H$. So $f \mapsto f(H)$ is a bijection from the set of equivariant maps $G/H \to X$ to $X^H$.
3. For $X = G/K$: the coset $aK$ is fixed by $H$ exactly when $a^{-1}Ha \le K$. So the equivariant maps $G/H \to G/K$ are the maps $gH \mapsto gaK$ with $a^{-1}Ha \le K$, one for each coset $aK$ with this property; and there is at least one exactly when $H$ is contained in a conjugate of $K$.

<!-- unit: kind=theorem id=grp.actions.automorphisms-of-a-coset-space check=attacked -->
**Theorem (the automorphisms of a coset space).** Let $H \le G$ and $N = N_G(H)$, the normaliser of $H$. For $n \in N$ the rule $\alpha_n(gH) = gn^{-1}H$ is a well-defined automorphism of the action on $G/H$, and $n \mapsto \alpha_n$ is a surjective homomorphism $N \to \mathrm{Aut}_G(G/H)$ with kernel $H$. So

$$\mathrm{Aut}_G(G/H) \cong N_G(H)/H ,$$

and if $[N_G(H) : H]$ is finite there are exactly $[N_G(H):H]$ automorphisms. The inverse in $n^{-1}$ is needed: $gH \mapsto gnH$ is also an automorphism, but $n \mapsto (gH \mapsto gnH)$ reverses products.

<!-- unit: kind=theorem id=grp.actions.decomposition-into-orbits check=attacked -->
**Theorem (every action is a disjoint union of coset spaces).** Let $G$ act on $X$ and let $R$ be a set of orbit representatives.

1. $X \cong \bigsqcup_{x \in R} G/G_x$, by the map sending $(x, gG_x)$ to $g \cdot x$.
2. Call two orbits of the same *type* if their point stabilisers are conjugate; by [[grp.actions.coset-actions-isomorphic-iff-conjugate]] this says that the two orbits are isomorphic actions. Two actions $X$ and $Y$ of $G$ are isomorphic if and only if there is a bijection from the set of orbits of $X$ to the set of orbits of $Y$ that matches each orbit with one of the same type.
3. In particular, if $X$ and $Y$ have finitely many orbits, $X \cong Y$ exactly when, for each conjugacy class of subgroups $[L]$, $X$ and $Y$ have the same number of orbits of type $G/L$.

<!-- unit: kind=theorem id=grp.actions.transitive-subgroup-factorisation check=attacked -->
**Theorem (when a subgroup is transitive).** Let $G$ act on $X$ and let $H \le G$, acting on $X$ by restriction.

1. $H$ is transitive on $X$ if and only if $G$ is transitive on $X$ and $G = HG_x$ for every $x \in X$, where $HG_x = \lbrace hs : h \in H, s \in G_x \rbrace$.
2. If $G$ is transitive and $G = HG_x$ for one point $x$, then $H$ is transitive, and so $G = HG_y$ for every $y \in X$.
3. Read on a coset space: $H$ is transitive on $G/K$ if and only if $G = HK$. If $G$ is finite, this holds exactly when $|H| / |H \cap K| = [G:K]$.

The condition is on the set $HG_x$, which need not be a subgroup; when $G = HG_x$ it is one, namely $G$.

<!-- unit: kind=theorem id=grp.actions.orbits-on-cosets-are-double-cosets check=attacked -->
**Theorem (the orbits of a subgroup on a coset space).** Let $H, K \le G$ and let $H$ act on $G/K$ by $h \cdot gK = hgK$.

1. The orbit of $gK$ is $\lbrace hgK : h \in H \rbrace$, and the union of the cosets in it is the double coset $HgK = \lbrace hgk : h \in H, k \in K \rbrace$. So $\mathcal{O} \mapsto \bigcup \mathcal{O}$ is a bijection from the orbits of $H$ on $G/K$ to the double cosets $HgK$, which partition $G$ ([[grp.cosets.double-coset]]).
2. The stabiliser of $gK$ in $H$ is $H \cap gKg^{-1}$, so the orbit of $gK$ has $[H : H \cap gKg^{-1}]$ points.
3. If $H$ and $K$ are finite, $|HgK| = |H|\,|K| / |H \cap gKg^{-1}|$. If $[G:K]$ is finite and $g_1, \dots, g_m$ represent the double cosets, $[G:K] = \sum_{i=1}^{m} [H : H \cap g_i K g_i^{-1}]$.

## Proofs

<!-- unit: kind=proof id=grp.actions.coset-action.proof-well-defined-then-axioms of=grp.actions.coset-action check=attacked -->
**Proof A of the theorem on the action on left cosets: check well-definedness, then the axioms, then read off.**

*Idea.* An equality of cosets is a membership in $H$, and left multiplication by $a$ does not change $y^{-1}x$; after that, the axioms are associativity, and the stabiliser of $aH$ is found by moving $a$ to the other side.

*Part 1.* Let $a \in G$ and suppose $xH = yH$. Then $y^{-1}x \in H$ ([[grp.cosets.coset]]). Now $(ay)^{-1}(ax) = y^{-1}a^{-1}ax = y^{-1}x$, which lies in $H$, so $axH = ayH$ by the same criterion. So $\mu_a(xH) = axH$ depends only on the coset $xH$ and not on the element $x$ chosen to name it, and it is again a left coset of $H$; $\mu_a$ is a map from $G/H$ to $G/H$. For every coset, $\mu_{a^{-1}}(\mu_a(xH)) = a^{-1}axH = xH$ and $\mu_a(\mu_{a^{-1}}(xH)) = aa^{-1}xH = xH$, so $\mu_{a^{-1}}$ is a two-sided inverse of $\mu_a$ and $\mu_a$ is a permutation of $G/H$.

*Part 2.* $\mu_e(xH) = exH = xH$, so $\mu_e$ is the identity. For $a, b \in G$, $\mu_a(\mu_b(xH)) = \mu_a(bxH) = a(bx)H = (ab)xH = \mu_{ab}(xH)$, by associativity. So $\mu_{ab} = \mu_a \circ \mu_b$ and $\mu$ is a homomorphism. These two equations are the two axioms of an action for the rule $a \cdot xH = axH$ ([[grp.actions.action]]), and the permutation by which $a$ acts is $\mu_a$, so $\mu$ is the permutation representation of this action.

*Part 3.* For every coset $aH$, $a \cdot H = aeH = aH$. So the orbit of the coset $H$ is all of $G/H$, which is not empty, and the action is transitive ([[grp.actions.transitive-action]]).

*Part 4.* For $g \in G$: $g \cdot aH = aH$ means $gaH = aH$, which by the criterion for equal cosets means $a^{-1}ga \in H$, that is $g \in aHa^{-1}$. So the stabiliser of $aH$ is $aHa^{-1}$; for $a = e$ it is $H$.

*Part 5.* The kernel of an action is the intersection of the stabilisers of all the points ([[grp.actions.kernel-is-intersection-of-stabilisers]]). By part 4 this is $\bigcap_{a \in G} aHa^{-1}$, which is $\operatorname{core}_G(H)$ by definition, and the core is the largest normal subgroup of $G$ inside $H$ ([[grp.cosets.core]]). The action is faithful when the kernel is $\lbrace e \rbrace$, that is when the largest normal subgroup of $G$ inside $H$ is $\lbrace e \rbrace$. If $H$ is normal, every conjugate $aHa^{-1}$ equals $H$ ([[grp.cosets.normal-subgroup]]), so the intersection is $H$. $\blacksquare$

*Uses.* [[grp.cosets.coset]], [[grp.actions.action]], [[grp.actions.transitive-action]], [[grp.actions.kernel-is-intersection-of-stabilisers]], [[grp.cosets.core]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct, part by part.

<!-- unit: kind=proof id=grp.actions.coset-action.proof-orbit-of-the-translation-action of=grp.actions.coset-action check=attacked -->
**Proof B of parts 1 to 4: the cosets are one orbit of the action on subsets.**

*Idea.* $G$ already acts on all of its subsets by left translation; the left cosets of $H$ form the orbit of $H$, and an action restricted to one orbit is a transitive action. Nothing is defined through a representative, so there is nothing to check for well-definedness.

Let $\mathcal{P}(G)$ be the set of subsets of $G$ and let $G$ act on it by $g \cdot S = gS = \lbrace gs : s \in S \rbrace$; this is an action ([[grp.actions.action-on-subsets]]). For a left coset $aH$, the set $g(aH) = \lbrace gah : h \in H \rbrace$ is the left coset $(ga)H$. So the orbit of the subset $H$ is $\lbrace gH : g \in G \rbrace = G/H$. An orbit is carried to itself by every element, and the action restricted to an orbit is a transitive action ([[grp.actions.decomposition-into-transitive-actions]], parts 1 and 2). So $a \cdot xH = axH$ is a transitive action of $G$ on $G/H$, which gives parts 2 and 3; each $\mu_a$ is then a permutation with inverse $\mu_{a^{-1}}$, because in any action $a$ and $a^{-1}$ act by mutually inverse permutations ([[grp.actions.action]]), which is part 1. Here "$axH$" is a product of an element and a set, computed without choosing $x$: if $xH = yH$ as sets then $a(xH) = a(yH)$ as sets, with no argument needed. For part 4, stay with sets. First, for $y \in G$, $yH = H$ exactly when $y \in H$: if $yH = H$ then $y = ye \in H$, and if $y \in H$ then $yH \subseteq H$ by closure and $H = y(y^{-1}H) \subseteq yH$. Now $g(aH) = aH$ as sets exactly when $a^{-1}gaH = H$, since multiplying a subset on the left by $a^{-1}$ or by $a$ undoes the other; by the first remark this says $a^{-1}ga \in H$, that is $g \in aHa^{-1}$. So the stabiliser of $aH$ is $aHa^{-1}$. (As an aside: an exercise of a later lesson, [[x.grp.actions.subgroups-and-subsets.02]], finds the stabiliser of the subset $aH$ under translation directly; this proof does not rely on it.) $\blacksquare$

*Uses.* [[grp.actions.action-on-subsets]], [[grp.actions.decomposition-into-transitive-actions]], [[grp.actions.action]], [[grp.actions.permutation-representation]] (an action is the same as a homomorphism to the symmetric group, which turns "this is an action" into part 2).
*Packaging.* Direct: restriction of a known action to an orbit.

<!-- unit: kind=proof id=grp.actions.coset-action.proof-kernel-is-largest-normal-subgroup-inside of=grp.actions.coset-action check=attacked -->
**Proof C of part 5: the kernel is the largest normal subgroup inside $H$.**

*Idea.* The kernel is normal because it is a kernel, and it lies in $H$ because $H$ is a stabiliser; any normal subgroup inside $H$ fixes every coset, because conjugating it keeps it inside $H$.

Let $\mathcal{K} = \ker \mu$. It is a normal subgroup of $G$, as the kernel of the homomorphism $\mu$ of part 2 ([[grp.homs.kernel-normal]]). Every element of $\mathcal{K}$ fixes the coset $H$, so $\mathcal{K}$ lies in the stabiliser of $H$, which is $H$ by part 4 with $a = e$. Now let $N$ be any normal subgroup of $G$ with $N \subseteq H$. For $n \in N$ and $a \in G$, $a^{-1}na \in N$ because $N$ is normal, so $a^{-1}na \in H$, and then $naH = a(a^{-1}na)H = aH$, since $yH = H$ for $y \in H$. So $n$ fixes every coset and $N \subseteq \mathcal{K}$. Hence $\mathcal{K}$ is a normal subgroup of $G$ inside $H$ that contains every normal subgroup of $G$ inside $H$: it is the largest one. The core has the same property ([[grp.cosets.core]]), and a largest element is unique, so $\mathcal{K} = \operatorname{core}_G(H)$. $\blacksquare$

*Uses.* [[grp.homs.kernel-normal]], [[grp.cosets.core]], parts 2 and 4 of [[grp.actions.coset-action]].
*Packaging.* Direct: two inclusions, the second for an arbitrary normal subgroup.

**Comparing the proofs.** Proof A checks by hand that the rule makes sense, which is the move every later definition through a representative repeats (the right cosets, the automorphisms $\alpha_n$, the maps $gH \mapsto gaK$). Proof B shows that the check was never needed: the coset action is a piece of an action that exists before any subgroup is chosen, and it explains why the result is transitive. Proof B does not reach the kernel. For the kernel, Proof A computes the intersection of the stabilisers and gets the formula $\bigcap aHa^{-1}$; Proof C never computes a stabiliser other than that of $H$, and gets the description "largest normal subgroup inside $H$" directly; together with Proof A, which gives the kernel as $\bigcap aHa^{-1}$, it proves again the half of [[grp.cosets.core]] that matters here. Proof C is the one that generalises. In any action, the kernel is the largest normal subgroup of $G$ contained in every point stabiliser. In a transitive action, a normal subgroup that fixes one point fixes all of them, since the stabilisers are the conjugates of one of them; so there the kernel is the largest normal subgroup inside a single point stabiliser. Transitivity is needed for the second statement: let $S_3$ act on $\lbrace 1, 2, 3 \rbrace$ together with one extra point fixed by every element; then the normal subgroup $A_3$ fixes the extra point, but the kernel is $\lbrace e \rbrace$.

<!-- unit: kind=proof id=grp.actions.right-cosets-need-the-inverse.proof-check-the-axioms-and-a-failing-case of=grp.actions.right-cosets-need-the-inverse check=attacked -->
**Proof A of the theorem on right cosets: check each claim with the criterion for right cosets.**

*Idea.* $Ha = Hb$ means $ab^{-1} \in H$; multiplying both elements on the right by the same element leaves $ab^{-1}$ alone, while multiplying on the left conjugates it.

*Part 1.* Suppose $Ha = Hb$, so $ab^{-1} \in H$ ([[grp.cosets.coset]]). Then $(ag^{-1})(bg^{-1})^{-1} = ag^{-1}gb^{-1} = ab^{-1} \in H$, so $Hag^{-1} = Hbg^{-1}$: the rule is well defined. The axioms: $e \cdot Ha = Hae^{-1} = Ha$, and $g \cdot (k \cdot Ha) = g \cdot Hak^{-1} = Hak^{-1}g^{-1} = Ha(gk)^{-1} = (gk) \cdot Ha$. Transitive: $Ha = a^{-1} \cdot H$ for every right coset. Stabiliser: $g \cdot Ha = Ha$ means $Hag^{-1} = Ha$, that is $ag^{-1}a^{-1} \in H$, that is $g^{-1} \in a^{-1}Ha$, that is $g \in a^{-1}Ha$. The kernel is the intersection of the stabilisers, $\bigcap_a a^{-1}Ha$; as $a$ runs over $G$ so does $a^{-1}$, so this is $\operatorname{core}_G(H)$.

*Part 2.* If $aH = bH$ then $b^{-1}a \in H$, so its inverse $a^{-1}b = a^{-1}(b^{-1})^{-1}$ lies in $H$, which says $Ha^{-1} = Hb^{-1}$. So $\iota$ is well defined; reading the same steps backwards shows it is injective. It is surjective, since $Hc = \iota(c^{-1}H)$. And $\iota(g \cdot aH) = \iota(gaH) = H(ga)^{-1} = Ha^{-1}g^{-1} = g \cdot Ha^{-1} = g \cdot \iota(aH)$.

*Part 3.* If $H$ is normal and $Ha = Hb$, then $(ga)(gb)^{-1} = g(ab^{-1})g^{-1} \in H$, so $Hga = Hgb$. Conversely suppose the rule is well defined for every $g$. For $h \in H$ we have $Hh = He$, so $Hgh = Hg$ for every $g$, which says $(gh)g^{-1} = ghg^{-1} \in H$. So $gHg^{-1} \subseteq H$ for every $g \in G$, and $H$ is normal ([[grp.cosets.normal-subgroup]]). When $H$ is normal, $Ha = aH$ for every $a$, so $Hga = gaH = g \cdot aH$. $\blacksquare$

*Uses.* [[grp.cosets.coset]], [[grp.cosets.normal-subgroup]], [[grp.actions.action]], [[grp.actions.kernel-is-intersection-of-stabilisers]].
*Packaging.* Direct; part 3 is two implications, the second by specialising to $a = h$, $b = e$.

<!-- unit: kind=proof id=grp.actions.right-cosets-need-the-inverse.proof-transport-along-inversion of=grp.actions.right-cosets-need-the-inverse check=attacked -->
**Proof B of parts 1 and 2: carry the action on left cosets across inversion.**

*Idea.* Inverting every element of a left coset gives a right coset. Any action can be carried along a bijection; carrying the action on left cosets along inversion produces a rule on right cosets, which is then an action with no axioms to check, and computing it gives $Hag^{-1}$.

For a subset $S \subseteq G$ write $S^{-1} = \lbrace s^{-1} : s \in S \rbrace$. Then $(aH)^{-1} = \lbrace h^{-1}a^{-1} : h \in H \rbrace = Ha^{-1}$, because $h \mapsto h^{-1}$ is a bijection of $H$. So $\iota(S) = S^{-1}$ maps $G/H$ to $H \backslash G$; it is defined on sets, so no well-definedness question arises; and applying it twice gives the identity, so it is a bijection with $\iota^{-1}(Hb) = b^{-1}H$. Given any action of $G$ on a set $X$ and a bijection $\iota \colon X \to Y$, the rule $g \cdot y = \iota(g \cdot \iota^{-1}(y))$ is an action on $Y$: $e$ acts as $\iota \circ \mathrm{id} \circ \iota^{-1}$, and $g$ followed by $k$ is $\iota \circ \rho(k) \circ \iota^{-1} \circ \iota \circ \rho(g) \circ \iota^{-1} = \iota \circ \rho(kg) \circ \iota^{-1}$, where $\rho$ is the permutation representation of the action on $X$. By construction $\iota$ is then equivariant. Computing the transported rule: $g \cdot Ha = \iota(g \cdot a^{-1}H) = \iota(ga^{-1}H) = H(ga^{-1})^{-1} = Hag^{-1}$. That gives parts 1 and 2 at once, and the stabilisers and the kernel are carried across by [[grp.actions.stabilisers-under-equivariant-maps]]: the stabiliser of $Ha = \iota(a^{-1}H)$ is the stabiliser of $a^{-1}H$, which is $a^{-1}Ha$ by [[grp.actions.coset-action]]. $\blacksquare$

*Uses.* [[grp.actions.coset-action]], [[grp.actions.action]], [[grp.actions.stabilisers-under-equivariant-maps]].
*Packaging.* Direct: transport of structure.

**Comparing the two proofs.** Proof A explains why the inverse is needed: right multiplication leaves the test element $ab^{-1}$ alone, but reverses the order of products, and the inverse puts the order right. Proof B explains where the formula comes from and shows at once that nothing new is happening: the action on right cosets is the action on left cosets under the renaming $aH \mapsto Ha^{-1}$. Only Proof A proves part 3, the failure of left multiplication. The move of Proof B, carrying an action along a bijection, is used again in Exercise 16.

<!-- unit: kind=proof id=grp.actions.stabilisers-under-equivariant-maps.proof-apply-f-to-both-sides of=grp.actions.stabilisers-under-equivariant-maps check=attacked -->
**Proof of the proposition on equivariant maps.**

*Idea.* Apply $f$ to an equation $g \cdot x = x$, or to the set $G \cdot x$, and move $g$ out with equivariance.

*Part 1.* For $g \in G$ and $x \in X$: $f'(f(g \cdot x)) = f'(g \cdot f(x)) = g \cdot f'(f(x))$, using equivariance of $f$ and then of $f'$. If $f$ is a bijection, let $y \in Y$ and $x = f^{-1}(y)$; then $f(g \cdot x) = g \cdot f(x) = g \cdot y$, and applying $f^{-1}$ gives $g \cdot f^{-1}(y) = f^{-1}(g \cdot y)$. The identity map is an isomorphism, so isomorphism of actions is reflexive; by what was just shown it is symmetric and transitive. $\mathrm{Aut}_G(X)$ contains the identity and is closed under composition and inverses, so it is a subgroup of $\mathrm{Sym}(X)$.

*Part 2.* If $g \cdot x = x$ then $g \cdot f(x) = f(g \cdot x) = f(x)$, so $G_x \le G_{f(x)}$. If $f$ is injective and $g \cdot f(x) = f(x)$, then $f(g \cdot x) = f(x)$, so $g \cdot x = x$; then the two stabilisers are equal.

*Part 3.* $f(G \cdot x) = \lbrace f(g \cdot x) : g \in G \rbrace = \lbrace g \cdot f(x) : g \in G \rbrace = G \cdot f(x)$. If $x \in X^L$ then $\ell \cdot f(x) = f(\ell \cdot x) = f(x)$ for every $\ell \in L$, so $f(x) \in Y^L$.

*Part 4.* By the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]), $|G \cdot x| = [G : G_x]$ and $|G \cdot f(x)| = [G : G_{f(x)}]$. By part 2, $G_x \le G_{f(x)} \le G$, so $[G : G_x] = [G : G_{f(x)}]\,[G_{f(x)} : G_x]$ ([[grp.cosets.index-multiplicative]]); since the left side is finite, both factors are finite, and $[G : G_{f(x)}]$ divides $[G:G_x]$.

*Part 5.* Apply part 2 to $f$ and to $f^{-1}$, which is equivariant by part 1: $G_x \le G_{f(x)} \le G_{f^{-1}(f(x))} = G_x$. By part 3 for $f$ and $f^{-1}$, $f$ maps each orbit onto an orbit and is injective, so the two orbits have the same size. The kernel is the intersection of all the stabilisers ([[grp.actions.kernel-is-intersection-of-stabilisers]]); as $x$ runs over $X$, $f(x)$ runs over $Y$, and $G_{f(x)} = G_x$, so the two intersections are equal. By part 3, $f$ maps $X^L$ into $Y^L$ and $f^{-1}$ maps $Y^L$ into $X^L$, so $f$ restricts to a bijection between them. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]], [[grp.cosets.index-multiplicative]], [[grp.actions.kernel-is-intersection-of-stabilisers]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.transitive-is-coset-action.proof-orbit-map-is-equivariant of=grp.actions.transitive-is-coset-action check=attacked -->
**Proof A that every transitive action is a coset action: the orbit–stabiliser bijection respects the action.**

*Idea.* Two elements send $x$ to the same point exactly when they lie in the same coset of $G_x$; that is well-definedness and injectivity together. Equivariance is the second axiom of the action.

Let $g, g' \in G$. The set of elements carrying $x$ to $g \cdot x$ is the coset $gG_x$ ([[grp.actions.transporter-is-coset]]). So $g' \cdot x = g \cdot x$ holds exactly when $g' \in gG_x$, that is when $g'G_x = gG_x$. Read from right to left, this says that $\varphi(gG_x) = g \cdot x$ does not depend on the choice of $g$ in its coset; read from left to right, that $\varphi$ is injective. The image of $\varphi$ is $\lbrace g \cdot x : g \in G \rbrace = G \cdot x$. For $k \in G$, $\varphi(k \cdot gG_x) = \varphi(kgG_x) = (kg) \cdot x = k \cdot (g \cdot x) = k \cdot \varphi(gG_x)$, by the second axiom of an action, so $\varphi$ is equivariant. Hence $\varphi$ is an equivariant bijection from $G/G_x$ onto $G \cdot x$, which is an action of $G$ by [[grp.actions.decomposition-into-transitive-actions]]. If $G$ is transitive, $G \cdot x = X$. Conversely $G/H$ is transitive and the stabiliser of the point $H$ is $H$, by parts 3 and 4 of [[grp.actions.coset-action]]. $\blacksquare$

*Uses.* [[grp.actions.transporter-is-coset]], [[grp.actions.action]], [[grp.actions.decomposition-into-transitive-actions]], [[grp.actions.coset-action]].
*Packaging.* Direct: an explicit bijection.

<!-- unit: kind=proof id=grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points of=grp.actions.transitive-is-coset-action check=attacked -->
**Proof B: build the map from a fixed point, then compare stabilisers.**

*Idea.* The point $x$ is fixed by $G_x$, so it defines an equivariant map out of $G/G_x$; an equivariant map out of a transitive action that does not enlarge stabilisers is injective.

Let $L = G_x$. Every element of $L$ fixes $x$, so $x \in X^L$, and by part 1 of [[grp.actions.maps-between-coset-spaces]] the rule $\varphi(gL) = g \cdot x$ is a well-defined equivariant map $G/L \to X$. By part 3 of [[grp.actions.stabilisers-under-equivariant-maps]], $\varphi$ maps the orbit of the point $L$, which is all of $G/L$ ([[grp.actions.coset-action]], part 3), onto the orbit of $\varphi(L) = x$. For injectivity, compare stabilisers: the stabiliser of the point $gL$ of $G/L$ is $gLg^{-1}$ ([[grp.actions.coset-action]], part 4), and the stabiliser of $\varphi(gL) = g \cdot x$ is $gG_xg^{-1} = gLg^{-1}$ ([[grp.actions.stabilisers-conjugate]]); they are equal. Now suppose $\varphi(p) = \varphi(q)$ for points $p, q$ of $G/L$. As $G/L$ is transitive, $q = k \cdot p$ for some $k$, and then $\varphi(p) = \varphi(k \cdot p) = k \cdot \varphi(p)$, so $k$ lies in the stabiliser of $\varphi(p)$, which equals the stabiliser of $p$. So $q = k \cdot p = p$. $\blacksquare$

*Uses.* [[grp.actions.maps-between-coset-spaces]], [[grp.actions.stabilisers-under-equivariant-maps]], [[grp.actions.coset-action]], [[grp.actions.stabilisers-conjugate]].
*Packaging.* Direct; injectivity by the general fact that an equivariant map out of a transitive action with $G_p = G_{\varphi(p)}$ for every $p$ is injective (Exercise 6(b)).

**Comparing the two proofs.** Proof A is the coset proof of the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser.proof-coset-bijection]]) with one more line, the check of equivariance; it uses the lemma that the elements carrying $x$ to $g \cdot x$ form a coset. Proof B uses a property of $G/L$ that has nothing to do with $X$: maps out of $G/L$ are the same as points fixed by $L$. It shows that the isomorphism is not a lucky formula but the only equivariant map sending $L$ to $x$, and its injectivity step compares stabilisers: on a transitive action, an equivariant map that keeps stabilisers is injective. The converse comparison, that an injective equivariant map keeps stabilisers, is the step that proves the "only if" half of [[grp.actions.coset-actions-isomorphic-iff-conjugate]] (Proof A) and the surjectivity in [[grp.actions.automorphisms-of-a-coset-space]]. Proof A is shorter, and apart from its last sentence, which proves the converse clause (every $G/H$ is transitive and $H$ is the stabiliser of the point $H$) from parts 3 and 4 of [[grp.actions.coset-action]], it needs nothing from this lesson; Proof B uses three other results of this lesson.

<!-- unit: kind=proof id=grp.actions.coset-actions-isomorphic-iff-conjugate.proof-compare-stabilisers of=grp.actions.coset-actions-isomorphic-iff-conjugate check=attacked -->
**Proof A of the theorem on isomorphic coset spaces: stabilisers are invariants.**

*Idea.* An isomorphism keeps stabilisers, and the stabilisers in $G/K$ are the conjugates of $K$; conversely, a conjugating element gives the isomorphism.

*Part 1, only if.* Let $f \colon G/H \to G/K$ be an isomorphism and write $f(H) = aK$. By part 5 of [[grp.actions.stabilisers-under-equivariant-maps]], the stabiliser of the point $H$ equals the stabiliser of the point $aK$. By part 4 of [[grp.actions.coset-action]], these are $H$ and $aKa^{-1}$. So $H = aKa^{-1}$, that is $K = a^{-1}Ha$.

*Part 1, if.* Let $K = a^{-1}Ha$ and put $f(gH) = gaK$. If $gH = g'H$ then $g'^{-1}g \in H$, so $(g'a)^{-1}(ga) = a^{-1}(g'^{-1}g)a \in a^{-1}Ha = K$, and $gaK = g'aK$: $f$ is well defined. It is equivariant: $f(k \cdot gH) = kgaK = k \cdot f(gH)$. Since $H = aKa^{-1} = (a^{-1})^{-1}K(a^{-1})$, the same argument with $a^{-1}$ in place of $a$ and the roles of $H$ and $K$ exchanged shows that $f'(gK) = ga^{-1}H$ is well defined. Then $f'(f(gH)) = gaa^{-1}H = gH$ and $f(f'(gK)) = ga^{-1}aK = gK$, so $f$ is a bijection.

*Part 2.* Let $X$ and $Y$ be transitive with points $x$ and $y$. By [[grp.actions.transitive-is-coset-action]], $X \cong G/G_x$ and $Y \cong G/G_y$. Isomorphism is an equivalence relation (part 1 of [[grp.actions.stabilisers-under-equivariant-maps]]), so $X \cong Y$ exactly when $G/G_x \cong G/G_y$, which by part 1 holds exactly when $G_x$ and $G_y$ are conjugate. The stabilisers of the other points of $X$ are the conjugates of $G_x$ ([[grp.actions.stabilisers-conjugate]]), and conjugacy of subgroups is an equivalence relation, so then every stabiliser of $X$ is conjugate to every stabiliser of $Y$.

*Part 3.* Send the conjugacy class of $H$ to the isomorphism class of $G/H$. By the "if" half of part 1 this does not depend on the subgroup chosen in the class; by the "only if" half it is injective; by [[grp.actions.transitive-is-coset-action]] every transitive action is isomorphic to some $G/H$, so it is surjective. The set $G/H$ has $[G:H]$ points, and conjugate subgroups have the same index (the isomorphism $gH \mapsto gaK$ of part 1 is a bijection between the two coset sets), so the actions on $n$ points correspond to the classes of subgroups of index $n$; no finiteness of $G$ is needed. $\blacksquare$

*Uses.* [[grp.actions.stabilisers-under-equivariant-maps]], [[grp.actions.coset-action]], [[grp.actions.transitive-is-coset-action]], [[grp.actions.stabilisers-conjugate]], [[grp.cosets.coset]].
*Packaging.* Direct; part 1 is two implications.

<!-- unit: kind=proof id=grp.actions.coset-actions-isomorphic-iff-conjugate.proof-maps-both-ways of=grp.actions.coset-actions-isomorphic-iff-conjugate check=attacked -->
**Proof B of part 1: an isomorphism is a map each way, and each map gives an inclusion.**

*Idea.* An equivariant map $G/H \to G/K$ exists only when a conjugate of $H$ lies in $K$; an isomorphism gives maps both ways, hence inclusions both ways, and two inclusions between conjugates make an equality.

Suppose $f \colon G/H \to G/K$ is an isomorphism. By part 3 of [[grp.actions.maps-between-coset-spaces]], $f(gH) = gaK$ for some $a$ with $a^{-1}Ha \le K$, and the inverse $f^{-1}$, which is equivariant, is $f^{-1}(gK) = gbH$ for some $b$ with $b^{-1}Kb \le H$. Then $H = f^{-1}(f(H)) = f^{-1}(aK) = abH$, so $c = ab$ lies in $H$, and $b = a^{-1}c$. Now $b^{-1}Kb \le H$ gives $K \le bHb^{-1} = a^{-1}cHc^{-1}a = a^{-1}Ha$, because $cHc^{-1} = H$ for $c \in H$. Together with $a^{-1}Ha \le K$ this gives $K = a^{-1}Ha$.

Conversely, if $K = a^{-1}Ha$ then both $a^{-1}Ha \le K$ and $(a^{-1})^{-1}K(a^{-1}) = aKa^{-1} \le H$ hold, so by the same part of [[grp.actions.maps-between-coset-spaces]] there are equivariant maps $f(gH) = gaK$ and $f'(gK) = ga^{-1}H$; they are inverse to each other, as in Proof A. $\blacksquare$

*Uses.* [[grp.actions.maps-between-coset-spaces]], [[grp.actions.stabilisers-under-equivariant-maps]] (part 1, that $f^{-1}$ is equivariant).
*Packaging.* Direct: two inclusions.

**Comparing the two proofs.** Proof A uses one invariant, the stabiliser, and gets the conjugating element as "where $f$ sends the base point". Proof B never compares stabilisers of single points; it uses the description of all equivariant maps, so it shows where the work lies. Maps in both directions give the two inclusions $a^{-1}Ha \le K$ and $b^{-1}Kb \le H$. For finite groups these alone force $K = a^{-1}Ha$, by comparing orders, since the first inclusion gives $|H| \le |K|$ and the second $|K| \le |H|$. For infinite groups an inclusion of a conjugate need not be an equality ([[grp.actions.false-conjugate-inside-means-normalises]]), and Proof B uses instead that the two maps are inverse to each other, which gives $ab \in H$.

<!-- unit: kind=proof id=grp.actions.maps-between-coset-spaces.proof-determined-by-the-image-of-the-base-coset of=grp.actions.maps-between-coset-spaces check=attacked -->
**Proof of the theorem on maps out of a coset space.**

*Idea.* Every coset is $g \cdot H$, so an equivariant map is fixed by where it sends the base coset $H$; that image must be fixed by $H$, since $H$ fixes the base coset; and any point fixed by $H$ will do.

*Part 1.* Let $x \in X^H$. If $gH = g'H$ then $g = g'h$ for some $h \in H$ ([[grp.cosets.coset]]), so $g \cdot x = g' \cdot (h \cdot x) = g' \cdot x$, using the second axiom and $h \cdot x = x$. So $f_x$ is well defined. For $k \in G$, $f_x(k \cdot gH) = f_x(kgH) = (kg) \cdot x = k \cdot (g \cdot x) = k \cdot f_x(gH)$.

*Part 2.* Let $f$ be equivariant and $x = f(H)$. For $h \in H$, $h \cdot x = h \cdot f(H) = f(hH) = f(H) = x$, since $hH = H$; so $x \in X^H$. For every coset, $f(gH) = f(g \cdot H) = g \cdot f(H) = g \cdot x = f_x(gH)$; so $f = f_x$. Conversely $f_x(H) = e \cdot x = x$. So $x \mapsto f_x$ and $f \mapsto f(H)$ are inverse to each other.

*Part 3.* By part 4 of [[grp.actions.coset-action]] the stabiliser of $aK$ is $aKa^{-1}$, so $aK$ is fixed by every element of $H$ exactly when $H \le aKa^{-1}$, that is $a^{-1}Ha \le K$. For such $a$, $f_{aK}(gH) = g \cdot aK = gaK$. Different cosets $aK$ give different maps, by part 2. There is such a coset exactly when $H$ lies in some conjugate $aKa^{-1}$. $\blacksquare$

*Uses.* [[grp.cosets.coset]], [[grp.actions.action]], [[grp.actions.coset-action]].
*Packaging.* Direct; part 2 is "a map is determined by one value".

<!-- unit: kind=proof id=grp.actions.automorphisms-of-a-coset-space.proof-right-multiplication-by-the-normaliser of=grp.actions.automorphisms-of-a-coset-space check=attacked -->
**Proof of the theorem on automorphisms of a coset space.**

*Idea.* An automorphism is an equivariant map $gH \mapsto gbH$; it is a bijection exactly when $bH$ has the same stabiliser as $H$, which means that $b$ normalises $H$. Multiplying on the right reverses products, so $n$ acts through $n^{-1}$.

*Well defined and equivariant.* Let $n \in N_G(H)$. Then $(n^{-1})^{-1}H(n^{-1}) = nHn^{-1} = H$, so the coset $n^{-1}H$ is fixed by $H$ (part 3 of [[grp.actions.maps-between-coset-spaces]], with $K = H$ and $a = n^{-1}$), and $\alpha_n(gH) = gn^{-1}H$ is a well-defined equivariant map $G/H \to G/H$.

*A homomorphism into the bijections.* For $n, m \in N_G(H)$, $\alpha_n(\alpha_m(gH)) = \alpha_n(gm^{-1}H) = gm^{-1}n^{-1}H = g(nm)^{-1}H = \alpha_{nm}(gH)$, and $\alpha_e$ is the identity. So $\alpha_n \circ \alpha_{n^{-1}} = \alpha_e = \alpha_{n^{-1}} \circ \alpha_n$: each $\alpha_n$ is a bijection, hence an automorphism, and $n \mapsto \alpha_n$ is a homomorphism $N_G(H) \to \mathrm{Aut}_G(G/H)$.

*Kernel.* If $\alpha_n$ is the identity then $n^{-1}H = \alpha_n(H) = H$, so $n^{-1} \in H$ and $n \in H$. Conversely if $n \in H$ then $gn^{-1}H = gH$ for every $g$. So the kernel is $H$.

*Surjective.* Let $\alpha$ be an automorphism and $\alpha(H) = bH$. By parts 2 and 3 of [[grp.actions.maps-between-coset-spaces]], $\alpha(gH) = gbH$. Since $\alpha$ is injective, the stabiliser of $H$ equals the stabiliser of $bH$ (part 2 of [[grp.actions.stabilisers-under-equivariant-maps]]), that is $H = bHb^{-1}$ ([[grp.actions.coset-action]], part 4). So $b \in N_G(H)$, then $b^{-1} \in N_G(H)$, and $\alpha = \alpha_{b^{-1}}$.

By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $N_G(H)/H \cong \mathrm{Aut}_G(G/H)$. If $[N_G(H):H]$ is finite this is the number of automorphisms. Finally, $\beta_n(gH) = gnH$ is $\alpha_{n^{-1}}$, so it is an automorphism, but $\beta_n(\beta_m(gH)) = gmnH = \beta_{mn}(gH)$: the order of the product is reversed. $\blacksquare$

*Uses.* [[grp.actions.maps-between-coset-spaces]], [[grp.actions.stabilisers-under-equivariant-maps]], [[grp.actions.coset-action]], [[grp.cosets.normaliser]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct.

*Equivariant maps against automorphisms.* By part 3 of [[grp.actions.maps-between-coset-spaces]] with $K = H$, the equivariant maps $G/H \to G/H$ correspond to the cosets $bH$ fixed by $H$, that is to the $b$ with $b^{-1}Hb \le H$, by $gH \mapsto gbH$. The automorphisms are those with $b^{-1}Hb = H$, that is $b \in N_G(H)$. When $H$ is finite, or of finite index in $G$, the inclusion $b^{-1}Hb \le H$ already forces equality, because $b^{-1}Hb$ has the same order and the same index as $H$; then every equivariant map $G/H \to G/H$ is an automorphism, and the count $[N_G(H):H]$ is the number of cosets fixed by $H$, as in [[grp.actions.cosets-fixed-by-a-subgroup]]. In general the inclusion can be strict. Let $G$ be the group of maps $x \mapsto 2^k x + c$ of $\mathbb{Z}[1/2]$ to itself, with $k \in \mathbb{Z}$ and $c \in \mathbb{Z}[1/2]$; let $H$ be the translations $t_n(x) = x + n$ with $n \in \mathbb{Z}$, and $b(x) = x/2$. Then $b^{-1}t_n b = t_{2n}$, so $b^{-1}Hb$ is the group of translations by even integers, a proper subgroup of $H$. So the coset $bH$ is fixed by $H$ but $b \notin N_G(H)$, and the equivariant map $gH \mapsto gbH$ is not injective: it sends $t_{1/2}H \ne H$ and $H$ to the same coset, because $b^{-1}t_{1/2}b = t_1 \in H$. The proof above does not compare sizes: it gets $bHb^{-1} = H$ from the injectivity of $\alpha$, so it needs no finiteness.

<!-- unit: kind=proof id=grp.actions.decomposition-into-orbits.proof-orbit-by-orbit of=grp.actions.decomposition-into-orbits check=attacked -->
**Proof of the decomposition into coset spaces.**

*Idea.* Cut the action into orbits, replace each orbit by a coset space, and note that an isomorphism carries orbits to orbits of the same type.

*Part 1.* The orbits partition $X$ and each is a transitive action ([[grp.actions.decomposition-into-transitive-actions]]). For $x \in R$, the map $\varphi_x(gG_x) = g \cdot x$ is an isomorphism from $G/G_x$ onto $G \cdot x$ ([[grp.actions.transitive-is-coset-action]]). The map $\Phi(x, gG_x) = \varphi_x(gG_x)$ from $\bigsqcup_{x \in R} G/G_x$ to $X$ is injective, because each $\varphi_x$ is injective and distinct representatives have disjoint orbits, and surjective, because the orbits of the representatives cover $X$. It is equivariant because each $\varphi_x$ is: $\Phi(k \cdot (x, gG_x)) = \varphi_x(kgG_x) = k \cdot \varphi_x(gG_x)$.

*Part 2, only if.* Let $f \colon X \to Y$ be an isomorphism. By parts 3 and 5 of [[grp.actions.stabilisers-under-equivariant-maps]], $f$ maps each orbit $O$ of $X$ onto an orbit $f(O)$ of $Y$, with $G_{f(x)} = G_x$; distinct orbits go to distinct orbits since $f$ is injective, and every orbit of $Y$ is reached since $f$ is surjective. So $O \mapsto f(O)$ is a bijection of orbits, and matched orbits have equal stabilisers, so the same type.

*Part 2, if.* Suppose $O \mapsto O'$ is such a bijection. For each orbit $O$ of $X$, pick points $x \in O$ and $x' \in O'$; their stabilisers are conjugate, so $O \cong G/G_x \cong G/G_{x'} \cong O'$ by [[grp.actions.transitive-is-coset-action]] and [[grp.actions.coset-actions-isomorphic-iff-conjugate]]; choose an isomorphism $f_O \colon O \to O'$. (With infinitely many orbits, making all these choices at once uses the axiom of choice.) Define $f(y) = f_O(y)$ for $y$ in the orbit $O$. It is a bijection because the orbits partition $X$ and $Y$ and the matching is a bijection; it is equivariant because $g \cdot y$ lies in the same orbit as $y$, where $f$ is the equivariant $f_O$.

*Part 3.* With finitely many orbits, a type-preserving bijection of orbits exists exactly when each type occurs equally often on both sides. $\blacksquare$

*Uses.* [[grp.actions.decomposition-into-transitive-actions]], [[grp.actions.transitive-is-coset-action]], [[grp.actions.coset-actions-isomorphic-iff-conjugate]], [[grp.actions.stabilisers-under-equivariant-maps]].
*Packaging.* Direct, orbit by orbit.

<!-- unit: kind=proof id=grp.actions.transitive-subgroup-factorisation.proof-correct-by-a-stabiliser-element of=grp.actions.transitive-subgroup-factorisation check=attacked -->
**Proof A of the theorem on transitive subgroups: correct an element of $G$ by one of the stabiliser.**

*Idea.* If $H$ can already move $x$ to wherever $g$ moves it, then $g$ differs from an element of $H$ by an element fixing $x$; conversely, a factorisation $g = hs$ shows that $h$ moves $x$ where $g$ does.

*Part 1, only if.* Let $H$ be transitive. Then $X$ is not empty and $H \cdot x = X$ for every $x$; since $H \cdot x \subseteq G \cdot x$, also $G \cdot x = X$, and $G$ is transitive. Fix $x \in X$ and let $g \in G$. The point $g \cdot x$ lies in $X = H \cdot x$, so $g \cdot x = h \cdot x$ for some $h \in H$. Then $(h^{-1}g) \cdot x = x$, so $s = h^{-1}g$ lies in $G_x$, and $g = hs \in HG_x$. So $G \subseteq HG_x$, and the other inclusion holds because $H$ and $G_x$ lie in $G$.

*Part 2, which also gives the "if" of part 1.* Let $G$ be transitive and $G = HG_x$ for one point $x$. Let $y \in X$. By transitivity $y = g \cdot x$ for some $g \in G$; write $g = hs$ with $h \in H$ and $s \in G_x$. Then $y = h \cdot (s \cdot x) = h \cdot x$. So $H \cdot x = X$, and $H$ is transitive. By the "only if" half, $G = HG_y$ for every $y$.

*Part 3.* $G$ is transitive on $G/K$ and the stabiliser of the point $K$ is $K$ ([[grp.actions.coset-action]], parts 3 and 4). By parts 1 and 2 with $x = K$, $H$ is transitive on $G/K$ exactly when $G = HK$. If $G$ is finite, $HK \subseteq G$ and $|HK| = |H|\,|K| / |H \cap K|$ ([[grp.cosets.product-formula]]), so $G = HK$ exactly when $|H|\,|K| / |H \cap K| = |G|$, that is $|H| / |H \cap K| = |G|/|K| = [G:K]$. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.actions.transitive-action]], [[grp.actions.coset-action]], [[grp.cosets.product-formula]].
*Packaging.* Direct; part 1 by two inclusions.

<!-- unit: kind=proof id=grp.actions.transitive-subgroup-factorisation.proof-count-with-the-product-formula of=grp.actions.transitive-subgroup-factorisation check=attacked -->
**Proof B of parts 1 and 2 for a finite group: count the orbit of $H$.**

*Idea.* The orbit of $x$ under $H$ has $|HG_x| / |G_x|$ points; it is all of $X$ exactly when $HG_x$ is all of $G$.

Let $G$ be finite and $x \in X$. The stabiliser of $x$ in $H$ is $H \cap G_x$, so by the orbit–stabiliser theorem applied to $H$ ([[grp.actions.orbit-stabiliser]]) and Lagrange's theorem, $|H \cdot x| = |H| / |H \cap G_x|$. By the product formula ([[grp.cosets.product-formula]]), $|HG_x| = |H|\,|G_x| / |H \cap G_x|$. So

$$|H \cdot x| = \frac{|HG_x|}{|G_x|} \le \frac{|G|}{|G_x|} = |G \cdot x| ,$$

with equality exactly when $|HG_x| = |G|$, that is $HG_x = G$. If $H$ is transitive, then $G$ is (its orbits contain those of $H$), $H \cdot x = X = G \cdot x$, and so $G = HG_x$, for every $x$. If $G$ is transitive and $G = HG_x$ for one $x$, then $|H \cdot x| = |G \cdot x| = |X|$, so $H \cdot x = X$ and $H$ is transitive. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]], [[grp.cosets.product-formula]], [[grp.cosets.lagrange]].
*Packaging.* Direct: compare two counts.

**Comparing the two proofs.** Proof A is constructive: given $g$, it produces $h \in H$ and $s \in G_x$ with $g = hs$, and it works for infinite groups and infinite sets. It is the shape of the Frattini argument ([[grp.sylow.frattini-argument]]), where $H$ is a normal subgroup and $X$ is the set of its Sylow subgroups. Proof B needs finiteness and produces no factorisation, but it measures how far a non-transitive $H$ is from transitive: the orbit of $x$ under $H$ is the fraction $|HG_x|/|G|$ of the orbit under $G$. Both proofs rest on the same fact, that the stabiliser of $x$ in $H$ is $H \cap G_x$, used once as an element and once as a count.

<!-- unit: kind=proof id=grp.actions.orbits-on-cosets-are-double-cosets.proof-read-off-orbit-and-stabiliser of=grp.actions.orbits-on-cosets-are-double-cosets check=attacked -->
**Proof of the theorem on the orbits of a subgroup on a coset space.**

*Idea.* Restricting the action on $G/K$ to $H$ is still an action; its orbits are sets of cosets whose unions are the double cosets, and its stabilisers are the stabilisers in $G$ cut down to $H$.

*Part 1.* The rule $h \cdot gK = hgK$ is the action of [[grp.actions.coset-action]] with only elements of $H$ acting, so it is an action of $H$; its orbit of $gK$ is $\lbrace hgK : h \in H \rbrace$ by definition, and the union of these cosets is $\lbrace hgk : h \in H, k \in K \rbrace = HgK$. Every double coset $HgK$ is the union of the orbit of $gK$. Conversely the orbit $\mathcal{O}$ can be recovered from its union $U$: a left coset $cK$ with $cK \subseteq U$ meets some $hgK$ in $\mathcal{O}$, and two left cosets that meet are equal ([[grp.cosets.coset]]), so $cK \in \mathcal{O}$; thus $\mathcal{O}$ is the set of left cosets of $K$ inside $U$. So $\mathcal{O} \mapsto \bigcup \mathcal{O}$ is injective, and it is a bijection onto the set of double cosets. The orbits partition $G/K$ and the cosets partition $G$, so the double cosets partition $G$.

*Part 2.* An element $h \in H$ fixes $gK$ exactly when it lies in $gKg^{-1}$, by part 4 of [[grp.actions.coset-action]]. So the stabiliser of $gK$ in $H$ is $H \cap gKg^{-1}$, and by the orbit–stabiliser theorem for $H$ ([[grp.actions.orbit-stabiliser]]) the orbit has $[H : H \cap gKg^{-1}]$ points.

*Part 3.* $HgK$ is the disjoint union of the cosets in the orbit of $gK$, each with $|K|$ elements; if $H$ and $K$ are finite, Lagrange's theorem in $H$ gives $|HgK| = |K| \cdot |H| / |H \cap gKg^{-1}|$. If $[G:K]$ is finite, the orbits of $H$ partition the $[G:K]$ points of $G/K$ ([[grp.actions.orbits-partition]]), and adding the orbit sizes over the representatives gives the last formula. $\blacksquare$

*Uses.* [[grp.actions.coset-action]], [[grp.cosets.coset]], [[grp.actions.orbit-stabiliser]], [[grp.actions.orbits-partition]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

## Examples and false neighbours

<!-- unit: kind=example id=grp.actions.eg-transitive-actions-of-s3 check=attacked,script -->
**Example (every transitive action of $S_3$).** The subgroups of $S_3$ are $\lbrace e \rbrace$, the three subgroups of order $2$ (one for each transposition), $A_3 = \langle (1\,2\,3) \rangle$ and $S_3$. The three subgroups of order $2$ are conjugate, since conjugating a transposition gives a transposition; each of the other three subgroups is alone in its class. So there are four conjugacy classes of subgroups, and by [[grp.actions.coset-actions-isomorphic-iff-conjugate]] exactly four transitive actions of $S_3$ up to isomorphism:

| Subgroup $L$ | Points of $S_3/L$ | Kernel | The action, recognised |
|---|---|---|---|
| $S_3$ | $1$ | $S_3$ | the trivial action on one point |
| $A_3$ | $2$ | $A_3$ | even permutations fix both cosets, odd ones swap them: the sign |
| $\langle (1\,2) \rangle$ | $3$ | $\lbrace e \rbrace$ | the action on $\lbrace 1, 2, 3 \rbrace$ (Case 1 of the pair) |
| $\lbrace e \rbrace$ | $6$ | $\lbrace e \rbrace$ | $S_3$ acting on itself by left multiplication |

The kernels come from part 5 of [[grp.actions.coset-action]]: $A_3$ and $S_3$ are normal, so each is its own core, and the conjugates of $\langle (1\,2) \rangle$ meet in $\lbrace e \rbrace$. So any action of $S_3$ on any set, transitive or not, is made of these four pieces ([[grp.actions.decomposition-into-orbits]]); in particular $S_3$ has no transitive action on $4$ or $5$ points, and only one, up to isomorphism, on $3$ points.

<!-- unit: kind=example id=grp.actions.eg-cube-and-its-coset-spaces check=attacked,script -->
**Example (the rotations of a cube, and maps between its parts).** Let $G$ be the group of $24$ rotations of a cube. It acts transitively on the $6$ faces, the $8$ vertices, the $12$ edges, the $4$ long diagonals (each joining a vertex to the opposite vertex) and the $3$ axes through the centres of opposite faces. By the orbit–stabiliser theorem the point stabilisers have orders $24/6 = 4$, $24/8 = 3$, $24/12 = 2$, $24/4 = 6$ and $24/3 = 8$: the rotations about the axis through a face centre (cyclic of order $4$), about the diagonal through a vertex (order $3$), the half turn about the axis through the midpoints of an edge and the opposite edge, together with $e$ (order $2$), and so on. By [[grp.actions.transitive-is-coset-action]] the five actions are $G/F$, $G/V$, $G/E$, $G/D$, $G/A$ for these stabilisers $F, V, E, D, A$ of a chosen face, vertex, edge, diagonal and axis.

*Equivariant maps.* Place the cube with vertices $(\pm 1, \pm 1, \pm 1)$; rotations are linear maps. Sending a vertex $v$ to the diagonal $\lbrace v, -v \rbrace$ through it is equivariant, because a rotation $g$ carries $\lbrace v, -v \rbrace$ to $\lbrace gv, -gv \rbrace$; it is two-to-one, and $V \le D$ for the vertex $v$ and its diagonal, as part 2 of [[grp.actions.stabilisers-under-equivariant-maps]] requires. By [[grp.actions.maps-between-coset-spaces]] the equivariant maps from vertices to diagonals correspond to the diagonals fixed by $V$. A rotation of order $3$ about the diagonal through $v$ fixes that diagonal and permutes the other three in a $3$-cycle, so exactly one diagonal is fixed: "the diagonal through it" is the only rule that assigns a diagonal to each vertex compatibly with all rotations. In the same way, sending a face to its axis is equivariant and two-to-one.

There is no equivariant map from vertices to faces: it would need $V$, of order $3$, inside a conjugate of $F$, of order $4$, which Lagrange's theorem forbids. No rule picks one of the three faces at a vertex compatibly with the rotations. For the same reason there is none from faces to diagonals ($4$ does not divide $6$) or from vertices to edges.

*Automorphisms.* The map $v \mapsto -v$ on vertices is equivariant, since $g(-v) = -g(v)$ for a linear map, and it is not the identity. By [[grp.actions.automorphisms-of-a-coset-space]] the vertex action has $[N_G(V) : V]$ automorphisms. For a rotation $a$, the conjugate $aVa^{-1}$ is the stabiliser of the vertex $av$ ([[grp.actions.stabilisers-conjugate]]). The rotations fixing $v$ also fix $-v$, being linear, so $-v$ has the same stabiliser as $v$ (both have order $3$). A rotation of order $3$ about the diagonal through $v$ fixes only the two vertices on that diagonal, so a vertex on another diagonal has a different stabiliser. Hence $aVa^{-1} = V$ exactly when $av \in \lbrace v, -v \rbrace$, that is when $a$ lies in the stabiliser $D$ of the diagonal through $v$: $N_G(V) = D$, of order $6$. (Equivalently $V$ has $24/6 = 4$ conjugates, one for each diagonal, in agreement with [[grp.actions.number-of-conjugates]] of a later lesson.) So there are exactly $6/3 = 2$ automorphisms: the identity and $v \mapsto -v$. Finally, $G$ acting on the three axes gives a homomorphism to $S_3$; its kernel, the rotations fixing every axis, is the identity and the three half turns about the axes, of order $4$.

<!-- unit: kind=example id=grp.actions.eg-conjugacy-class-as-coset-space check=attacked,script -->
**Example (a conjugacy class is a coset space of a centraliser).** Let $G$ act on itself by conjugation, $g \cdot x = gxg^{-1}$. The orbit of $x$ is its conjugacy class and the stabiliser is the centraliser $C_G(x)$, so by [[grp.actions.transitive-is-coset-action]] the class of $x$, with $G$ acting by conjugation, is isomorphic to $G/C_G(x)$, by $gC_G(x) \mapsto gxg^{-1}$.

In $S_3$, the class of the transposition $(1\,2)$ has centraliser $\langle (1\,2) \rangle$, so the three transpositions under conjugation form an action isomorphic to $S_3/\langle (1\,2) \rangle$, which is the action on $\lbrace 1, 2, 3 \rbrace$ (Case 1 of the pair). The isomorphism can be written without cosets: send the transposition $(i\,j)$ to the third point $k$. It is equivariant because $g (i\,j) g^{-1} = (g(i)\,g(j))$, whose third point is $g(k)$. It is the only isomorphism, since $\langle (1\,2) \rangle$ is its own normaliser and so the action has only the identity as automorphism ([[grp.actions.automorphisms-of-a-coset-space]]).

<!-- unit: kind=example id=grp.actions.eg-lines-in-the-plane check=attacked,script -->
**Example (a matrix group acting on lines).** Let $p$ be a prime and $G = GL_2(\mathbb{F}_p)$, the invertible $2 \times 2$ matrices over the field with $p$ elements, of order $(p^2 - 1)(p^2 - p)$. It acts on the set $\mathcal{L}$ of lines through $0$ in $\mathbb{F}_p^2$ (subspaces of dimension $1$). There are $(p^2 - 1)/(p - 1) = p + 1$ lines, since each contains $p - 1$ non-zero vectors. The action is transitive: any non-zero vector $v$ extends to a basis $v, w$, and the matrix with columns $v$ and $w$ sends the first basis vector $e_1$ to $v$. The stabiliser of the line $\langle e_1 \rangle$ is the group $B$ of matrices whose lower-left entry is $0$, of order $(p-1)^2 p$; and indeed $(p+1)(p-1)^2 p = (p^2-1)(p^2-p)$. So $\mathcal{L} \cong G/B$.

The kernel is $\operatorname{core}_G(B)$, the matrices fixing every line. Such a matrix sends $e_1$ to $\lambda e_1$ and $e_2$ to $\mu e_2$, so it is diagonal, and it sends $e_1 + e_2$ to $\lambda e_1 + \mu e_2$, a multiple of $e_1 + e_2$ only if $\lambda = \mu$. So the kernel is the group of the $p - 1$ non-zero scalar matrices. For $p = 2$ the kernel is trivial and $G$, of order $6$, acts faithfully on $3$ lines, so $G \cong S_3$. For $p = 3$ the kernel is $\lbrace \pm I \rbrace$ and $G/\lbrace \pm I \rbrace$, of order $24$, acts faithfully on $4$ lines, so it is isomorphic to $S_4$. This action is the starting point of [[grp.linear.projective-groups]].

<!-- unit: kind=false-statement id=grp.actions.false-kernel-of-coset-action-is-h check=attacked,script -->
**False: "the kernel of the action of $G$ on $G/H$ is $H$."**

*Why it is tempting.* $H$ is the stabiliser of the coset $H$, and when $H$ is normal the statement is true: $G/H$ is then a group, and only the elements of $H$ fix every one of its elements.

*Witness.* $G = S_3$ and $H = \langle (1\,2) \rangle$. By Case 1 of the pair the action on the three cosets is the action on $\lbrace 1, 2, 3 \rbrace$, which is faithful: the kernel is $\lbrace e \rbrace \ne H$. Here $[G:H] = 3$, while the kernel has index $6$.

*Where the argument fails.* An element $h \in H$ fixes the coset $H$, but it fixes $aH$ only when $a^{-1}ha \in H$. The kernel is the intersection of all the stabilisers $aHa^{-1}$ ([[grp.actions.coset-action]], part 5), which equals $H$ exactly when $H$ is normal, since $H$ is then its own core, and otherwise the core is a smaller normal subgroup.

<!-- unit: kind=false-statement id=grp.actions.false-left-multiplication-on-right-cosets check=attacked,script -->
**False: "$g \cdot Ha = Hga$ is a well-defined action of $G$ on the right cosets of $H$."**

*Why it is tempting.* It is the formula for left cosets with the coset written on the other side, and for normal $H$ it is correct.

*Witness.* $G = S_3$, $H = \langle (1\,2) \rangle$ and $g = (1\,3)$. The cosets $He$ and $H(1\,2)$ are both $H$. But $H(1\,3) = \lbrace (1\,3), (1\,3\,2) \rbrace$, since $(1\,2)(1\,3) = (1\,3\,2)$, while $(1\,3)(1\,2) = (1\,2\,3)$ and $H(1\,2\,3) = \lbrace (1\,2\,3), (2\,3) \rbrace$. So the rule sends the one coset $H$ to two different cosets.

*Where the argument fails.* $Ha = Hb$ says that $ab^{-1} \in H$. For $Hga = Hgb$ one needs $(ga)(gb)^{-1} = g(ab^{-1})g^{-1} \in H$: a conjugate of an element of $H$, which need not be in $H$. Multiplying on the right by $g^{-1}$ instead leaves $ab^{-1}$ unchanged, which is why the action on right cosets is $Hag^{-1}$ ([[grp.actions.right-cosets-need-the-inverse]]).

<!-- unit: kind=false-statement id=grp.actions.false-isomorphic-stabilisers-isomorphic-actions check=attacked,script -->
**False: "if $H$ and $K$ are isomorphic subgroups of $G$, then $G/H$ and $G/K$ are isomorphic actions."**

*Why it is tempting.* $G/H$ and $G/K$ have the same number of points, and their point stabilisers are isomorphic groups.

*Witness.* Let $V_4 = \lbrace e, a, b, c \rbrace$ be the Klein four-group. In $V_4/\langle a \rangle$ the element $a$ fixes both points and $b$ swaps them; in $V_4/\langle b \rangle$ it is the other way round. Both subgroups are normal, so the kernels are $\langle a \rangle$ and $\langle b \rangle$, which differ, and isomorphic actions have equal kernels ([[grp.actions.stabilisers-under-equivariant-maps]], part 5). A witness in which the actions differ even more: in $D_4$ the subgroups $\langle s \rangle$ and $\langle r^2 \rangle$ both have order $2$, but the action on the cosets of the first is faithful and on the cosets of the second it is not (the pair).

*Where the argument fails.* An isomorphism of actions preserves stabilisers as subgroups of $G$, not only up to isomorphism; the stabilisers of $G/H$ are the conjugates of $H$. So what matters is how $H$ sits inside $G$, which [[grp.actions.coset-actions-isomorphic-iff-conjugate]] captures: conjugacy, not isomorphism. In $V_4$, which is abelian, conjugacy is equality.

<!-- unit: kind=false-statement id=grp.actions.false-isomorphism-of-actions-is-unique check=attacked,script -->
**False: "between two isomorphic transitive actions there is exactly one isomorphism."**

*Why it is tempting.* An isomorphism is fixed by the image of one point, and in Case 1 of the pair and in [[grp.actions.eg-conjugacy-class-as-coset-space]] it was unique.

*Witness.* Let $C_2 = \lbrace e, t \rbrace$ act on itself by left multiplication. The identity and the swap $x \mapsto tx$ are both isomorphisms from this action to itself; the swap is equivariant because $C_2$ is abelian: $t(gx) = g(tx)$.

*Where the argument fails.* An isomorphism is fixed by the image of one point, but that image can be any point with the same stabiliser. The isomorphisms from $X$ to $Y$, when there is one, are that one composed with each automorphism of $X$, and by [[grp.actions.automorphisms-of-a-coset-space]] there are $[N_G(H):H]$ of these. They are unique exactly when $H$ is its own normaliser.

<!-- unit: kind=false-statement id=grp.actions.false-equal-fixed-point-counts-isomorphic check=attacked,script -->
**False: "for a finite group $G$, two actions of $G$ on finite sets in which every element has the same number of fixed points are isomorphic."**

*Why it is tempting.* Isomorphic actions do have equal fixed-point counts ([[grp.actions.stabilisers-under-equivariant-maps]], part 5), and those counts determine the number of points (the count for $e$) and, by averaging over the group, which is possible because $G$ is finite, the number of orbits.

*Witness.* In $V_4 = \lbrace e, a, b, c \rbrace$, compare the two actions on $6$ points

$$X = V_4/\langle a \rangle \sqcup V_4/\langle b \rangle \sqcup V_4/\langle c \rangle, \qquad Y = V_4/\lbrace e \rbrace \sqcup 2 \cdot V_4/V_4 .$$

In $X$, the element $a$ fixes both points of $V_4/\langle a \rangle$ and no point of the other two pieces, where it acts as a swap; so $a$ fixes $2$ points, and likewise $b$ and $c$. In $Y$, each of $a, b, c$ fixes no point of the regular piece and both of the single points: again $2$. And $e$ fixes all $6$ in both. But $X$ has three orbits of size $2$, and $Y$ has orbits of sizes $4$, $1$, $1$, so $X \not\cong Y$.

*Where the argument fails.* An isomorphism preserves $|X^L|$ for every subgroup $L$, not only for cyclic ones, and the subgroup $V_4$ separates the two: $|X^{V_4}| = 0$ and $|Y^{V_4}| = 2$. Fixed-point counts of single elements see only the cyclic subgroups. For cyclic groups the statement is true (Exercise 19), so a witness needs a non-cyclic group, and $V_4$ is the smallest; $S_3$ gives another (Exercise 18).

<!-- unit: kind=false-statement id=grp.actions.false-there-is-always-an-equivariant-map check=attacked,script -->
**False: "between any two transitive actions of $G$ there is an equivariant map."**

*Why it is tempting.* Each is a coset space $G/H$ or $G/K$, and a map $gH \mapsto gK$ looks available.

*Witness.* Let $C_2 = \lbrace e, t \rbrace$, let $X$ be one point and $Y = C_2$ with left multiplication. An equivariant $f \colon X \to Y$ would send the point, which is fixed by $C_2$, to a point fixed by $C_2$ ([[grp.actions.stabilisers-under-equivariant-maps]], part 2), and $t$ fixes no point of $Y$. So there is none, although there is one from $Y$ to $X$. The vertices and faces of the cube give a geometric witness ([[grp.actions.eg-cube-and-its-coset-spaces]]).

*Where the argument fails.* $gH \mapsto gK$ is well defined only if $H \le K$, and in general a map $G/H \to G/K$ needs a conjugate of $H$ inside $K$ ([[grp.actions.maps-between-coset-spaces]]). Here $H = C_2$ and $K = \lbrace e \rbrace$.

<!-- unit: kind=false-statement id=grp.actions.false-transitive-action-of-every-divisor-size check=attacked,script -->
**False: "a finite group $G$ has a transitive action on $d$ points for every divisor $d$ of $|G|$."**

*Why it is tempting.* Orbit sizes divide $|G|$, and for cyclic groups every divisor occurs.

*Witness.* $A_4$, of order $12$, and $d = 2$. A transitive action on $2$ points would be isomorphic to $A_4/L$ with $[A_4 : L] = 2$ ([[grp.actions.transitive-is-coset-action]]), so $|L| = 6$; but $A_4$ has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]).

*Where the argument fails.* "Orbit sizes divide $|G|$" is the converse direction. A transitive action on $d$ points is the same as a subgroup of index $d$, up to conjugacy, so the statement is the false converse of Lagrange's theorem in disguise.

<!-- unit: kind=false-statement id=grp.actions.false-large-subgroup-is-transitive check=attacked,script -->
**False: "if $G$ is transitive on a finite set $X$ and $H \le G$ has $|H|\,|G_x| \ge |G|$, then $H$ is transitive on $X$."**

*Why it is tempting.* By [[grp.actions.transitive-subgroup-factorisation]], $H$ is transitive exactly when $HG_x = G$, and the "size" of $HG_x$ looks like $|H|\,|G_x|$.

*Witness.* $G = S_4$ acting on $\lbrace 1, 2, 3, 4 \rbrace$, with $G_4 \cong S_3$ of order $6$, and $H = \langle (1\,2), (3\,4) \rangle = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$ of order $4$. Then $|H|\,|G_4| = 24 = |G|$, but $H$ has the two orbits $\lbrace 1, 2 \rbrace$ and $\lbrace 3, 4 \rbrace$.

*Where the argument fails.* $|HG_x| = |H|\,|G_x| / |H \cap G_x|$ ([[grp.cosets.product-formula]]), and here $H \cap G_4 = \lbrace e, (1\,2) \rbrace$, so $|HG_4| = 12$. The criterion is $|H|/|H \cap G_x| = |X|$. The normal Klein subgroup $\lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, of the same order, meets $G_4$ only in $e$ and is transitive.

## Exercises

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** The quaternion group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ has six subgroups: $\lbrace 1 \rbrace$, $\langle -1 \rangle$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ and $Q_8$. For each subgroup $L$, give the number of points of $Q_8/L$ and the kernel of the action of $Q_8$ on $Q_8/L$. Which of these six actions are faithful? How many transitive actions does $Q_8$ have, up to isomorphism?

<details>
<summary>Solution</summary>

**Answer.** $Q_8/\lbrace 1 \rbrace$ has $8$ points, $Q_8/\langle -1 \rangle$ has $4$, each $Q_8/\langle i \rangle$, $Q_8/\langle j \rangle$, $Q_8/\langle k \rangle$ has $2$, and $Q_8/Q_8$ has $1$. In every case the kernel is $L$ itself. Only the action on $Q_8/\lbrace 1 \rbrace$, which is $Q_8$ acting on itself by left multiplication, is faithful. There are six transitive actions up to isomorphism.

*Every subgroup is normal.* $\langle -1 \rangle = \lbrace \pm 1 \rbrace$ is normal because $-1$ commutes with every element. Each of $\langle i \rangle = \lbrace \pm 1, \pm i \rbrace$, $\langle j \rangle$, $\langle k \rangle$ has index $2$, and a subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]). The trivial subgroup and $Q_8$ are normal in any group.

*Kernels.* By part 5 of [[grp.actions.coset-action]] the kernel of the action on $Q_8/L$ is the core of $L$, which is $L$ when $L$ is normal. So the action is faithful only for $L = \lbrace 1 \rbrace$. The number of points is $[Q_8 : L] = 8/|L|$.

*Count.* Each subgroup, being normal, is alone in its conjugacy class, so there are six classes and, by [[grp.actions.coset-actions-isomorphic-iff-conjugate]], six transitive actions up to isomorphism. In the action on the four cosets of $\langle -1 \rangle$ the image is $Q_8/\langle -1 \rangle$, a group of order $4$ in which every element squares to the identity, since $x^2 \in \lbrace \pm 1 \rbrace$ for every $x \in Q_8$; it is the Klein four-group acting regularly.

**Techniques.** None from the registry. The solution reads the kernel off part 5 of the theorem once it has shown that every subgroup is normal.

**Where else.** That every subgroup of $Q_8$ is normal is [[x.grp.actions.subgroups-and-subsets.11]]. An abelian group has the same property, and there [[grp.actions.abelian-faithful-transitive-is-regular]] gives the conclusion directly; $Q_8$ is the smallest non-abelian group that behaves the same way (Exercise 9(c)).

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.02 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $H \le G$ and let $G$ act on $G/H$ by left multiplication. True or false?

(a) Every element of $H$ fixes the coset $H$.
(b) Every element of $H$ fixes every coset of $H$.
(c) If $H$ is normal in $G$, the kernel of the action is $H$.
(d) If the action is faithful, then $H = \lbrace e \rbrace$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False.

(a) For $h \in H$, $hH = H$, because $hH \subseteq H$ by closure and every $h' \in H$ is $h(h^{-1}h')$ with $h^{-1}h' \in H$.

(b) In $S_3$ with $H = \langle (1\,2) \rangle$: $(1\,2)(1\,3) = (1\,3\,2)$, so $(1\,2) \cdot (1\,3)H = (1\,3\,2)H = (2\,3)H$, which is not $(1\,3)H$ (the pair lists the three cosets). In general $h$ fixes $aH$ only when $a^{-1}ha \in H$.

(c) The kernel is the core of $H$ ([[grp.actions.coset-action]], part 5). If $H$ is normal, all its conjugates equal $H$, so the core is $H$.

(d) The same $S_3$ and $H$: the action is faithful (Case 1 of the pair), and $H$ has order $2$. Faithfulness says that the core is trivial, not that $H$ is.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** Part (b) and (d) are [[grp.actions.false-kernel-of-coset-action-is-h]] seen from two sides. Part (c) is used in Exercise 1 and in [[grp.actions.n-factorial]] when $H$ is normal.

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Let $H \le G$. The following proof that each $a \in G$ permutes the left cosets of $H$, and that $a \mapsto \mu_a$ is a homomorphism, has one step missing. Supply it, with its reason.

> For $a \in G$ put $\mu_a(xH) = axH$.
> (1) Suppose $xH = yH$. Then $y^{-1}x \in H$.
> (2) $\underline{\qquad\qquad\qquad\qquad}$
> (3) So $axH = ayH$, and $\mu_a$ is a well-defined map from $G/H$ to $G/H$.
> (4) For $a, b \in G$, $\mu_a(\mu_b(xH)) = \mu_a(bxH) = abxH = \mu_{ab}(xH)$, so $\mu_{ab} = \mu_a \circ \mu_b$.
> (5) $\mu_e$ is the identity, so by (4) $\mu_a \circ \mu_{a^{-1}} = \mu_{a^{-1}} \circ \mu_a = \mu_e$, and each $\mu_a$ is a permutation of $G/H$.

<details>
<summary>Solution</summary>

**Answer.** (2): $(ay)^{-1}(ax) = y^{-1}a^{-1}ax = y^{-1}x$, which lies in $H$.

Its reason: the inverse of a product is the product of the inverses in the reverse order, $(ay)^{-1} = y^{-1}a^{-1}$, and then $a^{-1}a = e$. Step (3) then follows from the criterion that $uH = vH$ exactly when $v^{-1}u \in H$ ([[grp.cosets.coset]]), with $u = ax$ and $v = ay$. Step (1) is the same criterion with $u = x$, $v = y$.

The point of (2) is that left multiplication by $a$ does not change the element $y^{-1}x$ that tests whether two cosets are equal. Right multiplication would change it: $(yg)^{-1}(xg) = g^{-1}(y^{-1}x)g$, a conjugate, which is why multiplying left cosets on the right is not well defined unless $H$ is normal.

**Techniques.** [[tech.check-well-definedness]], [[tech.turn-coset-equality-into-membership]].

**Where else.** The same check for right cosets is part 1 of [[grp.actions.right-cosets-need-the-inverse.proof-check-the-axioms-and-a-failing-case]]; for the product of cosets of a normal subgroup it is [[grp.cosets.quotient-group]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** List the transitive actions of $D_4$ up to isomorphism, giving the number of points of each. Which of them are faithful? Describe the faithful ones on fewer than $8$ points as actions on parts of the square.

<details>
<summary>Solution</summary>

**Answer.** Eight transitive actions, on $8, 4, 4, 4, 2, 2, 2, 1$ points. Three are faithful: the action on $8$ points (on $D_4$ itself), the action on the four corners (the cosets of $\langle s \rangle$) and the action on the four sides (the cosets of $\langle rs \rangle$).

*Subgroups.* $D_4$ has ten subgroups: $\lbrace e \rbrace$; five of order $2$, namely $\langle r^2 \rangle$, $\langle s \rangle$, $\langle r^2 s \rangle$, $\langle rs \rangle$, $\langle r^3 s \rangle$; three of order $4$, namely $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$; and $D_4$. To see that the list is complete: by Lagrange's theorem a subgroup has order $1$, $2$, $4$ or $8$. A subgroup of order $2$ is $\langle x \rangle$ for an element $x$ of order $2$, and these are $r^2$ and the four reflections. A subgroup of order $4$ is either cyclic, generated by $r$ or $r^3$, which gives $\langle r \rangle$; or it is $\lbrace e, x, y, xy \rbrace$ for two commuting elements $x, y$ of order $2$. Its three elements of order $2$ include at most one rotation, $r^2$, so at least two reflections. From $sr^j = r^{-j}s$ one gets $(r^i s)(r^j s) = r^{i-j}$, so two distinct reflections multiply to a rotation other than $e$, which in such a subgroup has order $2$ and so is $r^2$; hence such a subgroup contains $r^2$ and is $\lbrace e, r^2, r^i s, r^{i+2} s \rbrace$, with $i$ even or $i$ odd.

*Conjugacy classes.* From $srs^{-1} = r^{-1}$ one gets $r(r^i s)r^{-1} = r^{i+2}s$ and $s(r^i s)s^{-1} = r^{-i}s$, so conjugation keeps the parity of $i$ and moves $i$ by $2$: $\langle s \rangle$ and $\langle r^2 s \rangle$ are conjugate, $\langle rs \rangle$ and $\langle r^3 s \rangle$ are conjugate, and no reflection with $i$ even is conjugate to one with $i$ odd (the same computation for every $D_n$ is [[grp.actions.eg-reflection-subgroups-of-dihedral]], in a later lesson). The element $r^2$ commutes with everything, so $\langle r^2 \rangle$ is normal; the subgroups of order $4$ have index $2$ and so are normal ([[grp.cosets.index-two-normal]]). So there are eight classes: $\lbrace e \rbrace$, $\langle r^2 \rangle$, the class of $\langle s \rangle$, the class of $\langle rs \rangle$, $\langle r \rangle$, the two Klein subgroups, and $D_4$. By [[grp.actions.coset-actions-isomorphic-iff-conjugate]] these give eight transitive actions, on $8/|L|$ points.

*Faithful.* By part 5 of [[grp.actions.coset-action]] the kernel is the core. For a normal $L$ the core is $L$, so of the normal subgroups only $\lbrace e \rbrace$ gives a faithful action. The core of $\langle s \rangle$ is $\langle s \rangle \cap \langle r^2 s \rangle = \lbrace e \rbrace$, and likewise for $\langle rs \rangle$. So three faithful actions, on $8$, $4$ and $4$ points.

*Geometry.* $\langle s \rangle$ is the stabiliser of corner $1$, so $D_4/\langle s \rangle$ is the action on corners (the pair). The reflection $rs = (1\,2)(3\,4)$ is the reflection in the line through the midpoints of the sides $\lbrace 1, 2 \rbrace$ and $\lbrace 3, 4 \rbrace$; the stabiliser of the side $\lbrace 1, 2 \rbrace$ has order $8/4 = 2$ and contains $rs$, so it is $\langle rs \rangle$, and $D_4/\langle rs \rangle$ is the action on the four sides.

**Techniques.** [[tech.act-on-cosets]], [[tech.combine-all-conjugates]].

**Where else.** The same count for $S_3$ is [[grp.actions.eg-transitive-actions-of-s3]]. That the two faithful actions on four points are not isomorphic is Exercise 9(a).

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.05 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 5.** The following argument claims that the kernel of the action of $G$ on $G/H$ is always $H$. Exactly one step is wrong. Which, and why?

> Let $\mathcal{K}$ be the kernel.
> (1) If $g \in \mathcal{K}$ then $g$ fixes the coset $H$, so $gH = H$ and $g \in H$. So $\mathcal{K} \subseteq H$.
> (2) Conversely let $h \in H$, and let $aH$ be any coset.
> (3) Then $h \cdot aH = haH$.
> (4) Since $h \in H$, $haH = aH$.
> (5) So $h$ fixes every coset, $H \subseteq \mathcal{K}$, and $\mathcal{K} = H$.

<details>
<summary>Solution</summary>

**Answer.** Step (4).

From $h \in H$ one gets $hH = H$, but $haH = aH$ says $a^{-1}ha \in H$, which needs $h$ to lie in $aHa^{-1}$, not in $H$. In $S_3$ with $H = \langle (1\,2) \rangle$, $h = (1\,2)$ and $a = (1\,3)$: $(1\,2)(1\,3) = (1\,3\,2)$ and $(1\,3\,2)H = (2\,3)H \ne (1\,3)H$. Step (1) is correct, since the stabiliser of the coset $H$ is $H$; it shows $\mathcal{K} \subseteq H$, which is true. Step (3) is the definition. The correct statement is that $\mathcal{K}$ is the intersection of the conjugates $aHa^{-1}$ ([[grp.actions.coset-action]], part 5).

**Techniques.** None from the registry. Each step is checked against the criterion for equal cosets.

**Where else.** [[grp.actions.false-kernel-of-coset-action-is-h]] is the statement this argument claims. The same slip, treating $a^{-1}ha$ as if it were $h$, is in [[x.grp.actions.subgroups-and-subsets.05]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** Let $G$ act on $X$ and on $Y$, and let $f \colon X \to Y$ be equivariant. True or false?

(a) If $G_x = G_{f(x)}$ for every $x \in X$, then $f$ is injective.
(b) If $G$ is transitive on $X$ and $G_x = G_{f(x)}$ for every $x \in X$, then $f$ is injective.
(c) If $X$ is not empty and $G$ is transitive on $Y$, then $f$ is surjective.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True.

(a) Let $G$ be any group, $X = \lbrace 1, 2 \rbrace$ and $Y = \lbrace 1 \rbrace$, both with the trivial action, and $f$ the only map. It is equivariant, every stabiliser is $G$, and $f$ is not injective.

(b) Let $f(x) = f(y)$. As $G$ is transitive on $X$, $y = g \cdot x$ for some $g$. Then $f(x) = f(y) = f(g \cdot x) = g \cdot f(x)$, so $g \in G_{f(x)} = G_x$, and $y = g \cdot x = x$.

(c) Take $x \in X$. By part 3 of [[grp.actions.stabilisers-under-equivariant-maps]], $f(G \cdot x) = G \cdot f(x)$, which is $Y$ because $G$ is transitive on $Y$. So $f$ is onto.

So in (a) the failure is between orbits: $f$ is injective on each orbit, but two orbits can be sent to one.

**Techniques.** None from the registry. Each part applies the definition of an equivariant map, together with transitivity.

**Where else.** Part (b) is the injectivity step of [[grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points]]; its converse, that an injective equivariant map keeps stabilisers, is used in [[grp.actions.automorphisms-of-a-coset-space.proof-right-multiplication-by-the-normaliser]]. Part (c) is used in Exercise 13.

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** Let $H = \langle (1\,2) \rangle \le S_3$ act on $S_3/H$ by left multiplication. Find its orbits, and find the double cosets $HgH$ of $H$ in $S_3$ with their sizes. Then settle: is the number of elements of a double coset $HgK$ in a finite group always a divisor of $|G|$?

<details>
<summary>Solution</summary>

**Answer.** Orbits $\lbrace H \rbrace$ and $\lbrace (1\,3)H, (2\,3)H \rbrace$. Double cosets $H = \lbrace e, (1\,2) \rbrace$, of size $2$, and $H(1\,3)H = \lbrace (1\,3), (1\,2\,3), (2\,3), (1\,3\,2) \rbrace$, of size $4$. The divisibility is false: $4$ does not divide $6$.

*Orbits.* Label the cosets as in Case 1 of the pair, by the image of $3$: $H \leftrightarrow 3$, $(1\,3)H \leftrightarrow 1$, $(2\,3)H \leftrightarrow 2$. The element $(1\,2)$ acts on labels as $(1\,2)$ acts on points: it fixes $3$ and swaps $1$ and $2$. So $H$ has the two orbits listed.

*Double cosets.* By [[grp.actions.orbits-on-cosets-are-double-cosets]], the double cosets are the unions of the orbits: $HeH = H$ and $H(1\,3)H = (1\,3)H \cup (2\,3)H$. As a check of the size formula: $(1\,3)H(1\,3)^{-1} = \langle (2\,3) \rangle$ meets $H$ in $\lbrace e \rbrace$, so $|H(1\,3)H| = 2 \cdot 2 / 1 = 4$.

*Divisibility.* A double coset $HgK$ is a union of left cosets of $K$ and of right cosets of $H$, so its size is a multiple of $|K|$ and of $|H|$; but it need not divide $|G|$, as $4$ and $6$ show. The double cosets partition $G$ into pieces of unequal sizes, here $6 = 2 + 4$.

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]].

**Where else.** The orbits of $H$ on its own cosets are the main tool of [[grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points]]. The size formula is [[grp.cosets.double-coset-size]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** Put lines from the list in order to prove: *$G/H \cong G/K$ if and only if $H$ and $K$ are conjugate.* Two of the lines do not belong.

- **A.** For the "only if" half, let $f \colon G/H \to G/K$ be an isomorphism of actions, and write $f(H) = aK$.
- **B.** An isomorphism of actions does not change stabilisers, so the stabiliser of $H$ in $G/H$ equals the stabiliser of $aK$ in $G/K$.
- **C.** These two stabilisers are $H$ and $aKa^{-1}$, since the stabiliser of a coset $bL$ in $G/L$ is $bLb^{-1}$.
- **D.** So $H = aKa^{-1}$, and $H$ and $K$ are conjugate.
- **E.** For the "if" half, suppose $H = aKa^{-1}$, and define $f(gH) = gaK$.
- **F.** If $gH = g'H$ then $g'^{-1}g \in H = aKa^{-1}$, so $(g'a)^{-1}(ga) = a^{-1}g'^{-1}ga \in K$ and $gaK = g'aK$: $f$ is well defined.
- **G.** As $f$ is well defined, $f(x \cdot gH) = xgaK = x \cdot f(gH)$: $f$ is equivariant.
- **H.** The same argument with $a^{-1}$ in place of $a$, using $K = a^{-1}Ha$, gives a well-defined map $gK \mapsto ga^{-1}H$ inverse to $f$; so the equivariant map $f$ is an isomorphism.
- **X.** Since $G/H$ and $G/K$ have the same number of points, $H$ and $K$ have the same order, so they are isomorphic.
- **Y.** Since $f$ is a bijection of coset spaces, it sends the coset $H$ to the coset $K$.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D, E, F, G, H, or the two blocks the other way round: E, F, G, H, A, B, C, D. Both are accepted. Lines X and Y do not belong.

A to D prove "only if": B is part 5 of [[grp.actions.stabilisers-under-equivariant-maps]], C is part 4 of [[grp.actions.coset-action]]. E to H prove "if": F is the well-definedness check, G the equivariance, H the inverse. Inside each block the order is forced: A introduces $f$ and $a$, C refers to the two stabilisers named in B, and D uses C; E defines $f$, G uses that $f$ is well defined (F), and H uses that $f$ is equivariant (G). The two halves of an "if and only if" are independent, and each block opens by naming its half and introducing its own $f$ and $a$, with no word such as "conversely" that refers back to the other block; so either may come first.

Line X is beside the point, and both of its steps fail. For infinite groups the first fails: equal index does not give equal order. Even for finite groups the second fails: equal order does not give isomorphic subgroups; in $D_4$, $\langle r \rangle$ is cyclic of order $4$ while $\lbrace e, r^2, s, r^2 s \rbrace$, also of order $4$, has no element of order $4$. And isomorphic subgroups need not give isomorphic actions ([[grp.actions.false-isomorphic-stabilisers-isomorphic-actions]]). Line Y is false: an isomorphism can send $H$ to any coset $aK$ with the right stabiliser. In $D_4$, the automorphism of the corner action sending each corner to the opposite one (Exercise 10(d)) sends the coset $\langle s \rangle$ to $r^2\langle s \rangle$.

**Techniques.** [[tech.check-well-definedness]] (line F).

**Where else.** This is [[grp.actions.coset-actions-isomorphic-iff-conjugate.proof-compare-stabilisers]]. The same comparison of stabilisers proves that an automorphism of $G/H$ comes from the normaliser, in [[grp.actions.automorphisms-of-a-coset-space.proof-right-multiplication-by-the-normaliser]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.09 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 9.** Find:

(a) two faithful transitive actions of $D_4$ on four points that are not isomorphic;
(b) a transitive action of $D_4$ on four points that is not faithful;
(c) a non-abelian group whose only faithful transitive action, up to isomorphism, is its action on itself by left multiplication.

<details>
<summary>Solution</summary>

**Answer.** (a) The actions on the four corners and on the four sides of the square, that is on $D_4/\langle s \rangle$ and $D_4/\langle rs \rangle$. (b) The action on $D_4/\langle r^2 \rangle$. (c) $Q_8$.

(a) Both are faithful and transitive (Exercise 4). They are not isomorphic: the reflection $s = (2\,4)$ fixes the corners $1$ and $3$, but it fixes no side, since it sends the side $\lbrace 1, 2 \rbrace$ to $\lbrace 1, 4 \rbrace$ and $\lbrace 2, 3 \rbrace$ to $\lbrace 4, 3 \rbrace$; isomorphic actions give each element the same number of fixed points ([[grp.actions.stabilisers-under-equivariant-maps]], part 5). Equivalently, $\langle s \rangle$ and $\langle rs \rangle$ are not conjugate.

(b) $\langle r^2 \rangle$ has index $4$ and is normal, so the action on its four cosets is transitive with kernel $\langle r^2 \rangle$ (Case 2 of the pair).

(c) In $Q_8$ every subgroup is normal, so the action on $Q_8/L$ has kernel $L$, and it is faithful only for $L = \lbrace 1 \rbrace$ (Exercise 1). Every transitive action is isomorphic to some $Q_8/L$ ([[grp.actions.transitive-is-coset-action]]), so the only faithful one is the action on $Q_8$ itself. Any abelian group has the same property, which is why the question asks for a non-abelian one; $Q_8$ is the smallest, since the non-abelian groups of order $6$ and $8$ other than $Q_8$, namely $S_3$ and $D_4$, have faithful actions on $3$ and $4$ points.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** Part (a) is a second instance of two transitive actions of one group, on the same number of points, with isomorphic stabilisers, that are not isomorphic; the first is $V_4/\langle a \rangle$ against $V_4/\langle b \rangle$ in [[grp.actions.false-isomorphic-stabilisers-isomorphic-actions]]. For abelian groups, (c) is [[grp.actions.abelian-faithful-transitive-is-regular]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.10 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 10.** Find the number of automorphisms of each of these actions:

(a) $S_3$ acting on itself by left multiplication;
(b) $S_3$ acting on $\lbrace 1, 2, 3 \rbrace$;
(c) $D_4$ acting on $D_4/\langle r^2 \rangle$;
(d) $D_4$ acting on the four corners of the square. In (d), describe the automorphisms.

<details>
<summary>Solution</summary>

**Answer.** (a) $6$. (b) $1$. (c) $4$. (d) $2$: the identity, and the map sending each corner to the opposite corner.

In each case the action is $G/L$ for a subgroup $L$, and by [[grp.actions.automorphisms-of-a-coset-space]] it has $[N_G(L) : L]$ automorphisms.

(a) $L = \lbrace e \rbrace$ and $N_G(L) = S_3$: $6$ automorphisms. They are the maps $x \mapsto xn^{-1}$, right multiplications, which commute with left multiplications by associativity.

(b) The action is $S_3/\langle (1\,2) \rangle$ (the pair). For $a \in S_3$, $a(1\,2)a^{-1} = (a(1)\,a(2))$ ([[grp.actions.eg-conjugacy-class-as-coset-space]]), so $a$ normalises $\langle (1\,2) \rangle$ exactly when $a$ maps $\lbrace 1, 2 \rbrace$ to itself, that is when $a$ fixes $3$. So the normaliser is the stabiliser of $3$, which is $\langle (1\,2) \rangle$ itself: $1$ automorphism. No relabelling of $1, 2, 3$ other than the identity commutes with all of $S_3$.

(c) $\langle r^2 \rangle$ is normal, so $N_G(L) = D_4$ and there are $8/2 = 4$ automorphisms: the maps $gL \mapsto gn^{-1}L$, one for each coset $nL$. They are the right multiplications by the four elements of the group $D_4/\langle r^2 \rangle$.

(d) The corner action is $D_4/\langle s \rangle$. The normaliser of $\langle s \rangle$ is $\lbrace e, r^2, s, r^2 s \rbrace$. Indeed $\langle s \rangle$ is the stabiliser of corner $1$, so $a\langle s \rangle a^{-1}$ is the stabiliser of corner $a(1)$ ([[grp.actions.stabilisers-conjugate]]). The reflection $s = (2\,4)$ fixes corners $1$ and $3$, so these two corners have the stabiliser $\langle s \rangle$, while corners $2$ and $4$ have the stabiliser $\langle r^2 s \rangle = \langle (1\,3) \rangle$. So $a$ normalises $\langle s \rangle$ exactly when $a(1) \in \lbrace 1, 3 \rbrace$; the elements sending $1$ to $1$ are $e, s$, and those sending $1$ to $3$ are $r^2, r^2 s$. So there are $4/2 = 2$ automorphisms. Besides the identity, $\alpha_{r^2}(g\langle s \rangle) = gr^{-2}\langle s \rangle$; on labels, the coset of $g$ is the corner $g(1)$, and it goes to $gr^{-2}(1) = g(3)$. So it sends corner $g(1)$ to $g(3)$, which is the corner opposite $g(1)$ since $g$ is a symmetry. This is the action of $r^2$ itself, which commutes with every element because $r^2$ is central.

**Techniques.** None from the registry. Each part applies the theorem on automorphisms after finding a normaliser.

**Where else.** The antipodal map on the vertices of a cube is the same phenomenon: [[grp.actions.eg-cube-and-its-coset-spaces]]. The count $[N_G(L) : L]$ of cosets fixed by $L$ is [[grp.actions.cosets-fixed-by-a-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.11 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 11.** Let $p$ be a prime and $n \ge 0$. How many actions of the cyclic group $C_p$ on a set of $n$ points are there, up to isomorphism? What is the number for $p = 3$ and $n = 7$?

<details>
<summary>Solution</summary>

**Answer.** $\lfloor n/p \rfloor + 1$. For $p = 3$, $n = 7$: three.

By Lagrange's theorem the subgroups of $C_p$ are $\lbrace e \rbrace$ and $C_p$, so by [[grp.actions.coset-actions-isomorphic-iff-conjugate]] there are two transitive actions: a single fixed point ($C_p/C_p$) and the regular action on $p$ points ($C_p/\lbrace e \rbrace$). In other words every orbit has $1$ or $p$ points, as orbit sizes divide $|C_p|$. By [[grp.actions.decomposition-into-orbits]], an action is determined up to isomorphism by the number $k$ of orbits of size $p$ and the number $m$ of fixed points, and these satisfy $kp + m = n$. Every $k$ with $0 \le k \le \lfloor n/p \rfloor$ occurs, with $m = n - kp$, and different values of $k$ give non-isomorphic actions. So there are $\lfloor n/p \rfloor + 1$.

For $p = 3$, $n = 7$: $k = 0, 1, 2$, giving $7$ fixed points; one orbit of size $3$ and $4$ fixed points; two orbits of size $3$ and one fixed point. In the language of the definition of an isomorphism, these are the conjugacy classes of elements $x \in S_7$ with $x^3 = e$: the cycle types $1^7$, $3 \cdot 1^4$ and $3^2 \cdot 1$.

**Techniques.** [[tech.separate-existence-completeness-distinctness]].

**Where else.** The same listing for $S_3$ is Exercise 15. That an action of a group of order $p$ has orbits of size $1$ or $p$ is the start of [[grp.actions.fixed-point-congruence]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.12 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 12.** Let $H, K \le G$.

(a) Prove that $G = HK$ if and only if $G = KH$.
(b) Deduce that $H$ is transitive on $G/K$ if and only if $K$ is transitive on $G/H$.
(c) In $S_4$, let $K$ be the stabiliser of $4$ and $C = \langle (1\,2\,3\,4) \rangle$. Show that $K$ acts transitively on the six cosets of $C$, and that every stabiliser of this action is trivial.

<details>
<summary>Solution</summary>

(a) Suppose $G = HK$ and let $g \in G$. Then $g^{-1} = hk$ for some $h \in H$, $k \in K$, so $g = k^{-1}h^{-1} \in KH$. So $G \subseteq KH$, and $KH \subseteq G$ always. The converse is the same argument with $H$ and $K$ exchanged.

(b) By part 3 of [[grp.actions.transitive-subgroup-factorisation]], $H$ is transitive on $G/K$ exactly when $G = HK$, and $K$ is transitive on $G/H$ exactly when $G = KH$. By (a) these are the same condition.

(c) $C$ is transitive on $\lbrace 1, 2, 3, 4 \rbrace$, since its generator is a $4$-cycle. The action of $S_4$ on the four points is isomorphic to $S_4/K$ ([[grp.actions.transitive-is-coset-action]]), so $C$ is transitive on $S_4/K$, and by (b) $K$ is transitive on $S_4/C$, which has $24/4 = 6$ points. The stabiliser in $K$ of the coset $gC$ is $K \cap gCg^{-1}$ ([[grp.actions.orbits-on-cosets-are-double-cosets]], part 2). By orbit–stabiliser it has order $6/6 = 1$. So $K \cong S_3$ acts regularly on the six cosets of a cyclic subgroup of order $4$; equivalently $K \cap gCg^{-1} = \lbrace e \rbrace$ for every $g$, which can be seen directly: a conjugate of $C$ is generated by a $4$-cycle, and no non-identity power of a $4$-cycle fixes a point.

**Techniques.** [[tech.frattini-argument]].

**Where else.** Factorisations $G = HK$ with $H \cap K = \lbrace e \rbrace$, as in (c), are the subject of [[grp.products.internal-semidirect-product]] when one factor is normal. The step from a transitive subgroup to a factorisation is [[grp.actions.transitive-subgroup-factorisation.proof-correct-by-a-stabiliser-element]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.13 form=prove marking=judged level=2 check=attacked -->
**Exercise 13.** Let $H, K \le G$ with $[G:H]$ finite, and let $f \colon G/H \to G/K$ be equivariant.

(a) Prove that $f$ is surjective and that $[G:K]$ is finite.
(b) Prove that every fibre $f^{-1}(y)$, for $y \in G/K$, has $[G:H]/[G:K]$ points.
(c) Write $f(H) = aK$. Show that the fibre over $aK$ is the set of cosets $gH$ with $g \in aKa^{-1}$, and deduce again the size found in (b).

<details>
<summary>Solution</summary>

(a) $G/H$ is not empty and $G/K$ is transitive, so $f$ is surjective (Exercise 6(c)). Then $[G:K] = |G/K| \le |G/H| = [G:H]$, which is finite.

(b) Let $y, y' \in G/K$; by transitivity $y' = g \cdot y$ for some $g$. If $f(x) = y$ then $f(g \cdot x) = g \cdot f(x) = y'$, so $x \mapsto g \cdot x$ maps $f^{-1}(y)$ into $f^{-1}(y')$; likewise $x \mapsto g^{-1} \cdot x$ maps $f^{-1}(y')$ into $f^{-1}(y)$, and the two maps are inverse to each other. So all the fibres have the same size $c$. The $[G:K]$ fibres partition $G/H$, so $[G:H] = [G:K] \cdot c$.

(c) By [[grp.actions.maps-between-coset-spaces]], $a^{-1}Ha \le K$ and $f(gH) = gaK$. So $f(gH) = aK$ exactly when $a^{-1}(ga) \in K$, that is $a^{-1}ga \in K$, that is $g \in aKa^{-1}$. The subgroup $L = aKa^{-1}$ contains $H$ (from $a^{-1}Ha \le K$), and the cosets $gH$ with $g \in L$ are the left cosets of $H$ in $L$; there are $[L : H]$ of them. Since $[G:H] = [G:L][L:H]$ ([[grp.cosets.index-multiplicative]]) and $[G:L] = [G:K]$ (conjugate subgroups have the same index, as $g \mapsto aga^{-1}$ carries the cosets of $K$ to those of $L$), the fibre has $[G:H]/[G:K]$ points.

**Techniques.** [[tech.fibres-are-cosets]].

**Where else.** The two-to-one maps of the cube, vertices to diagonals and faces to axes, are cases: [[grp.actions.eg-cube-and-its-coset-spaces]]. Equal fibres by translating with the group is also [[grp.actions.orbit-stabiliser.proof-count-fibres]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.14 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 14.** Let $K \le S_4$ be the stabiliser of the point $4$. How many subgroups $H$ of $S_4$ satisfy $S_4 = HK$? List them by order.

<details>
<summary>Solution</summary>

**Answer.** Nine: $S_4$ (order $24$), $A_4$ (order $12$), the three subgroups of order $8$, the three cyclic subgroups of order $4$, and the normal Klein subgroup $\lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$.

*Reduce to transitivity.* $S_4/K$ is isomorphic to the action on $\lbrace 1, 2, 3, 4 \rbrace$, so by part 3 of [[grp.actions.transitive-subgroup-factorisation]], $S_4 = HK$ exactly when $H$ is transitive on the four points. A transitive $H$ has an orbit of size $4$, and orbit sizes divide $|H|$, so $4$ divides $|H|$: $|H| \in \lbrace 4, 8, 12, 24 \rbrace$.

*Orders $24$ and $12$.* $S_4$ is transitive. The only subgroup of order $12$ is $A_4$ ([[grp.zoo.s4]]), and it is transitive, since it contains $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$, which send $1$ to $2$, $3$, $4$.

*Order $8$.* There are three subgroups of order $8$ ([[grp.zoo.s4]]). Each is transitive: if not, its orbits have sizes dividing $8$ (orbit sizes divide the order of the group, by [[grp.actions.orbit-stabiliser]]) and less than $4$, so at most $2$; they would split the four points into pieces of sizes at most $2$, and it would lie in a group of the form $\mathrm{Sym}(\lbrace a, b \rbrace) \times \mathrm{Sym}(\lbrace c, d \rbrace)$ of order $4$, or in a smaller one.

*Order $4$.* $S_4$ has $6$ four-cycles, $3$ products of two disjoint transpositions and $6$ transpositions. A cyclic subgroup of order $4$ contains two $4$-cycles, so there are $3$ of them, each transitive. A non-cyclic subgroup of order $4$ consists of $e$ and three commuting elements of order $2$. If it contains a transposition $(a\,b)$, the elements of order $2$ commuting with it are $(c\,d)$ and $(a\,b)(c\,d)$ (with $\lbrace c, d \rbrace$ the other two points), so it is $\lbrace e, (a\,b), (c\,d), (a\,b)(c\,d) \rbrace$, with orbits $\lbrace a, b \rbrace$ and $\lbrace c, d \rbrace$: three such subgroups, none transitive. Otherwise it is the normal Klein subgroup, which is transitive. So $4$ of the $7$ subgroups of order $4$ are transitive.

Total: $1 + 1 + 3 + 4 = 9$. The product formula gives the same test: $|HK| = |H| \cdot 6 / |H \cap K|$, which is $24$ exactly when $|H| = 4\,|H \cap K|$. For $H = \langle (1\,2), (3\,4) \rangle$, $H \cap K = \langle (1\,2) \rangle$ and $4 \ne 8$.

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]], [[tech.frattini-argument]].

**Where else.** The non-transitive subgroup $\langle (1\,2), (3\,4) \rangle$ is the witness of [[grp.actions.false-large-subgroup-is-transitive]]. Exercise 12(c) uses one of the nine.

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.15 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 15.** How many actions of $S_3$ on a set of $3$ points are there, up to isomorphism? How many on a set of $6$ points? (Equivalently: how many homomorphisms $S_3 \to S_n$ are there for $n = 3$ and $n = 6$, if two are counted as the same when one is the other followed by conjugation by an element of $S_n$?)

<details>
<summary>Solution</summary>

**Answer.** Three on $3$ points; eight on $6$ points.

By [[grp.actions.eg-transitive-actions-of-s3]], the transitive actions of $S_3$ have $6$, $3$, $2$ and $1$ points, one of each size. By [[grp.actions.decomposition-into-orbits]], an action on $n$ points is determined up to isomorphism by the numbers $a, b, c, d \ge 0$ of orbits of sizes $6, 3, 2, 1$, subject to $6a + 3b + 2c + d = n$, and every solution occurs. The equivalence with homomorphisms is the remark in [[grp.actions.equivariant-map]] on actions on $\lbrace 1, \dots, n \rbrace$.

*$n = 3$.* $(a, b, c, d) = (0, 1, 0, 0)$, $(0, 0, 1, 1)$, $(0, 0, 0, 3)$: the action on $\lbrace 1, 2, 3 \rbrace$; the sign action on two points plus a fixed point; the trivial action.

*$n = 6$.* $a = 1$: $(1, 0, 0, 0)$. $a = 0$, $b = 2$: $(0, 2, 0, 0)$. $b = 1$: $2c + d = 3$, so $(0, 1, 1, 1)$, $(0, 1, 0, 3)$. $b = 0$: $2c + d = 6$, so $c = 3, 2, 1, 0$ with $d = 0, 2, 4, 6$. In all $1 + 1 + 2 + 4 = 8$.

**Techniques.** [[tech.separate-existence-completeness-distinctness]].

**Where else.** The same count for a cyclic group of prime order is Exercise 11. Counting homomorphisms up to conjugation is the first step of [[tech.classify-actions-up-to-equivalence]] for semidirect products.

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.16 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 16.** Let $G$ act on $X$ and let $\alpha$ be an automorphism of $G$. Define $g \ast x = \alpha(g) \cdot x$.

(a) Prove that $\ast$ is an action of $G$ on $X$. Call it $X^\alpha$.
(b) Prove that if $\alpha$ is inner, $\alpha(g) = aga^{-1}$ for a fixed $a$, then $X^\alpha \cong X$.
(c) Prove that $(G/H)^\alpha \cong G/\alpha^{-1}(H)$ for every $H \le G$.
(d) In $V_4 = \lbrace e, a, b, c \rbrace$ let $\alpha$ exchange $a$ and $b$ and fix $c$. Show that $(V_4/\langle a \rangle)^\alpha$ is not isomorphic to $V_4/\langle a \rangle$.

<details>
<summary>Solution</summary>

(a) $e \ast x = \alpha(e) \cdot x = e \cdot x = x$, and $g \ast (k \ast x) = \alpha(g) \cdot (\alpha(k) \cdot x) = (\alpha(g)\alpha(k)) \cdot x = \alpha(gk) \cdot x = (gk) \ast x$, since $\alpha$ is a homomorphism.

(b) Let $f(x) = a^{-1} \cdot x$, a bijection of $X$ with inverse $x \mapsto a \cdot x$. As a map from $X^\alpha$ to $X$ it is equivariant: $f(g \ast x) = a^{-1} \cdot (aga^{-1} \cdot x) = (ga^{-1}) \cdot x = g \cdot (a^{-1} \cdot x) = g \cdot f(x)$.

(c) $(G/H)^\alpha$ is transitive, because $\alpha(g)$ runs over all of $G$ as $g$ does and $G$ is transitive on $G/H$. The stabiliser of the point $H$ is $\lbrace g : \alpha(g)H = H \rbrace = \lbrace g : \alpha(g) \in H \rbrace = \alpha^{-1}(H)$. By [[grp.actions.transitive-is-coset-action]], $(G/H)^\alpha \cong G/\alpha^{-1}(H)$.

(d) $\alpha$ is an automorphism, because it permutes the three elements of order $2$ and the product of any two of them is the third. Here $\alpha^{-1} = \alpha$, so by (c) the twisted action is isomorphic to $V_4/\langle b \rangle$, whose kernel is $\langle b \rangle$, while the kernel of $V_4/\langle a \rangle$ is $\langle a \rangle$. Isomorphic actions have the same kernel, so the two are not isomorphic. Since $V_4$ is abelian, its only inner automorphism is the identity, in agreement with (b).

So inner automorphisms never change an action up to isomorphism, and outer ones can; for coset spaces (c) agrees with [[grp.actions.coset-actions-isomorphic-iff-conjugate]], since for inner $\alpha$ the subgroup $\alpha^{-1}(H) = a^{-1}Ha$ is conjugate to $H$.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]].

**Where else.** Carrying an action along a bijection is [[grp.actions.right-cosets-need-the-inverse.proof-transport-along-inversion]]. The inner automorphisms are [[grp.homs.inner-automorphisms]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.17 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 17.** Let $H, K \le G$ and let $G$ act on $G/H \times G/K$ by $g \cdot (aH, bK) = (gaH, gbK)$.

(a) Prove that the orbits of this action correspond to the double cosets $HcK$, the orbit of $(aH, bK)$ corresponding to $Ha^{-1}bK$.
(b) For $G = S_3$ and $H = K = \langle (1\,2) \rangle$, find the orbits and their sizes.
(c) Let $[G:H] \ge 2$. Show that $G$ is transitive on the set of ordered pairs of distinct points of $G/H$ if and only if $G$ has exactly two double cosets $HgH$.

<details>
<summary>Solution</summary>

(a) *Well defined.* If $(a'H, b'K) = g \cdot (aH, bK)$, then $a' = gah$ and $b' = gbk$ for some $h \in H$, $k \in K$, so $a'^{-1}b' = h^{-1}a^{-1}bk \in Ha^{-1}bK$, and $Ha'^{-1}b'K = Ha^{-1}bK$. Also the coset names $a$ and $b$ may be changed within their cosets, which changes $a^{-1}b$ only by such factors $h$ and $k$. So the double coset depends only on the orbit. *Surjective.* $(H, cK)$ goes to $HcK$. *Injective.* Every orbit contains a point with first coordinate $H$: apply $a^{-1}$ to $(aH, bK)$ to get $(H, a^{-1}bK)$. Two points $(H, cK)$ and $(H, c'K)$ lie in one orbit exactly when some $g$ has $gH = H$ and $gcK = c'K$, that is some $h \in H$ has $hcK = c'K$: the cosets $cK$ and $c'K$ are in one orbit of $H$ on $G/K$. By [[grp.actions.orbits-on-cosets-are-double-cosets]] that happens exactly when $HcK = Hc'K$.

(b) By the pair, $S_3/H$ is the action on $\lbrace 1, 2, 3 \rbrace$, so the action is on the $9$ ordered pairs of points. The three pairs $(i, i)$ form one orbit and the six pairs $(i, j)$ with $i \ne j$ form another, because $S_3$ can send any ordered pair of distinct points to any other. Sizes $3$ and $6$. There are two double cosets, $H$ and $H(1\,3)H$ (Exercise 7), as (a) predicts.

(c) The pairs $(x, x)$ form one orbit, since $G$ is transitive on $G/H$; it corresponds to the double coset $HeH = H$. The other pairs, which exist because $[G:H] \ge 2$, form one orbit or several, and $G$ is transitive on them exactly when they form one. By (a) that is exactly when there is one double coset besides $H$.

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]].

**Where else.** The orbit count in (a) for $H = K$ is the number of orbits of $H$ on its own cosets, used in [[grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points]]. The counting formula for double cosets is [[grp.cosets.double-coset-counting]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.18 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 18.** Take one subgroup of $S_3$ from each conjugacy class: $1 = \lbrace e \rbrace$, $C_2 = \langle (1\,2) \rangle$, $C_3 = A_3$ and $S_3$.

(a) For each pair $L, K$ of these, compute the number of points of $S_3/K$ fixed by every element of $L$. Arrange the sixteen numbers in a table with a row for each $L$ and a column for each $K$.
(b) Describe the pattern: which entries are zero, and what are the diagonal entries?
(c) Show that an action $X$ of $S_3$ on a finite set is determined up to isomorphism by the four numbers $|X^L|$.
(d) Is it determined by the three numbers $|X^L|$ for $L = 1, C_2, C_3$, that is, by the number of points fixed by each element? Investigate.

<details>
<summary>Solution</summary>

(a) By [[grp.actions.maps-between-coset-spaces]], $|(S_3/K)^L|$ is the number of cosets $aK$ with $a^{-1}La \le K$. With columns $K = 1, C_2, C_3, S_3$:

| $L$ | $K = 1$ | $K = C_2$ | $K = C_3$ | $K = S_3$ |
|---|---|---|---|---|
| $1$ | $6$ | $3$ | $2$ | $1$ |
| $C_2$ | $0$ | $1$ | $0$ | $1$ |
| $C_3$ | $0$ | $0$ | $2$ | $1$ |
| $S_3$ | $0$ | $0$ | $0$ | $1$ |

The first row counts the points. In the row of $C_2$: $(1\,2)$ fixes one of the three points of $S_3/C_2$, by the pair; it moves both cosets of $C_3$, being odd; and it fixes no element of $S_3/1 = S_3$. In the row of $C_3$: a $3$-cycle fixes no point of $\lbrace 1, 2, 3 \rbrace$, and $C_3$ is normal, so it fixes both of its own cosets.

(b) An entry is non-zero exactly when $L$ lies in a conjugate of $K$ ([[grp.actions.maps-between-coset-spaces]], part 3), so with the subgroups listed by increasing order, every entry below the diagonal is zero: the table is triangular. The diagonal entry for $K$ counts the cosets $aK$ with $a^{-1}Ka \le K$; as $a^{-1}Ka$ has the same finite order as $K$, this says $a^{-1}Ka = K$, that is $a \in N_{S_3}(K)$. So the diagonal entry is the number of cosets of $K$ inside $N_{S_3}(K)$, which is $[N_{S_3}(K) : K]$ (the same count is [[grp.actions.cosets-fixed-by-a-subgroup]] in a later lesson): $6, 1, 2, 1$. None is zero.

(c) By [[grp.actions.decomposition-into-orbits]], $X \cong a \cdot S_3/1 \sqcup b \cdot S_3/C_2 \sqcup c \cdot S_3/C_3 \sqcup d \cdot S_3/S_3$ for whole numbers $a, b, c, d$, and $X$ is determined by them. A point of a disjoint union is fixed by $L$ exactly when it is fixed in its piece, so each number $|X^L|$ is a weighted sum along the row of $L$ in the table, with weights $a, b, c, d$:

$$|X^{S_3}| = d, \quad |X^{C_3}| = 2c + d, \quad |X^{C_2}| = b + d, \quad |X^{1}| = 6a + 3b + 2c + d .$$

Read from the first equation to the last, these give $d$, then $c$, then $b$, then $a$. Because the table is triangular with non-zero diagonal, the four numbers $|X^L|$ determine $a, b, c, d$, and so determine $X$.

(d) No. Without the equation for $S_3$, the system $6a + 3b + 2c + d = 0$, $b + d = 0$, $2c + d = 0$ has the non-zero solution $(a, b, c, d) = (-1, 2, 1, -2)$. Splitting it into its positive and negative parts gives two actions on $8$ points:

$$X = 2 \cdot S_3/C_2 \sqcup S_3/C_3, \qquad Y = S_3/1 \sqcup 2 \cdot S_3/S_3 .$$

In both, $e$ fixes $8$ points, a transposition fixes $2$ (one in each copy of $S_3/C_2$, against the two single points), and a $3$-cycle fixes $2$ (the two cosets of $C_3$, against the two single points). But $X$ has orbits of sizes $3, 3, 2$ and $Y$ of sizes $6, 1, 1$.

What else a reader might find: the same argument works for every finite group $G$. List one subgroup from each conjugacy class in order of size; the table of numbers $|(G/K)^L|$ is triangular with diagonal entries $[N_G(K) : K]$, so the numbers $|X^L|$, one for each class of subgroups, always determine $X$. The question is how many of the subgroups are needed. For $S_3$ and for $V_4$ ([[grp.actions.false-equal-fixed-point-counts-isomorphic]]) the cyclic subgroups are not enough; for cyclic groups they are, because every subgroup is cyclic (Exercise 19).

**Techniques.** [[tech.tabulate-and-guess]], [[tech.interpret-the-fixed-points]].

**Where else.** The witness of [[grp.actions.false-equal-fixed-point-counts-isomorphic]] is the same construction for $V_4$. Counting the points fixed by a subgroup as the cosets it fixes is also [[grp.actions.p-subgroup-normaliser-congruence.proof-fixed-cosets]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.actions-on-cosets.19 form=prove marking=judged level=4 check=attacked -->
**Exercise 19.** Let $G$ be a finite cyclic group, and let $X$ and $Y$ be finite sets on which $G$ acts, such that every $g \in G$ fixes as many points of $X$ as of $Y$. Prove that $X \cong Y$.

<details>
<summary>Solution</summary>

*Step 1: from elements to subgroups.* Every subgroup $L$ of $G$ is cyclic ([[grp.foundations.subgroups-of-cyclic]]); write $L = \langle \ell \rangle$. A point fixed by $\ell$ is fixed by every power of $\ell$, so $X^L$ is the set of points fixed by $\ell$. Hence $|X^L| = |Y^L|$ for every subgroup $L$.

*Step 2: count by exact stabiliser.* For a subgroup $D$, let $n_X(D)$ be the number of points of $X$ whose stabiliser is exactly $D$. A point is fixed by $L$ exactly when $L$ lies in its stabiliser, so

$$|X^L| = \sum_{D \ge L} n_X(D) ,$$

the sum over the subgroups $D$ containing $L$, and the same for $Y$.

*Step 3: invert, from the top down.* Show $n_X(D) = n_Y(D)$ by induction on $[G:D]$. If $[G:D] = 1$, then $D = G$ and $n_X(G) = |X^G| = |Y^G| = n_Y(G)$. In general, $n_X(D) = |X^D| - \sum_{D' > D} n_X(D')$, the sum over subgroups strictly containing $D$, which have smaller index; by induction the terms agree with those for $Y$, and $|X^D| = |Y^D|$, so $n_X(D) = n_Y(D)$.

*Step 4: from points to orbits.* $G$ is abelian, so the stabiliser is the same at every point of an orbit: $G_{g \cdot x} = gG_xg^{-1} = G_x$ ([[grp.actions.stabilisers-conjugate]]). An orbit whose points have stabiliser $D$ has $[G:D]$ points, so $X$ has $n_X(D)/[G:D]$ orbits of type $G/D$, and $Y$ has the same number. In an abelian group each conjugacy class of subgroups is a single subgroup, so by part 3 of [[grp.actions.decomposition-into-orbits]], $X \cong Y$.

Steps 2 to 4 hold for every finite abelian group, given the numbers $|X^L|$ for all subgroups $L$. Only Step 1 uses that $G$ is cyclic, and it cannot be dropped: in $V_4$ the subgroup $V_4$ is not generated by one element, and [[grp.actions.false-equal-fixed-point-counts-isomorphic]] gives two non-isomorphic actions with the same counts for each element.

**Techniques.** None from the registry. The solution inverts a triangular system of counts by induction from the largest subgroup down, after turning the counts for elements into counts for subgroups.

**Where else.** The triangular table is Exercise 18 for $S_3$. Classifying actions of a cyclic group of prime order directly is Exercise 11.

</details>

## Techniques in this lesson

**[[tech.act-on-cosets]]: let $G$ act on the cosets of a subgroup; the kernel is the core, and every transitive action is of this kind.** It is the subject of the lesson: [[grp.actions.coset-action]] sets it up and [[grp.actions.transitive-is-coset-action]] shows that nothing is lost by using it. Used in Exercise 4 to list the transitive actions of $D_4$. Where else: [[grp.actions.n-factorial]]; [[grp.actions.smallest-prime-index]]; [[grp.permutations.cayley]] (the case $H = \lbrace e \rbrace$).

**[[tech.check-well-definedness]]: when a rule is defined through a representative, take two representatives and compare.** Used in Proof A of [[grp.actions.coset-action]], Proof A of [[grp.actions.right-cosets-need-the-inverse]] (and its failure for $Hga$), Proof A of [[grp.actions.coset-actions-isomorphic-iff-conjugate]], part 1 of the proof of [[grp.actions.maps-between-coset-spaces]], and in Exercises 3 and 8. Proof B of [[grp.actions.coset-action]] shows a way round it: define the rule on sets, where no choice is made. Where else: [[grp.cosets.quotient-group]]; [[grp.actions.quotient-acts-faithfully.proof-let-the-quotient-act]].

**[[tech.turn-coset-equality-into-membership]]: rewrite $aH = bH$ as $b^{-1}a \in H$.** Every computation of a stabiliser in this lesson does it: $gaH = aH$ becomes $a^{-1}ga \in H$. Used in Exercise 3. Where else: [[grp.actions.transporter-is-coset]]; [[grp.cosets.coset]].

**[[tech.combine-all-conjugates]]: intersect all the conjugates of a subgroup to get a normal one.** The kernel of the coset action is that intersection (part 5 of [[grp.actions.coset-action]]); used in Exercise 4 to find which actions of $D_4$ are faithful. Where else: [[grp.cosets.core]]; [[grp.actions.n-factorial]].

**[[tech.show-normal-as-a-kernel]]: prove a subgroup normal by exhibiting a homomorphism of which it is the kernel.** Used in Proof C of [[grp.actions.coset-action]], where the kernel of $\mu$ is normal before anything is known about it. Where else: [[grp.homs.kernel-normal]]; [[grp.permutations.alternating-group]].

**[[tech.interpret-the-fixed-points]]: say what a fixed point means in the group.** A coset $aK$ fixed by $H$ means $a^{-1}Ha \le K$, and that is what an equivariant map out of $G/H$ needs ([[grp.actions.maps-between-coset-spaces]]); the same reading gives the automorphisms ([[grp.actions.automorphisms-of-a-coset-space]]). Used in Exercise 18, where the table of fixed points is read as a table of inclusions. Where else: [[grp.actions.cosets-fixed-by-a-subgroup]]; [[grp.actions.p-subgroup-normaliser-congruence]].

**[[tech.restrict-the-action-to-a-subgroup]]: let only a subgroup act.** The orbits of $H$ on $G/K$ are the double cosets ([[grp.actions.orbits-on-cosets-are-double-cosets]]), and a subgroup is transitive when it factorises $G$ ([[grp.actions.transitive-subgroup-factorisation]]). Used in Exercises 7, 14 and 17. Where else: [[grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points]]; [[grp.sylow.conjugacy]].

**[[tech.frattini-argument]]: when a subgroup is transitive, correct any element of $G$ by a stabiliser element, which gives $G = HG_x$.** It is Proof A of [[grp.actions.transitive-subgroup-factorisation]]. Used in Exercises 12 and 14, where a factorisation is turned into transitivity and back. Where else: [[grp.sylow.frattini-argument]]; [[x.grp.actions.transitive-and-regular.16]].

**[[tech.transport-structure-along-an-isomorphism]]: carry a structure across a bijection instead of building it again.** Used in Proof B of [[grp.actions.right-cosets-need-the-inverse]], where the action on right cosets is the action on left cosets carried along inversion, and in Exercise 16, where an action is twisted by an automorphism of $G$. Where else: [[grp.homs.inner-automorphisms]]; [[grp.actions.stabilisers-conjugate]].

**[[tech.fibres-are-cosets]]: show that the fibres of a map are translates of one another, so all have one size.** Used in Exercise 13, where the fibres of an equivariant map between coset spaces are the cosets of $H$ in a conjugate of $K$. Where else: [[grp.actions.orbit-stabiliser.proof-count-fibres]]; [[grp.homs.first-isomorphism]].

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion and let a count give equality.** Used in Proof B of [[grp.actions.transitive-subgroup-factorisation]], where $H \cdot x \subseteq G \cdot x$ is an equality exactly when $|HG_x| = |G|$. Where else: [[x.grp.actions.subgroups-and-subsets.01]]; [[grp.cosets.index-two-normal]].

**[[tech.separate-existence-completeness-distinctness]]: split a classification into a list, a proof that every case is on the list, and a proof that no two are the same.** [[grp.actions.coset-actions-isomorphic-iff-conjugate]], part 3, is such a classification of transitive actions, and [[grp.actions.decomposition-into-orbits]] extends it to all actions. Used in Exercises 11 and 15. Where else: [[grp.actions.eg-transitive-actions-of-s3]]; [[grp.abelian.finite-structure]].

**[[tech.search-the-small-groups-first]]: test a statement on $S_3$, $D_4$, $Q_8$ and the other small groups.** Used in Exercises 2 and 9. Every witness of a false statement in this lesson comes from $C_2$, $V_4$, $S_3$, $D_4$, $A_4$ or $S_4$. Where else: [[grp.zoo.counterexamples]]; [[x.grp.actions.subgroups-and-subsets.03]].

**[[tech.tabulate-and-guess]]: compute a quantity for all small cases, tabulate, and look for the pattern.** Used in Exercise 18, where the table of fixed points turns out triangular. Where else: [[x.grp.actions.subgroups-and-subsets.16]].

Exercises 1, 5, 6, 10 and 19 use none of these techniques; each says so in its solution, with what it does instead.

## Connections

- **What the results use.** The action on cosets uses only the criterion for two cosets to be equal ([[grp.cosets.coset]]) and the general facts about an action from the earlier lessons: the kernel is the intersection of the stabilisers ([[grp.actions.kernel-is-intersection-of-stabilisers]]), and stabilisers along an orbit are conjugate ([[grp.actions.stabilisers-conjugate]]). The identification of the kernel with the largest normal subgroup inside $H$ is [[grp.cosets.core]]. The theorem that every transitive action is a coset action is the coset proof of the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]) with equivariance added. The automorphisms of $G/H$ are counted by the normaliser ([[grp.cosets.normaliser]]), and the orbits of a subgroup on $G/K$ are the double cosets of [[grp.cosets.double-coset]], with the size formula [[grp.cosets.double-coset-size]].
- **What uses them.** The $n!$ theorem ([[grp.actions.n-factorial]]) and everything in [[lesson.grp.actions.n-factorial]] start from part 5 of [[grp.actions.coset-action]]. The fixed-point congruence for groups of prime power order, applied to a subgroup acting on its own cosets, counts the fixed cosets as in [[grp.actions.maps-between-coset-spaces]] ([[grp.actions.p-subgroup-normaliser-congruence]]). The Frattini argument ([[grp.sylow.frattini-argument]]) is [[grp.actions.transitive-subgroup-factorisation]] for a normal subgroup acting on its Sylow subgroups. The projective linear groups start from the action of $GL_2$ on lines as a coset space ([[grp.actions.eg-lines-in-the-plane]], [[grp.linear.projective-groups]]).
- **What they generalise and specialise.** For $H = \lbrace e \rbrace$ the coset action is the action of $G$ on itself, which is Cayley's theorem ([[grp.permutations.cayley]]); for $H$ normal it is the action of the group $G/H$ on itself, pulled back along $G \to G/H$. A conjugacy class is a coset space of a centraliser ([[grp.actions.eg-conjugacy-class-as-coset-space]]), and the set of conjugates of a subgroup is a coset space of its normaliser ([[grp.actions.number-of-conjugates]]). [[grp.actions.decomposition-into-orbits]] refines [[grp.actions.decomposition-into-transitive-actions]] by naming each piece.
- **What they are easily confused with.** The kernel of the coset action is the core of $H$, not $H$; left multiplication does not act on right cosets; isomorphic subgroups do not give isomorphic actions, conjugate ones do; an isomorphism of actions need not be unique; equal fixed-point counts for every element do not make actions isomorphic, although counts for every subgroup do (Exercise 18); there need be no equivariant map between two transitive actions; a group need not act transitively on $d$ points for each divisor $d$ of its order; and a subgroup can be large without being transitive. Each is a false statement above with a witness.
- **Outside group theory.** The classification of transitive actions by conjugacy classes of subgroups has the same shape as the classification of connected covering spaces of a space by conjugacy classes of subgroups of its fundamental group; no link was checked in detail for this lesson, and none is recorded in the front matter.

## Check record

**Round 1.** On 5 December 2026 one attacker, given only this file, read every unit, re-derived the proofs and solutions, and recomputed with its own script the subgroups, classes, cores and normalisers of $D_4$ and $S_3$ used in Exercises 4, 9 and 10, the answer to Exercise 14, the intersections of Exercise 12(c), the product set of the false statement on large subgroups, the table of Exercise 18, the claims about the cube and the lines in $GL_2(\mathbb{F}_p)$ for $p = 2, 3, 5$. All of its numbers agreed with the lesson, and it found the witnesses of all eight false statements correct. It raised 16 objections: 1 error, 2 gaps, 4 unclear, 9 nits. No proof, stated answer or witness was found wrong; the error is in a remark after a proof and in the matching front-matter connection. Each objection was checked again by the writer (the counterexample of objection 1 and the new claims are asserted by the script) and all 16 were accepted and fixed. None is open and no unit is disputed.

**The objections of round 1, and what was done about each.**

1. [[grp.actions.automorphisms-of-a-coset-space.proof-right-multiplication-by-the-normaliser]] (the remark after the proof) and the front-matter connection to [[grp.actions.cosets-fixed-by-a-subgroup]], error. The remark said that the cosets $bH$ fixed by $H$ are the cosets of $H$ in $N_G(H)$, and read as a general claim. A coset $bH$ is fixed by $H$ exactly when $b^{-1}Hb \le H$, which for infinite $H$ of infinite index is weaker than $b \in N_G(H)$. Checked with the attacker's witness: in the group of maps $x \mapsto 2^k x + c$ of $\mathbb{Z}[1/2]$, with $H$ the integer translations and $b(x) = x/2$, $b^{-1}t_n b = t_{2n}$, so $bH$ is fixed by $H$ and $b \notin N_G(H)$. Fixed: the remark now separates equivariant maps $G/H \to G/H$ (the $b$ with $b^{-1}Hb \le H$) from automorphisms ($b \in N_G(H)$), says that the two agree when $H$ is finite or of finite index and why, gives the witness, and shows that $gH \mapsto gbH$ is then not injective ($t_{1/2}H$ and $H$ have the same image). The theorem and its proof were right and are unchanged; the proof gets $b \in N_G(H)$ from injectivity. The connection is now `same-idea-as`, with "is determined by" in place of the garbled "is fixed by", and says when the fixed cosets are the cosets in $N_G(H)$. The other units that cite fixed cosets (Exercises 10 and 18, [[grp.actions.false-isomorphism-of-actions-is-unique]]) are about finite groups and needed no change. The script asserts the witness on a window of the group.
2. Front matter `assumes`, gap. Several results were used without being proved or assumed. Fixed: [[grp.cosets.lagrange]], [[grp.actions.orbits-partition]], [[grp.cosets.index-two-normal]] and [[grp.foundations.subgroups-of-cyclic]] are now in `assumes`, each with a reason. [[grp.actions.number-of-conjugates]] and [[grp.actions.cosets-fixed-by-a-subgroup]] belong to `07-subgroups-and-subsets.md`, which comes after this lesson on the cluster's route, so they were not added to `assumes`; instead the units that used them now argue directly. The cube example finds $N_G(V)$ as the stabiliser of the diagonal through $v$, from $aVa^{-1} = G_{av}$. Exercise 10(b) finds the normaliser of $\langle (1\,2) \rangle$ from $a(1\,2)a^{-1} = (a(1)\,a(2))$, and 10(d) the normaliser of $\langle s \rangle$ from the stabilisers of the corners. Exercise 18(b) gets the diagonal entries from part 3 of [[grp.actions.maps-between-coset-spaces]] and a comparison of orders. Each still names the later unit as a cross-reference. The exercise of a later lesson in Proof B of [[grp.actions.coset-action]] is now marked as an aside that the proof does not rely on. In Exercise 4 the citation of the zoo unit for $D_4$ was dropped and the list of ten subgroups is now derived in the solution from Lagrange's theorem and $sr^j = r^{-j}s$; the reason for [[grp.zoo.dn]] says so. The citation of [[grp.actions.eg-reflection-subgroups-of-dihedral]] there is now marked as a cross-reference to a later lesson, since the solution derives the fact itself.
3. [[grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points]] (the paragraph comparing the two proofs), unclear. It said the injectivity step of Proof B also proves the theorem on isomorphic coset spaces and the theorem on automorphisms; those proofs use the converse comparison (an injective equivariant map keeps stabilisers). Fixed: the paragraph now states the step of Proof B and says that the converse comparison is what proves the "only if" half of [[grp.actions.coset-actions-isomorphic-iff-conjugate]] and the surjectivity in [[grp.actions.automorphisms-of-a-coset-space]].
4. [[x.grp.actions.actions-on-cosets.08]], unclear. The rule-marked answer accepted only the order "only if, then if", though the other order of the two blocks is an equally good proof; and the solution did not say that line X fails for finite groups too. Fixed: both block orders are now accepted and stated. Lines C, G and H were reworded so that each refers to the line before it ("These two stabilisers", "As $f$ is well defined", "the equivariant map $f$"), which forces the order inside each block, and the solution says so. The solution now adds that equal order does not give isomorphic subgroups: $\langle r \rangle$ and $\lbrace e, r^2, s, r^2 s \rbrace$ in $D_4$.
5. [[grp.actions.coset-action.proof-kernel-is-largest-normal-subgroup-inside]] (the paragraph comparing the proofs), unclear. The sentence on how Proof C generalises mixed "any action" with "a transitive action", and a normal subgroup fixing one point of a non-transitive action need not lie in the kernel. Fixed: the paragraph now states the two facts separately, gives the reason for the transitive one, and gives the attacker's witness ($S_3$ on $\lbrace 1, 2, 3 \rbrace$ with one extra fixed point, where $A_3$ fixes the extra point and the kernel is trivial). It also now says that Proof C re-proves the half of [[grp.cosets.core]] only together with Proof A.
6. [[x.grp.actions.actions-on-cosets.18]], part (c), unclear. "Sums along the columns" was wrong: $|X^L|$ is a weighted sum along the row of $L$, with weights $a, b, c, d$, as the displayed equations show. Fixed in those words.
7. [[grp.actions.pair-cosets-of-s3-and-d4]], Case 2, nit. "Each element other than $e$ and $r^2$ swaps the cosets in two pairs" needed also that such an element fixes no coset. Fixed: the text now says that, $Z$ being normal, every coset has stabiliser $Z$, so an element outside $Z$ fixes no coset; the script asserts this.
8. [[grp.actions.eg-cube-and-its-coset-spaces]], the automorphisms paragraph, nit. "Moves every vertex off the other three diagonals" was hard to parse. Fixed: "a rotation of order $3$ about the diagonal through $v$ fixes only the two vertices on that diagonal, so a vertex on another diagonal has a different stabiliser". The paragraph was also rewritten for objection 2; the script asserts the new claims.
9. [[grp.actions.false-equal-fixed-point-counts-isomorphic]], nit. The averaging that gives the number of orbits needs $G$ finite, which the statement did not say. Fixed: the statement is now about a finite group $G$ acting on finite sets, and the remark says where finiteness is used. The witness is unchanged.
10. [[grp.actions.coset-actions-isomorphic-iff-conjugate]], part 3, nit. "If $G$ is finite" was not needed. Fixed in the statement and in part 3 of [[grp.actions.coset-actions-isomorphic-iff-conjugate.proof-compare-stabilisers]], which now says why the index is well defined on a conjugacy class.
11. Front matter, the reason for [[grp.actions.stabilisers-conjugate]], nit. It credited the factorisation through a transitive subgroup, whose proofs do not use it. Fixed: the reason now names the units that do.
12. Front-matter connection to [[grp.cosets.double-coset-size]], nit. "Cosets of $H$ meet $gKg^{-1}$ in $H$" was garbled. Fixed: "cosets of $H \cap gKg^{-1}$ in $H$".
13. [[grp.actions.coset-action.proof-orbit-of-the-translation-action]], nit. Part 2 was read off from "this is an action" through [[grp.actions.permutation-representation]], which was not in *Uses*. Fixed: added, with what it gives.
14. [[x.grp.actions.actions-on-cosets.14]], the paragraph on order $8$, gap. The pattern of orbits $3 + 1$ was not excluded. Fixed: the solution now says that the orbits of a subgroup of order $8$ have sizes dividing $8$ ([[grp.actions.orbit-stabiliser]]) and less than $4$, so at most $2$. The answer is unchanged.
15. [[x.grp.actions.actions-on-cosets.09]], *Where else*, nit. It called part (a) a second instance after the cube, whose five actions all have different sizes. Fixed: the first instance named is now $V_4/\langle a \rangle$ against $V_4/\langle b \rangle$ from [[grp.actions.false-isomorphic-stabilisers-isomorphic-actions]].
16. This record, the paragraph on the script, nit. It said the script asserts the answers to Exercises 2, 5 and 6, whose true parts 2(a), 2(c), 6(b) and 6(c) are general statements that a script can only test on examples. Fixed: the paragraph below now says which answers are asserted outright and which general parts are only tested on examples.

**Changed after round 1.** The text of fifteen units changed: [[grp.actions.pair-cosets-of-s3-and-d4]], [[grp.actions.coset-action.proof-orbit-of-the-translation-action]], [[grp.actions.coset-action.proof-kernel-is-largest-normal-subgroup-inside]] (the paragraph comparing the proofs), [[grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points]] (the paragraph comparing the proofs), [[grp.actions.coset-actions-isomorphic-iff-conjugate]], [[grp.actions.coset-actions-isomorphic-iff-conjugate.proof-compare-stabilisers]], [[grp.actions.automorphisms-of-a-coset-space.proof-right-multiplication-by-the-normaliser]] (the remark after it), [[grp.actions.eg-cube-and-its-coset-spaces]], [[grp.actions.false-equal-fixed-point-counts-isomorphic]], and Exercises 4, 8, 9, 10, 14 and 18; so did the front matter and this record. These changes were examined in round 2.

**Round 2.** Later on 5 December 2026 a fresh attacker, not the one of round 1, was given this file and asked to examine the fifteen units changed in round 1, the remark with the witness in $\mathbb{Z}[1/2]$, the front matter and this Check record. It re-derived the proofs and solutions in that scope and recomputed with its own script the $30$ subgroups of $S_4$ and the nine with $S_4 = HK$ (of orders $4, 4, 4, 4, 8, 8, 8, 12, 24$), the ten subgroups of $D_4$ in eight conjugacy classes, exactly three of the classes with trivial core (subgroups of orders $1$, $2$, $2$), and the conjugations $b^{-1}t_n b = t_{2n}$, $bt_nb^{-1} = t_{n/2}$ and $b^{-1}t_{1/2}b = t_1$ in the affine group of $\mathbb{Z}[1/2]$. It found the witness of the remark after the proof on automorphisms correct, the proof of that theorem valid with no finiteness, all 16 fixes of round 1 present in the text, the counts $1/2/4/9$ in agreement with the list, and the list of fifteen changed units accurate. It found no error and no gap, and every concrete claim it recomputed agreed with the lesson. It raised 5 objections: 0 errors, 0 gaps, 1 unclear, 4 nits. All 5 were checked against the text by the writer, found correct, and fixed. None is open and no unit is disputed.

**The objections of round 2, and what was done about each.**

1. [[x.grp.actions.actions-on-cosets.08]], unclear. The solution accepted both block orders, but line E began "Conversely", which refers back to the "only if" block, so the order E to H, then A to D, opened with a word that refers to nothing; the accepted set did not match what the lines say. Fixed: line A now opens by naming the "only if" half and line E by naming the "if" half, and "Conversely" is gone, so each block names its half and introduces its own $f$ and $a$. Both orders stay accepted, and the solution now gives this as the reason.
2. [[grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points]] (the paragraph comparing the proofs), nit. "Proof A needs nothing from this lesson" overlooked its last sentence, which proves the converse clause from parts 3 and 4 of [[grp.actions.coset-action]]. Fixed: the sentence now makes that exception and says that Proof B uses three other results of this lesson.
3. [[grp.actions.coset-action.proof-orbit-of-the-translation-action]], nit. Headed "Proof B of parts 1 to 4", it proved part 4 only by referring to Proof A. Fixed: the heading is kept and part 4 is now computed with sets: $yH = H$ exactly when $y \in H$ (proved in the line), so $g(aH) = aH$ exactly when $a^{-1}gaH = H$, that is $a^{-1}ga \in H$.
4. [[grp.actions.pair-cosets-of-s3-and-d4]], Case 2, nit. The sentence added for objection 7 of round 1 used the stabiliser formula $aZa^{-1}$, which the reader is asked to find in the Prompt and which is derived only in the hidden answer and in part 4 of [[grp.actions.coset-action]]. Fixed: that wording was replaced by an argument in place, from the fact the paragraph has already stated, that $r^2$ commutes with every element: $g$ fixes $aZ$ exactly when $a^{-1}ga \in Z$, and since conjugation fixes both elements of $Z$ this holds exactly when $g \in Z$. The claim is unchanged and the script still asserts it.
5. Front matter, `assumes`, nit. Three reasons understated or misdescribed the uses. (a) The reason for [[grp.cosets.index-two-normal]] named only Exercise 1, though Exercise 4 uses that the subgroups of order $4$ of $D_4$ are normal. Fixed: the reason names Exercise 4, and Exercise 4 now cites the unit at that step. (b) The reason for [[grp.zoo.s4]] said that Exercise 14 takes the subgroups of order $4$ from the zoo, but the solution finds them itself. Fixed: the reason now names only the three subgroups of order $8$ and the one of order $12$. (c) The reason for [[grp.actions.orbit-stabiliser]] named Proof A of [[grp.actions.transitive-is-coset-action]], which does not cite it, and omitted the units that do. Fixed: it now names part 4 of the proof on equivariant maps, Proof B of the factorisation through a transitive subgroup, part 2 of the proof on double cosets, the opening of the cube example, Exercise 12(c), and Exercises 11 and 14, and says that Proof A rebuilds the orbit–stabiliser bijection without citing the theorem.

**Changed after round 2, and not re-examined.** The text of five units changed: [[grp.actions.pair-cosets-of-s3-and-d4]] (Case 2), [[grp.actions.coset-action.proof-orbit-of-the-translation-action]] (part 4), [[grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points]] (the paragraph comparing the proofs), [[x.grp.actions.actions-on-cosets.04]] (one citation) and [[x.grp.actions.actions-on-cosets.08]] (lines A and E and the solution); so did three reasons in the front matter and this record. No attacker has read these changes. No concrete claim changed, so the script is unchanged. Every unit was examined by the round-1 attacker and is marked `attacked`; the fifteen units changed in round 1 were examined a second time.

**Script.** `checks/actions_on_cosets.py` asserts the concrete claims of the units marked `script`: the pair (the three cosets of $\langle (1\,2) \rangle$ in $S_3$ and the products that give them, the labelling by the image of $3$ and that each element moves labels as it moves points, the faithful action; the four cosets of $\langle s \rangle$ and of $\langle r^2 \rangle$ in $D_4$, the reflections as permutations, the labelling by corners, the kernels, that every coset of $\langle r^2 \rangle$ has stabiliser $\langle r^2 \rangle$, and that each element outside it fixes no coset and swaps them in two pairs); the example on $S_3$ (four classes of subgroups, the kernels, the unique isomorphism with the action on three points); the cube (the $24$ rotations as signed permutation matrices, the five actions with stabilisers of orders $4, 3, 2, 6, 8$, the face stabiliser cyclic and the diagonal stabiliser non-abelian, the map from vertices to diagonals equivariant and the only one, the absence of maps from vertices to faces, faces to diagonals and vertices to edges, that $aVa^{-1}$ is the stabiliser of $av$, that two vertices have the same stabiliser exactly when they lie on one diagonal, the normaliser of a vertex stabiliser equal to the stabiliser of its diagonal, of order $6$, the four conjugates, the antipodal map as the non-trivial automorphism, and the kernel of order $4$ on the axes); the conjugacy class of transpositions; the lines in the plane for $p = 2, 3, 5$ (the counts, the stabiliser $B$, the kernel of scalars equal to the core of $B$, the isomorphism with $G/B$ for $p = 2, 3$); the witnesses of all eight false statements; and, for the exercises marked `script`, every finite computation and every answer about a particular group: Exercises 1, 4 (with the list of subgroups of $D_4$ and the products $(r^i s)(r^j s) = r^{i-j}$), 7, 9, 10 (with the normalisers found in (b) and (d) and the stabilisers of the corners), 11 (by brute force for $n \le 7$ and $p = 2, 3, 5$), 12(c), 14 (all subgroups of $S_4$), 15 (by counting the homomorphisms $S_3 \to S_n$ up to conjugation, for $n = 3$ and $n = 6$), 16(d), 17(b) and 18, and the witnesses and verdicts of Exercises 2, 5 and 6. The general true parts of those three, 2(a), 2(c), 6(b) and 6(c), are statements about every group; the script only tests 2(a) and 2(c) on examples (every normal subgroup of $D_4$, $Q_8$ and $S_4$ for 2(c)), and 6(b) and 6(c) rest on the written solution.

It also tests, without earning a mark: parts 1 to 5 of [[grp.actions.coset-action]] and parts 1 to 3 of [[grp.actions.right-cosets-need-the-inverse]] on every subgroup of $S_3$, $D_4$, $A_4$, $S_4$, $Q_8$ and $V_4$; that two coset spaces of $D_4$ are isomorphic exactly when the subgroups are conjugate, by searching all bijections; [[grp.actions.maps-between-coset-spaces]] and the fibre sizes of Exercise 13 on every pair of subgroups of $S_4$ and $D_4$ for which there are at most $5000$ maps between the coset sets; the witness in the remark after the proof of [[grp.actions.automorphisms-of-a-coset-space]], on the translations $t_n$ with $-20 \le n \le 20$; the identity of Exercise 3 on $S_3$; the two subgroups of order $4$ of line X in Exercise 8; Exercise 17(a) on five pairs of subgroups of $S_3$, $D_4$, $S_4$ and $A_4$; and Exercise 19 for cyclic groups of order at most $6$ acting on at most $6$ points. The proofs, Exercises 3, 8, 13 and 19, and the general parts of Exercises 12, 16 and 17 are not checked by the script.
