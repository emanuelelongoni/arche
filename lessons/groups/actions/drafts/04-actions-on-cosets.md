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
    reason: Proof A of the theorem that every transitive action is a coset action shows that the bijection of the orbit–stabiliser theorem respects the action; Exercises 11 and 14 use that orbit sizes divide the order of the group.
  - id: grp.actions.transporter-is-coset
    reason: Proof A of the theorem that every transitive action is a coset action uses that the elements carrying x to g.x form the coset gG_x, to show that the map is well defined and injective.
  - id: grp.actions.stabilisers-conjugate
    reason: The proof that coset actions are isomorphic exactly when the subgroups are conjugate, and the proof of the factorisation through a transitive subgroup, use that the stabilisers along an orbit are conjugate.
  - id: grp.actions.kernel-is-intersection-of-stabilisers
    reason: Proof A of the theorem on the action on cosets finds the kernel as the intersection of the stabilisers of the cosets.
  - id: grp.actions.transitive-action
    reason: The classification is a statement about transitive actions, and the three equivalent forms of transitivity are used throughout.
  - id: grp.actions.decomposition-into-transitive-actions
    reason: The proof of the decomposition of an action into coset spaces starts from the decomposition of an action into its orbits.
  - id: grp.actions.action-on-subsets
    reason: Proof B of the theorem on the action on cosets obtains the action as the restriction of the action of G on its subsets by left translation.
  - id: grp.cosets.coset
    reason: Every well-definedness check uses that aH = bH exactly when b^{-1}a lies in H, and the coset space G/H is the set of left cosets, which partition G.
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
    reason: Case 2 of the opening pair and Exercises 4, 9 and 10 compute in D_4 with the relation s r s^{-1} = r^{-1}.
  - id: grp.zoo.v4
    reason: Two false statements and Exercise 16 use the three subgroups of order 2 of the Klein four-group.
  - id: grp.zoo.q8
    reason: Exercises 1 and 9 use the six subgroups of the quaternion group.
  - id: grp.zoo.s4
    reason: Exercise 14 uses the list of subgroups of S_4 of orders 4, 8 and 12.
techniques: [tech.act-on-cosets, tech.check-well-definedness, tech.turn-coset-equality-into-membership, tech.combine-all-conjugates, tech.show-normal-as-a-kernel, tech.interpret-the-fixed-points, tech.restrict-the-action-to-a-subgroup, tech.frattini-argument, tech.transport-structure-along-an-isomorphism, tech.distinguish-by-an-invariant, tech.fibres-are-cosets, tech.compare-sizes-to-force-equality, tech.act-on-itself-by-translation, tech.separate-existence-completeness-distinctness, tech.search-the-small-groups-first, tech.tabulate-and-guess]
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
    reason: The orbit of gK under H has [H : H meet gKg^{-1}] points by orbit–stabiliser, and the union of the cosets in it is the double coset HgK, so the formula for the size of a double coset is this orbit count multiplied by |K|.
  - from: grp.actions.transitive-subgroup-factorisation
    rel: generalises
    to: grp.sylow.frattini
    reason: In the Frattini argument a normal subgroup N acts transitively by conjugation on its Sylow p-subgroups, which G permutes; the factorisation gives G = N G_P with G_P = N_G(P).
  - from: grp.actions.automorphisms-of-a-coset-space
    rel: uses
    to: grp.actions.cosets-fixed-by-a-subgroup
    reason: An automorphism of G/H is fixed by the coset to which it sends H, and that coset must be fixed by H; the fixed cosets are the cosets of H inside N_G(H).
  - from: grp.actions.decomposition-into-orbits
    rel: uses
    to: grp.actions.decomposition-into-transitive-actions
    reason: The decomposition into orbits is proved first for any action; this lesson replaces each orbit by a coset space and adds that the types of the orbits determine the action.
checks:
  scripts: [checks/actions_on_cosets.py]
  attack: {date: null, objections: 0, open: 0, note: "not yet attacked"}
---

# The action on cosets, equivariant maps and the classification of transitive actions

Throughout, $G$ is a group with identity $e$ and $H$, $K$ are subgroups of $G$. The set of left cosets of $H$ is written $G/H$; it is only a set, and a group only when $H$ is normal. The set of right cosets is written $H \backslash G$. Recall that $aH = bH$ exactly when $b^{-1}a \in H$, and $Ha = Hb$ exactly when $ab^{-1} \in H$ ([[grp.cosets.coset]]). The *core* of $H$ is

$$\operatorname{core}_G(H) = \bigcap_{a \in G} aHa^{-1} ,$$

the largest normal subgroup of $G$ contained in $H$ ([[grp.cosets.core]]). For an action of $G$ on a set $X$ and a subgroup $L \le G$, write $X^L = \lbrace x \in X : \ell \cdot x = x \text{ for every } \ell \in L \rbrace$ for the set of points fixed by every element of $L$. In $D_4$, the group of symmetries of a square with corners $1, 2, 3, 4$ in order round the square, $r = (1\,2\,3\,4)$ is the quarter turn and $s = (2\,4)$ is the reflection in the diagonal through corners $1$ and $3$, so that $srs^{-1} = r^{-1}$ ([[grp.zoo.dn]]). Permutations compose right to left.

## Two cases first

<!-- unit: kind=pair id=grp.actions.pair-cosets-of-s3-and-d4 check=script -->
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

The element $r^2$ commutes with every element of $D_4$, so $r^2 \cdot aZ = ar^2 Z = aZ$: it moves no coset. The elements that move no coset are $e$ and $r^2$. The square of every element of $D_4$ lies in $Z$, so each element other than $e$ and $r^2$ swaps the cosets in two pairs; for instance $r$ sends $Z \to rZ \to r^2 Z = Z$ and $sZ \to rsZ \to r^2 s Z = sZ$.

**Prompt.** In each case, which elements fix the coset $aH$? Which elements move no coset at all? Why do $\langle s \rangle$ and $\langle r^2 \rangle$, two subgroups of the same order in the same group, behave differently? And in Cases 1 and 2 with $\langle s \rangle$, what did the labelling by points do?

<details>
<summary>What the two cases share</summary>

In both cases where the labelling worked, $H$ was the stabiliser of a point ($3$, or corner $1$), and the coset $aH$ was the set of elements carrying that point to $a$ of it. So the cosets are names for the points of the orbit, and acting on cosets is acting on points. That is the content of [[grp.actions.transitive-is-coset-action]]: every transitive action looks like this.

An element $g$ fixes $aH$ exactly when $gaH = aH$, that is $a^{-1}ga \in H$, that is $g \in aHa^{-1}$. So the stabiliser of $aH$ is the conjugate $aHa^{-1}$, and the elements moving no coset are those in every conjugate of $H$: the core of $H$. In $S_3$ the three conjugates of $\langle (1\,2) \rangle$ meet in $\lbrace e \rbrace$. In $D_4$ the conjugates of $\langle s \rangle$ are $\langle s \rangle$ and $r \langle s \rangle r^{-1} = \langle r^2 s \rangle$, which meet in $\lbrace e \rbrace$. But $\langle r^2 \rangle$ is normal, its only conjugate is itself, and its core is itself.

So the order of $H$ does not decide the action; its conjugacy class does. Two subgroups of order $2$ in $D_4$ give two actions on four points that cannot be matched up by any relabelling, since in one of them a non-identity element fixes every point. [[grp.actions.coset-actions-isomorphic-iff-conjugate]] says exactly when two coset actions match.

</details>

## Statements

<!-- unit: kind=theorem id=grp.actions.coset-action check=none -->
**Theorem (the action on left cosets).** Let $H \le G$ and let $G/H$ be the set of left cosets of $H$.

1. *Each element permutes the cosets.* For $a \in G$, the rule $\mu_a(xH) = axH$ is a well-defined map from $G/H$ to itself: if $xH = yH$ then $axH = ayH$. It is a permutation of $G/H$, with inverse $\mu_{a^{-1}}$.
2. *It is an action.* The map $\mu \colon G \to \mathrm{Sym}(G/H)$, $a \mapsto \mu_a$, is a homomorphism: $\mu_{ab} = \mu_a \circ \mu_b$. Equivalently, $a \cdot xH = axH$ is an action of $G$ on $G/H$, whose permutation representation is $\mu$ ([[grp.actions.permutation-representation]]).
3. *It is transitive.* Every coset is $aH = a \cdot H$, so the orbit of the coset $H$ is all of $G/H$.
4. *Stabilisers.* The stabiliser of the coset $aH$ is $aHa^{-1}$. In particular the stabiliser of the coset $H$ is $H$.
5. *Kernel.* The kernel of the action, $\ker \mu$, is $\operatorname{core}_G(H) = \bigcap_{a \in G} aHa^{-1}$, the largest normal subgroup of $G$ contained in $H$. So the action is faithful exactly when $H$ contains no normal subgroup of $G$ other than $\lbrace e \rbrace$; and when $H$ is normal the kernel is $H$ itself.

If $[G:H] = n$ is finite, $G/H$ has $n$ points and $\mu$ is a homomorphism from $G$ to a group isomorphic to $S_n$; what follows from that is the subject of [[grp.actions.n-factorial]].

<!-- unit: kind=theorem id=grp.actions.right-cosets-need-the-inverse check=none -->
**Theorem (right cosets need the inverse).** Let $H \le G$ and let $H \backslash G$ be the set of right cosets.

1. The rule $g \cdot Ha = Hag^{-1}$ is a well-defined action of $G$ on $H \backslash G$. It is transitive, the stabiliser of $Ha$ is $a^{-1}Ha$, and the kernel is $\operatorname{core}_G(H)$.
2. The map $\iota \colon G/H \to H \backslash G$, $\iota(aH) = Ha^{-1}$, is a well-defined bijection, and $\iota(g \cdot aH) = g \cdot \iota(aH)$ for all $g, a$, the left side computed with the action on left cosets and the right side with the action of part 1.
3. The rule $Ha \mapsto Hga$ is well defined for every $g \in G$ (that is, $Ha = Hb$ implies $Hga = Hgb$) exactly when $H$ is normal in $G$. In that case $Ha = aH$ for every $a$, and the rule is the action on left cosets.

So "left multiplication on right cosets" is not an action unless $H$ is normal; the correct action on right cosets multiplies on the right by the inverse, and it is the action on left cosets in disguise.

<!-- unit: kind=definition id=grp.actions.equivariant-map check=none -->
**Definition (equivariant map, isomorphism of actions).** Let $G$ act on sets $X$ and $Y$.

- A map $f \colon X \to Y$ is *equivariant* (or a *$G$-map*) if $f(g \cdot x) = g \cdot f(x)$ for every $g \in G$ and $x \in X$. In words: moving a point and then applying $f$ gives the same as applying $f$ and then moving.
- An *isomorphism of actions* is an equivariant bijection. The actions on $X$ and $Y$ are *isomorphic* (also called *equivalent*), written $X \cong Y$, if there is one. An isomorphism from $X$ to itself is an *automorphism* of the action; the automorphisms form the set $\mathrm{Aut}_G(X)$.
- For the permutation representations $\rho_X \colon G \to \mathrm{Sym}(X)$ and $\rho_Y \colon G \to \mathrm{Sym}(Y)$, the condition on $f$ reads $f \circ \rho_X(g) = \rho_Y(g) \circ f$ for every $g$. So a bijection $f$ is an isomorphism exactly when $\rho_Y(g) = f \circ \rho_X(g) \circ f^{-1}$ for every $g$: the two actions are the same up to renaming the points by $f$. When $X = Y = \lbrace 1, \dots, n \rbrace$, two homomorphisms $G \to S_n$ give isomorphic actions exactly when one is the other followed by conjugation by a single permutation $\sigma \in S_n$.
- If $G$ acts on sets $X_i$ ($i \in I$), the *disjoint union* $\bigsqcup_i X_i$ is the set of pairs $(i, x)$ with $x \in X_i$, with $g \cdot (i, x) = (i, g \cdot x)$. For a whole number $m$, $m \cdot X$ is the disjoint union of $m$ copies of $X$.

A coset space $G/H$ always means the action of [[grp.actions.coset-action]] on it.

<!-- unit: kind=theorem id=grp.actions.stabilisers-under-equivariant-maps check=none -->
**Proposition (what equivariant maps do).** Let $G$ act on $X$, $Y$ and $W$, and let $f \colon X \to Y$ be equivariant.

1. If $f' \colon Y \to W$ is equivariant, so is $f' \circ f$. If $f$ is a bijection, $f^{-1}$ is equivariant. So "isomorphic" is an equivalence relation on actions of $G$, and $\mathrm{Aut}_G(X)$ is a subgroup of $\mathrm{Sym}(X)$.
2. For every $x \in X$, $G_x \le G_{f(x)}$, with equality if $f$ is injective.
3. For every $x \in X$, $f(G \cdot x) = G \cdot f(x)$: $f$ maps each orbit onto an orbit. For every $L \le G$, $f$ maps $X^L$ into $Y^L$.
4. If the orbit $G \cdot x$ is finite, then $G \cdot f(x)$ is finite and its size divides $|G \cdot x|$.
5. An isomorphism $f$ preserves everything defined from the action: $G_{f(x)} = G_x$; orbits go to orbits of the same size; the kernels are equal; and $|X^L| = |Y^L|$ for every $L \le G$, in particular $X$ and $Y$ have the same number of points fixed by each $g \in G$.

<!-- unit: kind=theorem id=grp.actions.transitive-is-coset-action check=none -->
**Theorem (every transitive action is an action on cosets).** Let $G$ act on $X$ and let $x \in X$. The rule

$$\varphi \colon G/G_x \to X, \qquad \varphi(gG_x) = g \cdot x ,$$

is well defined and equivariant, it is injective, and its image is the orbit $G \cdot x$. So $\varphi$ is an isomorphism of actions from $G/G_x$ onto the orbit of $x$. In particular, if $G$ is transitive on $X$, then $X \cong G/G_x$: every transitive action is isomorphic to the action on the left cosets of a point stabiliser, and conversely every coset space $G/H$ is transitive and $H$ is the stabiliser of its point $H$.

<!-- unit: kind=theorem id=grp.actions.coset-actions-isomorphic-iff-conjugate check=none -->
**Theorem (coset spaces are isomorphic exactly when the subgroups are conjugate).** Let $H, K \le G$.

1. $G/H \cong G/K$ if and only if $K = a^{-1}Ha$ for some $a \in G$. When $K = a^{-1}Ha$, the map $gH \mapsto gaK$ is an isomorphism.
2. Two transitive actions of $G$ are isomorphic if and only if a point stabiliser of the one is conjugate to a point stabiliser of the other (and then every point stabiliser of the one is conjugate to every point stabiliser of the other).
3. So $H \mapsto G/H$ induces a bijection from the set of conjugacy classes of subgroups of $G$ to the set of isomorphism classes of transitive actions of $G$. If $G$ is finite, the transitive actions on $n$ points, up to isomorphism, correspond to the conjugacy classes of subgroups of index $n$.

<!-- unit: kind=theorem id=grp.actions.maps-between-coset-spaces check=none -->
**Theorem (maps out of a coset space).** Let $H \le G$ and let $G$ act on a set $X$.

1. For every $x \in X^H$ the rule $f_x(gH) = g \cdot x$ is a well-defined equivariant map $G/H \to X$.
2. Every equivariant map $f \colon G/H \to X$ is $f_x$ for $x = f(H)$, and $f(H)$ always lies in $X^H$. So $f \mapsto f(H)$ is a bijection from the set of equivariant maps $G/H \to X$ to $X^H$.
3. For $X = G/K$: the coset $aK$ is fixed by $H$ exactly when $a^{-1}Ha \le K$. So the equivariant maps $G/H \to G/K$ are the maps $gH \mapsto gaK$ with $a^{-1}Ha \le K$, one for each coset $aK$ with this property; and there is at least one exactly when $H$ is contained in a conjugate of $K$.

<!-- unit: kind=theorem id=grp.actions.automorphisms-of-a-coset-space check=none -->
**Theorem (the automorphisms of a coset space).** Let $H \le G$ and $N = N_G(H)$, the normaliser of $H$. For $n \in N$ the rule $\alpha_n(gH) = gn^{-1}H$ is a well-defined automorphism of the action on $G/H$, and $n \mapsto \alpha_n$ is a surjective homomorphism $N \to \mathrm{Aut}_G(G/H)$ with kernel $H$. So

$$\mathrm{Aut}_G(G/H) \cong N_G(H)/H ,$$

and if $[N_G(H) : H]$ is finite there are exactly $[N_G(H):H]$ automorphisms. The inverse in $n^{-1}$ is needed: $gH \mapsto gnH$ is also an automorphism, but $n \mapsto (gH \mapsto gnH)$ reverses products.

<!-- unit: kind=theorem id=grp.actions.decomposition-into-orbits check=none -->
**Theorem (every action is a disjoint union of coset spaces).** Let $G$ act on $X$ and let $R$ be a set of orbit representatives.

1. $X \cong \bigsqcup_{x \in R} G/G_x$, by the map sending $(x, gG_x)$ to $g \cdot x$.
2. Call two orbits of the same *type* if their point stabilisers are conjugate; by [[grp.actions.coset-actions-isomorphic-iff-conjugate]] this says that the two orbits are isomorphic actions. Two actions $X$ and $Y$ of $G$ are isomorphic if and only if there is a bijection from the set of orbits of $X$ to the set of orbits of $Y$ that matches each orbit with one of the same type.
3. In particular, if $X$ and $Y$ have finitely many orbits, $X \cong Y$ exactly when, for each conjugacy class of subgroups $[L]$, $X$ and $Y$ have the same number of orbits of type $G/L$.

<!-- unit: kind=theorem id=grp.actions.transitive-subgroup-factorisation check=none -->
**Theorem (when a subgroup is transitive).** Let $G$ act on $X$ and let $H \le G$, acting on $X$ by restriction.

1. $H$ is transitive on $X$ if and only if $G$ is transitive on $X$ and $G = HG_x$ for every $x \in X$, where $HG_x = \lbrace hs : h \in H, s \in G_x \rbrace$.
2. If $G$ is transitive and $G = HG_x$ for one point $x$, then $H$ is transitive, and so $G = HG_y$ for every $y \in X$.
3. Read on a coset space: $H$ is transitive on $G/K$ if and only if $G = HK$. If $G$ is finite, this holds exactly when $|H| / |H \cap K| = [G:K]$.

The condition is on the set $HG_x$, which need not be a subgroup; when $G = HG_x$ it is one, namely $G$.

<!-- unit: kind=theorem id=grp.actions.orbits-on-cosets-are-double-cosets check=none -->
**Theorem (the orbits of a subgroup on a coset space).** Let $H, K \le G$ and let $H$ act on $G/K$ by $h \cdot gK = hgK$.

1. The orbit of $gK$ is $\lbrace hgK : h \in H \rbrace$, and the union of the cosets in it is the double coset $HgK = \lbrace hgk : h \in H, k \in K \rbrace$. So $\mathcal{O} \mapsto \bigcup \mathcal{O}$ is a bijection from the orbits of $H$ on $G/K$ to the double cosets $HgK$, which partition $G$ ([[grp.cosets.double-coset]]).
2. The stabiliser of $gK$ in $H$ is $H \cap gKg^{-1}$, so the orbit of $gK$ has $[H : H \cap gKg^{-1}]$ points.
3. If $H$ and $K$ are finite, $|HgK| = |H|\,|K| / |H \cap gKg^{-1}|$. If $[G:K]$ is finite and $g_1, \dots, g_m$ represent the double cosets, $[G:K] = \sum_{i=1}^{m} [H : H \cap g_i K g_i^{-1}]$.

## Proofs

<!-- unit: kind=proof id=grp.actions.coset-action.proof-well-defined-then-axioms of=grp.actions.coset-action check=none -->
**Proof A of the theorem on the action on left cosets: check well-definedness, then the axioms, then read off.**

*Idea.* An equality of cosets is a membership in $H$, and left multiplication by $a$ does not change $y^{-1}x$; after that, the axioms are associativity, and the stabiliser of $aH$ is found by moving $a$ to the other side.

*Part 1.* Let $a \in G$ and suppose $xH = yH$. Then $y^{-1}x \in H$ ([[grp.cosets.coset]]). Now $(ay)^{-1}(ax) = y^{-1}a^{-1}ax = y^{-1}x$, which lies in $H$, so $axH = ayH$ by the same criterion. So $\mu_a(xH) = axH$ depends only on the coset $xH$ and not on the element $x$ chosen to name it, and it is again a left coset of $H$; $\mu_a$ is a map from $G/H$ to $G/H$. For every coset, $\mu_{a^{-1}}(\mu_a(xH)) = a^{-1}axH = xH$ and $\mu_a(\mu_{a^{-1}}(xH)) = aa^{-1}xH = xH$, so $\mu_{a^{-1}}$ is a two-sided inverse of $\mu_a$ and $\mu_a$ is a permutation of $G/H$.

*Part 2.* $\mu_e(xH) = exH = xH$, so $\mu_e$ is the identity. For $a, b \in G$, $\mu_a(\mu_b(xH)) = \mu_a(bxH) = a(bx)H = (ab)xH = \mu_{ab}(xH)$, by associativity. So $\mu_{ab} = \mu_a \circ \mu_b$ and $\mu$ is a homomorphism. These two equations are the two axioms of an action for the rule $a \cdot xH = axH$ ([[grp.actions.action]]), and the permutation by which $a$ acts is $\mu_a$, so $\mu$ is the permutation representation of this action.

*Part 3.* For every coset $aH$, $a \cdot H = aeH = aH$. So the orbit of the coset $H$ is all of $G/H$, which is not empty, and the action is transitive ([[grp.actions.transitive-action]]).

*Part 4.* For $g \in G$: $g \cdot aH = aH$ means $gaH = aH$, which by the criterion for equal cosets means $a^{-1}ga \in H$, that is $g \in aHa^{-1}$. So the stabiliser of $aH$ is $aHa^{-1}$; for $a = e$ it is $H$.

*Part 5.* The kernel of an action is the intersection of the stabilisers of all the points ([[grp.actions.kernel-is-intersection-of-stabilisers]]). By part 4 this is $\bigcap_{a \in G} aHa^{-1}$, which is $\operatorname{core}_G(H)$ by definition, and the core is the largest normal subgroup of $G$ inside $H$ ([[grp.cosets.core]]). The action is faithful when the kernel is $\lbrace e \rbrace$, that is when the largest normal subgroup of $G$ inside $H$ is $\lbrace e \rbrace$. If $H$ is normal, every conjugate $aHa^{-1}$ equals $H$ ([[grp.cosets.normal-subgroup]]), so the intersection is $H$. $\blacksquare$

*Uses.* [[grp.cosets.coset]], [[grp.actions.action]], [[grp.actions.transitive-action]], [[grp.actions.kernel-is-intersection-of-stabilisers]], [[grp.cosets.core]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct, part by part.

<!-- unit: kind=proof id=grp.actions.coset-action.proof-orbit-of-the-translation-action of=grp.actions.coset-action check=none -->
**Proof B of parts 1 to 4: the cosets are one orbit of the action on subsets.**

*Idea.* $G$ already acts on all of its subsets by left translation; the left cosets of $H$ form the orbit of $H$, and an action restricted to one orbit is a transitive action. Nothing is defined through a representative, so there is nothing to check for well-definedness.

Let $\mathcal{P}(G)$ be the set of subsets of $G$ and let $G$ act on it by $g \cdot S = gS = \lbrace gs : s \in S \rbrace$; this is an action ([[grp.actions.action-on-subsets]]). For a left coset $aH$, the set $g(aH) = \lbrace gah : h \in H \rbrace$ is the left coset $(ga)H$. So the orbit of the subset $H$ is $\lbrace gH : g \in G \rbrace = G/H$. An orbit is carried to itself by every element, and the action restricted to an orbit is a transitive action ([[grp.actions.decomposition-into-transitive-actions]], parts 1 and 2). So $a \cdot xH = axH$ is a transitive action of $G$ on $G/H$, which gives parts 2 and 3; each $\mu_a$ is then a permutation with inverse $\mu_{a^{-1}}$, because in any action $a$ and $a^{-1}$ act by mutually inverse permutations ([[grp.actions.action]]), which is part 1. Here "$axH$" is a product of an element and a set, computed without choosing $x$: if $xH = yH$ as sets then $a(xH) = a(yH)$ as sets, with no argument needed. The stabiliser of $aH$ is computed as in Proof A, or by [[x.grp.actions.subgroups-and-subsets.02]], which finds the stabiliser of the subset $aH$ under translation to be $aHa^{-1}$. $\blacksquare$

*Uses.* [[grp.actions.action-on-subsets]], [[grp.actions.decomposition-into-transitive-actions]], [[grp.actions.action]].
*Packaging.* Direct: restriction of a known action to an orbit.

<!-- unit: kind=proof id=grp.actions.coset-action.proof-kernel-is-largest-normal-subgroup-inside of=grp.actions.coset-action check=none -->
**Proof C of part 5: the kernel is the largest normal subgroup inside $H$.**

*Idea.* The kernel is normal because it is a kernel, and it lies in $H$ because $H$ is a stabiliser; any normal subgroup inside $H$ fixes every coset, because conjugating it keeps it inside $H$.

Let $\mathcal{K} = \ker \mu$. It is a normal subgroup of $G$, as the kernel of the homomorphism $\mu$ of part 2 ([[grp.homs.kernel-normal]]). Every element of $\mathcal{K}$ fixes the coset $H$, so $\mathcal{K}$ lies in the stabiliser of $H$, which is $H$ by part 4 with $a = e$. Now let $N$ be any normal subgroup of $G$ with $N \subseteq H$. For $n \in N$ and $a \in G$, $a^{-1}na \in N$ because $N$ is normal, so $a^{-1}na \in H$, and then $naH = a(a^{-1}na)H = aH$, since $yH = H$ for $y \in H$. So $n$ fixes every coset and $N \subseteq \mathcal{K}$. Hence $\mathcal{K}$ is a normal subgroup of $G$ inside $H$ that contains every normal subgroup of $G$ inside $H$: it is the largest one. The core has the same property ([[grp.cosets.core]]), and a largest element is unique, so $\mathcal{K} = \operatorname{core}_G(H)$. $\blacksquare$

*Uses.* [[grp.homs.kernel-normal]], [[grp.cosets.core]], parts 2 and 4 of [[grp.actions.coset-action]].
*Packaging.* Direct: two inclusions, the second for an arbitrary normal subgroup.

**Comparing the proofs.** Proof A checks by hand that the rule makes sense, which is the move every later definition through a representative repeats (the right cosets, the automorphisms $\alpha_n$, the maps $gH \mapsto gaK$). Proof B shows that the check was never needed: the coset action is a piece of an action that exists before any subgroup is chosen, and it explains why the result is transitive. Proof B does not reach the kernel. For the kernel, Proof A computes the intersection of the stabilisers and gets the formula $\bigcap aHa^{-1}$; Proof C never computes a stabiliser other than that of $H$, and gets the description "largest normal subgroup inside $H$" directly, so it proves again the half of [[grp.cosets.core]] that matters here. Proof C is the one that generalises: in any action, the kernel is a normal subgroup contained in every point stabiliser and containing every normal subgroup that fixes a point of a transitive action.

<!-- unit: kind=proof id=grp.actions.right-cosets-need-the-inverse.proof-check-the-axioms-and-a-failing-case of=grp.actions.right-cosets-need-the-inverse check=none -->
**Proof A of the theorem on right cosets: check each claim with the criterion for right cosets.**

*Idea.* $Ha = Hb$ means $ab^{-1} \in H$; multiplying both elements on the right by the same element leaves $ab^{-1}$ alone, while multiplying on the left conjugates it.

*Part 1.* Suppose $Ha = Hb$, so $ab^{-1} \in H$ ([[grp.cosets.coset]]). Then $(ag^{-1})(bg^{-1})^{-1} = ag^{-1}gb^{-1} = ab^{-1} \in H$, so $Hag^{-1} = Hbg^{-1}$: the rule is well defined. The axioms: $e \cdot Ha = Hae^{-1} = Ha$, and $g \cdot (k \cdot Ha) = g \cdot Hak^{-1} = Hak^{-1}g^{-1} = Ha(gk)^{-1} = (gk) \cdot Ha$. Transitive: $Ha = a^{-1} \cdot H$ for every right coset. Stabiliser: $g \cdot Ha = Ha$ means $Hag^{-1} = Ha$, that is $ag^{-1}a^{-1} \in H$, that is $g^{-1} \in a^{-1}Ha$, that is $g \in a^{-1}Ha$. The kernel is the intersection of the stabilisers, $\bigcap_a a^{-1}Ha$; as $a$ runs over $G$ so does $a^{-1}$, so this is $\operatorname{core}_G(H)$.

*Part 2.* If $aH = bH$ then $b^{-1}a \in H$, so its inverse $a^{-1}b = a^{-1}(b^{-1})^{-1}$ lies in $H$, which says $Ha^{-1} = Hb^{-1}$. So $\iota$ is well defined; reading the same steps backwards shows it is injective. It is surjective, since $Hc = \iota(c^{-1}H)$. And $\iota(g \cdot aH) = \iota(gaH) = H(ga)^{-1} = Ha^{-1}g^{-1} = g \cdot Ha^{-1} = g \cdot \iota(aH)$.

*Part 3.* If $H$ is normal and $Ha = Hb$, then $(ga)(gb)^{-1} = g(ab^{-1})g^{-1} \in H$, so $Hga = Hgb$. Conversely suppose the rule is well defined for every $g$. For $h \in H$ we have $Hh = He$, so $Hgh = Hg$ for every $g$, which says $(gh)g^{-1} = ghg^{-1} \in H$. So $gHg^{-1} \subseteq H$ for every $g \in G$, and $H$ is normal ([[grp.cosets.normal-subgroup]]). When $H$ is normal, $Ha = aH$ for every $a$, so $Hga = gaH = g \cdot aH$. $\blacksquare$

*Uses.* [[grp.cosets.coset]], [[grp.cosets.normal-subgroup]], [[grp.actions.action]], [[grp.actions.kernel-is-intersection-of-stabilisers]].
*Packaging.* Direct; part 3 is two implications, the second by specialising to $a = h$, $b = e$.

<!-- unit: kind=proof id=grp.actions.right-cosets-need-the-inverse.proof-transport-along-inversion of=grp.actions.right-cosets-need-the-inverse check=none -->
**Proof B of parts 1 and 2: carry the action on left cosets across inversion.**

*Idea.* Inverting every element of a left coset gives a right coset. Any action can be carried along a bijection; carrying the action on left cosets along inversion produces a rule on right cosets, which is then an action with no axioms to check, and computing it gives $Hag^{-1}$.

For a subset $S \subseteq G$ write $S^{-1} = \lbrace s^{-1} : s \in S \rbrace$. Then $(aH)^{-1} = \lbrace h^{-1}a^{-1} : h \in H \rbrace = Ha^{-1}$, because $h \mapsto h^{-1}$ is a bijection of $H$. So $\iota(S) = S^{-1}$ maps $G/H$ to $H \backslash G$; it is defined on sets, so no well-definedness question arises; and applying it twice gives the identity, so it is a bijection with $\iota^{-1}(Hb) = b^{-1}H$. Given any action of $G$ on a set $X$ and a bijection $\iota \colon X \to Y$, the rule $g \cdot y = \iota(g \cdot \iota^{-1}(y))$ is an action on $Y$: $e$ acts as $\iota \circ \mathrm{id} \circ \iota^{-1}$, and $g$ followed by $k$ is $\iota \circ \rho(k) \circ \iota^{-1} \circ \iota \circ \rho(g) \circ \iota^{-1} = \iota \circ \rho(kg) \circ \iota^{-1}$, where $\rho$ is the permutation representation of the action on $X$. By construction $\iota$ is then equivariant. Computing the transported rule: $g \cdot Ha = \iota(g \cdot a^{-1}H) = \iota(ga^{-1}H) = H(ga^{-1})^{-1} = Hag^{-1}$. That gives parts 1 and 2 at once, and the stabilisers and the kernel are carried across by [[grp.actions.stabilisers-under-equivariant-maps]]: the stabiliser of $Ha = \iota(a^{-1}H)$ is the stabiliser of $a^{-1}H$, which is $a^{-1}Ha$ by [[grp.actions.coset-action]]. $\blacksquare$

*Uses.* [[grp.actions.coset-action]], [[grp.actions.action]], [[grp.actions.stabilisers-under-equivariant-maps]].
*Packaging.* Direct: transport of structure.

**Comparing the two proofs.** Proof A explains why the inverse is needed: right multiplication leaves the test element $ab^{-1}$ alone, but reverses the order of products, and the inverse puts the order right. Proof B explains where the formula comes from and shows at once that nothing new is happening: the action on right cosets is the action on left cosets under the renaming $aH \mapsto Ha^{-1}$. Only Proof A proves part 3, the failure of left multiplication. The move of Proof B, carrying an action along a bijection, is used again in Exercise 16.

<!-- unit: kind=proof id=grp.actions.stabilisers-under-equivariant-maps.proof-apply-f-to-both-sides of=grp.actions.stabilisers-under-equivariant-maps check=none -->
**Proof of the proposition on equivariant maps.**

*Idea.* Apply $f$ to an equation $g \cdot x = x$, or to the set $G \cdot x$, and move $g$ out with equivariance.

*Part 1.* For $g \in G$ and $x \in X$: $f'(f(g \cdot x)) = f'(g \cdot f(x)) = g \cdot f'(f(x))$, using equivariance of $f$ and then of $f'$. If $f$ is a bijection, let $y \in Y$ and $x = f^{-1}(y)$; then $f(g \cdot x) = g \cdot f(x) = g \cdot y$, and applying $f^{-1}$ gives $g \cdot f^{-1}(y) = f^{-1}(g \cdot y)$. The identity map is an isomorphism, so isomorphism of actions is reflexive; by what was just shown it is symmetric and transitive. $\mathrm{Aut}_G(X)$ contains the identity and is closed under composition and inverses, so it is a subgroup of $\mathrm{Sym}(X)$.

*Part 2.* If $g \cdot x = x$ then $g \cdot f(x) = f(g \cdot x) = f(x)$, so $G_x \le G_{f(x)}$. If $f$ is injective and $g \cdot f(x) = f(x)$, then $f(g \cdot x) = f(x)$, so $g \cdot x = x$; then the two stabilisers are equal.

*Part 3.* $f(G \cdot x) = \lbrace f(g \cdot x) : g \in G \rbrace = \lbrace g \cdot f(x) : g \in G \rbrace = G \cdot f(x)$. If $x \in X^L$ then $\ell \cdot f(x) = f(\ell \cdot x) = f(x)$ for every $\ell \in L$, so $f(x) \in Y^L$.

*Part 4.* By the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]), $|G \cdot x| = [G : G_x]$ and $|G \cdot f(x)| = [G : G_{f(x)}]$. By part 2, $G_x \le G_{f(x)} \le G$, so $[G : G_x] = [G : G_{f(x)}]\,[G_{f(x)} : G_x]$ ([[grp.cosets.index-multiplicative]]); since the left side is finite, both factors are finite, and $[G : G_{f(x)}]$ divides $[G:G_x]$.

*Part 5.* Apply part 2 to $f$ and to $f^{-1}$, which is equivariant by part 1: $G_x \le G_{f(x)} \le G_{f^{-1}(f(x))} = G_x$. By part 3 for $f$ and $f^{-1}$, $f$ maps each orbit onto an orbit and is injective, so the two orbits have the same size. The kernel is the intersection of all the stabilisers ([[grp.actions.kernel-is-intersection-of-stabilisers]]); as $x$ runs over $X$, $f(x)$ runs over $Y$, and $G_{f(x)} = G_x$, so the two intersections are equal. By part 3, $f$ maps $X^L$ into $Y^L$ and $f^{-1}$ maps $Y^L$ into $X^L$, so $f$ restricts to a bijection between them. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]], [[grp.cosets.index-multiplicative]], [[grp.actions.kernel-is-intersection-of-stabilisers]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.transitive-is-coset-action.proof-orbit-map-is-equivariant of=grp.actions.transitive-is-coset-action check=none -->
**Proof A that every transitive action is a coset action: the orbit–stabiliser bijection respects the action.**

*Idea.* Two elements send $x$ to the same point exactly when they lie in the same coset of $G_x$; that is well-definedness and injectivity together. Equivariance is the second axiom of the action.

Let $g, g' \in G$. The set of elements carrying $x$ to $g \cdot x$ is the coset $gG_x$ ([[grp.actions.transporter-is-coset]]). So $g' \cdot x = g \cdot x$ holds exactly when $g' \in gG_x$, that is when $g'G_x = gG_x$. Read from right to left, this says that $\varphi(gG_x) = g \cdot x$ does not depend on the choice of $g$ in its coset; read from left to right, that $\varphi$ is injective. The image of $\varphi$ is $\lbrace g \cdot x : g \in G \rbrace = G \cdot x$. For $k \in G$, $\varphi(k \cdot gG_x) = \varphi(kgG_x) = (kg) \cdot x = k \cdot (g \cdot x) = k \cdot \varphi(gG_x)$, by the second axiom of an action, so $\varphi$ is equivariant. Hence $\varphi$ is an equivariant bijection from $G/G_x$ onto $G \cdot x$, which is an action of $G$ by [[grp.actions.decomposition-into-transitive-actions]]. If $G$ is transitive, $G \cdot x = X$. Conversely $G/H$ is transitive and the stabiliser of the point $H$ is $H$, by parts 3 and 4 of [[grp.actions.coset-action]]. $\blacksquare$

*Uses.* [[grp.actions.transporter-is-coset]], [[grp.actions.action]], [[grp.actions.decomposition-into-transitive-actions]], [[grp.actions.coset-action]].
*Packaging.* Direct: an explicit bijection.

<!-- unit: kind=proof id=grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points of=grp.actions.transitive-is-coset-action check=none -->
**Proof B: build the map from a fixed point, then compare stabilisers.**

*Idea.* The point $x$ is fixed by $G_x$, so it defines an equivariant map out of $G/G_x$; an equivariant map out of a transitive action that does not enlarge stabilisers is injective.

Let $L = G_x$. Every element of $L$ fixes $x$, so $x \in X^L$, and by part 1 of [[grp.actions.maps-between-coset-spaces]] the rule $\varphi(gL) = g \cdot x$ is a well-defined equivariant map $G/L \to X$. By part 3 of [[grp.actions.stabilisers-under-equivariant-maps]], $\varphi$ maps the orbit of the point $L$, which is all of $G/L$ ([[grp.actions.coset-action]], part 3), onto the orbit of $\varphi(L) = x$. For injectivity, compare stabilisers: the stabiliser of the point $gL$ of $G/L$ is $gLg^{-1}$ ([[grp.actions.coset-action]], part 4), and the stabiliser of $\varphi(gL) = g \cdot x$ is $gG_xg^{-1} = gLg^{-1}$ ([[grp.actions.stabilisers-conjugate]]); they are equal. Now suppose $\varphi(p) = \varphi(q)$ for points $p, q$ of $G/L$. As $G/L$ is transitive, $q = k \cdot p$ for some $k$, and then $\varphi(p) = \varphi(k \cdot p) = k \cdot \varphi(p)$, so $k$ lies in the stabiliser of $\varphi(p)$, which equals the stabiliser of $p$. So $q = k \cdot p = p$. $\blacksquare$

*Uses.* [[grp.actions.maps-between-coset-spaces]], [[grp.actions.stabilisers-under-equivariant-maps]], [[grp.actions.coset-action]], [[grp.actions.stabilisers-conjugate]].
*Packaging.* Direct; injectivity by the general fact that an equivariant map out of a transitive action with $G_p = G_{\varphi(p)}$ for every $p$ is injective (Exercise 6(b)).

**Comparing the two proofs.** Proof A is the coset proof of the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser.proof-coset-bijection]]) with one more line, the check of equivariance; it uses the lemma that the elements carrying $x$ to $g \cdot x$ form a coset. Proof B uses a property of $G/L$ that has nothing to do with $X$: maps out of $G/L$ are the same as points fixed by $L$. It shows that the isomorphism is not a lucky formula but the only equivariant map sending $L$ to $x$, and its injectivity step (equal stabilisers on a transitive action) is the step that also proves [[grp.actions.coset-actions-isomorphic-iff-conjugate]] and [[grp.actions.automorphisms-of-a-coset-space]]. Proof A is shorter and needs nothing from this lesson.

<!-- unit: kind=proof id=grp.actions.coset-actions-isomorphic-iff-conjugate.proof-compare-stabilisers of=grp.actions.coset-actions-isomorphic-iff-conjugate check=none -->
**Proof A of the theorem on isomorphic coset spaces: stabilisers are invariants.**

*Idea.* An isomorphism keeps stabilisers, and the stabilisers in $G/K$ are the conjugates of $K$; conversely, a conjugating element gives the isomorphism.

*Part 1, only if.* Let $f \colon G/H \to G/K$ be an isomorphism and write $f(H) = aK$. By part 5 of [[grp.actions.stabilisers-under-equivariant-maps]], the stabiliser of the point $H$ equals the stabiliser of the point $aK$. By part 4 of [[grp.actions.coset-action]], these are $H$ and $aKa^{-1}$. So $H = aKa^{-1}$, that is $K = a^{-1}Ha$.

*Part 1, if.* Let $K = a^{-1}Ha$ and put $f(gH) = gaK$. If $gH = g'H$ then $g'^{-1}g \in H$, so $(g'a)^{-1}(ga) = a^{-1}(g'^{-1}g)a \in a^{-1}Ha = K$, and $gaK = g'aK$: $f$ is well defined. It is equivariant: $f(k \cdot gH) = kgaK = k \cdot f(gH)$. Since $H = aKa^{-1} = (a^{-1})^{-1}K(a^{-1})$, the same argument with $a^{-1}$ in place of $a$ and the roles of $H$ and $K$ exchanged shows that $f'(gK) = ga^{-1}H$ is well defined. Then $f'(f(gH)) = gaa^{-1}H = gH$ and $f(f'(gK)) = ga^{-1}aK = gK$, so $f$ is a bijection.

*Part 2.* Let $X$ and $Y$ be transitive with points $x$ and $y$. By [[grp.actions.transitive-is-coset-action]], $X \cong G/G_x$ and $Y \cong G/G_y$. Isomorphism is an equivalence relation (part 1 of [[grp.actions.stabilisers-under-equivariant-maps]]), so $X \cong Y$ exactly when $G/G_x \cong G/G_y$, which by part 1 holds exactly when $G_x$ and $G_y$ are conjugate. The stabilisers of the other points of $X$ are the conjugates of $G_x$ ([[grp.actions.stabilisers-conjugate]]), and conjugacy of subgroups is an equivalence relation, so then every stabiliser of $X$ is conjugate to every stabiliser of $Y$.

*Part 3.* Send the conjugacy class of $H$ to the isomorphism class of $G/H$. By the "if" half of part 1 this does not depend on the subgroup chosen in the class; by the "only if" half it is injective; by [[grp.actions.transitive-is-coset-action]] every transitive action is isomorphic to some $G/H$, so it is surjective. For finite $G$, the set $G/H$ has $[G:H]$ points, so the actions on $n$ points correspond to the classes of subgroups of index $n$. $\blacksquare$

*Uses.* [[grp.actions.stabilisers-under-equivariant-maps]], [[grp.actions.coset-action]], [[grp.actions.transitive-is-coset-action]], [[grp.actions.stabilisers-conjugate]], [[grp.cosets.coset]].
*Packaging.* Direct; part 1 is two implications.

<!-- unit: kind=proof id=grp.actions.coset-actions-isomorphic-iff-conjugate.proof-maps-both-ways of=grp.actions.coset-actions-isomorphic-iff-conjugate check=none -->
**Proof B of part 1: an isomorphism is a map each way, and each map gives an inclusion.**

*Idea.* An equivariant map $G/H \to G/K$ exists only when a conjugate of $H$ lies in $K$; an isomorphism gives maps both ways, hence inclusions both ways, and two inclusions between conjugates make an equality.

Suppose $f \colon G/H \to G/K$ is an isomorphism. By part 3 of [[grp.actions.maps-between-coset-spaces]], $f(gH) = gaK$ for some $a$ with $a^{-1}Ha \le K$, and the inverse $f^{-1}$, which is equivariant, is $f^{-1}(gK) = gbH$ for some $b$ with $b^{-1}Kb \le H$. Then $H = f^{-1}(f(H)) = f^{-1}(aK) = abH$, so $c = ab$ lies in $H$, and $b = a^{-1}c$. Now $b^{-1}Kb \le H$ gives $K \le bHb^{-1} = a^{-1}cHc^{-1}a = a^{-1}Ha$, because $cHc^{-1} = H$ for $c \in H$. Together with $a^{-1}Ha \le K$ this gives $K = a^{-1}Ha$.

Conversely, if $K = a^{-1}Ha$ then both $a^{-1}Ha \le K$ and $(a^{-1})^{-1}K(a^{-1}) = aKa^{-1} \le H$ hold, so by the same part of [[grp.actions.maps-between-coset-spaces]] there are equivariant maps $f(gH) = gaK$ and $f'(gK) = ga^{-1}H$; they are inverse to each other, as in Proof A. $\blacksquare$

*Uses.* [[grp.actions.maps-between-coset-spaces]], [[grp.actions.stabilisers-under-equivariant-maps]] (part 1, that $f^{-1}$ is equivariant).
*Packaging.* Direct: two inclusions.

**Comparing the two proofs.** Proof A uses one invariant, the stabiliser, and gets the conjugating element as "where $f$ sends the base point". Proof B never mentions a stabiliser of a point other than through the description of all maps, and shows more: it proves that if $H$ maps onto $G/K$ and $K$ maps onto $G/H$ then they are conjugate, which is the step one wants for finite groups, where $a^{-1}Ha \le K$ and $|H| = |K|$ already give equality. In infinite groups that shortcut fails (a subgroup can be conjugate to a proper subgroup of itself, as in [[grp.actions.false-conjugate-inside-means-normalises]]), and Proof B's use of both directions is exactly what avoids it.

<!-- unit: kind=proof id=grp.actions.maps-between-coset-spaces.proof-determined-by-the-image-of-the-base-coset of=grp.actions.maps-between-coset-spaces check=none -->
**Proof of the theorem on maps out of a coset space.**

*Idea.* Every coset is $g \cdot H$, so an equivariant map is fixed by where it sends the base coset $H$; that image must be fixed by $H$, since $H$ fixes the base coset; and any point fixed by $H$ will do.

*Part 1.* Let $x \in X^H$. If $gH = g'H$ then $g = g'h$ for some $h \in H$ ([[grp.cosets.coset]]), so $g \cdot x = g' \cdot (h \cdot x) = g' \cdot x$, using the second axiom and $h \cdot x = x$. So $f_x$ is well defined. For $k \in G$, $f_x(k \cdot gH) = f_x(kgH) = (kg) \cdot x = k \cdot (g \cdot x) = k \cdot f_x(gH)$.

*Part 2.* Let $f$ be equivariant and $x = f(H)$. For $h \in H$, $h \cdot x = h \cdot f(H) = f(hH) = f(H) = x$, since $hH = H$; so $x \in X^H$. For every coset, $f(gH) = f(g \cdot H) = g \cdot f(H) = g \cdot x = f_x(gH)$; so $f = f_x$. Conversely $f_x(H) = e \cdot x = x$. So $x \mapsto f_x$ and $f \mapsto f(H)$ are inverse to each other.

*Part 3.* By part 4 of [[grp.actions.coset-action]] the stabiliser of $aK$ is $aKa^{-1}$, so $aK$ is fixed by every element of $H$ exactly when $H \le aKa^{-1}$, that is $a^{-1}Ha \le K$. For such $a$, $f_{aK}(gH) = g \cdot aK = gaK$. Different cosets $aK$ give different maps, by part 2. There is such a coset exactly when $H$ lies in some conjugate $aKa^{-1}$. $\blacksquare$

*Uses.* [[grp.cosets.coset]], [[grp.actions.action]], [[grp.actions.coset-action]].
*Packaging.* Direct; part 2 is "a map is determined by one value".

<!-- unit: kind=proof id=grp.actions.automorphisms-of-a-coset-space.proof-right-multiplication-by-the-normaliser of=grp.actions.automorphisms-of-a-coset-space check=none -->
**Proof of the theorem on automorphisms of a coset space.**

*Idea.* An automorphism is an equivariant map $gH \mapsto gbH$; it is a bijection exactly when $bH$ has the same stabiliser as $H$, which means that $b$ normalises $H$. Multiplying on the right reverses products, so $n$ acts through $n^{-1}$.

*Well defined and equivariant.* Let $n \in N_G(H)$. Then $(n^{-1})^{-1}H(n^{-1}) = nHn^{-1} = H$, so the coset $n^{-1}H$ is fixed by $H$ (part 3 of [[grp.actions.maps-between-coset-spaces]], with $K = H$ and $a = n^{-1}$), and $\alpha_n(gH) = gn^{-1}H$ is a well-defined equivariant map $G/H \to G/H$.

*A homomorphism into the bijections.* For $n, m \in N_G(H)$, $\alpha_n(\alpha_m(gH)) = \alpha_n(gm^{-1}H) = gm^{-1}n^{-1}H = g(nm)^{-1}H = \alpha_{nm}(gH)$, and $\alpha_e$ is the identity. So $\alpha_n \circ \alpha_{n^{-1}} = \alpha_e = \alpha_{n^{-1}} \circ \alpha_n$: each $\alpha_n$ is a bijection, hence an automorphism, and $n \mapsto \alpha_n$ is a homomorphism $N_G(H) \to \mathrm{Aut}_G(G/H)$.

*Kernel.* If $\alpha_n$ is the identity then $n^{-1}H = \alpha_n(H) = H$, so $n^{-1} \in H$ and $n \in H$. Conversely if $n \in H$ then $gn^{-1}H = gH$ for every $g$. So the kernel is $H$.

*Surjective.* Let $\alpha$ be an automorphism and $\alpha(H) = bH$. By parts 2 and 3 of [[grp.actions.maps-between-coset-spaces]], $\alpha(gH) = gbH$. Since $\alpha$ is injective, the stabiliser of $H$ equals the stabiliser of $bH$ (part 2 of [[grp.actions.stabilisers-under-equivariant-maps]]), that is $H = bHb^{-1}$ ([[grp.actions.coset-action]], part 4). So $b \in N_G(H)$, then $b^{-1} \in N_G(H)$, and $\alpha = \alpha_{b^{-1}}$.

By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $N_G(H)/H \cong \mathrm{Aut}_G(G/H)$. If $[N_G(H):H]$ is finite this is the number of automorphisms. Finally, $\beta_n(gH) = gnH$ is $\alpha_{n^{-1}}$, so it is an automorphism, but $\beta_n(\beta_m(gH)) = gmnH = \beta_{mn}(gH)$: the order of the product is reversed. $\blacksquare$

*Uses.* [[grp.actions.maps-between-coset-spaces]], [[grp.actions.stabilisers-under-equivariant-maps]], [[grp.actions.coset-action]], [[grp.cosets.normaliser]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct.

The automorphisms are in bijection with the cosets $bH$ fixed by $H$, which are the cosets of $H$ lying in $N_G(H)$; that count is [[grp.actions.cosets-fixed-by-a-subgroup]] for finite $H$. The proof here does not need $H$ to be finite: the injectivity of $\alpha$ gives the equality $bHb^{-1} = H$ that finiteness gave there.

<!-- unit: kind=proof id=grp.actions.decomposition-into-orbits.proof-orbit-by-orbit of=grp.actions.decomposition-into-orbits check=none -->
**Proof of the decomposition into coset spaces.**

*Idea.* Cut the action into orbits, replace each orbit by a coset space, and note that an isomorphism carries orbits to orbits of the same type.

*Part 1.* The orbits partition $X$ and each is a transitive action ([[grp.actions.decomposition-into-transitive-actions]]). For $x \in R$, the map $\varphi_x(gG_x) = g \cdot x$ is an isomorphism from $G/G_x$ onto $G \cdot x$ ([[grp.actions.transitive-is-coset-action]]). The map $\Phi(x, gG_x) = \varphi_x(gG_x)$ from $\bigsqcup_{x \in R} G/G_x$ to $X$ is injective, because each $\varphi_x$ is injective and distinct representatives have disjoint orbits, and surjective, because the orbits of the representatives cover $X$. It is equivariant because each $\varphi_x$ is: $\Phi(k \cdot (x, gG_x)) = \varphi_x(kgG_x) = k \cdot \varphi_x(gG_x)$.

*Part 2, only if.* Let $f \colon X \to Y$ be an isomorphism. By parts 3 and 5 of [[grp.actions.stabilisers-under-equivariant-maps]], $f$ maps each orbit $O$ of $X$ onto an orbit $f(O)$ of $Y$, with $G_{f(x)} = G_x$; distinct orbits go to distinct orbits since $f$ is injective, and every orbit of $Y$ is reached since $f$ is surjective. So $O \mapsto f(O)$ is a bijection of orbits, and matched orbits have equal stabilisers, so the same type.

*Part 2, if.* Suppose $O \mapsto O'$ is such a bijection. For each orbit $O$ of $X$, pick points $x \in O$ and $x' \in O'$; their stabilisers are conjugate, so $O \cong G/G_x \cong G/G_{x'} \cong O'$ by [[grp.actions.transitive-is-coset-action]] and [[grp.actions.coset-actions-isomorphic-iff-conjugate]]; choose an isomorphism $f_O \colon O \to O'$. (With infinitely many orbits, making all these choices at once uses the axiom of choice.) Define $f(y) = f_O(y)$ for $y$ in the orbit $O$. It is a bijection because the orbits partition $X$ and $Y$ and the matching is a bijection; it is equivariant because $g \cdot y$ lies in the same orbit as $y$, where $f$ is the equivariant $f_O$.

*Part 3.* With finitely many orbits, a type-preserving bijection of orbits exists exactly when each type occurs equally often on both sides. $\blacksquare$

*Uses.* [[grp.actions.decomposition-into-transitive-actions]], [[grp.actions.transitive-is-coset-action]], [[grp.actions.coset-actions-isomorphic-iff-conjugate]], [[grp.actions.stabilisers-under-equivariant-maps]].
*Packaging.* Direct, orbit by orbit.

<!-- unit: kind=proof id=grp.actions.transitive-subgroup-factorisation.proof-correct-by-a-stabiliser-element of=grp.actions.transitive-subgroup-factorisation check=none -->
**Proof A of the theorem on transitive subgroups: correct an element of $G$ by one of the stabiliser.**

*Idea.* If $H$ can already move $x$ to wherever $g$ moves it, then $g$ differs from an element of $H$ by an element fixing $x$; conversely, a factorisation $g = hs$ shows that $h$ moves $x$ where $g$ does.

*Part 1, only if.* Let $H$ be transitive. Then $X$ is not empty and $H \cdot x = X$ for every $x$; since $H \cdot x \subseteq G \cdot x$, also $G \cdot x = X$, and $G$ is transitive. Fix $x \in X$ and let $g \in G$. The point $g \cdot x$ lies in $X = H \cdot x$, so $g \cdot x = h \cdot x$ for some $h \in H$. Then $(h^{-1}g) \cdot x = x$, so $s = h^{-1}g$ lies in $G_x$, and $g = hs \in HG_x$. So $G \subseteq HG_x$, and the other inclusion holds because $H$ and $G_x$ lie in $G$.

*Part 2, which also gives the "if" of part 1.* Let $G$ be transitive and $G = HG_x$ for one point $x$. Let $y \in X$. By transitivity $y = g \cdot x$ for some $g \in G$; write $g = hs$ with $h \in H$ and $s \in G_x$. Then $y = h \cdot (s \cdot x) = h \cdot x$. So $H \cdot x = X$, and $H$ is transitive. By the "only if" half, $G = HG_y$ for every $y$.

*Part 3.* $G$ is transitive on $G/K$ and the stabiliser of the point $K$ is $K$ ([[grp.actions.coset-action]], parts 3 and 4). By parts 1 and 2 with $x = K$, $H$ is transitive on $G/K$ exactly when $G = HK$. If $G$ is finite, $HK \subseteq G$ and $|HK| = |H|\,|K| / |H \cap K|$ ([[grp.cosets.product-formula]]), so $G = HK$ exactly when $|H|\,|K| / |H \cap K| = |G|$, that is $|H| / |H \cap K| = |G|/|K| = [G:K]$. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.actions.transitive-action]], [[grp.actions.coset-action]], [[grp.cosets.product-formula]].
*Packaging.* Direct; part 1 by two inclusions.

<!-- unit: kind=proof id=grp.actions.transitive-subgroup-factorisation.proof-count-with-the-product-formula of=grp.actions.transitive-subgroup-factorisation check=none -->
**Proof B of parts 1 and 2 for a finite group: count the orbit of $H$.**

*Idea.* The orbit of $x$ under $H$ has $|HG_x| / |G_x|$ points; it is all of $X$ exactly when $HG_x$ is all of $G$.

Let $G$ be finite and $x \in X$. The stabiliser of $x$ in $H$ is $H \cap G_x$, so by the orbit–stabiliser theorem applied to $H$ ([[grp.actions.orbit-stabiliser]]) and Lagrange's theorem, $|H \cdot x| = |H| / |H \cap G_x|$. By the product formula ([[grp.cosets.product-formula]]), $|HG_x| = |H|\,|G_x| / |H \cap G_x|$. So

$$|H \cdot x| = \frac{|HG_x|}{|G_x|} \le \frac{|G|}{|G_x|} = |G \cdot x| ,$$

with equality exactly when $|HG_x| = |G|$, that is $HG_x = G$. If $H$ is transitive, then $G$ is (its orbits contain those of $H$), $H \cdot x = X = G \cdot x$, and so $G = HG_x$, for every $x$. If $G$ is transitive and $G = HG_x$ for one $x$, then $|H \cdot x| = |G \cdot x| = |X|$, so $H \cdot x = X$ and $H$ is transitive. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]], [[grp.cosets.product-formula]], [[grp.cosets.lagrange]].
*Packaging.* Direct: compare two counts.

**Comparing the two proofs.** Proof A is constructive: given $g$, it produces $h \in H$ and $s \in G_x$ with $g = hs$, and it works for infinite groups and infinite sets. It is the shape of the Frattini argument ([[grp.sylow.frattini]]), where $H$ is a normal subgroup and $X$ is the set of its Sylow subgroups. Proof B needs finiteness and produces no factorisation, but it measures how far a non-transitive $H$ is from transitive: the orbit of $x$ under $H$ is the fraction $|HG_x|/|G|$ of the orbit under $G$. Both proofs rest on the same fact, that the stabiliser of $x$ in $H$ is $H \cap G_x$, used once as an element and once as a count.

<!-- unit: kind=proof id=grp.actions.orbits-on-cosets-are-double-cosets.proof-read-off-orbit-and-stabiliser of=grp.actions.orbits-on-cosets-are-double-cosets check=none -->
**Proof of the theorem on the orbits of a subgroup on a coset space.**

*Idea.* Restricting the action on $G/K$ to $H$ is still an action; its orbits are sets of cosets whose unions are the double cosets, and its stabilisers are the stabilisers in $G$ cut down to $H$.

*Part 1.* The rule $h \cdot gK = hgK$ is the action of [[grp.actions.coset-action]] with only elements of $H$ acting, so it is an action of $H$; its orbit of $gK$ is $\lbrace hgK : h \in H \rbrace$ by definition, and the union of these cosets is $\lbrace hgk : h \in H, k \in K \rbrace = HgK$. Every double coset $HgK$ is the union of the orbit of $gK$. Conversely the orbit $\mathcal{O}$ can be recovered from its union $U$: a left coset $cK$ with $cK \subseteq U$ meets some $hgK$ in $\mathcal{O}$, and two left cosets that meet are equal ([[grp.cosets.coset]]), so $cK \in \mathcal{O}$; thus $\mathcal{O}$ is the set of left cosets of $K$ inside $U$. So $\mathcal{O} \mapsto \bigcup \mathcal{O}$ is injective, and it is a bijection onto the set of double cosets. The orbits partition $G/K$ and the cosets partition $G$, so the double cosets partition $G$.

*Part 2.* An element $h \in H$ fixes $gK$ exactly when it lies in $gKg^{-1}$, by part 4 of [[grp.actions.coset-action]]. So the stabiliser of $gK$ in $H$ is $H \cap gKg^{-1}$, and by the orbit–stabiliser theorem for $H$ ([[grp.actions.orbit-stabiliser]]) the orbit has $[H : H \cap gKg^{-1}]$ points.

*Part 3.* $HgK$ is the disjoint union of the cosets in the orbit of $gK$, each with $|K|$ elements; if $H$ and $K$ are finite, Lagrange's theorem in $H$ gives $|HgK| = |K| \cdot |H| / |H \cap gKg^{-1}|$. If $[G:K]$ is finite, the orbits of $H$ partition the $[G:K]$ points of $G/K$ ([[grp.actions.orbits-partition]]), and adding the orbit sizes over the representatives gives the last formula. $\blacksquare$

*Uses.* [[grp.actions.coset-action]], [[grp.cosets.coset]], [[grp.actions.orbit-stabiliser]], [[grp.actions.orbits-partition]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

## Examples and false neighbours

<!-- unit: kind=example id=grp.actions.eg-transitive-actions-of-s3 check=script -->
**Example (every transitive action of $S_3$).** The subgroups of $S_3$ are $\lbrace e \rbrace$, the three subgroups of order $2$ (one for each transposition), $A_3 = \langle (1\,2\,3) \rangle$ and $S_3$. The three subgroups of order $2$ are conjugate, since conjugating a transposition gives a transposition; each of the other three subgroups is alone in its class. So there are four conjugacy classes of subgroups, and by [[grp.actions.coset-actions-isomorphic-iff-conjugate]] exactly four transitive actions of $S_3$ up to isomorphism:

| Subgroup $L$ | Points of $S_3/L$ | Kernel | The action, recognised |
|---|---|---|---|
| $S_3$ | $1$ | $S_3$ | the trivial action on one point |
| $A_3$ | $2$ | $A_3$ | even permutations fix both cosets, odd ones swap them: the sign |
| $\langle (1\,2) \rangle$ | $3$ | $\lbrace e \rbrace$ | the action on $\lbrace 1, 2, 3 \rbrace$ (Case 1 of the pair) |
| $\lbrace e \rbrace$ | $6$ | $\lbrace e \rbrace$ | $S_3$ acting on itself by left multiplication |

The kernels come from part 5 of [[grp.actions.coset-action]]: $A_3$ and $S_3$ are normal, so each is its own core, and the conjugates of $\langle (1\,2) \rangle$ meet in $\lbrace e \rbrace$. So any action of $S_3$ on any set, transitive or not, is made of these four pieces ([[grp.actions.decomposition-into-orbits]]); in particular $S_3$ has no transitive action on $4$ or $5$ points, and only one, up to isomorphism, on $3$ points.

<!-- unit: kind=example id=grp.actions.eg-cube-and-its-coset-spaces check=script -->
**Example (the rotations of a cube, and maps between its parts).** Let $G$ be the group of $24$ rotations of a cube. It acts transitively on the $6$ faces, the $8$ vertices, the $12$ edges, the $4$ long diagonals (each joining a vertex to the opposite vertex) and the $3$ axes through the centres of opposite faces. By the orbit–stabiliser theorem the point stabilisers have orders $24/6 = 4$, $24/8 = 3$, $24/12 = 2$, $24/4 = 6$ and $24/3 = 8$: the rotations about the axis through a face centre (cyclic of order $4$), about the diagonal through a vertex (order $3$), the half turn about the axis through the midpoints of an edge and the opposite edge, together with $e$ (order $2$), and so on. By [[grp.actions.transitive-is-coset-action]] the five actions are $G/F$, $G/V$, $G/E$, $G/D$, $G/A$ for these stabilisers $F, V, E, D, A$ of a chosen face, vertex, edge, diagonal and axis.

*Equivariant maps.* Place the cube with vertices $(\pm 1, \pm 1, \pm 1)$; rotations are linear maps. Sending a vertex $v$ to the diagonal $\lbrace v, -v \rbrace$ through it is equivariant, because a rotation $g$ carries $\lbrace v, -v \rbrace$ to $\lbrace gv, -gv \rbrace$; it is two-to-one, and $V \le D$ for the vertex $v$ and its diagonal, as part 2 of [[grp.actions.stabilisers-under-equivariant-maps]] requires. By [[grp.actions.maps-between-coset-spaces]] the equivariant maps from vertices to diagonals correspond to the diagonals fixed by $V$. A rotation of order $3$ about the diagonal through $v$ fixes that diagonal and permutes the other three in a $3$-cycle, so exactly one diagonal is fixed: "the diagonal through it" is the only rule that assigns a diagonal to each vertex compatibly with all rotations. In the same way, sending a face to its axis is equivariant and two-to-one.

There is no equivariant map from vertices to faces: it would need $V$, of order $3$, inside a conjugate of $F$, of order $4$, which Lagrange's theorem forbids. No rule picks one of the three faces at a vertex compatibly with the rotations. For the same reason there is none from faces to diagonals ($4$ does not divide $6$) or from vertices to edges.

*Automorphisms.* The map $v \mapsto -v$ on vertices is equivariant, since $g(-v) = -g(v)$ for a linear map, and it is not the identity. By [[grp.actions.automorphisms-of-a-coset-space]] the vertex action has $[N_G(V) : V]$ automorphisms. The conjugates of $V$ are the stabilisers of the vertices ([[grp.actions.stabilisers-conjugate]]); the rotations fixing $v$ also fix $-v$, so opposite vertices have the same stabiliser, while a rotation of order $3$ about one diagonal moves every vertex off the other three diagonals, so vertices on different diagonals have different stabilisers. So $V$ has $4$ conjugates and $|N_G(V)| = 24/4 = 6$ ([[grp.actions.number-of-conjugates]]). So there are exactly $6/3 = 2$ automorphisms: the identity and $v \mapsto -v$. Finally, $G$ acting on the three axes gives a homomorphism to $S_3$; its kernel, the rotations fixing every axis, is the identity and the three half turns about the axes, of order $4$.

<!-- unit: kind=example id=grp.actions.eg-conjugacy-class-as-coset-space check=script -->
**Example (a conjugacy class is a coset space of a centraliser).** Let $G$ act on itself by conjugation, $g \cdot x = gxg^{-1}$. The orbit of $x$ is its conjugacy class and the stabiliser is the centraliser $C_G(x)$, so by [[grp.actions.transitive-is-coset-action]] the class of $x$, with $G$ acting by conjugation, is isomorphic to $G/C_G(x)$, by $gC_G(x) \mapsto gxg^{-1}$.

In $S_3$, the class of the transposition $(1\,2)$ has centraliser $\langle (1\,2) \rangle$, so the three transpositions under conjugation form an action isomorphic to $S_3/\langle (1\,2) \rangle$, which is the action on $\lbrace 1, 2, 3 \rbrace$ (Case 1 of the pair). The isomorphism can be written without cosets: send the transposition $(i\,j)$ to the third point $k$. It is equivariant because $g (i\,j) g^{-1} = (g(i)\,g(j))$, whose third point is $g(k)$. It is the only isomorphism, since $\langle (1\,2) \rangle$ is its own normaliser and so the action has only the identity as automorphism ([[grp.actions.automorphisms-of-a-coset-space]]).

<!-- unit: kind=example id=grp.actions.eg-lines-in-the-plane check=script -->
**Example (a matrix group acting on lines).** Let $p$ be a prime and $G = GL_2(\mathbb{F}_p)$, the invertible $2 \times 2$ matrices over the field with $p$ elements, of order $(p^2 - 1)(p^2 - p)$. It acts on the set $\mathcal{L}$ of lines through $0$ in $\mathbb{F}_p^2$ (subspaces of dimension $1$). There are $(p^2 - 1)/(p - 1) = p + 1$ lines, since each contains $p - 1$ non-zero vectors. The action is transitive: any non-zero vector $v$ extends to a basis $v, w$, and the matrix with columns $v$ and $w$ sends the first basis vector $e_1$ to $v$. The stabiliser of the line $\langle e_1 \rangle$ is the group $B$ of matrices whose lower-left entry is $0$, of order $(p-1)^2 p$; and indeed $(p+1)(p-1)^2 p = (p^2-1)(p^2-p)$. So $\mathcal{L} \cong G/B$.

The kernel is $\operatorname{core}_G(B)$, the matrices fixing every line. Such a matrix sends $e_1$ to $\lambda e_1$ and $e_2$ to $\mu e_2$, so it is diagonal, and it sends $e_1 + e_2$ to $\lambda e_1 + \mu e_2$, a multiple of $e_1 + e_2$ only if $\lambda = \mu$. So the kernel is the group of the $p - 1$ non-zero scalar matrices. For $p = 2$ the kernel is trivial and $G$, of order $6$, acts faithfully on $3$ lines, so $G \cong S_3$. For $p = 3$ the kernel is $\lbrace \pm I \rbrace$ and $G/\lbrace \pm I \rbrace$, of order $24$, acts faithfully on $4$ lines, so it is isomorphic to $S_4$. This action is the starting point of [[grp.linear.projective-groups]].

<!-- unit: kind=false-statement id=grp.actions.false-kernel-of-coset-action-is-h check=script -->
**False: "the kernel of the action of $G$ on $G/H$ is $H$."**

*Why it is tempting.* $H$ is the stabiliser of the coset $H$, and when $H$ is normal the statement is true: $G/H$ is then a group, and only the elements of $H$ act trivially on it.

*Witness.* $G = S_3$ and $H = \langle (1\,2) \rangle$. By Case 1 of the pair the action on the three cosets is the action on $\lbrace 1, 2, 3 \rbrace$, which is faithful: the kernel is $\lbrace e \rbrace \ne H$. Here $[G:H] = 3$, while the kernel has index $6$.

*Where the argument fails.* An element $h \in H$ fixes the coset $H$, but it fixes $aH$ only when $a^{-1}ha \in H$. The kernel is the intersection of all the stabilisers $aHa^{-1}$ ([[grp.actions.coset-action]], part 5), which equals $H$ exactly when $H$ is normal, since $H$ is then its own core, and otherwise the core is a smaller normal subgroup.

<!-- unit: kind=false-statement id=grp.actions.false-left-multiplication-on-right-cosets check=script -->
**False: "$g \cdot Ha = Hga$ is a well-defined action of $G$ on the right cosets of $H$."**

*Why it is tempting.* It is the formula for left cosets with the coset written on the other side, and for normal $H$ it is correct.

*Witness.* $G = S_3$, $H = \langle (1\,2) \rangle$ and $g = (1\,3)$. The cosets $He$ and $H(1\,2)$ are both $H$. But $H(1\,3) = \lbrace (1\,3), (1\,3\,2) \rbrace$, since $(1\,2)(1\,3) = (1\,3\,2)$, while $(1\,3)(1\,2) = (1\,2\,3)$ and $H(1\,2\,3) = \lbrace (1\,2\,3), (2\,3) \rbrace$. So the rule sends the one coset $H$ to two different cosets.

*Where the argument fails.* $Ha = Hb$ says that $ab^{-1} \in H$. For $Hga = Hgb$ one needs $(ga)(gb)^{-1} = g(ab^{-1})g^{-1} \in H$: a conjugate of an element of $H$, which need not be in $H$. Multiplying on the right by $g^{-1}$ instead leaves $ab^{-1}$ unchanged, which is why the action on right cosets is $Hag^{-1}$ ([[grp.actions.right-cosets-need-the-inverse]]).

<!-- unit: kind=false-statement id=grp.actions.false-isomorphic-stabilisers-isomorphic-actions check=script -->
**False: "if $H$ and $K$ are isomorphic subgroups of $G$, then $G/H$ and $G/K$ are isomorphic actions."**

*Why it is tempting.* $G/H$ and $G/K$ have the same number of points, and their point stabilisers are isomorphic groups.

*Witness.* Let $V_4 = \lbrace e, a, b, c \rbrace$ be the Klein four-group. In $V_4/\langle a \rangle$ the element $a$ fixes both points and $b$ swaps them; in $V_4/\langle b \rangle$ it is the other way round. Both subgroups are normal, so the kernels are $\langle a \rangle$ and $\langle b \rangle$, which differ, and isomorphic actions have equal kernels ([[grp.actions.stabilisers-under-equivariant-maps]], part 5). A witness in which the actions differ even more: in $D_4$ the subgroups $\langle s \rangle$ and $\langle r^2 \rangle$ both have order $2$, but the action on the cosets of the first is faithful and on the cosets of the second it is not (the pair).

*Where the argument fails.* An isomorphism of actions preserves stabilisers as subgroups of $G$, not only up to isomorphism; the stabilisers of $G/H$ are the conjugates of $H$. So what matters is how $H$ sits inside $G$, which [[grp.actions.coset-actions-isomorphic-iff-conjugate]] captures: conjugacy, not isomorphism. In $V_4$, which is abelian, conjugacy is equality.

<!-- unit: kind=false-statement id=grp.actions.false-isomorphism-of-actions-is-unique check=script -->
**False: "between two isomorphic transitive actions there is exactly one isomorphism."**

*Why it is tempting.* An isomorphism is fixed by the image of one point, and in Case 1 of the pair and in [[grp.actions.eg-conjugacy-class-as-coset-space]] it was unique.

*Witness.* Let $C_2 = \lbrace e, t \rbrace$ act on itself by left multiplication. The identity and the swap $x \mapsto tx$ are both isomorphisms from this action to itself; the swap is equivariant because $C_2$ is abelian: $t(gx) = g(tx)$.

*Where the argument fails.* An isomorphism is fixed by the image of one point, but that image can be any point with the same stabiliser. The isomorphisms from $X$ to $Y$, when there is one, are that one composed with each automorphism of $X$, and by [[grp.actions.automorphisms-of-a-coset-space]] there are $[N_G(H):H]$ of these. They are unique exactly when $H$ is its own normaliser.

<!-- unit: kind=false-statement id=grp.actions.false-equal-fixed-point-counts-isomorphic check=script -->
**False: "two finite actions of $G$ in which every element has the same number of fixed points are isomorphic."**

*Why it is tempting.* Isomorphic actions do have equal fixed-point counts ([[grp.actions.stabilisers-under-equivariant-maps]], part 5), and those counts determine the number of points (the count for $e$) and, by averaging over the group, the number of orbits.

*Witness.* In $V_4 = \lbrace e, a, b, c \rbrace$, compare the two actions on $6$ points

$$X = V_4/\langle a \rangle \sqcup V_4/\langle b \rangle \sqcup V_4/\langle c \rangle, \qquad Y = V_4/\lbrace e \rbrace \sqcup 2 \cdot V_4/V_4 .$$

In $X$, the element $a$ fixes both points of $V_4/\langle a \rangle$ and no point of the other two pieces, where it acts as a swap; so $a$ fixes $2$ points, and likewise $b$ and $c$. In $Y$, each of $a, b, c$ fixes no point of the regular piece and both of the single points: again $2$. And $e$ fixes all $6$ in both. But $X$ has three orbits of size $2$, and $Y$ has orbits of sizes $4$, $1$, $1$, so $X \not\cong Y$.

*Where the argument fails.* An isomorphism preserves $|X^L|$ for every subgroup $L$, not only for cyclic ones, and the subgroup $V_4$ separates the two: $|X^{V_4}| = 0$ and $|Y^{V_4}| = 2$. Fixed-point counts of single elements see only the cyclic subgroups. For cyclic groups the statement is true (Exercise 19), so a witness needs a non-cyclic group, and $V_4$ is the smallest; $S_3$ gives another (Exercise 18).

<!-- unit: kind=false-statement id=grp.actions.false-there-is-always-an-equivariant-map check=script -->
**False: "between any two transitive actions of $G$ there is an equivariant map."**

*Why it is tempting.* Each is a coset space $G/H$ or $G/K$, and a map $gH \mapsto gK$ looks available.

*Witness.* Let $C_2 = \lbrace e, t \rbrace$, let $X$ be one point and $Y = C_2$ with left multiplication. An equivariant $f \colon X \to Y$ would send the point, which is fixed by $C_2$, to a point fixed by $C_2$ ([[grp.actions.stabilisers-under-equivariant-maps]], part 2), and $t$ fixes no point of $Y$. So there is none, although there is one from $Y$ to $X$. The vertices and faces of the cube give a geometric witness ([[grp.actions.eg-cube-and-its-coset-spaces]]).

*Where the argument fails.* $gH \mapsto gK$ is well defined only if $H \le K$, and in general a map $G/H \to G/K$ needs a conjugate of $H$ inside $K$ ([[grp.actions.maps-between-coset-spaces]]). Here $H = C_2$ and $K = \lbrace e \rbrace$.

<!-- unit: kind=false-statement id=grp.actions.false-transitive-action-of-every-divisor-size check=script -->
**False: "a finite group $G$ has a transitive action on $d$ points for every divisor $d$ of $|G|$."**

*Why it is tempting.* Orbit sizes divide $|G|$, and for cyclic groups every divisor occurs.

*Witness.* $A_4$, of order $12$, and $d = 2$. A transitive action on $2$ points would be isomorphic to $A_4/L$ with $[A_4 : L] = 2$ ([[grp.actions.transitive-is-coset-action]]), so $|L| = 6$; but $A_4$ has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]).

*Where the argument fails.* "Orbit sizes divide $|G|$" is the converse direction. A transitive action on $d$ points is the same as a subgroup of index $d$, up to conjugacy, so the statement is the false converse of Lagrange's theorem in disguise.

<!-- unit: kind=false-statement id=grp.actions.false-large-subgroup-is-transitive check=script -->
**False: "if $G$ is transitive on a finite set $X$ and $H \le G$ has $|H|\,|G_x| \ge |G|$, then $H$ is transitive on $X$."**

*Why it is tempting.* By [[grp.actions.transitive-subgroup-factorisation]], $H$ is transitive exactly when $HG_x = G$, and the "size" of $HG_x$ looks like $|H|\,|G_x|$.

*Witness.* $G = S_4$ acting on $\lbrace 1, 2, 3, 4 \rbrace$, with $G_4 \cong S_3$ of order $6$, and $H = \langle (1\,2), (3\,4) \rangle = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$ of order $4$. Then $|H|\,|G_4| = 24 = |G|$, but $H$ has the two orbits $\lbrace 1, 2 \rbrace$ and $\lbrace 3, 4 \rbrace$.

*Where the argument fails.* $|HG_x| = |H|\,|G_x| / |H \cap G_x|$ ([[grp.cosets.product-formula]]), and here $H \cap G_4 = \lbrace e, (1\,2) \rbrace$, so $|HG_4| = 12$. The criterion is $|H|/|H \cap G_x| = |X|$. The normal Klein subgroup $\lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, of the same order, meets $G_4$ trivially and is transitive.

