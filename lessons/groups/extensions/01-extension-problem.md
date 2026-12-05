---
id: lesson.grp.extensions.extension-problem
title: The extension problem and when two extensions are the same
cluster: grp.extensions
state: draft
assumes:
  - id: grp.homs.first-isomorphism
    reason: The definition identifies G/ι(N) with Q through π, and the proof of the count of classes writes every surjection with kernel K as an isomorphism G/K → Q composed with the quotient map.
  - id: grp.cosets.normal-subgroup
    reason: The image ι(N) is normal in G because it is a kernel; the outer action conjugates it into itself.
  - id: grp.homs.automorphism-group
    reason: The outer action takes values in Aut(N), and the twists and the count of classes use the groups Aut(N), Aut(Q) and Aut(G).
  - id: grp.homs.inner-automorphisms
    reason: The outer action is well defined only modulo Inn(N), which is normal in Aut(N); the proof uses f c_m f^{-1} = c_{f(m)}.
  - id: grp.homs.outer-automorphism-group
    reason: Out(N) = Aut(N)/Inn(N) is the target of the outer action.
  - id: grp.homs.injective-iff-trivial-kernel
    reason: Both proofs of the five lemma show injectivity by showing that the kernel of θ is trivial.
  - id: grp.classification.order-up-to-7
    reason: The example of the extensions of C2 by C2 uses that a group of order 4 is abelian, and the least-order arguments of the false statements use the list of groups of order at most 7.
  - id: grp.pgroups.order-p-squared
    reason: The example on C9 lists all extensions of C3 by C3 using that a group of order 9 is C9 or C3 x C3.
  - id: grp.homs.aut-of-cyclic
    reason: The example on C9 uses that the automorphisms of Z/9 are the maps x -> ux with u prime to 3.
  - id: grp.homs.automorphisms-permute-classes
    reason: The example of S4 over A4 shows that conjugation by (1 2) is not inner on A4 because it moves a 3-cycle out of its A4-class.
  - id: grp.cosets.lagrange
    reason: Proof B of the five lemma, the example of the extensions of C2 by C2 and the least-order arguments of the false statements use |G| = |N| |G/N| for a finite group G with normal subgroup N.
  - id: grp.series.composition-series
    reason: The statement of the extension problem and the solution of Exercise 11 use that every finite group has a composition series.
  - id: grp.series.jordan-holder
    reason: The statement of the extension problem explains its place in the classification of finite groups through composition factors, which Jordan–Hölder makes an invariant.
  - id: grp.classification.order-8
    reason: The solutions of Exercises 3, 12 and 13 run through the five groups of order 8, C8, C4 x C2, C2^3, D4 and Q8, as the complete list.
  - id: grp.nilpotent.nilpotent-group
    reason: The solution of Exercise 6 uses that abelian groups are nilpotent and that a group with trivial centre, whose upper central series never grows, is not.
  - id: grp.products.internal-direct-product
    reason: The solution of Exercise 16 concludes that G is the direct product of two normal subgroups that meet in e and together generate G.
  - id: grp.homs.aut-of-s3
    reason: The remark after Exercise 16 gives S3 as a group with trivial centre all of whose automorphisms are inner.
  - id: grp.zoo.a4-automorphisms
    reason: The example of S4 over A4 notes that Aut(A4) has 24 elements, so that Out(A4) has order 2.
  - id: grp.zoo.a4-elements-and-classes
    reason: The example of S4 over A4 uses that (1 2 3) and (1 3 2) lie in different conjugacy classes of A4, and lists the class of (1 2 3).
  - id: grp.pgroups.aut-of-small-p-groups
    reason: The example on C9 and the solution of Exercise 14 use that the automorphisms of C_p x C_p are the invertible 2 x 2 matrices over F_p; both also give the reason in a clause.
  - id: grp.solvable.solvable-equivalent-definitions
    reason: The remark after Exercise 11 uses that a finite group is solvable exactly when its composition factors have prime order.
  - id: grp.permutations.centre-of-sn
    reason: The remark after Exercise 16 uses that S_n has trivial centre for n >= 3.
  - id: grp.permutations.aut-of-sn
    reason: The remark after Exercise 16 uses that every automorphism of S_n is inner for n >= 3, n != 6.
techniques: [tech.check-well-definedness, tech.act-on-normal-subgroup-by-automorphisms, tech.transport-structure-along-an-isomorphism, tech.compare-sizes-to-force-equality, tech.distinguish-by-an-invariant, tech.search-the-small-groups-first, tech.drop-a-hypothesis, tech.choose-a-section-and-measure-its-failure, tech.pin-down-a-map-by-generator-images, tech.look-at-the-smallest-case, tech.lift-from-a-quotient, tech.assemble-from-normal-subgroup-and-quotient, tech.tabulate-and-guess, tech.recognise-a-product-from-inside, tech.realise-inside-a-concrete-group]
connections:
  - from: grp.extensions.equivalence-is-isomorphism
    rel: uses
    to: grp.homs.injective-iff-trivial-kernel
    reason: The injectivity half of both proofs shows that the kernel of θ is trivial, pushing an element of it into the kernel of π, then into ι(N), where ι' detects it.
  - from: grp.extensions.outer-action
    rel: uses
    to: grp.homs.inner-automorphisms
    reason: Changing the lift of q by an element m of N changes the automorphism of N by the inner automorphism c_m, so only the class modulo Inn(N) is defined.
  - from: grp.extensions.count-classes-on-a-middle-group
    rel: same-idea-as
    to: grp.actions.orbit-stabiliser
    reason: The extensions on a fixed (G, K) are a set on which Aut(K) × Aut(G/K) acts freely and transitively; the classes are the orbits of the image of Aut(G)_K, and the self-equivalences are the kernel of that image map, as stabilisers are in orbit–stabiliser.
  - from: grp.extensions.twisted-classes
    rel: contrasts-with
    to: grp.extensions.equivalence-is-isomorphism
    reason: An equivalence must be the identity on N and on Q; an isomorphism of pairs may move both, and twisting by Aut(N) × Aut(Q) is exactly the difference.
  - from: grp.extensions.extension-problem
    rel: uses
    to: grp.series.jordan-holder
    reason: A finite group is built from its composition factors by successive extensions, and Jordan–Hölder says which factors, so classification reduces to simple groups plus extension problems.
  - from: grp.extensions.false-isomorphic-kernels-isomorphic-quotients
    rel: same-idea-as
    to: grp.homs.false-iso-subgroups-iso-quotients
    reason: The same statement with the same witness, C4 x C2 with <(2,0)> and <(0,1)>; the homomorphisms cluster meets it among quotients, this lesson among extensions.
  - from: grp.extensions.extension
    rel: generalises
    to: grp.products.semidirect-product
    reason: A semidirect product N ⋊ Q with the inclusion of N and the projection to Q is an extension of N by Q; the split extensions of lesson.grp.extensions.split-extensions are exactly those equivalent to one of these.
checks:
  scripts: [checks/extension_problem.py]
  attack: {date: 2026-12-05, objections: 14, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 8 changed units, the front matter assumes, the Techniques section and the Check record; the round-2 fixes were not re-attacked"}
---

# The extension problem and when two extensions are the same

A normal subgroup $N$ of a group $G$ cuts $G$ into two pieces, $N$ and $G/N$. This lesson asks the reverse question: given the two pieces, which groups can be assembled from them, and when should two assemblies count as the same? Throughout, groups are written multiplicatively with identity $e$, and for an element $m$ of a group, $c_m$ is the inner automorphism $x \mapsto m x m^{-1}$.

## Two cases first

<!-- unit: kind=pair id=grp.extensions.pair-two-ways-to-differ check=attacked,script -->
**Two ways for two groups with the same pieces to differ.**

*Case 1: kernel $C_3$, quotient $C_2$.* In $C_6 = \mathbb{Z}/6$ (written additively) the subgroup $\lbrace 0, 2, 4 \rbrace$ has order $3$ and quotient of order $2$. In $S_3$ the subgroup $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ has order $3$ and quotient of order $2$. So both groups contain a normal $C_3$ with quotient $C_2$. Pick an element $t$ outside the normal subgroup and see what conjugation by $t$ does to it. In $C_6$, with $t = 1$, conjugation does nothing: the group is abelian. In $S_3$, with $t = (1\,2)$,

$$(1\,2)(1\,2\,3)(1\,2)^{-1} = (1\,3\,2) = (1\,2\,3)^{-1},$$

and every one of the three transpositions does the same: each conjugates $A_3$ by inversion.

*Case 2: kernel $C_2$, quotient $C_2$.* In $C_4 = \mathbb{Z}/4$ the subgroup $\lbrace 0, 2 \rbrace$ has quotient of order $2$; in $V_4 = C_2 \times C_2$ the subgroup $C_2 \times \lbrace 0 \rbrace$ has quotient of order $2$. Both groups are abelian, so conjugation by an element $t$ outside the subgroup does nothing in either. Look instead at the square of $t$, which lies in the subgroup because the quotient has order $2$. In $C_4$ the two elements outside, $1$ and $3$, both have $1 + 1 = 3 + 3 = 2$, the non-identity element of the subgroup. In $V_4$ every element has square $e$.

**Prompt.** In each case two non-isomorphic groups have isomorphic normal subgroups with isomorphic quotients. In each case, what is the difference between the two groups, expressed as something an element outside the normal subgroup does?

<details>
<summary>What the two cases share</summary>

In both cases the normal subgroup and the quotient do not determine the group. In Case 1 the difference is how the quotient acts on the normal subgroup by conjugation: as the identity in $C_6$, by inversion in $S_3$. The action does not depend on which element outside $A_3$ is chosen, because $A_3$ is abelian; this is [[grp.extensions.outer-action]].

In Case 2 the action is the same (trivial) in both groups, and the difference is elsewhere: whether an element $t$ outside the subgroup, mapping to the generator of the quotient, can have $t^2 = e$. In $V_4$ it can, so $\lbrace e, t \rbrace$ is a copy of the quotient inside the group; in $C_4$ it cannot. Lesson [[lesson.grp.extensions.split-extensions]] calls the first situation split, and [[grp.extensions.factor-set]] measures the second kind of difference by a factor set. So two pieces of data beyond $N$ and $Q$ enter: an action, and a measure of how far the quotient fails to sit inside the group.

</details>

## Statements

<!-- unit: kind=definition id=grp.extensions.extension check=attacked -->
**Definition (extension, morphism, equivalence).** Let $N$ and $Q$ be groups.

1. An *extension of $N$ by $Q$* is a triple $E = (G, \iota, \pi)$ in which $G$ is a group, $\iota \colon N \to G$ is an injective homomorphism, $\pi \colon G \to Q$ is a surjective homomorphism, and $\iota(N) = \ker \pi$. It is written

   $$1 \longrightarrow N \xrightarrow{\ \iota\ } G \xrightarrow{\ \pi\ } Q \longrightarrow 1 .$$

   $N$ is the *kernel*, $Q$ the *quotient* and $G$ the *middle group* of the extension. Some books say "an extension of $Q$ by $N$" for the same thing; this library always says "kernel $N$, quotient $Q$".
2. Since $\iota(N)$ is the kernel of $\pi$, it is a normal subgroup of $G$, and by [[grp.homs.first-isomorphism]] $\pi$ induces an isomorphism $G/\iota(N) \to Q$. Conversely, for every normal subgroup $K$ of a group $G$, the inclusion $K \to G$ and the quotient map $G \to G/K$ make $G$ an extension of $K$ by $G/K$.
3. A *morphism* from an extension $(G, \iota, \pi)$ of $N$ by $Q$ to another extension $(G', \iota', \pi')$ of the same $N$ by the same $Q$ is a homomorphism $\theta \colon G \to G'$ with

   $$\theta \circ \iota = \iota' \qquad\text{and}\qquad \pi' \circ \theta = \pi :$$

   on $N$ it is "the identity" and on $Q$ it induces "the identity".
4. Two extensions of $N$ by $Q$ are *equivalent* if there is a morphism from the first to the second. A morphism from an extension to itself is a *self-equivalence*.

Equivalence asks much more than an isomorphism of middle groups. [[grp.extensions.equivalence-is-isomorphism]] shows that it is an equivalence relation.

<!-- unit: kind=theorem id=grp.extensions.equivalence-is-isomorphism check=attacked -->
**Theorem (short five lemma).** Let $\theta$ be a morphism from an extension $(G, \iota, \pi)$ of $N$ by $Q$ to an extension $(G', \iota', \pi')$ of $N$ by $Q$. Then $\theta$ is an isomorphism of groups, and $\theta^{-1}$ is a morphism from the second extension to the first. Consequently equivalence of extensions of $N$ by $Q$ is an equivalence relation, and equivalent extensions have isomorphic middle groups.

Nothing is assumed finite. Both hypotheses on $\theta$ are needed: see [[grp.extensions.false-five-lemma-kernel-into-kernel]] and [[grp.extensions.false-five-lemma-without-quotient]].

<!-- unit: kind=theorem id=grp.extensions.outer-action check=attacked -->
**Theorem (the outer action of an extension).** Let $E = (G, \iota, \pi)$ be an extension of $N$ by $Q$. For $g \in G$ define $\kappa_g \colon N \to N$ by

$$\iota(\kappa_g(n)) = g\, \iota(n)\, g^{-1} .$$

1. $\kappa_g$ is an automorphism of $N$, and $g \mapsto \kappa_g$ is a homomorphism $G \to \operatorname{Aut}(N)$ with $\kappa_{\iota(m)} = c_m$ for $m \in N$.
2. If $\pi(g) = \pi(h)$, then $h = g\, \iota(m)$ for some $m \in N$, and $\kappa_h = \kappa_g\, c_m$. So $\kappa_g$ and $\kappa_h$ have the same image in $\operatorname{Out}(N) = \operatorname{Aut}(N)/\operatorname{Inn}(N)$.
3. Hence $\psi_E \colon Q \to \operatorname{Out}(N)$, $\psi_E(\pi(g)) = \kappa_g \operatorname{Inn}(N)$, is a well-defined homomorphism: the *outer action* of $E$.
4. If $N$ is abelian, $\operatorname{Inn}(N)$ is trivial, $\kappa_g$ depends only on $\pi(g)$, and $q \cdot n = \kappa_g(n)$ for any $g$ with $\pi(g) = q$ defines an action of $Q$ on $N$ by automorphisms: the *action* of the extension.
5. Equivalent extensions have the same outer action (for abelian $N$, the same action).

<!-- unit: kind=theorem id=grp.extensions.twisted-classes check=attacked -->
**Theorem (isomorphisms of pairs are equivalences up to twisting).** For an extension $E = (G, \iota, \pi)$ of $N$ by $Q$ and automorphisms $\alpha \in \operatorname{Aut}(N)$, $\beta \in \operatorname{Aut}(Q)$, the *twist* of $E$ by $(\alpha, \beta)$ is

$$E^{(\alpha, \beta)} = (G,\ \iota \circ \alpha^{-1},\ \beta \circ \pi) .$$

1. $E^{(\alpha, \beta)}$ is an extension of $N$ by $Q$ with the same middle group and the same image of $N$. Twisting $E^{(\alpha,\beta)}$ by $(\alpha', \beta')$ gives $E^{(\alpha'\alpha,\ \beta'\beta)}$, and twists of equivalent extensions by the same pair are equivalent. So $\operatorname{Aut}(N) \times \operatorname{Aut}(Q)$ acts on the set of equivalence classes.
2. For extensions $E = (G, \iota, \pi)$ and $E' = (G', \iota', \pi')$ of $N$ by $Q$, there is an isomorphism $\theta \colon G \to G'$ with $\theta(\iota(N)) = \iota'(N)$ if and only if $E'$ is equivalent to some twist $E^{(\alpha, \beta)}$ of $E$.
3. The outer action of a twist is $\psi_{E^{(\alpha,\beta)}}(q) = \bar\alpha\, \psi_E(\beta^{-1}(q))\, \bar\alpha^{-1}$, where $\bar\alpha = \alpha \operatorname{Inn}(N)$.

So the pairs (group, normal subgroup) with kernel $\cong N$ and quotient $\cong Q$, up to isomorphism of pairs, correspond to the orbits of $\operatorname{Aut}(N) \times \operatorname{Aut}(Q)$ on the equivalence classes.

<!-- unit: kind=theorem id=grp.extensions.count-classes-on-a-middle-group check=attacked -->
**Theorem (how many classes live on one middle group).** Let $G$ be a group with a normal subgroup $K$, and let $N \cong K$ and $Q \cong G/K$. Let $\operatorname{Aut}(G)_K$ be the group of automorphisms $\varphi$ of $G$ with $\varphi(K) = K$; each restricts to an automorphism $\varphi|_K$ of $K$ and induces an automorphism $\bar\varphi(gK) = \varphi(g) K$ of $G/K$. Put

$$\rho \colon \operatorname{Aut}(G)_K \to \operatorname{Aut}(K) \times \operatorname{Aut}(G/K), \qquad \rho(\varphi) = (\varphi|_K, \bar\varphi) .$$

1. The extensions of $N$ by $Q$ with middle group $G$ and $\iota(N) = K$ fall into exactly $[\operatorname{Aut}(K) \times \operatorname{Aut}(G/K) : \rho(\operatorname{Aut}(G)_K)]$ equivalence classes. For finite $G$ this is $|\operatorname{Aut}(N)|\,|\operatorname{Aut}(Q)| \,/\, |\rho(\operatorname{Aut}(G)_K)|$.
2. The self-equivalences of any one of these extensions form the group $\ker \rho$.
3. An extension of $N$ by $Q$ whose middle group is isomorphic to $G$ by an isomorphism carrying the image of $N$ onto $K$ is equivalent to one of the extensions in 1. Extensions on $G$ with images $K$ and $K'$ of $N$ are equivalent only if some automorphism of $G$ carries $K$ to $K'$. So the number of classes with middle group isomorphic to $G$ is the sum of the indices in 1 over one $K$ from each orbit of $\operatorname{Aut}(G)$ on the normal subgroups $K$ with $K \cong N$ and $G/K \cong Q$.

<!-- unit: kind=definition id=grp.extensions.extension-problem check=attacked -->
**Definition (the extension problem).** Given groups $N$ and $Q$, the *extension problem* asks for

1. the extensions of $N$ by $Q$ up to equivalence, and
2. the middle groups of these extensions up to isomorphism.

Part 2 is the one classification needs; part 1 is the one with structure (for abelian $N$ and a fixed action it is a group, [[grp.extensions.factor-set]]). The two are linked by [[grp.extensions.twisted-classes]] and [[grp.extensions.count-classes-on-a-middle-group]]: pass from classes to orbits of $\operatorname{Aut}(N) \times \operatorname{Aut}(Q)$, then forget which normal subgroup was chosen.

*Why it is the problem.* Every finite group $G$ has a composition series $\lbrace e \rbrace = G_0 \trianglelefteq G_1 \trianglelefteq \cdots \trianglelefteq G_r = G$, each $G_{j-1}$ normal in $G_j$ with $G_j / G_{j-1}$ simple ([[grp.series.composition-series]]), and by [[grp.series.jordan-holder]] the factors $G_j/G_{j-1}$, counted with multiplicity, depend only on $G$. Each $G_j$ is an extension of $G_{j-1}$ by the simple group $G_j/G_{j-1}$. So every finite group is reached from $\lbrace e \rbrace$ by $r$ extensions, each by a simple group, and classifying the finite groups splits into two tasks: list the finite simple groups, and solve the extension problems. The first task has been completed. The second has no general answer, and the rest of this cluster solves it in the cases where it can be solved.

## Proofs

<!-- unit: kind=proof id=grp.extensions.equivalence-is-isomorphism.proof-chase-kernel-and-image of=grp.extensions.equivalence-is-isomorphism check=attacked -->
**Proof A of the short five lemma: chase an element through the kernel and through the image.**

*Idea.* An element killed by $\theta$ is killed by $\pi$, so it comes from $N$, where $\iota'$ sees it. An element of $G'$ agrees with some $\theta(g)$ modulo $\iota'(N)$, and $\iota'(N)$ is already in the image of $\theta$.

Let $\theta \colon G \to G'$ satisfy $\theta \circ \iota = \iota'$ and $\pi' \circ \theta = \pi$.

*$\theta$ is injective.* Let $g \in G$ with $\theta(g) = e$. Then $\pi(g) = \pi'(\theta(g)) = \pi'(e) = e$, so $g \in \ker \pi = \iota(N)$; write $g = \iota(n)$ with $n \in N$. Then $\iota'(n) = \theta(\iota(n)) = \theta(g) = e$, and $\iota'$ is injective, so $n = e$ and $g = \iota(e) = e$. A homomorphism with trivial kernel is injective.

*$\theta$ is surjective.* Let $g' \in G'$. Since $\pi$ is surjective there is $g \in G$ with $\pi(g) = \pi'(g')$. Then

$$\pi'\big(\theta(g)^{-1} g'\big) = \pi'(\theta(g))^{-1}\, \pi'(g') = \pi(g)^{-1}\, \pi'(g') = e ,$$

so $\theta(g)^{-1} g' \in \ker \pi' = \iota'(N)$; write $\theta(g)^{-1} g' = \iota'(m)$ with $m \in N$. Then

$$g' = \theta(g)\, \iota'(m) = \theta(g)\, \theta(\iota(m)) = \theta\big(g\, \iota(m)\big) .$$

*The inverse is a morphism.* The inverse of a bijective homomorphism is a homomorphism. From $\theta \circ \iota = \iota'$ we get $\theta^{-1} \circ \iota' = \theta^{-1} \circ \theta \circ \iota = \iota$, and from $\pi' \circ \theta = \pi$ we get $\pi \circ \theta^{-1} = \pi' \circ \theta \circ \theta^{-1} = \pi'$.

*Equivalence relation.* The identity of $G$ is a morphism from an extension to itself, so the relation is reflexive. It is symmetric because the inverse of a morphism is a morphism. It is transitive because if $\theta$ goes from $(G, \iota, \pi)$ to $(G', \iota', \pi')$ and $\theta'$ from there to $(G'', \iota'', \pi'')$, then $\theta' \theta \iota = \theta' \iota' = \iota''$ and $\pi'' \theta' \theta = \pi' \theta = \pi$. Equivalent extensions have isomorphic middle groups because $\theta$ is an isomorphism. $\blacksquare$

*Uses.* [[grp.extensions.extension]]; that a homomorphism with trivial kernel is injective ([[grp.homs.injective-iff-trivial-kernel]]).
*Packaging.* Direct: two element chases.

<!-- unit: kind=proof id=grp.extensions.equivalence-is-isomorphism.proof-injective-and-equal-orders of=grp.extensions.equivalence-is-isomorphism check=attacked -->
**Proof B of the short five lemma, for finite groups only: injective between sets of the same size.**

*Idea.* Both middle groups have order $|N|\,|Q|$, so an injective map between them is bijective, and only injectivity needs an argument.

Assume $G$ and $G'$ are finite. The injectivity of $\theta$ is proved exactly as in Proof A. Since $\iota$ is injective, $|\iota(N)| = |N|$, and $G/\iota(N) \cong Q$ by [[grp.homs.first-isomorphism]], so Lagrange's theorem ([[grp.cosets.lagrange]]) gives

$$|G| = |\iota(N)|\, [G : \iota(N)] = |N|\, |Q| ,$$

and in the same way $|G'| = |N|\,|Q|$. An injective map from a finite set to a set of the same size is surjective, so $\theta$ is a bijection. The inverse is a morphism, and equivalence is an equivalence relation, by the last two paragraphs of Proof A. $\blacksquare$

*Uses.* [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]], and the injectivity half of Proof A.
*Packaging.* Direct: the count replaces the surjectivity chase.

This proof does not extend to infinite groups. Injective homomorphisms from a group to an isomorphic group need not be surjective ($x \mapsto 2x$ on $\mathbb{Z}$), so something must be said about the image, and that is the surjectivity chase of Proof A.

**Comparing the two proofs.** The injectivity half is the same in both; they differ in how surjectivity is obtained, and these are two different ideas. Proof A builds a preimage: it uses that $\pi$ is surjective and that $\ker \pi' = \iota'(N)$, and it works for all groups. Proof B counts: it uses finiteness and Lagrange's theorem, and it shows that for finite groups the content of the theorem is the injectivity alone. The chase is the one that generalises: the same steps, read in a category of modules, prove the short five lemma for modules, where no count is available, and a longer chase of the same kind proves the five lemma of homological algebra. The count is the one to reach for in a finite setting where a preimage would be hard to write down; [[grp.extensions.count-classes-on-a-middle-group]] uses the theorem for morphisms from $G$ to itself, and when $G$ is finite either proof will do there.

<!-- unit: kind=proof id=grp.extensions.outer-action.proof-conjugate-and-pull-back of=grp.extensions.outer-action check=attacked -->
**Proof of the outer action.**

*Idea.* Conjugation by $g$ preserves the normal subgroup $\iota(N)$, and $\iota$ carries it back to $N$. Two lifts of the same element of $Q$ differ by an element of $\iota(N)$, which acts by an inner automorphism.

*Part 1.* $\iota(N)$ is the kernel of $\pi$, so it is normal in $G$ ([[grp.cosets.normal-subgroup]]), and $g\, \iota(n)\, g^{-1} \in \iota(N)$. As $\iota$ is injective, there is exactly one element $\kappa_g(n)$ of $N$ with $\iota(\kappa_g(n)) = g\, \iota(n)\, g^{-1}$, so $\kappa_g$ is a well-defined map $N \to N$. For $n, n' \in N$,

$$\iota(\kappa_g(n n')) = g\, \iota(n)\, \iota(n')\, g^{-1} = \big(g\, \iota(n)\, g^{-1}\big)\big(g\, \iota(n')\, g^{-1}\big) = \iota\big(\kappa_g(n)\, \kappa_g(n')\big),$$

and injectivity of $\iota$ gives $\kappa_g(nn') = \kappa_g(n)\kappa_g(n')$. For $g, h \in G$,

$$\iota(\kappa_{gh}(n)) = g\, h\, \iota(n)\, h^{-1} g^{-1} = g\, \iota(\kappa_h(n))\, g^{-1} = \iota\big(\kappa_g(\kappa_h(n))\big),$$

so $\kappa_{gh} = \kappa_g \kappa_h$; also $\kappa_e$ is the identity. Hence $\kappa_g \kappa_{g^{-1}} = \kappa_{g^{-1}} \kappa_g = \kappa_e$, so $\kappa_g$ is a bijective homomorphism, an automorphism of $N$, and $g \mapsto \kappa_g$ is a homomorphism $G \to \operatorname{Aut}(N)$. Finally $\iota(\kappa_{\iota(m)}(n)) = \iota(m)\, \iota(n)\, \iota(m)^{-1} = \iota(m n m^{-1})$, so $\kappa_{\iota(m)} = c_m$.

*Part 2.* If $\pi(g) = \pi(h)$ then $\pi(g^{-1} h) = e$, so $g^{-1} h \in \ker \pi = \iota(N)$, say $g^{-1} h = \iota(m)$. By Part 1, $\kappa_h = \kappa_{g \iota(m)} = \kappa_g\, \kappa_{\iota(m)} = \kappa_g\, c_m$. Since $c_m \in \operatorname{Inn}(N)$, the cosets $\kappa_h \operatorname{Inn}(N)$ and $\kappa_g \operatorname{Inn}(N)$ are equal.

*Part 3.* Every $q \in Q$ is $\pi(g)$ for some $g$, because $\pi$ is surjective, and by Part 2 the coset $\kappa_g \operatorname{Inn}(N)$ does not depend on the choice of $g$; so $\psi_E$ is well defined. $\operatorname{Inn}(N)$ is normal in $\operatorname{Aut}(N)$ ([[grp.homs.inner-automorphisms]]), so $\operatorname{Out}(N)$ is a group ([[grp.homs.outer-automorphism-group]]) and

$$\psi_E(\pi(g)\pi(h)) = \psi_E(\pi(gh)) = \kappa_{gh} \operatorname{Inn}(N) = \kappa_g \kappa_h \operatorname{Inn}(N) = \big(\kappa_g \operatorname{Inn}(N)\big)\big(\kappa_h \operatorname{Inn}(N)\big) .$$

*Part 4.* If $N$ is abelian then $c_m$ is the identity for every $m$, so $\operatorname{Inn}(N)$ is trivial and Part 2 gives $\kappa_h = \kappa_g$ whenever $\pi(g) = \pi(h)$. So $q \cdot n = \kappa_g(n)$, for any $g$ with $\pi(g) = q$, is well defined. Taking $g = e$ for $q = e$ gives $e \cdot n = n$; taking lifts $g$ of $q$ and $h$ of $q'$, the product $gh$ lifts $qq'$, and $(qq') \cdot n = \kappa_{gh}(n) = \kappa_g(\kappa_h(n)) = q \cdot (q' \cdot n)$. Each map $n \mapsto q \cdot n$ is the automorphism $\kappa_g$.

*Part 5.* Let $\theta$ be a morphism from $E = (G, \iota, \pi)$ to $E' = (G', \iota', \pi')$ and write $\kappa'$ for the automorphisms defined by $E'$. For $g \in G$ the element $\theta(g)$ lifts $\pi'(\theta(g)) = \pi(g)$, and

$$\iota'\big(\kappa'_{\theta(g)}(n)\big) = \theta(g)\, \iota'(n)\, \theta(g)^{-1} = \theta(g)\, \theta(\iota(n))\, \theta(g)^{-1} = \theta\big(g\, \iota(n)\, g^{-1}\big) = \theta\big(\iota(\kappa_g(n))\big) = \iota'(\kappa_g(n)) .$$

So $\kappa'_{\theta(g)} = \kappa_g$, and $\psi_{E'}(\pi(g)) = \psi_E(\pi(g))$ for every $g$. $\blacksquare$

*Uses.* [[grp.extensions.extension]], [[grp.cosets.normal-subgroup]], [[grp.homs.inner-automorphisms]], [[grp.homs.outer-automorphism-group]].
*Packaging.* Direct, part by part.

<!-- unit: kind=proof id=grp.extensions.twisted-classes.proof-read-off-the-twist of=grp.extensions.twisted-classes check=attacked -->
**Proof that isomorphisms of pairs are equivalences up to twisting.**

*Idea.* An isomorphism carrying $\iota(N)$ onto $\iota'(N)$ restricts to an automorphism of $N$ and induces an automorphism of $Q$, once both are read through $\iota, \iota'$ and $\pi, \pi'$. Twisting $E$ by these two automorphisms turns the isomorphism into an equivalence.

*Part 1.* $\iota \circ \alpha^{-1}$ is an injective homomorphism, as a composite of two, with image $\iota(\alpha^{-1}(N)) = \iota(N)$. Since $\beta$ is injective, $\ker(\beta \circ \pi) = \ker \pi = \iota(N)$, and $\beta \circ \pi$ is surjective as a composite of surjections. So $E^{(\alpha,\beta)}$ is an extension of $N$ by $Q$ with middle group $G$ and image $\iota(N)$. Twisting it by $(\alpha', \beta')$ gives $(G,\ \iota \alpha^{-1} \alpha'^{-1},\ \beta' \beta \pi) = (G,\ \iota (\alpha'\alpha)^{-1},\ (\beta'\beta)\pi) = E^{(\alpha'\alpha,\ \beta'\beta)}$. If $\theta$ is a morphism from $E$ to $E' = (G', \iota', \pi')$, then $\theta \iota \alpha^{-1} = \iota' \alpha^{-1}$ and $\beta \pi' \theta = \beta \pi$, so $\theta$ is also a morphism from $E^{(\alpha,\beta)}$ to $E'^{(\alpha,\beta)}$. Twisting by the identity pair changes nothing. These three facts say that $(\alpha, \beta)$ acting by twisting is an action of $\operatorname{Aut}(N) \times \operatorname{Aut}(Q)$ on the set of equivalence classes.

*Part 2, "if".* Suppose $\theta$ is a morphism from $E^{(\alpha,\beta)}$ to $E'$ (or from $E'$ to $E^{(\alpha,\beta)}$; by [[grp.extensions.equivalence-is-isomorphism]] each gives the other). By that theorem $\theta \colon G \to G'$ is an isomorphism, and $\theta(\iota(N)) = \theta(\iota(\alpha^{-1}(N))) = \iota'(N)$.

*Part 2, "only if".* Let $\theta \colon G \to G'$ be an isomorphism with $\theta(\iota(N)) = \iota'(N)$. For $n \in N$, $\theta(\iota(n))$ lies in $\iota'(N)$; define $\alpha(n)$ by $\iota'(\alpha(n)) = \theta(\iota(n))$. Then $\alpha$ is a homomorphism (a composite of homomorphisms, read through the injective $\iota'$), injective (a composite of injective maps), and surjective, because every $\iota'(m)$ is $\theta(\iota(n))$ for some $n$. So $\alpha \in \operatorname{Aut}(N)$ and $\theta \circ \iota = \iota' \circ \alpha$.

Next define $\beta \colon Q \to Q$ by $\beta(\pi(g)) = \pi'(\theta(g))$. It is well defined: if $\pi(g) = \pi(h)$ then $g^{-1}h \in \iota(N)$, so $\theta(g)^{-1}\theta(h) = \theta(g^{-1}h) \in \iota'(N) = \ker \pi'$, and $\pi'(\theta(g)) = \pi'(\theta(h))$. It is a homomorphism because $\pi$, $\theta$ and $\pi'$ are. It is surjective because $\pi' \circ \theta$ is. It is injective: if $\pi'(\theta(g)) = e$ then $\theta(g) \in \iota'(N) = \theta(\iota(N))$, so $g \in \iota(N) = \ker \pi$ since $\theta$ is injective, and $\pi(g) = e$. So $\beta \in \operatorname{Aut}(Q)$ and $\pi' \circ \theta = \beta \circ \pi$.

Now $\theta \circ (\iota \circ \alpha^{-1}) = \iota' \circ \alpha \circ \alpha^{-1} = \iota'$ and $\pi' \circ \theta = \beta \circ \pi$, which say that $\theta$ is a morphism from $E^{(\alpha,\beta)}$ to $E'$.

*Part 3.* Let $q \in Q$ and choose $g \in G$ with $\beta(\pi(g)) = q$, that is $\pi(g) = \beta^{-1}(q)$; this $g$ lifts $q$ in $E^{(\alpha,\beta)}$. The automorphism it defines in $E^{(\alpha,\beta)}$ sends $n$ to the element $n'$ with $\iota(\alpha^{-1}(n')) = g\, \iota(\alpha^{-1}(n))\, g^{-1} = \iota\big(\kappa_g(\alpha^{-1}(n))\big)$, so $n' = \alpha \kappa_g \alpha^{-1}(n)$. Its class in $\operatorname{Out}(N)$ is $\bar\alpha\, \psi_E(\pi(g))\, \bar\alpha^{-1} = \bar\alpha\, \psi_E(\beta^{-1}(q))\, \bar\alpha^{-1}$. $\blacksquare$

*Uses.* [[grp.extensions.equivalence-is-isomorphism]], [[grp.extensions.outer-action]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.extensions.count-classes-on-a-middle-group.proof-free-action-and-cosets of=grp.extensions.count-classes-on-a-middle-group check=attacked -->
**Proof of the count of classes on one middle group.**

*Idea.* The extensions on a fixed $(G, K)$ are the ways of naming $K$ as $N$ and $G/K$ as $Q$. The group $\operatorname{Aut}(K) \times \operatorname{Aut}(G/K)$ moves these names around freely and transitively, and an equivalence is an automorphism of $G$ acting on the names through $\rho$. So classes are orbits of a subgroup of a group acting on itself, that is cosets.

Let $X$ be the set of extensions $(G, \iota, \pi)$ of $N$ by $Q$ with middle group $G$ and $\iota(N) = K$. Let $q_K \colon G \to G/K$ be the quotient map and $P = \operatorname{Aut}(K) \times \operatorname{Aut}(G/K)$.

*Step 1: what an element of $X$ is.* For $(G, \iota, \pi) \in X$, $\iota$ is an isomorphism from $N$ onto $K$ (followed by the inclusion), and $\pi$ is a surjection with kernel $K$, so $\pi = \bar\pi \circ q_K$ for exactly one isomorphism $\bar\pi \colon G/K \to Q$ ([[grp.homs.first-isomorphism]]). Conversely an isomorphism $j \colon N \to K$ and an isomorphism $b \colon G/K \to Q$ give the element $(G, j, b \circ q_K)$ of $X$. As $N \cong K$ and $Q \cong G/K$, $X$ is not empty.

*Step 2: $P$ acts on $X$ freely and transitively.* Define $(a, b) \cdot (G, \iota, \pi) = (G,\ a \circ \iota,\ \bar\pi \circ b^{-1} \circ q_K)$. By Step 1 this lies in $X$. The identity of $P$ fixes every element of $X$, and $(a, b) \cdot ((a', b') \cdot E) = (aa', bb') \cdot E$ by composing, so this is an action. Given $E_1 = (G, \iota_1, \bar\pi_1 q_K)$ and $E_2 = (G, \iota_2, \bar\pi_2 q_K)$ in $X$, the equation $(a, b) \cdot E_1 = E_2$ says $a \iota_1 = \iota_2$ and $\bar\pi_1 b^{-1} = \bar\pi_2$, which hold for exactly one pair: $a = \iota_2 \iota_1^{-1}$ (with $\iota_1, \iota_2$ read as isomorphisms $N \to K$) and $b = \bar\pi_2^{-1} \bar\pi_1$.

*Step 3: equivalences are the action of $\rho(\operatorname{Aut}(G)_K)$.* The map $\rho$ is a homomorphism, since restricting to $K$ and inducing on $G/K$ both respect composition; so $H = \rho(\operatorname{Aut}(G)_K)$ is a subgroup of $P$. Let $E_1, E_2 \in X$ and let $\theta$ be a morphism from $E_1$ to $E_2$. By [[grp.extensions.equivalence-is-isomorphism]] $\theta$ is an automorphism of $G$, and $\theta(K) = \theta(\iota_1(N)) = \iota_2(N) = K$, so $\theta \in \operatorname{Aut}(G)_K$. The condition $\theta \iota_1 = \iota_2$ reads $\theta|_K \circ \iota_1 = \iota_2$. Since $q_K \circ \theta = \bar\theta \circ q_K$, the condition $\pi_2 \theta = \pi_1$ reads $\bar\pi_2 \bar\theta q_K = \bar\pi_1 q_K$, and as $q_K$ is surjective this is $\bar\pi_2 = \bar\pi_1 \bar\theta^{-1}$. Together: $E_2 = \rho(\theta) \cdot E_1$. Read backwards, the same computation shows that every $\theta \in \operatorname{Aut}(G)_K$ with $\rho(\theta) \cdot E_1 = E_2$ is a morphism from $E_1$ to $E_2$. So the equivalence classes in $X$ are the orbits of $H$ on $X$.

*Step 4: count.* Fix $E_0 \in X$. By Step 2, $x \mapsto x \cdot E_0$ is a bijection $P \to X$, and it carries left multiplication by $h \in H$ on $P$ to the action of $h$ on $X$. The orbits of $H$ acting on $P$ by left multiplication are the right cosets $Hx$, so there are $[P : H]$ classes. The isomorphisms $N \cong K$ and $Q \cong G/K$ give $|P| = |\operatorname{Aut}(N)|\,|\operatorname{Aut}(Q)|$ for finite groups, which is part 1.

*Part 2.* A self-equivalence of $E_0$ is, by Step 3, an element $\theta \in \operatorname{Aut}(G)_K$ with $\rho(\theta) \cdot E_0 = E_0$; the action is free, so this says $\rho(\theta) = 1$, that is $\theta \in \ker \rho$. Conversely every $\theta \in \ker \rho$ fixes $K$ pointwise and induces the identity on $G/K$, so it is a self-equivalence.

*Part 3.* Let $E' = (G', \iota', \pi')$ be an extension of $N$ by $Q$ and $\sigma \colon G' \to G$ an isomorphism with $\sigma(\iota'(N)) = K$. Then $E'' = (G, \sigma \iota', \pi' \sigma^{-1})$ lies in $X$: $\sigma\iota'$ is injective with image $K$, and $\pi'\sigma^{-1}$ is surjective with kernel $\sigma(\ker \pi') = K$. And $\sigma$ is a morphism from $E'$ to $E''$, since $\sigma \circ \iota' = \sigma\iota'$ and $(\pi' \sigma^{-1}) \circ \sigma = \pi'$. Next, a morphism between extensions on $G$ with images $K$ and $K'$ is, by [[grp.extensions.equivalence-is-isomorphism]], an automorphism of $G$ carrying $K$ onto $K'$. Finally, if $\varphi \in \operatorname{Aut}(G)$ carries $K$ to $K'$, it is (by the first sentence of this paragraph with $\sigma = \varphi$) an equivalence from each extension with image $K$ to one with image $K'$. So each class with middle group isomorphic to $G$ has a representative whose image of $N$ is the chosen subgroup in its $\operatorname{Aut}(G)$-orbit, and classes with images in different orbits are distinct. Summing part 1 over the chosen subgroups counts them all. $\blacksquare$

*Uses.* [[grp.homs.first-isomorphism]], [[grp.extensions.equivalence-is-isomorphism]], [[grp.homs.automorphism-group]].
*Packaging.* Direct: a bijection with a set of cosets.

The parallel with [[grp.actions.orbit-stabiliser]] is close: $P$ acts on $X$ simply transitively, the subgroup $\operatorname{Aut}(G)_K$ acts on $X$ through $\rho$, the orbits are the classes, and the stabiliser of every point is $\ker \rho$. Read as an orbit–stabiliser count for the finite group $\operatorname{Aut}(G)_K$, each class has $|\operatorname{Aut}(G)_K| / |\ker \rho| = |H|$ elements of $X$, and $X$ has $|P|$ elements, which gives $[P : H]$ again.

## Examples and false neighbours

<!-- unit: kind=example id=grp.extensions.eg-extensions-of-c2-by-c2 check=attacked,script -->
**Example (all extensions of $C_2$ by $C_2$).** Write $N = \lbrace e, z \rbrace$ and $Q = \lbrace e, q \rbrace$, both of order $2$. There are exactly two classes of extensions of $N$ by $Q$: one with middle group $V_4$ and one with middle group $C_4$.

Let $E = (G, \iota, \pi)$ be an extension. By Lagrange's theorem $|G| = |N|\,|Q| = 4$, so $G$ is abelian ([[grp.classification.order-up-to-7]]). Choose $t \in G$ with $\pi(t) = q$. The cosets of $\iota(N)$ are $\iota(N)$ and $t\,\iota(N)$, so $G = \lbrace e, \iota(z), t, t\iota(z) \rbrace$. Since $\pi(t^2) = q^2 = e$, the square $t^2$ lies in $\iota(N)$; let $\sigma(E) \in N$ be the element with $\iota(\sigma(E)) = t^2$.

*$\sigma(E)$ does not depend on $t$.* The other choice is $t\,\iota(z)$, and $(t\,\iota(z))^2 = t^2\, \iota(z)^2 = t^2$ because $G$ is abelian and $z^2 = e$.

*$\sigma(E)$ is unchanged by equivalence.* If $\theta$ is a morphism from $E$ to $E'$, then $\theta(t)$ lifts $\pi'(\theta(t)) = \pi(t) = q$, and $\theta(t)^2 = \theta(t^2) = \theta(\iota(\sigma(E))) = \iota'(\sigma(E))$. So $\sigma(E') = \sigma(E)$.

*Extensions with the same $\sigma$ are equivalent.* If $\sigma(E) = \sigma(E') = c$, define $\theta \colon G \to G'$ by $\theta(\iota(z)^a t^b) = \iota'(z)^a\, t'^b$ for $a, b \in \lbrace 0, 1 \rbrace$, where $t'$ lifts $q$ in $G'$. Every element of $G$ has exactly one such form. Both groups are abelian, and in both the product of $\iota(z)^a t^b$ and $\iota(z)^{a'} t^{b'}$ is computed by adding exponents and replacing $t^2$ by $\iota(c)$ and $\iota(z)^2$ by $e$; so $\theta$ is a homomorphism. It satisfies $\theta \iota = \iota'$ and $\pi' \theta = \pi$.

*Both values occur.* If $\sigma(E) = e$, every element of $G$ has square $e$ and $G \cong V_4$: the extension $C_2 \times \lbrace 0 \rbrace \to V_4 \to C_2$ of the pair is one. If $\sigma(E) = z$, then $t^2 \ne e$, so $t$ has order $4$ and $G \cong C_4$: the extension $\lbrace 0, 2 \rbrace \to \mathbb{Z}/4 \to \mathbb{Z}/2$ is one.

<!-- unit: kind=example id=grp.extensions.eg-c9-two-ways check=attacked,script -->
**Example (two inequivalent extensions on $C_9$).** Write $C_9 = \mathbb{Z}/9$ and $C_3 = \mathbb{Z}/3$, additively. Let $\iota(n) = 3n$, and let

$$\pi_1(x) = x \bmod 3, \qquad \pi_2(x) = -x \bmod 3 .$$

Both $\pi_1$ and $\pi_2$ are surjective with kernel $\lbrace 0, 3, 6 \rbrace = \iota(C_3)$, so $E_1 = (C_9, \iota, \pi_1)$ and $E_2 = (C_9, \iota, \pi_2)$ are extensions of $C_3$ by $C_3$ with the same middle group and even the same $\iota$.

*They are not equivalent.* A morphism $E_1 \to E_2$ would be an automorphism of $\mathbb{Z}/9$, so $x \mapsto ux$ with $u \in \lbrace 1, 2, 4, 5, 7, 8 \rbrace$ ([[grp.homs.aut-of-cyclic]]). The condition $\theta \iota = \iota$ says $3un \equiv 3n \pmod 9$ for all $n$, that is $u \equiv 1 \pmod 3$. The condition $\pi_2 \theta = \pi_1$ says $-ux \equiv x \pmod 3$ for all $x$, that is $u \equiv -1 \pmod 3$. No $u$ satisfies both.

*They differ by a twist.* $E_2 = E_1^{(\mathrm{id}, -1)}$, the twist by the inversion of $Q$; the identity of $C_9$ is an isomorphism of middle groups carrying kernel to kernel, as [[grp.extensions.twisted-classes]] predicts.

*All extensions of $C_3$ by $C_3$.* A group of order $9$ is $C_9$ or $C_3 \times C_3$ ([[grp.pgroups.order-p-squared]]). Apply [[grp.extensions.count-classes-on-a-middle-group]], where $P = \operatorname{Aut}(C_3) \times \operatorname{Aut}(C_3)$ has order $4$. In $C_9$ the only subgroup of order $3$ is $K = \lbrace 0, 3, 6 \rbrace$, and $x \mapsto ux$ acts on $K$ and on $C_9 / K$ both as multiplication by $u \bmod 3$, so $\rho$ has image $\lbrace (1, 1), (-1, -1) \rbrace$ of order $2$: two classes, $E_1$ and $E_2$. In $C_3 \times C_3 = \mathbb{F}_3^2$ the automorphisms are the invertible $2 \times 2$ matrices over $\mathbb{F}_3$, acting on column vectors ([[grp.pgroups.aut-of-small-p-groups]]: a homomorphism respects addition, hence multiplication by integers, so it is $\mathbb{F}_3$-linear). They permute the four lines transitively, since a non-zero vector $v$ extends to a basis $v, w$ and the matrix with columns $v, w$ carries $(1, 0)$ to $v$; and those fixing the line $K$ spanned by $(1, 0)$ are the upper triangular ones, with diagonal entries $(a, d)$ acting on $K$ by $a$ and on the quotient by $d$. Every pair $(a, d)$ occurs, so $\rho$ is onto: one class. In all, three classes on two middle groups.

<!-- unit: kind=example id=grp.extensions.eg-outer-action check=attacked,script -->
**Example (outer actions that tell extensions apart).**

*Non-abelian kernel: $A_4$ by $C_2$.* Both $S_4$ and $A_4 \times C_2$ contain a normal subgroup isomorphic to $A_4$ with quotient $C_2$. In $A_4 \times C_2$ an element $(a, t)$ conjugates $A_4 \times \lbrace e \rbrace$ by the inner automorphism $c_a$, so the outer action is trivial. In $S_4$ take the lift $(1\,2)$ of the non-identity element of the quotient: it conjugates $(1\,2\,3)$ to $(2\,1\,3) = (1\,3\,2)$. In $A_4$ the $3$-cycles $(1\,2\,3)$ and $(1\,3\,2)$ are not conjugate ([[grp.zoo.a4-elements-and-classes]]). The reason: with $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, the twelve products $v x$ with $v \in V$ and $x \in \langle (1\,2\,3) \rangle$ are distinct, because $V \cap \langle (1\,2\,3) \rangle = \lbrace e \rbrace$, so they are all of $A_4$; and $x$ commutes with $(1\,2\,3)$, so conjugating by $v x$ is the same as conjugating by $v$, and the conjugates of $(1\,2\,3)$ in $A_4$ are its conjugates by the four elements of $V$; by $\sigma (i\,j\,k) \sigma^{-1} = (\sigma(i)\ \sigma(j)\ \sigma(k))$ these are $(1\,2\,3)$, $(2\,1\,4) = (1\,4\,2)$, $(3\,4\,1) = (1\,3\,4)$ and $(4\,3\,2) = (2\,4\,3)$, and $(1\,3\,2)$ is not among them. An inner automorphism carries every conjugacy class onto itself ([[grp.homs.automorphisms-permute-classes]]), so $\kappa_{(1\,2)}$ is not inner. So the outer action of $S_4$ is a non-trivial homomorphism $C_2 \to \operatorname{Out}(A_4)$, while that of $A_4 \times C_2$ is trivial. (In fact $\operatorname{Out}(A_4)$ has order $2$: $\operatorname{Aut}(A_4)$ has $24$ elements ([[grp.zoo.a4-automorphisms]]) and $\operatorname{Inn}(A_4) \cong A_4 / Z(A_4) = A_4$ has $12$.) By [[grp.extensions.outer-action]] part 5 no extension with middle group $S_4$ is equivalent to one with middle group $A_4 \times C_2$. That conclusion is not new here: $S_4$ has an element of order $4$, and $A_4 \times C_2$ has none, since its elements have orders $1$, $2$, $3$ or $6$; so the middle groups are not isomorphic, and [[grp.extensions.equivalence-is-isomorphism]] already separates the two extensions. What this case shows is how an outer action is computed when the kernel is not abelian, so that only a class modulo $\operatorname{Inn}(N)$ is defined. In the next case the middle group and the image of the kernel are the same for two extensions, and only the action tells them apart.

*Abelian kernel: $V_4$ in $D_4$.* Let $D_4 = \langle r, s \rangle$ with $r$ of order $4$, $s$ of order $2$ and $s r s^{-1} = r^{-1}$. The subgroup $K = \lbrace e, r^2, s, r^2 s \rbrace$ is a copy of $V_4$ of index $2$, hence normal. The lift $r$ of the generator of $D_4 / K$ fixes $r^2$ and swaps $s$ with $r s r^{-1} = r^2 s$. So in any extension with middle group $D_4$ and image $K$, the quotient $C_2$ acts on $V_4$ by fixing one non-identity element and swapping the other two; which element is fixed depends on $\iota$ (Exercise 5). Two such extensions whose actions fix different elements of $V_4$ have the same middle group and the same image $K$, and by [[grp.extensions.outer-action]] part 5 they are not equivalent.

<!-- unit: kind=false-statement id=grp.extensions.false-kernel-and-quotient-determine-group check=attacked,script -->
**False: "a normal subgroup and its quotient determine the group": if $N \trianglelefteq G$ and $N' \trianglelefteq G'$ with $N \cong N'$ and $G/N \cong G'/N'$, then $G \cong G'$.**

*Why it is tempting.* The order $|G| = |N|\,|G/N|$ is determined, and in the first examples met (direct products) $G$ is literally built from the two pieces.

*Witness.* $C_4$ and $V_4$, each with a normal subgroup of order $2$ and quotient of order $2$; also $C_6$ and $S_3$, with kernel $C_3$ and quotient $C_2$ (the pair). Order $4$ is the least: for orders $1$, $2$ and $3$ there is only one group of each order.

*Where the argument fails.* The multiplication of $G$ is not determined by those of $N$ and $Q$. Two more pieces of data are needed: how the quotient acts on $N$ by conjugation (different for $C_6$ and $S_3$), and in which element of $N$ products of lifts land (the square of a lift, different for $C_4$ and $V_4$).

<!-- unit: kind=false-statement id=grp.extensions.false-isomorphic-middle-groups-equivalent check=attacked,script -->
**False: "two extensions of $N$ by $Q$ with isomorphic middle groups are equivalent."**

*Why it is tempting.* In [[grp.extensions.eg-extensions-of-c2-by-c2]], and for all extensions of order less than $8$ (below), the middle group is the only thing that differs between classes.

*Witness with $N$ and $Q$ of prime order.* The extensions $E_1$ and $E_2$ of $C_3$ by $C_3$ on $C_9$ in [[grp.extensions.eg-c9-two-ways]].

*Witness of least order.* $N = V_4 = \lbrace e, a, b, c \rbrace$, $Q = C_2$, middle group $C_4 \times C_2 = \langle x \rangle \times \langle y \rangle$ with $x$ of order $4$ and $y$ of order $2$. The elements of order at most $2$ form $K = \lbrace e, x^2, y, x^2 y \rbrace \cong V_4$, of index $2$, and every element outside $K$ has square $x^2$. For an extension $E = (C_4 \times C_2, \iota, \pi)$ with $\iota(V_4) = K$, let $\sigma(E) \in V_4$ be the element with $\iota(\sigma(E)) = t^2$ for a lift $t$ of the generator of $Q$. It does not depend on $t$, since $(t\, \iota(m))^2 = t^2 \iota(m)^2 = t^2$ in an abelian group whose subgroup $\iota(V_4)$ has exponent $2$, and it is unchanged by equivalence by the argument of [[grp.extensions.eg-extensions-of-c2-by-c2]]. Choosing $\iota$ to send $a$, $b$ or $c$ to $x^2$ gives three extensions with $\sigma = a, b, c$: three pairwise inequivalent extensions on one middle group. All three have trivial action, since $C_4 \times C_2$ is abelian; with the trivial action there are four classes in all, these three and one on $V_4 \times C_2$ ([[x.grp.extensions.extension-problem.13]] finds every class).

*Why order $8$ is least.* If $N$ or $Q$ is trivial there is one class: $\pi$ or $\iota$ is an isomorphism, and $\pi'^{-1}\pi$ or $\iota'\iota^{-1}$ is an equivalence. Otherwise $|N|\,|Q| \le 7$ forces $(|N|, |Q|)$ to be $(2, 2)$, $(2, 3)$ or $(3, 2)$. For $(2, 2)$ see [[grp.extensions.eg-extensions-of-c2-by-c2]]. In the other two cases $N$ and $Q$ are cyclic of prime order and the middle group, of order $6$, is $C_6$ or $S_3$ ([[grp.classification.order-up-to-7]]); use [[grp.extensions.count-classes-on-a-middle-group]], where $P = \operatorname{Aut}(C_2) \times \operatorname{Aut}(C_3)$ or $\operatorname{Aut}(C_3) \times \operatorname{Aut}(C_2)$ has order $2$, its non-identity element being inversion on the factor $C_3$. Write $C_6 = \mathbb{Z}/6$.

- For $(|N|, |Q|) = (2, 3)$ the only middle group is $C_6$: $S_3$ has no normal subgroup of order $2$, since its three subgroups of order $2$ are conjugate to one another. In $C_6$ the subgroup $K = \lbrace 0, 3 \rbrace$ is the only one of order $2$, and the inversion $x \mapsto -x$ of $C_6$ fixes $K$ pointwise and inverts $C_6 / K \cong C_3$. So $\rho$ is onto.
- For $(|N|, |Q|) = (3, 2)$ the middle groups are $C_6$ and $S_3$, and in each the subgroup $K$ of order $3$ is the only one of its order: $\lbrace 0, 2, 4 \rbrace$ in $C_6$ and $A_3$ in $S_3$. In $C_6$ the inversion inverts $K$ and induces the identity on $C_6 / K \cong C_2$; in $S_3$ conjugation by a transposition inverts $A_3$ and induces the identity on $S_3 / A_3 \cong C_2$. So $\rho$ is onto.

So each middle group of order $6$ carries one class. With $N$ and $Q$ of prime order, the least witness is the one of order $9$ above, since $8$ is not a product of two primes.

*Where the argument fails.* An isomorphism of middle groups need not be the identity on $N$ and on $Q$. In both witnesses one extension is a twist of the other ([[grp.extensions.twisted-classes]]): by inversion of $Q$ on $C_9$, by an automorphism of $V_4$ moving $a$ to $b$ on $C_4 \times C_2$. On a fixed middle group $G$ and image $K$, a witness appears exactly when $\rho$ in [[grp.extensions.count-classes-on-a-middle-group]] is not onto; in $C_4 \times C_2$ every automorphism fixes $x^2$, the only non-identity square, so the image of $\rho$ in $\operatorname{Aut}(K) \cong S_3$ has order at most $2$.

<!-- unit: kind=false-statement id=grp.extensions.false-isomorphic-kernels-isomorphic-quotients check=attacked,script -->
**False: "if $N$ and $M$ are isomorphic normal subgroups of $G$, then $G/N \cong G/M$."**

*Why it is tempting.* $G/N$ and $G/M$ have the same order, and in a cyclic group the statement holds because there is only one subgroup of each order.

*Witness.* $G = C_4 \times C_2$, written additively. $N = \langle (2, 0) \rangle$ and $M = \langle (0, 1) \rangle$ both have order $2$. Every element of $G$ doubled lies in $N$, since $2(a, b) = (2a, 0)$, so $G/N$ has exponent $2$ and is $V_4$. Modulo $M$, the element $(1, 0)$ has order $4$, since $(2, 0) \notin M$, so $G/M \cong C_4$. The same group refutes the dual statement, "normal subgroups with isomorphic quotients are isomorphic": $\langle (1, 0) \rangle \cong C_4$ and $\lbrace (0,0), (2, 0), (0, 1), (2, 1) \rbrace \cong V_4$ both have index $2$ and quotient $C_2$.

*Order $8$ is least, for both.* Let $|G| \le 7$. Isomorphic normal subgroups have equal order, so their quotients have equal order $k$. If $k \in \lbrace 4, 6 \rbrace$ then $|N| = 1$ and both quotients are $G$ itself; otherwise $k$ is $1$ or a prime and there is one group of order $k$. Dually, normal subgroups with quotients of equal order $k$ have equal order $|G|/k$; this is $1$, $2$ or $3$ unless $k = 1$, when both subgroups are $G$.

The same witness appears as [[grp.homs.false-iso-subgroups-iso-quotients]] and [[grp.homs.false-iso-quotients-iso-kernels]], among the facts about quotients; here it is read as a statement about extensions: one group is the middle group of extensions with kernel $C_2$ and two different quotients.

*Where the argument fails.* The isomorphism type of $N$ does not say how $N$ sits in $G$: here $N$ is the set of doubles $2g$, and $M$ is not contained in it. An automorphism of $G$ carrying $N$ to $M$ would give $G/N \cong G/M$, and there is none.

<!-- unit: kind=false-statement id=grp.extensions.false-five-lemma-kernel-into-kernel check=attacked,script -->
**False: "a homomorphism of middle groups carrying $\iota(N)$ into $\iota'(N)$ and inducing the identity on $Q$ is an isomorphism."** (The hypothesis $\theta \circ \iota = \iota'$ of [[grp.extensions.equivalence-is-isomorphism]], weakened.)

*Why it is tempting.* A homomorphism with $\pi' \circ \theta = \pi$ automatically carries $\ker \pi$ into $\ker \pi'$, so the weakened hypothesis looks like the natural one.

*Witness.* $V_4 = \lbrace e, n, t, tn \rbrace$, with $\iota$ sending the generator of $C_2$ to $n$ and $\pi \colon V_4 \to C_2$ the surjection with kernel $\lbrace e, n \rbrace$. Let $\theta \colon V_4 \to V_4$ send $e, n \mapsto e$ and $t, tn \mapsto t$: the projection of $\langle n \rangle \times \langle t \rangle$ onto its second factor, a homomorphism. Then $\theta(\iota(C_2)) = \lbrace e \rbrace \subseteq \iota(C_2)$ and $\pi \theta = \pi$, and $\theta$ is not injective.

*Where the argument fails.* In Proof A, $\theta(\iota(n)) = e$ no longer says $\iota'(n) = e$, so $n = e$ cannot be concluded. The true statement keeps an isomorphism on the kernel: if $\theta \circ \iota = \iota' \circ \alpha$ and $\pi' \circ \theta = \beta \circ \pi$ with $\alpha$ and $\beta$ automorphisms, then $\theta \circ (\iota \circ \alpha^{-1}) = \iota'$ and $\pi' \circ \theta = \beta \circ \pi$, so $\theta$ is a morphism from the twist $E^{(\alpha, \beta)} = (G, \iota \circ \alpha^{-1}, \beta \circ \pi)$, an extension by part 1 of [[grp.extensions.twisted-classes]], to $E' = (G', \iota', \pi')$, and hence an isomorphism by [[grp.extensions.equivalence-is-isomorphism]].

<!-- unit: kind=false-statement id=grp.extensions.false-five-lemma-without-quotient check=attacked,script -->
**False: "a homomorphism of middle groups that is the identity on $N$ is an isomorphism," even for finite groups of the same order.** (The hypothesis $\pi' \circ \theta = \pi$, dropped.)

*Why it is tempting.* Proof B suggests that only injectivity matters, and the identity on $N$ looks like enough to give it.

*Witness.* The same $V_4$, $\iota$ and $\pi$. Let $\theta$ send $e, t \mapsto e$ and $n, tn \mapsto n$: the projection onto the first factor. Then $\theta \circ \iota = \iota$, and $\theta(t) = e$, so $\theta$ is not injective; also $\pi(\theta(t)) = e \ne \pi(t)$.

*Where the argument fails.* The first step of the injectivity chase, $\pi(g) = \pi'(\theta(g))$, is no longer available: $t$ lies in the kernel of $\theta$ but not in $\iota(N)$.

<!-- unit: kind=false-statement id=grp.extensions.false-lifts-give-an-action check=attacked,script -->
**False: "for any choice of lifts $s(q)$ with $\pi(s(q)) = q$ and $s(e) = e$, the map $q \mapsto \kappa_{s(q)}$ is a homomorphism $Q \to \operatorname{Aut}(N)$."**

*Why it is tempting.* It is true when $N$ is abelian ([[grp.extensions.outer-action]] part 4), and $q \mapsto \kappa_{s(q)} \operatorname{Inn}(N)$ is always a homomorphism into $\operatorname{Out}(N)$.

*Witness.* $G = S_3 \times C_2$ with $C_2 = \lbrace e, q \rbrace$, $N = S_3$ embedded as $S_3 \times \lbrace e \rbrace$, and $\pi$ the projection onto $C_2$. Choose $s(q) = ((1\,2\,3), q)$. Then $\kappa_{s(q)} = c_{(1\,2\,3)}$ and $\kappa_{s(q)} \kappa_{s(q)} = c_{(1\,3\,2)}$, which is not the identity because $(1\,3\,2)$ is not central in $S_3$. But $\kappa_{s(q^2)} = \kappa_{s(e)}$ is the identity.

*Where the argument fails.* $\kappa$ is a homomorphism on $G$, so $\kappa_{s(q)} \kappa_{s(q)} = \kappa_{s(q) s(q)}$; but $s(q) s(q) = ((1\,3\,2), e)$ is not $s(q^2) = e$. The two lifts of $e$ differ by an element of $\iota(N)$, and the automorphisms differ by the inner automorphism $c_{(1\,3\,2)}$, as part 2 of the theorem allows. Here the choice $s(q) = (e, q)$ does give a homomorphism; whether some choice always does is a different question, and lesson [[lesson.grp.extensions.split-extensions]] shows that when $s$ itself can be chosen to be a homomorphism the extension is split.

## Exercises

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In each case $N$ is a normal subgroup of index $2$ in $G$. Find the automorphism of $N$ by which the non-identity element of $G/N$ acts in the extension $N \to G \to G/N$.

(a) $G = D_4 = \langle r, s \rangle$ with $r$ of order $4$, $s$ of order $2$, $s r s^{-1} = r^{-1}$, and $N = \langle r \rangle$.

(b) $G = Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ and $N = \langle i \rangle$.

(c) $G = C_4 \times C_2$ and $N = C_4 \times \lbrace 0 \rbrace$.

<details>
<summary>Solution</summary>

**Answer.** (a) Inversion. (b) Inversion. (c) The identity.

In each case $N$ is cyclic, hence abelian, so the automorphism does not depend on which element outside $N$ is used, and an automorphism of a cyclic group is fixed by the image of a generator.

(a) The element $s$ lies outside $\langle r \rangle$ and $s r s^{-1} = r^{-1}$, so the action is $r^k \mapsto r^{-k}$.

(b) The element $j$ lies outside $\langle i \rangle$. With $ij = k$, $ji = -k$, $kj = -i$ and $j^{-1} = -j$: $j i j^{-1} = -(ji) j = k j = -i = i^{-1}$. So the action is inversion.

(c) The group is abelian, so conjugation by every element is the identity.

The extensions in (a) and (b) have the same kernel, the same quotient and the same action, and different middle groups: $D_4$ has five elements of order $2$ and $Q_8$ has one. What tells them apart is the square of a lift: $s^2 = e$, while every element of $Q_8$ outside $\langle i \rangle$ squares to $-1$.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]].

**Where else.** Reading off how a complement acts on a normal subgroup is the first step in recognising a semidirect product ([[grp.products.internal-semidirect-product]]); the same comparison of $D_4$ and $Q_8$ by a lift's square returns in [[grp.extensions.central-extensions-of-c2-by-v4]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.02 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 2.** Supply the missing step in this argument, about an extension $(G, \iota, \pi)$ of $N$ by $Q$ and the automorphisms $\kappa_g$ defined by $\iota(\kappa_g(n)) = g\, \iota(n)\, g^{-1}$.

> Let $g, h \in G$ with $\pi(g) = \pi(h)$. Then $\pi(g^{-1} h) = e$, so $g^{-1} h \in \iota(N)$; write $h = g\, \iota(m)$ with $m \in N$. For every $n \in N$,
>
> $$\iota(\kappa_h(n)) = g\, \iota(m)\, \iota(n)\, \iota(m)^{-1}\, g^{-1} = \underline{\qquad\qquad} .$$
>
> Hence $\kappa_h = \kappa_g \circ c_m$, and $\kappa_h$ and $\kappa_g$ have the same image in $\operatorname{Out}(N)$.

<details>
<summary>Solution</summary>

**Answer.** $g\, \iota(m n m^{-1})\, g^{-1} = \iota\big(\kappa_g(m n m^{-1})\big) = \iota\big(\kappa_g(c_m(n))\big)$.

The first equality uses that $\iota$ is a homomorphism, so $\iota(m)\iota(n)\iota(m)^{-1} = \iota(mnm^{-1})$. The second is the definition of $\kappa_g$, applied to the element $m n m^{-1}$ of $N$. The third is the definition $c_m(n) = m n m^{-1}$. Since $\iota$ is injective, $\kappa_h(n) = \kappa_g(c_m(n))$ for all $n$.

**Techniques.** [[tech.check-well-definedness]]: two lifts of one element of $Q$ give automorphisms that agree up to $\operatorname{Inn}(N)$.

**Where else.** The same check, with a coset representative in place of a lift, makes the quotient group well defined in [[grp.cosets.quotient-group]], and makes the transfer independent of the transversal in [[grp.extensions.transfer]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** For each group $G$ of order $8$, list the pairs $(N, G/N)$, up to isomorphism of each entry, where $N$ runs over the normal subgroups of $G$ other than $\lbrace e \rbrace$ and $G$.

<details>
<summary>Solution</summary>

**Answer.**

| $G$ | pairs $(N, G/N)$ |
|---|---|
| $C_8$ | $(C_2, C_4)$, $(C_4, C_2)$ |
| $C_4 \times C_2$ | $(C_2, V_4)$, $(C_2, C_4)$, $(C_4, C_2)$, $(V_4, C_2)$ |
| $C_2 \times C_2 \times C_2$ | $(C_2, V_4)$, $(V_4, C_2)$ |
| $D_4$ | $(C_2, V_4)$, $(C_4, C_2)$, $(V_4, C_2)$ |
| $Q_8$ | $(C_2, V_4)$, $(C_4, C_2)$ |

These are the five groups of order $8$ ([[grp.classification.order-8]]). A subgroup of order $4$ has index $2$ and is normal; a quotient of order $2$ is $C_2$; a quotient of order $4$ is $V_4$ if every element of $G$ squares into $N$ and $C_4$ otherwise.

- $C_8 = \langle x \rangle$: one subgroup of each order, $\langle x^4 \rangle \cong C_2$ with cyclic quotient $C_4$, and $\langle x^2 \rangle \cong C_4$.
- $C_4 \times C_2$, additively: the subgroups of order $2$ are generated by $(2, 0)$, $(0, 1)$ and $(2, 1)$. Since $2(a, b) = (2a, 0)$, the quotient by $\langle (2,0) \rangle$ is $V_4$. Modulo $\langle (0,1) \rangle$ or $\langle (2, 1) \rangle$ the element $(1, 0)$ has order $4$, because $(2, 0)$ lies in neither, so those quotients are $C_4$. Of order $4$: $\langle (1, 0) \rangle$ and $\langle (1, 1) \rangle$, cyclic, and the elements of order at most $2$, a $V_4$.
- $C_2^3$: every subgroup of order $2$ has quotient of exponent $2$, so $V_4$; every subgroup of order $4$ has exponent $2$, so $V_4$.
- $D_4$: a normal subgroup of order $2$ is central, because conjugation fixes its only non-identity element, and $Z(D_4) = \langle r^2 \rangle$. Every element of $D_4$ squares into $\langle r^2 \rangle$ (reflections square to $e$, rotations to powers of $r^2$), so the quotient is $V_4$. Of order $4$: $\langle r \rangle \cong C_4$, and $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$, both $V_4$.
- $Q_8$: the only element of order $2$ is $-1$, so the only subgroup of order $2$ is $\langle -1 \rangle$, central; every element squares to $\pm 1$, so the quotient is $V_4$. The subgroups of order $4$ are $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$, all cyclic, because a $V_4$ would need three elements of order $2$.

Read by columns: the pair $(C_2, V_4)$ occurs in four of the five groups and $(C_4, C_2)$ in four, so these pieces say very little about the group.

**Techniques.** None from the registry. The solution lists normal subgroups from the known structure of each group and identifies each quotient by its exponent.

**Where else.** The same table, read as a list of extension problems, is what [[grp.classification.order-8]] solves in the other direction; the row for $C_4 \times C_2$ also supplies [[grp.extensions.false-isomorphic-kernels-isomorphic-quotients]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Let $E = (\mathbb{Z}/9, \iota, \pi)$ with $\iota(n) = 3n$ from $\mathbb{Z}/3$ and $\pi(x) = x \bmod 3$. List the self-equivalences of $E$. How many homomorphisms are there from $\mathbb{Z}/3$ to $\mathbb{Z}/3$?

<details>
<summary>Solution</summary>

**Answer.** Three self-equivalences, $x \mapsto x$, $x \mapsto 4x$ and $x \mapsto 7x$. Three homomorphisms, $n \mapsto 0$, $n \mapsto n$ and $n \mapsto 2n$.

A self-equivalence is a homomorphism $\theta \colon \mathbb{Z}/9 \to \mathbb{Z}/9$; it is fixed by $u = \theta(1)$, as $\theta(x) = ux$. It is bijective by [[grp.extensions.equivalence-is-isomorphism]], but the conditions decide $u$ anyway. $\theta \iota = \iota$ says $3un \equiv 3n \pmod 9$ for all $n$, that is $u \equiv 1 \pmod 3$. $\pi \theta = \pi$ says $ux \equiv x \pmod 3$ for all $x$, again $u \equiv 1 \pmod 3$. So $u \in \lbrace 1, 4, 7 \rbrace$. A homomorphism from $\mathbb{Z}/3$ is fixed by the image of $1$, which may be any element of $\mathbb{Z}/3$, because every element has order dividing $3$.

The two counts agree. That is no accident: for an abelian kernel the self-equivalences correspond to the functions $d \colon Q \to N$ with $d(xy) = d(x) + x \cdot d(y)$, which for a trivial action are the homomorphisms (Exercise 15). Here $\theta(x) = x + 3k x$ with $k \in \lbrace 0, 1, 2 \rbrace$, that is $x \mapsto x + \iota(k \cdot \pi(x))$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]].

**Where else.** [[grp.homs.aut-of-cyclic]]; [[grp.extensions.complements-and-h1]], where the same functions count complements.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.05 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 5.** True or false: if $E = (G, \iota, \pi)$ and $E' = (G', \iota', \pi')$ are extensions of an abelian group $N$ by $Q$, and some isomorphism $\theta \colon G \to G'$ carries $\iota(N)$ onto $\iota'(N)$, then $Q$ acts on $N$ in the same way in $E$ and in $E'$.

<details>
<summary>Solution</summary>

**Answer.** False.

Let $N = V_4 = \lbrace e, a, b, c \rbrace$, $Q = C_2 = \lbrace e, q \rbrace$, $G = G' = D_4 = \langle r, s \rangle$ with $s r s^{-1} = r^{-1}$, and $K = \lbrace e, r^2, s, r^2 s \rbrace$, of index $2$ and so normal. Let $\pi = \pi'$ be the surjection $D_4 \to C_2$ with kernel $K$. Let $\iota$ send $a, b, c$ to $r^2, s, r^2 s$, and let $\iota'$ send $a, b, c$ to $s, r^2, r^2 s$. Both are isomorphisms onto $K$, and $\theta = \mathrm{id}$ carries $K$ onto $K$.

The element $r$ lifts $q$. It fixes $r^2$ and swaps $s$ and $r s r^{-1} = r^2 s$. Read through $\iota$, $q$ fixes $a$ and swaps $b$ and $c$. Read through $\iota'$, $q$ fixes $b$ and swaps $a$ and $c$. The two actions are different automorphisms of $V_4$.

What is true is part 3 of [[grp.extensions.twisted-classes]]: $E'$ is the twist of $E$ by the automorphism $\alpha$ of $V_4$ that swaps $a$ and $b$, and the actions are conjugate by $\alpha$. So the action is an invariant of the extension up to equivalence, but only its conjugacy class under $\operatorname{Aut}(N)$ (and $\operatorname{Aut}(Q)$) is an invariant of the middle group with its normal subgroup.

**Techniques.** [[tech.search-the-small-groups-first]]: the action must be non-trivial and $N$ must have automorphisms that move the action, so $N = V_4$ and $G = D_4$ are the first place to look.

**Where else.** Conjugate homomorphisms into $\operatorname{Aut}(N)$ give isomorphic semidirect products in [[grp.products.semidirect-isomorphism-criterion]]; [[grp.extensions.false-h2-ignores-the-action]] shows that the action changes the classification.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.06 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 6.** Find a group $G$ with a normal subgroup $N$ such that $N$ and $G/N$ are both nilpotent and $G$ is not. What is the least possible order of such a $G$?

<details>
<summary>Solution</summary>

**Answer.** $G = S_3$ with $N = A_3$; order $6$ is the least.

$A_3 \cong C_3$ and $S_3 / A_3 \cong C_2$ are abelian, and abelian groups are nilpotent of class at most $1$ ([[grp.nilpotent.nilpotent-group]]). The centre of $S_3$ is trivial: a transposition commutes only with $e$ and itself, and a $3$-cycle only with its powers. So the upper central series of $S_3$ is $\lbrace e \rbrace = Z_0 = Z_1 = Z_2 = \cdots$ and never reaches $S_3$: $S_3$ is not nilpotent.

Every group of order at most $5$ is abelian ([[grp.classification.order-up-to-7]]), hence nilpotent, so no smaller $G$ exists.

The contrast is with solvability, which passes from $N$ and $G/N$ to $G$ ([[grp.solvable.closure-properties]]). Nilpotency does pass when $N$ is central or when $G$ is a $p$-group ([[grp.nilpotent.p-groups-nilpotent]]), and that is why the witness must mix two primes.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** [[grp.zoo.s3]] is the least witness to many false statements of this kind; [[grp.extensions.false-split-means-direct]] uses it again.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.07 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 7.** Let $\theta \colon G \to G'$ be a homomorphism with $\theta \circ \iota = \iota'$ and $\pi' \circ \theta = \pi$, where $(G, \iota, \pi)$ and $(G', \iota', \pi')$ are extensions of $N$ by $Q$; the groups may be infinite. The lines below, put in order, prove that $\theta$ is injective and then that it is surjective. Two lines do not belong. Give the order and name the two lines.

- **A.** Then $\iota'(n) = \theta(\iota(n)) = \theta(g) = e$; as $\iota'$ is injective, $n = e$, so $g = e$ and $\theta$ is injective.
- **B.** So $\theta(g)^{-1} g'$ lies in $\ker \pi' = \iota'(N)$; write $\theta(g)^{-1} g' = \iota'(m)$ with $m \in N$.
- **C.** Let $g \in G$ with $\theta(g) = e$. Then $\pi(g) = \pi'(\theta(g)) = e$.
- **D.** Since $G$ is abelian, $g\, \iota(m) = \iota(m)\, g$.
- **E.** Now let $g' \in G'$, and choose $g \in G$ with $\pi(g) = \pi'(g')$, which exists because $\pi$ is surjective.
- **F.** Then $g' = \theta(g)\, \iota'(m) = \theta(g)\, \theta(\iota(m)) = \theta(g\, \iota(m))$, so $\theta$ is surjective.
- **G.** So $g$ lies in $\ker \pi = \iota(N)$; write $g = \iota(n)$ with $n \in N$.
- **H.** Since $|G| = |N|\,|Q| = |G'|$ and $\theta$ is injective, $\theta$ is surjective.
- **I.** Then $\pi'(\theta(g)^{-1} g') = \pi(g)^{-1} \pi'(g') = e$.

<details>
<summary>Solution</summary>

**Answer.** C, G, A, E, I, B, F. Lines D and H do not belong.

C introduces $g$ and shows $\pi(g) = e$; G uses that to write $g = \iota(n)$; A uses $n$ and ends the injectivity half. E introduces $g'$ and the auxiliary $g$; I computes the image of $\theta(g)^{-1} g'$ under $\pi'$, which only makes sense once $g$ is chosen; B uses I to produce $m$; F uses $m$. Each line starts from what the previous one produced, so no other order works.

Line D is false in general (the middle group of an extension need not be abelian) and is not needed: F multiplies in the order $g\, \iota(m)$ without moving anything. Line H uses $|G| = |N|\,|Q|$, which needs $G$ finite; the exercise allows infinite groups, and for those an injective homomorphism between isomorphic groups need not be onto ($x \mapsto 2x$ on $\mathbb{Z}$). For finite groups line H would replace E, I, B and F, which is Proof B of [[grp.extensions.equivalence-is-isomorphism]].

**Techniques.** None from the registry. The proof is an element chase through the two kernels and the two images.

**Where else.** The same chase proves that a homomorphism inducing isomorphisms on a normal subgroup and on the quotient is an isomorphism, in the form used by [[grp.extensions.twisted-classes]]; the kernel half is the argument of [[grp.homs.injective-iff-trivial-kernel]] that a map with trivial kernel is injective.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.08 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 8.** The argument below claims to show that if $\iota(N)$ lies in the centre of $G$, then the extension $(G, \iota, \pi)$ of $N$ by $Q$ has middle group isomorphic to $N \times Q$. Exactly one step is wrong. Which, and why?

> (1) For each $q \in Q$ choose $s(q) \in G$ with $\pi(s(q)) = q$, taking $s(e) = e$; this is possible because $\pi$ is surjective.
> (2) Define $\Phi \colon N \times Q \to G$ by $\Phi(n, q) = \iota(n)\, s(q)$.
> (3) $\Phi$ is injective: if $\iota(n)\, s(q) = \iota(n')\, s(q')$, applying $\pi$ gives $q = q'$, then $s(q) = s(q')$, so $\iota(n) = \iota(n')$ and $n = n'$.
> (4) $\Phi$ is surjective: for $g \in G$ put $q = \pi(g)$; then $g\, s(q)^{-1} \in \ker \pi = \iota(N)$, say $g\, s(q)^{-1} = \iota(n)$, and $g = \Phi(n, q)$.
> (5) $\Phi(n, q)\, \Phi(n', q') = \iota(n)\, s(q)\, \iota(n')\, s(q') = \iota(n)\, \iota(n')\, s(q)\, s(q')$, because $\iota(n')$ is central.
> (6) $s(q)\, s(q') = s(qq')$, because both sides are elements of $G$ that $\pi$ sends to $qq'$.
> (7) So $\Phi(n, q)\, \Phi(n', q') = \iota(nn')\, s(qq') = \Phi\big((n, q)(n', q')\big)$, and $\Phi$ is an isomorphism.

<details>
<summary>Solution</summary>

**Answer.** Step (6).

Two elements of $G$ with the same image under $\pi$ differ by an element of $\ker \pi = \iota(N)$; they need not be equal. The correct statement is $s(q)\, s(q') = \iota(f(q, q'))\, s(qq')$ for some $f(q, q') \in N$, and step (7) then gives $\Phi(n, q)\Phi(n', q') = \Phi\big((n n' f(q, q'), qq')\big)$, which is not the product in $N \times Q$ unless $f$ is trivial. The claim is false: $C_4 = \mathbb{Z}/4$ with $\iota(N) = \lbrace 0, 2 \rbrace$ is central, and with $s(1) = 1$ one has $s(1) + s(1) = 2 \ne 0 = s(0)$; $C_4$ is not $C_2 \times C_2$.

Every other step is correct: (1) to (4) show that $\Phi$ is a bijection for any extension, whatever $s$, and (5) is where centrality is used. The step treats the set-theoretic choice $s$ as a homomorphism.

**Techniques.** [[tech.choose-a-section-and-measure-its-failure]]: the failure of $s$ to be a homomorphism is exactly $f$.

**Where else.** The function $f$ is the factor set of [[grp.extensions.factor-set]]; the extension is a direct product exactly when $s$ can be chosen with $f$ trivial, [[grp.extensions.split-central-is-direct]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.09 form=compute marking=rule level=2 check=attacked -->
**Exercise 9.** Let $n \ge 1$. Let $E = (\mathbb{Z}, \iota, \pi)$ with $\iota(m) = nm$ and $\pi(x) = x \bmod n$, an extension of $\mathbb{Z}$ by $\mathbb{Z}/n$, and let $E' = (\mathbb{Z}, \iota, -\pi)$. For which $n$ are $E$ and $E'$ equivalent?

<details>
<summary>Solution</summary>

**Answer.** Exactly for $n = 1$ and $n = 2$.

$-\pi$ is a surjective homomorphism with the same kernel $n\mathbb{Z}$, so $E'$ is an extension. A homomorphism $\theta \colon \mathbb{Z} \to \mathbb{Z}$ is $x \mapsto kx$ with $k = \theta(1)$. The condition $\theta \iota = \iota$ says $knm = nm$ for all $m$, so $k = 1$ and $\theta$ is the identity. The condition $(-\pi) \circ \theta = \pi$ then says $-x \equiv x \pmod n$ for every $x$, that is $n$ divides $2x$ for all $x$, that is $n \mid 2$.

For $n \ge 3$ this is an infinite witness to [[grp.extensions.false-isomorphic-middle-groups-equivalent]]: $E'$ is the twist of $E$ by the inversion of $\mathbb{Z}/n$, and the identity of $\mathbb{Z}$ is an isomorphism of middle groups carrying kernel to kernel.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]].

**Where else.** [[grp.extensions.eg-c9-two-ways]] is the same phenomenon on $\mathbb{Z}/9$; [[grp.homs.aut-of-cyclic]] pins down the automorphisms of a cyclic group the same way.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.10 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 10.** Find a group $N$, all of whose automorphisms are inner, and an extension of $N$ by $C_2$ whose middle group is not isomorphic to $N \times C_2$. Can $N$ be trivial?

<details>
<summary>Solution</summary>

**Answer.** $N = C_2$ and the extension $\lbrace 0, 2 \rbrace \to \mathbb{Z}/4 \to \mathbb{Z}/2$. $N$ cannot be trivial.

$\operatorname{Aut}(C_2)$ is trivial, since an automorphism must fix the only non-identity element, so every automorphism of $C_2$ is inner. The middle group $C_4$ has an element of order $4$, and $C_2 \times C_2$ has none. If $N$ is trivial, $\pi$ is an isomorphism and the middle group is $C_2 \cong N \times C_2$; so $C_2$ is the least possible $N$.

$C_2$ has non-trivial centre, and that is essential: when $Z(N)$ is trivial and every automorphism is inner, every extension is a direct product (Exercise 16).

**Techniques.** [[tech.look-at-the-smallest-case]].

**Where else.** [[grp.extensions.eg-extensions-of-c2-by-c2]]; [[grp.extensions.false-every-extension-splits]] uses the same extension.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $(G, \iota, \pi)$ be an extension of a finite group $N$ by a finite group $Q$. Prove that the composition factors of $G$, counted with multiplicity and up to isomorphism, are those of $N$ together with those of $Q$.

<details>
<summary>Solution</summary>

Take composition series $\lbrace e \rbrace = N_0 \trianglelefteq N_1 \trianglelefteq \cdots \trianglelefteq N_r = N$ and $\lbrace e \rbrace = Q_0 \trianglelefteq Q_1 \trianglelefteq \cdots \trianglelefteq Q_s = Q$; finite groups have them ([[grp.series.composition-series]]).

*The bottom part.* $\iota$ is an isomorphism from $N$ onto $K = \iota(N)$, so $\lbrace e \rbrace = \iota(N_0) \trianglelefteq \cdots \trianglelefteq \iota(N_r) = K$ is a composition series of $K$, with $\iota(N_j)/\iota(N_{j-1}) \cong N_j / N_{j-1}$.

*The top part.* Let $M_k = \pi^{-1}(Q_k)$. Then $M_0 = \ker \pi = K$ and $M_s = G$. For $m \in M_k$ and $x \in M_{k-1}$, $\pi(m x m^{-1}) = \pi(m)\, \pi(x)\, \pi(m)^{-1} \in Q_{k-1}$, since $Q_{k-1}$ is normal in $Q_k$; so $M_{k-1} \trianglelefteq M_k$. The map $M_k \to Q_k / Q_{k-1}$, $m \mapsto \pi(m) Q_{k-1}$, is a homomorphism, surjective because $\pi$ maps $M_k$ onto $Q_k$ (every element of $Q_k$ is $\pi$ of something, which then lies in $M_k$), and its kernel is $\pi^{-1}(Q_{k-1}) = M_{k-1}$. By [[grp.homs.first-isomorphism]], $M_k / M_{k-1} \cong Q_k / Q_{k-1}$, which is simple. This is the correspondence of subgroups of $Q$ with subgroups of $G$ containing $K$ ([[grp.homs.correspondence]]), checked by hand.

*Together.* $\lbrace e \rbrace = \iota(N_0) \trianglelefteq \cdots \trianglelefteq \iota(N_r) = M_0 \trianglelefteq M_1 \trianglelefteq \cdots \trianglelefteq M_s = G$ is a chain of subgroups, each normal in the next, with simple factors: it is a composition series of $G$, and its factors are those of $N$ followed by those of $Q$. By [[grp.series.jordan-holder]] every composition series of $G$ has the same factors with multiplicity. $\blacksquare$

In particular the composition length of $G$ is the sum of those of $N$ and $Q$, and $G$ is solvable exactly when $N$ and $Q$ are, since a finite group is solvable exactly when its composition factors have prime order ([[grp.solvable.solvable-equivalent-definitions]]).

**Techniques.** [[tech.lift-from-a-quotient]] (the series of $Q$ pulled back to $G$) and [[tech.assemble-from-normal-subgroup-and-quotient]].

**Where else.** [[grp.solvable.closure-properties]]; [[grp.series.composition-series-through-a-normal-subgroup]]; the order formula $|G| = |N|\,|Q|$ is the shadow of this statement in which each factor is replaced by its order.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.12 form=true-false marking=rule level=3 check=attacked,script -->
**Exercise 12.** True or false: any two extensions of $C_2$ by $C_4$ whose middle groups are isomorphic are equivalent.

<details>
<summary>Solution</summary>

**Answer.** True.

*The middle groups.* A middle group has order $8$ and a normal subgroup of order $2$ with quotient $C_4$. Of the five groups of order $8$ ([[grp.classification.order-8]]): $C_2^3$ has exponent $2$, so no quotient $C_4$; in $D_4$ and $Q_8$ a normal subgroup of order $2$ is central, hence the centre, and the quotient by the centre is $V_4$ (every element squares into the centre). That leaves $C_8$, with $K = \langle 4 \rangle$, and $C_4 \times C_2$, with $K_1 = \langle (0, 1) \rangle$ or $K_2 = \langle (2, 1) \rangle$ (the quotient by $\langle (2, 0) \rangle$ is $V_4$).

*One class on each.* Use [[grp.extensions.count-classes-on-a-middle-group]] with $P = \operatorname{Aut}(C_2) \times \operatorname{Aut}(C_4)$, which has order $2$, its non-identity element being inversion on $C_4$. On $C_8$, the inversion $x \mapsto -x$ preserves $K$ and induces inversion on $C_8 / K \cong C_4$, so $\rho$ is onto and there is one class. On $C_4 \times C_2$, the homomorphism $\sigma$ with $\sigma(1, 0) = (1, 1)$ and $\sigma(0, 1) = (2, 1)$ is an automorphism (the images have orders $4$ and $2$, as a homomorphism from $C_4 \times C_2$ requires, and they generate, since $(1,1) + (2,1) = (3, 0)$), and it carries $K_1$ to $K_2$: one orbit of subgroups. The inversion of $C_4 \times C_2$ preserves $K_1$ and induces inversion on the quotient, $C_4$: one class. So each middle group carries exactly one class, and there are two classes in all.

**Techniques.** None from the registry. The solution lists the candidate middle groups and applies the count of classes on each.

**Where else.** [[grp.extensions.false-isomorphic-middle-groups-equivalent]], where the same count gives more than one class; [[grp.extensions.central-extensions-of-cyclic]] explains why both middle groups are abelian.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.13 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 13.** Find all extensions of $V_4$ by $C_2$ up to equivalence, and the middle group of each.

<details>
<summary>Solution</summary>

**Answer.** Seven classes: one on $C_2 \times C_2 \times C_2$, three on $C_4 \times C_2$, three on $D_4$.

*Candidate pairs $(G, K)$.* $G$ has order $8$ and a subgroup $K \cong V_4$, normal because of index $2$. $C_8$ and $Q_8$ have none ($C_8$ has one subgroup of order $4$, cyclic; $Q_8$ has one element of order $2$). $C_2^3 = \mathbb{F}_2^3$ has seven, the planes, and the invertible $3 \times 3$ matrices over $\mathbb{F}_2$ permute them transitively (a basis of one plane extends to a basis of $\mathbb{F}_2^3$, and so does a basis of another). $C_4 \times C_2 = \langle x \rangle \times \langle y \rangle$ has one, $\lbrace e, x^2, y, x^2 y \rbrace$, its elements of order at most $2$. $D_4$ has two, $K_1 = \lbrace e, r^2, s, r^2 s \rbrace$ and $K_2 = \lbrace e, r^2, rs, r^3 s \rbrace$; the automorphism $r \mapsto r$, $s \mapsto rs$ of $D_4$ (it respects $s^2 = e$ and $s r s^{-1} = r^{-1}$, since $(rs)^2 = e$ and $(rs) r (rs)^{-1} = r^{-1}$) carries $K_1$ to $K_2$. So there is one orbit of $K$ in each of the three groups.

*The count.* Apply [[grp.extensions.count-classes-on-a-middle-group]] with $P = \operatorname{Aut}(V_4) \times \operatorname{Aut}(C_2) \cong S_3$, of order $6$.

- $C_2^3$ with a plane $K$: every automorphism of $K$ extends to $C_2^3$ (send a third basis vector to itself), so $\rho$ is onto. One class.
- $C_4 \times C_2$: every automorphism fixes $x^2$, the only non-identity square, so $\rho$ lands in the stabiliser of $x^2$ in $\operatorname{Aut}(K) \cong S_3$, of order $2$; the automorphism $x \mapsto x$, $y \mapsto x^2 y$ swaps $y$ and $x^2 y$, so the image has order $2$. Three classes.
- $D_4$ with $K_1$: every automorphism fixes $r^2$, the generator of the centre, so again the image has order at most $2$; conjugation by $r$ swaps $s$ and $r^2 s$. Three classes.

*What tells the classes apart.* On $C_4 \times C_2$ the action is trivial, and the three classes differ in which element of $V_4$ is the square of a lift ([[grp.extensions.false-isomorphic-middle-groups-equivalent]]). On $D_4$ the three classes have three different actions: the generator of $C_2$ fixes one of $a, b, c$ and swaps the other two (Exercise 5). On $C_2^3$ the action is trivial and the square of every lift is $e$.

The same seven classes come out of the factor sets of [[grp.extensions.factor-set]]: four for the trivial action and one for each of the three non-trivial actions.

**Techniques.** [[tech.distinguish-by-an-invariant]] (the square of a lift, and the action, separate the classes on one middle group).

**Where else.** [[grp.extensions.false-h2-ignores-the-action]] (the same kernel and quotient with the two kinds of action); [[grp.extensions.central-extensions-of-c2-by-v4]] (the reverse problem, kernel $C_2$ and quotient $V_4$).

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.14 form=explore marking=judged level=3 check=attacked -->
**Exercise 14.** Let $p$ be a prime.

(a) For $p = 2, 3, 5$, find the number of equivalence classes of extensions of $C_p$ by $C_p$, and the number of their middle groups up to isomorphism.

(b) State a conjecture for general $p$ and prove it.

(c) How many self-equivalences does each extension have?

<details>
<summary>Solution</summary>

**(a)**

| $p$ | classes | middle groups |
|---|---|---|
| $2$ | $2$ | $2$: $C_4$ once, $V_4$ once |
| $3$ | $3$ | $2$: $C_9$ twice, $C_3 \times C_3$ once |
| $5$ | $5$ | $2$: $C_{25}$ four times, $C_5 \times C_5$ once |

The rows for $p = 2$ and $p = 3$ are [[grp.extensions.eg-extensions-of-c2-by-c2]] and [[grp.extensions.eg-c9-two-ways]]; the row for $p = 5$ follows from the proof of (b).

**(b) Conjecture.** There are exactly $p$ classes: $p - 1$ on $C_{p^2}$ and one on $C_p \times C_p$.

*Proof.* A group of order $p^2$ is $C_{p^2}$ or $C_p \times C_p$ ([[grp.pgroups.order-p-squared]]). Use [[grp.extensions.count-classes-on-a-middle-group]], with $P = \operatorname{Aut}(C_p) \times \operatorname{Aut}(C_p)$ of order $(p-1)^2$.

On $C_{p^2} = \mathbb{Z}/p^2$ the only subgroup of order $p$ is $K = p\mathbb{Z}/p^2$. The automorphisms are $x \mapsto ux$ with $u$ prime to $p$ ([[grp.homs.aut-of-cyclic]]). Such a map sends $pk$ to $u \cdot pk$, so it acts on $K \cong \mathbb{Z}/p$ as multiplication by $u \bmod p$, and on $C_{p^2}/K \cong \mathbb{Z}/p$ also as multiplication by $u \bmod p$. So $\rho(u) = (u \bmod p,\ u \bmod p)$, and the image is the diagonal, of order $p - 1$. That gives $(p-1)^2/(p-1) = p - 1$ classes.

On $C_p \times C_p = \mathbb{F}_p^2$ the automorphisms are the invertible matrices, acting on column vectors ([[grp.pgroups.aut-of-small-p-groups]]: a homomorphism respects addition, hence multiplication by integers, so it is $\mathbb{F}_p$-linear). They permute the $p + 1$ lines transitively, since a non-zero vector $v$ extends to a basis $v, w$ and the matrix with columns $v, w$ carries $(1, 0)$ to $v$; so take $K$ spanned by $(1, 0)$. The matrices fixing $K$ are those with rows $(a, b)$ and $(0, d)$, $ad \ne 0$; such a matrix acts on $K$ by $a$ and on the quotient by $d$. Every pair $(a, d)$ occurs, so $\rho$ is onto: one class. In all, $p$ classes on two middle groups.

A second proof, without the count: $G$ is abelian, and for a lift $t$ of a fixed generator of $Q$, the element $c = \iota^{-1}(t^p)$ of $N$ does not depend on $t$ (another lift is $t\, \iota(m)$, and $(t\iota(m))^p = t^p \iota(m)^p = t^p$) and is unchanged by equivalence. Each value of $c$ occurs: $c = e$ on $C_p \times C_p$, and $c \ne e$ on $\mathbb{Z}/p^2$ with $\iota(k) = pk$ and $\pi(x) = c^{-1} x \bmod p$, writing $N = \mathbb{Z}/p$ additively, where $t = c$ is a lift of $1$ with $pt = \iota(c)$. Two extensions with the same $c$ are equivalent by $\iota(n) t^k \mapsto \iota'(n) t'^k$, as in the case $p = 2$. So the classes correspond to the $p$ elements of $N$.

**(c)** $p$ each. By part 2 of the count, the self-equivalences form $\ker \rho$: on $\mathbb{Z}/p^2$ the multipliers $u \equiv 1 \pmod p$, of which there are $p$; on $\mathbb{F}_p^2$ the matrices with rows $(1, b)$ and $(0, 1)$, again $p$. This is also the number of homomorphisms $C_p \to C_p$, as Exercise 15 predicts.

A reader might go on to ask the same for kernel $C_p$ and quotient $C_q$ with $p \ne q$: then there are as many classes as homomorphisms $C_q \to \operatorname{Aut}(C_p)$, and all of them split, which is the subject of [[grp.extensions.order-kills-cohomology]].

**Techniques.** [[tech.tabulate-and-guess]]; [[tech.look-at-the-smallest-case]]; [[tech.distinguish-by-an-invariant]] in the second proof.

**Where else.** [[grp.sylow.order-pq]] (the groups of order $pq$, by the same kind of count); [[grp.extensions.h2-of-cyclic]] (the general answer for a cyclic quotient).

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $(G, \iota, \pi)$ be an extension of an abelian group $N$, written additively, by $Q$, and let $Q$ act on $N$ as in the extension: $\iota(x \cdot a) = g\, \iota(a)\, g^{-1}$ for any $g$ with $\pi(g) = x$. Let $D$ be the set of functions $d \colon Q \to N$ with $d(xy) = d(x) + x \cdot d(y)$ for all $x, y \in Q$. Prove that $D$ is a group under pointwise addition, and that the self-equivalences of the extension form a group isomorphic to $D$.

<details>
<summary>Solution</summary>

*$D$ is a group.* Each $a \mapsto x \cdot a$ is an automorphism of $N$, so if $d, d' \in D$ then $(d + d')(xy) = d(x) + x\cdot d(y) + d'(x) + x \cdot d'(y) = (d + d')(x) + x \cdot (d + d')(y)$, using that $N$ is abelian; likewise for $-d$ and for the zero function. So $D$ is a subgroup of the abelian group of all functions $Q \to N$.

*From a self-equivalence to an element of $D$.* Let $\theta$ be a self-equivalence. For $g \in G$, $\pi(\theta(g)\, g^{-1}) = \pi(g)\, \pi(g)^{-1} = e$, so $\theta(g)\, g^{-1} \in \iota(N)$; define $\delta(g) \in N$ by $\iota(\delta(g)) = \theta(g)\, g^{-1}$. If $\pi(h) = \pi(g)$ then $h = \iota(a)\, g$ for some $a \in N$, and

$$\theta(h)\, h^{-1} = \theta(\iota(a))\, \theta(g)\, g^{-1}\, \iota(a)^{-1} = \iota(a)\, \big(\theta(g) g^{-1}\big)\, \iota(a)^{-1} = \theta(g)\, g^{-1},$$

using $\theta \iota = \iota$ and that $\iota(N)$ is abelian. So $\delta(g)$ depends only on $\pi(g)$: there is a function $d \colon Q \to N$ with

$$\theta(g) = \iota\big(d(\pi(g))\big)\, g \qquad \text{for all } g \in G .$$

For $x, y \in Q$ choose lifts $g, h$; then $gh$ lifts $xy$, and

$$\theta(g)\theta(h) = \iota(d(x))\, g\, \iota(d(y))\, h = \iota(d(x))\, \big(g\, \iota(d(y))\, g^{-1}\big)\, gh = \iota\big(d(x) + x \cdot d(y)\big)\, gh .$$

Since $\theta(gh) = \iota(d(xy))\, gh$ and $\theta(gh) = \theta(g)\theta(h)$, injectivity of $\iota$ gives $d(xy) = d(x) + x \cdot d(y)$: $d \in D$.

*From an element of $D$ to a self-equivalence.* Given $d \in D$, put $\theta_d(g) = \iota(d(\pi(g)))\, g$. The computation above, read backwards, shows $\theta_d(gh) = \theta_d(g)\theta_d(h)$. From $d(e) = d(e) + e \cdot d(e) = 2 d(e)$ we get $d(e) = 0$, so $\theta_d(\iota(a)) = \iota(a)$; and $\pi(\theta_d(g)) = \pi(g)$ because $\iota(N) = \ker \pi$. So $\theta_d$ is a morphism from the extension to itself, an automorphism of $G$ by [[grp.extensions.equivalence-is-isomorphism]].

*The two constructions are inverse, and respect the operations.* The first paragraph shows $\theta = \theta_d$ for the $d$ it produces, and the $d$ produced from $\theta_d$ is $d$, by injectivity of $\iota$. Finally, since $\theta_{d'}$ does not change $\pi(g)$,

$$\theta_d\big(\theta_{d'}(g)\big) = \iota\big(d(\pi(g))\big)\, \iota\big(d'(\pi(g))\big)\, g = \iota\big((d + d')(\pi(g))\big)\, g = \theta_{d + d'}(g) .$$

So $d \mapsto \theta_d$ is an isomorphism from $(D, +)$ onto the group of self-equivalences under composition. $\blacksquare$

In particular the self-equivalences commute with one another, even when $G$ is not abelian. For the trivial action, $D$ is the group of homomorphisms $Q \to N$, which explains the coincidence in Exercise 4.

**Techniques.** [[tech.check-well-definedness]] ($\theta(g) g^{-1}$ depends only on $\pi(g)$).

**Where else.** The functions in $D$ are the derivations of [[grp.extensions.derivation]], and in a split extension they also parametrise the complements, [[grp.extensions.complements-and-h1]]. By [[grp.extensions.count-classes-on-a-middle-group]] the same group is $\ker \rho$.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.16 form=prove marking=judged level=3 check=attacked -->
**Exercise 16.** Let $N$ be a group with trivial centre, all of whose automorphisms are inner. Prove that every extension $(G, \iota, \pi)$ of $N$ by any group $Q$ is equivalent to the extension $(N \times Q,\ n \mapsto (n, e),\ (n, q) \mapsto q)$.

<details>
<summary>Solution</summary>

Let $K = \iota(N)$ and let $C = C_G(K)$, the set of elements of $G$ commuting with every element of $K$.

*$C$ is normal.* For $g \in G$ and $c \in C$, the element $gcg^{-1}$ commutes with $g k g^{-1}$ for every $k \in K$, and $gKg^{-1} = K$ because $K$ is normal; so $gcg^{-1} \in C$.

*$C \cap K = \lbrace e \rbrace$.* An element of $C \cap K$ is $\iota(z)$ with $\iota(z)$ commuting with all of $\iota(N)$, so $z \in Z(N) = \lbrace e \rbrace$.

*$G = KC$.* Let $g \in G$. The automorphism $\kappa_g$ of $N$, $\iota(\kappa_g(n)) = g\, \iota(n)\, g^{-1}$, is inner by hypothesis: $\kappa_g = c_m$ for some $m \in N$. Then for every $n$,

$$\big(\iota(m)^{-1} g\big)\, \iota(n)\, \big(\iota(m)^{-1} g\big)^{-1} = \iota(m)^{-1}\, \iota(m n m^{-1})\, \iota(m) = \iota(n),$$

so $\iota(m)^{-1} g \in C$ and $g = \iota(m) \cdot \iota(m)^{-1} g \in KC$.

So $K$ and $C$ are normal subgroups with $KC = G$ and $K \cap C = \lbrace e \rbrace$, and $G$ is their internal direct product ([[grp.products.internal-direct-product]]): $(k, c) \mapsto kc$ is an isomorphism $K \times C \to G$, and elements of $K$ commute with elements of $C$.

*$C$ is a copy of $Q$.* The restriction of $\pi$ to $C$ has kernel $C \cap K = \lbrace e \rbrace$ and is onto, since $\pi(kc) = \pi(c)$; let $\sigma \colon Q \to C$ be its inverse, an isomorphism.

*The equivalence.* Define $\theta \colon N \times Q \to G$ by $\theta(n, q) = \iota(n)\, \sigma(q)$. It is a homomorphism, because $\iota$ and $\sigma$ are and elements of $K$ commute with elements of $C$. It satisfies $\theta(n, e) = \iota(n)$ and $\pi(\theta(n, q)) = \pi(\sigma(q)) = q$. So it is a morphism from the direct product extension to $(G, \iota, \pi)$, and the two are equivalent. $\blacksquare$

Examples of such $N$: $S_3$ ([[grp.homs.aut-of-s3]]), and $S_n$ for $n \ge 3$, $n \ne 6$, whose centre is trivial ([[grp.permutations.centre-of-sn]]) and whose automorphisms are all inner ([[grp.permutations.aut-of-sn]]). The hypothesis on the centre cannot be dropped: $N = C_2$ has only the identity automorphism and the non-split extension $C_4$ (Exercise 10).

**Techniques.** [[tech.recognise-a-product-from-inside]]; [[tech.act-on-normal-subgroup-by-automorphisms]] (the map $g \mapsto \kappa_g$, with kernel $C$).

**Where else.** [[grp.extensions.split-central-is-direct]], another route from a complement to a direct product; [[grp.homs.inner-automorphisms]], where $\operatorname{Inn}(N) \cong N/Z(N)$ is the same comparison of $N$ with its automorphisms.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.extension-problem.17 form=prove marking=judged level=4 check=attacked -->
**Exercise 17.** Let $N$ be a group with trivial centre and $Q$ any group. Prove that sending an extension to its outer action is a bijection from the equivalence classes of extensions of $N$ by $Q$ to the homomorphisms $Q \to \operatorname{Out}(N)$.

<details>
<summary>Solution</summary>

By [[grp.extensions.outer-action]] part 5 the map is well defined on classes. Write $\mathrm{pr} \colon \operatorname{Aut}(N) \to \operatorname{Out}(N)$ for the quotient map.

*A model for each $\psi$.* Given a homomorphism $\psi \colon Q \to \operatorname{Out}(N)$, let

$$P_\psi = \lbrace (\alpha, q) \in \operatorname{Aut}(N) \times Q : \mathrm{pr}(\alpha) = \psi(q) \rbrace .$$

It contains $(\mathrm{id}, e)$, and it is closed under products and inverses because $\mathrm{pr}$ and $\psi$ are homomorphisms; so it is a subgroup of $\operatorname{Aut}(N) \times Q$. Let $j \colon N \to P_\psi$, $j(n) = (c_n, e)$, and $p \colon P_\psi \to Q$, $p(\alpha, q) = q$. Then $j$ is a homomorphism, injective because $c_n = \mathrm{id}$ only for $n \in Z(N) = \lbrace e \rbrace$. The kernel of $p$ is the set of $(\alpha, e)$ with $\alpha$ inner, which is $j(N)$. And $p$ is onto, because the coset $\psi(q)$ is not empty. So $E_\psi = (P_\psi, j, p)$ is an extension of $N$ by $Q$. Its outer action is $\psi$: the element $(\alpha, q)$ conjugates $(c_n, e)$ to $(\alpha c_n \alpha^{-1}, e) = (c_{\alpha(n)}, e) = j(\alpha(n))$, so $\kappa_{(\alpha, q)} = \alpha$, whose class is $\psi(q)$. So the map is onto.

*Every extension is equivalent to its model.* Let $E = (G, \iota, \pi)$ have outer action $\psi$, and define $\Theta \colon G \to P_\psi$ by $\Theta(g) = (\kappa_g, \pi(g))$. It lands in $P_\psi$ because $\mathrm{pr}(\kappa_g) = \psi(\pi(g))$ by the definition of $\psi$, and it is a homomorphism because $g \mapsto \kappa_g$ and $\pi$ are. Also $\Theta(\iota(n)) = (\kappa_{\iota(n)}, e) = (c_n, e) = j(n)$ and $p \circ \Theta = \pi$. So $\Theta$ is a morphism from $E$ to $E_\psi$.

*So the map is injective.* Two extensions with the same outer action $\psi$ are both equivalent to $E_\psi$, hence to each other. $\blacksquare$

Exercise 16 is the case $\operatorname{Out}(N) = 1$: only the trivial homomorphism exists, and its model $P_\psi = \operatorname{Inn}(N) \times Q \cong N \times Q$. When $Z(N)$ is not trivial the map need not be injective: $N = C_2$ has $\operatorname{Out}(N) = 1$ and two classes of extensions by $C_2$. Whether every homomorphism $Q \to \operatorname{Out}(N)$ then comes from some extension is a harder question, not taken up here.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]]; [[tech.realise-inside-a-concrete-group]] (every extension is modelled inside $\operatorname{Aut}(N) \times Q$).

**Where else.** [[grp.products.holomorph]], another group built inside a product with $\operatorname{Aut}(N)$; [[grp.extensions.factor-set]], the opposite case of an abelian kernel, where $\operatorname{Inn}(N)$ is trivial and the classes for one action form $H^2$.

</details>

## Techniques in this lesson

**[[tech.act-on-normal-subgroup-by-automorphisms]]: let $G$ act on a normal subgroup by conjugation.** The outer action is this move made into an invariant of the extension: $g \mapsto \kappa_g$ is a homomorphism $G \to \operatorname{Aut}(N)$, and $\iota(N)$ acts through $\operatorname{Inn}(N)$. Used in [[grp.extensions.outer-action]], in [[grp.extensions.eg-outer-action]], and in Exercises 1, 16 (where its kernel $C_G(\iota(N))$ is the complement) and 17 (where it embeds the extension in $\operatorname{Aut}(N) \times Q$). Where else: [[grp.homs.n-over-c]]; [[grp.extensions.burnside-normal-complement]].

**[[tech.check-well-definedness]]: take two representatives and compare.** Lifts of an element of $Q$ differ by an element of $\iota(N)$, so whatever is defined from a lift must be checked against the choice. Used in [[grp.extensions.outer-action]] part 2 and Exercise 2 (the automorphisms change by an inner one), in the definition of $\beta$ in the proof of [[grp.extensions.twisted-classes]], in the invariant $\sigma$ of [[grp.extensions.eg-extensions-of-c2-by-c2]] and of [[grp.extensions.false-isomorphic-middle-groups-equivalent]], and in Exercise 15. Where else: [[grp.cosets.quotient-group]]; [[grp.extensions.transfer]].

**[[tech.transport-structure-along-an-isomorphism]]: carry a statement across an isomorphism.** An isomorphism of middle groups carries one extension to another with the same middle group, and part 3 of [[grp.extensions.count-classes-on-a-middle-group]] and the proof of [[grp.extensions.twisted-classes]] move extensions along it instead of re-proving anything. Where else: [[grp.actions.stabilisers-conjugate]]; [[grp.homs.characteristic-subgroup]].

**[[tech.compare-sizes-to-force-equality]]: an injective map between finite sets of one size is bijective.** Proof B of [[grp.extensions.equivalence-is-isomorphism]], which needs finiteness. Where else: [[grp.cosets.lagrange]]; [[grp.homs.fixed-point-free-automorphism]].

**[[tech.distinguish-by-an-invariant]]: compute something every equivalence preserves.** The action, the outer action and the square of a lift ($\sigma$) separate classes in [[grp.extensions.eg-extensions-of-c2-by-c2]], [[grp.extensions.eg-outer-action]], [[grp.extensions.false-isomorphic-middle-groups-equivalent]] and Exercises 13 and 14. Where else: [[grp.classification.order-8]]; [[grp.extensions.false-pairing-determines-class]].

**[[tech.search-the-small-groups-first]] and [[tech.look-at-the-smallest-case]]: test on the small groups, and settle the smallest case fully.** The witnesses of the false statements here are all small groups: $C_4$ and $V_4$, of order $4$, the least possible; $C_4 \times C_2$, of order $8$, the least possible for each of the three statements it refutes ([[grp.extensions.false-isomorphic-middle-groups-equivalent]], [[grp.extensions.false-isomorphic-kernels-isomorphic-quotients]] and the dual statement inside that unit); $V_4$ again for the two weakened five lemmas; and $S_3 \times C_2$ for lifts that fail to give an action. Exercises 5, 6 and 10 ask for such witnesses ($D_4$, $S_3$ and $C_2$ inside $C_4$; in Exercise 6 the order $6$ is shown to be least), and Exercise 14 starts from $p = 2$. Where else: [[grp.zoo.counterexamples]]; [[grp.pgroups.order-p-squared]].

**[[tech.drop-a-hypothesis]]: remove one hypothesis and look for a witness.** The two false versions of the five lemma, [[grp.extensions.false-five-lemma-kernel-into-kernel]] and [[grp.extensions.false-five-lemma-without-quotient]], drop one condition each. Where else: [[grp.cosets.lagrange]]; [[grp.zoo.counterexamples]].

**[[tech.choose-a-section-and-measure-its-failure]]: pick lifts and record how far they are from a homomorphism.** Exercise 8 (the flaw is to ignore the failure) and [[grp.extensions.false-lifts-give-an-action]] (the failure is an inner automorphism). This is the starting point of [[grp.extensions.factor-set]]. Where else: [[grp.extensions.transfer]]; [[grp.solvable.schur-zassenhaus]].

**[[tech.pin-down-a-map-by-generator-images]]: a homomorphism is fixed by the image of a generator.** Exercises 4 and 9, and the automorphisms of $C_9$ in [[grp.extensions.eg-c9-two-ways]]. Where else: [[grp.homs.aut-of-cyclic]]; [[grp.products.semidirect-isomorphism-criterion]].

**[[tech.lift-from-a-quotient]] and [[tech.assemble-from-normal-subgroup-and-quotient]]: pull a series of $Q$ back to $G$ and join it to a series of $N$.** Exercise 11. Where else: [[grp.solvable.closure-properties]]; [[grp.homs.correspondence]].

**[[tech.tabulate-and-guess]]: tabulate small cases and conjecture.** Exercise 14. Where else: [[grp.classification.order-up-to-15]]; [[grp.pgroups.counting-subgroups]].

**[[tech.recognise-a-product-from-inside]]: find two normal subgroups meeting only in $e$ whose product is the group.** Exercise 16. Where else: [[grp.products.internal-direct-product]]; [[grp.sylow.order-pq]].

**[[tech.realise-inside-a-concrete-group]]: model the group inside a known one.** Exercise 17, where every extension of a centreless $N$ lives inside $\operatorname{Aut}(N) \times Q$. Where else: [[grp.permutations.cayley]]; [[grp.products.holomorph]].

**A move without a registry entry.** To count extensions on one middle group, compare $\operatorname{Aut}(G)_K$ with $\operatorname{Aut}(K) \times \operatorname{Aut}(G/K)$: [[grp.extensions.count-classes-on-a-middle-group]], used in [[grp.extensions.eg-c9-two-ways]], [[grp.extensions.false-isomorphic-middle-groups-equivalent]] and Exercises 12, 13 and 14. Exercises 3, 7 and 12 are tagged with no technique from the registry, and each says what it does instead.

## Connections

- **What this lesson uses.** The first isomorphism theorem ([[grp.homs.first-isomorphism]]) identifies $G/\iota(N)$ with $Q$ and turns each surjection with kernel $K$ into an isomorphism $G/K \to Q$. Inner and outer automorphisms ([[grp.homs.inner-automorphisms]], [[grp.homs.outer-automorphism-group]]) are the target of the outer action. Lagrange's theorem gives $|G| = |N|\,|G/N|$, used in Proof B of the five lemma, in [[grp.extensions.eg-extensions-of-c2-by-c2]] and in the least-order arguments of the false statements. Composition series and Jordan–Hölder ([[grp.series.composition-series]], [[grp.series.jordan-holder]]) explain why the extension problem is the problem.
- **What uses it.** Every later lesson of the cluster works up to equivalence. [[lesson.grp.extensions.split-extensions]] picks out the extensions equivalent to a semidirect product; [[grp.extensions.factor-set]] turns the classes with abelian kernel and a fixed action into the group $H^2(Q, N)$, and its count must agree with [[grp.extensions.count-classes-on-a-middle-group]] (it does on every case computed here: Exercises 13 and 14); [[grp.extensions.derivation]] gives the self-equivalences of Exercise 15 their name.
- **What it is the same idea as.** The count of classes on one middle group is an orbit count ([[grp.actions.orbit-stabiliser]]): $\operatorname{Aut}(K) \times \operatorname{Aut}(G/K)$ acts simply transitively on the extensions on $(G, K)$, and the classes are the orbits of the image of $\operatorname{Aut}(G)_K$. The injectivity half of the five lemma is the argument of [[grp.homs.injective-iff-trivial-kernel]] carried through two kernels in turn.
- **What it generalises.** A semidirect product ([[grp.products.semidirect-product]]) and a direct product ([[grp.products.direct-product]]) are extensions, with the inclusion and the projection; the classification of semidirect products up to isomorphism by actions up to automorphisms ([[grp.products.semidirect-isomorphism-criterion]]) is the split case of [[grp.extensions.twisted-classes]].
- **What it is easily confused with.** Equivalence of extensions and isomorphism of middle groups: [[grp.extensions.false-isomorphic-middle-groups-equivalent]]. Isomorphic kernels and isomorphic quotients inside one group: [[grp.extensions.false-isomorphic-kernels-isomorphic-quotients]] is the same statement, with the same witness, as [[grp.homs.false-iso-subgroups-iso-quotients]], met there among quotients and here among extensions. A morphism of extensions and a homomorphism that merely respects $N$: [[grp.extensions.false-five-lemma-kernel-into-kernel]]. The action of $Q$ on $N$, which exists for abelian $N$, and the outer action, which is all there is in general: [[grp.extensions.false-lifts-give-an-action]].
- **Outside group theory.** The five lemma and the notion of equivalent extensions are the same for modules over a ring, where the classes with fixed ends form a group $\operatorname{Ext}^1$. No further connection was looked for.

## Check record

Written on 5 December 2026, and attacked twice the same day. Every unit is marked `attacked`: round 1 examined all of them.

**Attack, round 1 (5 December 2026).** A second agent, given only the text, re-derived every proof and exercise solution by hand and recomputed by its own brute-force scripts the classes of extensions for kernel and quotient $C_2$ and $C_2$, $C_3$ and $C_3$, $C_2$ and $C_3$, $C_3$ and $C_2$, $V_4$ and $C_2$, $C_2$ and $C_4$, $C_5$ and $C_5$, $C_2$ and $V_4$, $C_4$ and $C_2$, the table of Exercise 3, $|\operatorname{Aut}(A_4)| = 24$ and the non-conjugacy of $(1\,2\,3)$ and $(1\,3\,2)$ in $A_4$, all in agreement with the text. It found no step of any proof or solution wrong. It raised nine objections, all fixed:

1. Techniques in this lesson (not a unit), the paragraph on searching the small groups; error. "Every false statement here has its least witness found among $C_4$, $V_4$, $S_3$, $C_4 \times C_2$ and $D_4$" was false: the witness for lifts that fail to give an action is $S_3 \times C_2$, the two weakened five lemmas have witnesses of order $2$ once $N$ or $Q$ may be trivial, and $D_4$ witnesses no false statement. Answer: fixed: the paragraph now names the witness of each false statement and claims leastness only where a unit proves it (order $4$, order $8$ twice, and order $6$ in Exercise 6).
2. Front matter `assumes`; gap. Solutions used the groups of order $8$, nilpotency, the internal direct product and the automorphisms of $S_3$ without listing them, and the example on $A_4$ stated $|\operatorname{Aut}(A_4)| = 24$ without a source. Answer: fixed: [[grp.classification.order-8]], [[grp.nilpotent.nilpotent-group]], [[grp.products.internal-direct-product]], [[grp.homs.aut-of-s3]] and [[grp.zoo.a4-automorphisms]] are added to `assumes` with reasons, and the example cites the last. [[grp.homs.correspondence]] is not added: Exercise 11 proves by hand the part of it that it uses, and cites it only as a cross-reference.
3. grp.extensions.eg-outer-action; unclear. The conclusion for $A_4$ by $C_2$ followed already from the short five lemma, since $S_4$ and $A_4 \times C_2$ are not isomorphic. Answer: fixed, but not as the attacker proposed: "no isomorphism of pairs exists" is equally empty when the middle groups differ. The example now says that the middle groups already differ, with the reason (orders of elements), that the $A_4$ case shows how an outer action is computed for a non-abelian kernel, and that the $D_4$ case is the one where middle group and image are the same and only the action separates the extensions; it says so in the $D_4$ paragraph. The script asserts the orders of elements.
4. grp.extensions.false-isomorphic-middle-groups-equivalent ("Why order 8 is least"); unclear. The cases $(|N|, |Q|) = (2, 3)$ and $(3, 2)$ were merged, and "in each middle group of order $6$ the subgroup $K$ is the only subgroup of its order" read wrongly for $S_3$ with $K$ of order $2$. Answer: fixed: the two cases are separate; for $(2, 3)$ the text says that $S_3$ is not a middle group, because its subgroups of order $2$ are conjugate. The script asserts the new claims.
5. grp.extensions.false-five-lemma-kernel-into-kernel; nit. The true statement was credited to Part 2 of [[grp.extensions.twisted-classes]], which only asserts that some isomorphism exists. Answer: fixed: $\theta$ is shown to be a morphism from the twist $E^{(\alpha,\beta)}$ to $E'$, hence an isomorphism by the short five lemma.
6. grp.extensions.equivalence-is-isomorphism.proof-injective-and-equal-orders (the comparison paragraph); nit. The same steps prove the short five lemma for modules, not the five lemma. Answer: fixed.
7. x.grp.extensions.extension-problem.07 (Where else); nit. The kernel argument was credited to [[grp.homs.first-isomorphism]] instead of [[grp.homs.injective-iff-trivial-kernel]]. Answer: fixed.
8. x.grp.extensions.extension-problem.09 and the Check record; unclear. The exercise answers a question about every $n \ge 1$, which a script can check only for finitely many $n$, so the `script` mark claimed too much. Answer: fixed: the unit is no longer marked `script`, and the script's check of it, for $n \le 60$, is listed below among the instances.
9. grp.extensions.eg-c9-two-ways and x.grp.extensions.extension-problem.14 (b); nit. "Upper triangular" holds only for matrices acting on column vectors, and the convention was not stated. Answer: fixed: both units now say "acting on column vectors".

**Attack, round 2 (5 December 2026).** A second agent, given only the text, examined the units that changed after round 1 or had an objection in it: [[grp.extensions.equivalence-is-isomorphism.proof-injective-and-equal-orders]], [[grp.extensions.eg-c9-two-ways]], [[grp.extensions.eg-outer-action]], [[grp.extensions.false-isomorphic-middle-groups-equivalent]], [[grp.extensions.false-five-lemma-kernel-into-kernel]], and Exercises 7, 9 and 14; also the front matter `assumes`, the section "Techniques in this lesson" and this record. It re-derived each by hand and recomputed by script the $A_4$-class of $(1\,2\,3)$, the orders of the elements of $A_4 \times C_2$, Exercise 14 for $p = 2, 3, 5$ and Exercise 9 for $n \le 60$, all in agreement with the text. It found all nine round-1 objections resolved. It raised five new objections, all fixed:

1. grp.extensions.false-isomorphic-middle-groups-equivalent ("Why order 8 is least"); error. "All groups involved are cyclic or $S_3$" was false for $(|N|, |Q|) = (2, 2)$, where $V_4$ is a middle group; the argument was not affected, since that case is settled by [[grp.extensions.eg-extensions-of-c2-by-c2]]. Answer: fixed: the sentence now speaks only of the cases $(2, 3)$ and $(3, 2)$, where $N$ and $Q$ are cyclic of prime order and the middle group is $C_6$ or $S_3$.
2. grp.extensions.eg-outer-action; nit. That $(1\,2\,3)$ and $(1\,3\,2)$ are not conjugate in $A_4$ had neither a reason nor a citation. Answer: fixed: the example now cites [[grp.zoo.a4-elements-and-classes]] (added to `assumes`) and gives the reason: $A_4 = V \langle (1\,2\,3) \rangle$, so the class of $(1\,2\,3)$ is its set of conjugates by $V$, which is listed and does not contain $(1\,3\,2)$. The script asserts the product decomposition, the list and the exclusion.
3. Techniques in this lesson (not a unit), the paragraph on searching the small groups; nit. "The least possible for both statements it refutes" miscounted: $C_4 \times C_2$ refutes three statements, each with order $8$ least. Answer: fixed: "each of the three statements it refutes", with the two units named and the dual statement mentioned.
4. Front matter `assumes` and Connections; nit. (a) Lagrange's theorem is used also in [[grp.extensions.eg-extensions-of-c2-by-c2]], so "Lagrange's theorem enters only Proof B" was false. (b) The remark after Exercise 11 (solvable exactly when the composition factors have prime order) and the remark after Exercise 16 ($S_n$ for $n \ge 3$, $n \ne 6$, has trivial centre and only inner automorphisms) rested on uncited facts. Answer: fixed: (a) the `assumes` reason for [[grp.cosets.lagrange]] and the Connections sentence now name Proof B, the example of $C_2$ by $C_2$ and the least-order arguments of the false statements, which also use $|G| = |N|\,|G/N|$; (b) the remarks now cite [[grp.solvable.solvable-equivalent-definitions]], [[grp.permutations.centre-of-sn]] and [[grp.permutations.aut-of-sn]], and all three are added to `assumes`.
5. grp.extensions.eg-c9-two-ways and x.grp.extensions.extension-problem.14 (b); nit. That the automorphisms of $C_p \times C_p$ are the invertible matrices over $\mathbb{F}_p$, and that they permute the lines transitively, were stated without reason. Answer: fixed: both units now say why (a homomorphism respects multiplication by integers, so it is $\mathbb{F}_p$-linear; a non-zero vector is the first column of an invertible matrix) and cite [[grp.pgroups.aut-of-small-p-groups]], added to `assumes`. The script now asserts, for $p = 3$, that the automorphisms are exactly the $48$ invertible matrices, that they permute the four lines transitively, and that those fixing $K$ are upper triangular with every diagonal pair occurring.

**Changed after round 2, and not re-attacked.** The text of six units changed: [[grp.extensions.eg-c9-two-ways]], [[grp.extensions.eg-outer-action]], [[grp.extensions.false-isomorphic-middle-groups-equivalent]], and Exercises 11, 14 and 16 (in Exercises 11 and 16 only the remark after the proof); so did the front matter `assumes`, the sections "Techniques in this lesson" and "Connections", and this record. No attacker has read these changes.

**Script.** `checks/extension_problem.py` builds every group as a multiplication table and computes extensions without using any theorem of the lesson: for groups $N$, $Q$ and each group $G$ of order $|N|\,|Q|$ from the known lists of small groups (orders up to $9$, and $25$, $12$ where needed), it enumerates all pairs $(\iota, \pi)$ and finds the equivalence classes as orbits of $\operatorname{Aut}(G)$. It asserts every concrete claim of the pair; of [[grp.extensions.eg-extensions-of-c2-by-c2]], [[grp.extensions.eg-c9-two-ways]] (with the automorphisms of $C_3 \times C_3$ as invertible matrices, their transitive action on the lines and the stabiliser of $K$) and [[grp.extensions.eg-outer-action]] (with the $A_4$-class of $(1\,2\,3)$); of all six false statements, including each "least order" claim, checked by brute force over the groups of smaller order; and the answers of Exercises 1, 3, 4, 5, 6, 10, 12 and 13. These units are marked `script`.

It also checks instances only, which do not earn the mark: the short five lemma for every morphism between extensions of order $4$, $8$ and $9$; the count of [[grp.extensions.count-classes-on-a-middle-group]] for every normal subgroup of every group in eight cases (kernel and quotient $C_2$ and $C_2$, $C_2$ and $C_3$, $C_3$ and $C_2$, $C_3$ and $C_3$, $V_4$ and $C_2$, $C_4$ and $C_2$, $C_2$ and $V_4$, $C_2$ and $C_4$); the twist and the change of action in [[grp.extensions.twisted-classes]] on $D_4$; the answer of Exercise 9 for $n \le 60$; the table of Exercise 14 for $p = 2, 3, 5$, its invariant $c$ and its counts of self-equivalences; Exercise 15 for seventeen extensions on six middle groups; Exercises 16 and 17 for $N = S_3$, $Q = C_2$. The count for Exercise 13 is also checked a second way, by normalised factor sets for each action of $C_2$ on $V_4$.

**Not checked by any script.** All proofs; the fill-step, order-lines and find-flaw exercises (2, 7, 8); the general statements of Exercises 9, 11, 14, 15, 16 and 17. The lists of groups of small order are taken from [[grp.classification.order-up-to-7]], [[grp.classification.order-8]] and [[grp.pgroups.order-p-squared]], and the script asserts only that the groups in each list are pairwise non-isomorphic.
