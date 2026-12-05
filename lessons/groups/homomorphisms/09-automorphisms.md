---
id: lesson.grp.homs.automorphisms
title: Automorphisms, conjugation and the inner automorphism group
cluster: grp.homs
state: draft
assumes:
  - id: grp.homs.homomorphism
    reason: "The proof that conjugations are automorphisms checks the definition of a homomorphism for c_g and for g -> c_g."
  - id: grp.homs.kinds-of-homomorphism
    reason: "The definition of the automorphism group starts from the definitions of endomorphism and automorphism given there."
  - id: grp.homs.composite-of-homomorphisms
    reason: "The proof that Aut(G) is a group uses that a composite of homomorphisms is a homomorphism."
  - id: grp.homs.inverse-of-isomorphism
    reason: "The proof that Aut(G) is a group uses that the inverse map of a bijective homomorphism is a homomorphism."
  - id: grp.homs.isomorphism-invariants
    reason: "An automorphism keeps the order of each element and carries the centre onto the centre; the opening pair, the proposition on conjugacy classes, both proofs about S_3, Proof A that Inn(G) is never non-trivial cyclic (part 3: a copy of a cyclic group is cyclic), the example of D_4, the cyclic rows of the table of small groups and Exercises 4, 5, 10, 11, 12 and 14 use this."
  - id: grp.homs.determined-on-generators
    reason: "The opening pair, both proofs that Aut(S_3) has at most six elements, Proof B for V_4, the example of D_4, the cyclic rows of the table of small groups, the false statement on abelian automorphism groups and Exercises 4, 11, 12 and 14 use that a homomorphism is fixed by its values on a generating set."
  - id: grp.homs.hom-preserves-structure
    reason: "The example of Aut(Z), Proof B that Inn(G) is never non-trivial cyclic (c_a^m = c_{a^m} for every integer m) and Exercise 7 use that a homomorphism carries integer powers (in additive notation, integer multiples) to integer powers; so do f(2a) = 2f(a) in Exercise 4 and f(<r>) = <r> in the example of D_4 and in Exercise 12. That a homomorphism carries inverses to inverses is used in part 2 of Proof A on inner automorphisms, in the proof on conjugacy classes, in both proofs of the theorem on automorphisms fixing only e (f(b)f(a)^{-1} = f(ba^{-1}), f(a^{-1}) = f(a)^{-1} and the subgroup check of Proof B) and in Exercise 3 (psi(g^{-1}) = psi(g)^{-1})."
  - id: grp.homs.kernel-image-subgroups
    reason: "Inn(G) is a subgroup of Aut(G) because it is the image of the homomorphism g -> c_g."
  - id: grp.homs.first-isomorphism
    reason: "Proof A that G/Z(G) is isomorphic to Inn(G) applies the theorem to g -> c_g; Exercise 3 applies it to get Out(G) isomorphic to Out(H), and Exercise 11 to embed Out(Q_8) in a copy of S_3."
  - id: grp.cosets.centre
    reason: "The kernel of g -> c_g is the centre Z(G); the theorem on inner automorphisms is stated with G/Z(G)."
  - id: grp.cosets.normal-subgroup
    reason: "The theorem on inner automorphisms proves that Inn(G) is normal in Aut(G) by showing f Inn(G) f^{-1} = Inn(G) for every f."
  - id: grp.cosets.quotient-group
    reason: "G/Z(G) and Out(G) = Aut(G)/Inn(G) are quotient groups."
  - id: grp.cosets.coset-equality
    reason: "Proof B that G/Z(G) is isomorphic to Inn(G) uses that gZ = hZ exactly when h^{-1}g lies in Z, and the proof of the claims about Out(G) uses the same criterion in Aut(G)."
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: "Proof A that Inn(G) is never non-trivial cyclic is this statement carried across the isomorphism G/Z(G) -> Inn(G)."
  - id: grp.cosets.lagrange
    reason: "Proof A of the theorem on inner automorphisms uses the count |G/H| = |G|/|H| of Lagrange's theorem, for H = Z(G); the example of D_4 and the solutions of Exercises 4 and 13 use that the order of a subgroup of a finite group divides the order of the group."
  - id: grp.cosets.order-of-element-divides
    reason: "Exercise 15(a) uses that in a group of odd order no element has order 2, since the order of an element divides the order of the group."
  - id: grp.cosets.prime-order-cyclic
    reason: "Exercise 2(c) uses that a group of order 2 or 3 is cyclic, and Exercise 10(b) that a group of order 2 is cyclic."
  - id: grp.cosets.centraliser
    reason: "Exercise 13 uses that the centraliser C_G(x) is a subgroup, so that its order divides |G|."
  - id: grp.foundations.subgroup
    reason: "Proof B of part 1 of the theorem on automorphisms fixing only e checks that the fixed points of an automorphism form a subgroup."
  - id: grp.foundations.subgroups-of-cyclic
    reason: "Exercise 8 uses that every subgroup of a cyclic group is cyclic."
  - id: grp.foundations.inverse-of-product
    reason: "The proof of the theorem on inversion and squaring, the computation c_g c_h = c_{gh} and the solution of Exercise 13 (f(xy) = (xy)^{-1} = y^{-1} x^{-1}) use (ab)^{-1} = b^{-1} a^{-1}."
  - id: grp.foundations.symmetric-group-of-set
    reason: "Aut(G) is shown to be a group by showing that it is a subgroup of Sym(G)."
  - id: grp.foundations.even-order-involution
    reason: "The second part of the theorem on fixed-point-free automorphisms and Exercise 15 use that a finite group of even order has an element of order 2."
  - id: grp.zoo.v4
    reason: "The opening pair, the theorem on Aut(V_4) and several witnesses use V_4."
  - id: grp.zoo.s3
    reason: "The opening pair and the theorem on Aut(S_3) use S_3 and its three transpositions."
  - id: grp.zoo.d4
    reason: "The example of Aut(D_4), three false statements (on conjugations, on extending automorphisms and on cyclic Aut or Out) and Exercises 2(c), 8, 10 and 13 use D_4 with its conjugacy classes."
  - id: grp.zoo.q8
    reason: "Exercises 1, 6, 10 and 11 use Q_8 and its multiplication rules, and Exercise 2(c) uses Q_8 as a group with Inn of order 4."
techniques: [tech.act-on-normal-subgroup-by-automorphisms, tech.show-normal-as-a-kernel, tech.identify-a-quotient-by-a-surjection, tech.pin-down-a-map-by-generator-images, tech.rule-out-cyclic-central-quotient, tech.identify-by-a-faithful-action-and-order, tech.compare-sizes-to-force-equality, tech.do-linear-algebra-over-fp, tech.transport-structure-along-an-isomorphism, tech.test-against-infinite-groups, tech.fibres-are-cosets, tech.conjugate-by-relabelling, tech.count-by-successive-choices, tech.distinguish-by-an-invariant, tech.tabulate-and-guess, tech.evaluate-a-product-two-ways, tech.drop-a-hypothesis, tech.search-the-small-groups-first]
connections:
  - from: grp.homs.inner-automorphisms
    rel: uses
    to: grp.homs.first-isomorphism
    reason: "Proof A applies the first isomorphism theorem to the homomorphism g -> c_g from G onto Inn(G), whose kernel is Z(G)."
  - from: grp.homs.inn-not-cyclic
    rel: uses
    to: grp.cosets.quotient-by-centre-cyclic
    reason: "Inn(G) is isomorphic to G/Z(G), so Inn(G) is cyclic exactly when G/Z(G) is, and then G is abelian."
  - from: grp.homs.conjugation-automorphism
    rel: same-idea-as
    to: grp.cosets.conjugation-preserves-structure
    reason: "Both rest on the computation g(xy)g^{-1} = (gxg^{-1})(gyg^{-1}); this lesson adds that g -> c_g is a homomorphism into Aut(G) with kernel Z(G)."
  - from: grp.homs.n-over-c
    rel: generalises
    to: grp.homs.inner-automorphisms
    reason: "Taking H = G in the N/C theorem gives N_G(G) = G and C_G(G) = Z(G), and the image of conjugation is Inn(G); so the N/C theorem for H = G is the isomorphism G/Z(G) -> Inn(G)."
  - from: grp.homs.aut-of-v4
    rel: specialises
    to: grp.products.aut-of-elementary-abelian
    reason: "V_4 is C_2 x C_2, and Proof B identifies Aut(V_4) with GL_2(F_2), the case p = 2, n = 2 of Aut(C_p^n) = GL_n(F_p)."
  - from: grp.homs.aut-of-s3
    rel: specialises
    to: grp.permutations.aut-of-sn
    reason: "Aut(S_n) = Inn(S_n) is isomorphic to S_n for n other than 2 and 6; Proof A here, through the transpositions, is the case n = 3 of the argument there."
  - from: grp.homs.characteristic-subgroup
    rel: uses
    to: grp.homs.conjugation-automorphism
    reason: "A characteristic subgroup is normal because each conjugation c_g is an automorphism, so g H g^{-1} = c_g(H) = H."
  - from: grp.homs.false-aut-of-product
    rel: contrasts-with
    to: grp.products.aut-of-product-factorwise
    reason: "Aut(G) x Aut(H) is always a subgroup of Aut(G x H), and equality holds when the orders are coprime (C_2 x C_3) but fails for C_2 x C_2, where 1 x 1 sits inside a group of order 6."
checks:
  scripts: [checks/automorphisms.py]
  attack: {date: 2026-12-05, objections: 27, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 16 units changed in round 1, the units with an error or gap, the Techniques section and the front matter"}
---

# Automorphisms, conjugation and the inner automorphism group

Throughout, $G$ is a group with identity $e$. Maps are composed right to left: $fg$ means $f \circ g$, so $(fg)(x) = f(g(x))$. Permutations also compose right to left, $(\sigma\tau)(i) = \sigma(\tau(i))$. For $g \in G$ the map $c_g \colon G \to G$ is $c_g(x) = g x g^{-1}$, *conjugation by $g$*. The dihedral group $D_n$ has order $2n$ and is written $D_n = \langle r, s \rangle$ with $r^n = s^2 = e$ and $s r s^{-1} = r^{-1}$; its elements are $r^a s^\varepsilon$ with $0 \le a < n$ and $\varepsilon \in \lbrace 0, 1 \rbrace$.

## Two cases first

<!-- unit: kind=pair id=grp.homs.pair-s3-and-v4 check=attacked,script -->
**Six automorphisms, for opposite reasons.**

*Case A: $S_3$.* Let $T$ be the set of the three transpositions $(1\,2)$, $(1\,3)$, $(2\,3)$; they are the elements of order $2$ in $S_3$. Conjugating a transposition by a permutation $\sigma$ relabels its entries: $\sigma (a\,b) \sigma^{-1} = (\sigma(a)\,\sigma(b))$. So each conjugation $c_\sigma$ carries $T$ to itself. Here is what each of the six conjugations does to $T$.

| $\sigma$ | $(1\,2)$ goes to | $(1\,3)$ goes to | $(2\,3)$ goes to |
|---|---|---|---|
| $e$ | $(1\,2)$ | $(1\,3)$ | $(2\,3)$ |
| $(1\,2)$ | $(1\,2)$ | $(2\,3)$ | $(1\,3)$ |
| $(1\,3)$ | $(2\,3)$ | $(1\,3)$ | $(1\,2)$ |
| $(2\,3)$ | $(1\,3)$ | $(1\,2)$ | $(2\,3)$ |
| $(1\,2\,3)$ | $(2\,3)$ | $(1\,2)$ | $(1\,3)$ |
| $(1\,3\,2)$ | $(1\,3)$ | $(2\,3)$ | $(1\,2)$ |

The six rows are six different permutations of $T$, so they are all six permutations of a set with three elements, and the six conjugations are six different maps. Each conjugation is an automorphism of $S_3$. There are no others: an automorphism must carry the elements of order $2$ among themselves, and the three transpositions generate $S_3$, so an automorphism is fixed by what it does to $T$, and only six things can happen to $T$.

*Case B: $V_4$.* Write $V_4 = \lbrace e, a, b, c \rbrace$, where $a$, $b$, $c$ have order $2$ and the product of any two different ones among $a, b, c$ is the third. The group is abelian, so $g x g^{-1} = x$ for all $g, x$: every conjugation is the identity map. Yet take any permutation $\pi$ of $a, b, c$ and extend it by $\pi(e) = e$. Then $\pi$ respects products: a product with $e$ as a factor is the other factor, and since $\pi(e) = e$ the same holds for the images; a product of two equal non-identity elements is $e$, and so is the product of their images; a product of two different non-identity elements is the third, and the images are two different non-identity elements whose product is the third image. So all six permutations of $a, b, c$ are automorphisms of $V_4$, and only one of them is a conjugation.

**Prompt.** Count the automorphisms in each case and say how many of them are conjugations. What in each group decides how many different conjugations it has? In both cases an automorphism is pinned down by how it permutes three particular elements; what does that say about the automorphism group itself?

<details>
<summary>What the two cases share</summary>

Both groups have exactly six automorphisms, and in both the automorphisms correspond one to one with the permutations of a set of three elements (the transpositions; the non-identity elements), in a way that respects composition. So in both cases the automorphism group is a copy of $S_3$.

They differ in where the automorphisms come from. In $S_3$ the six conjugations are all different, because no element other than $e$ commutes with every element; in $V_4$ they all coincide, because every element commutes with every element. Two conjugations $c_g$ and $c_h$ agree exactly when $h^{-1} g$ commutes with everything, that is when $g$ and $h$ lie in the same coset of the centre. So the number of different conjugations is the number of cosets of the centre: $6 / 1$ for $S_3$ and $4 / 4$ for $V_4$. The theorem behind this is that $G / Z(G)$ is isomorphic to the group of conjugations of $G$.

</details>

## Statements

<!-- unit: kind=definition id=grp.homs.automorphism-group check=attacked -->
**Definition and proposition (the automorphism group).** An *endomorphism* of $G$ is a homomorphism from $G$ to $G$; an *automorphism* of $G$ is a bijective endomorphism, that is, an isomorphism from $G$ to itself ([[grp.homs.kinds-of-homomorphism]]). Write $\operatorname{Aut}(G)$ for the set of all automorphisms of $G$.

$\operatorname{Aut}(G)$ is a subgroup of the group $\operatorname{Sym}(G)$ of all bijections from the set $G$ to itself ([[grp.foundations.symmetric-group-of-set]]). So $\operatorname{Aut}(G)$ is a group under composition, the *automorphism group* of $G$; its identity is the identity map $\mathrm{id}_G$ and the inverse of $f$ is the inverse map $f^{-1}$.

<!-- unit: kind=theorem id=grp.homs.conjugation-automorphism check=attacked -->
**Theorem (conjugations are automorphisms).** Let $g, h \in G$.

1. $c_g$ is an automorphism of $G$, and its inverse is $c_{g^{-1}}$.
2. $c_g c_h = c_{gh}$ and $c_e = \mathrm{id}_G$. So the map $c \colon G \to \operatorname{Aut}(G)$, $g \mapsto c_g$, is a homomorphism.
3. The kernel of $c$ is the centre: $c_g = \mathrm{id}_G$ exactly when $g$ commutes with every element of $G$, that is, when $g \in Z(G)$.

<!-- unit: kind=definition id=grp.homs.inner-automorphism check=attacked -->
**Definition (inner and outer automorphisms).** An automorphism of $G$ is *inner* if it equals $c_g$ for some $g \in G$. The set of inner automorphisms is

$$\operatorname{Inn}(G) = \lbrace c_g : g \in G \rbrace ,$$

the image of the homomorphism $c$. An automorphism that is not inner is called *outer*.

<!-- unit: kind=theorem id=grp.homs.inner-automorphisms check=attacked -->
**Theorem (the inner automorphism group).**

1. $\operatorname{Inn}(G)$ is a subgroup of $\operatorname{Aut}(G)$.
2. For every $f \in \operatorname{Aut}(G)$ and every $a \in G$,
$$f \, c_a \, f^{-1} = c_{f(a)} .$$
So $f \operatorname{Inn}(G) f^{-1} = \operatorname{Inn}(G)$ for every automorphism $f$: $\operatorname{Inn}(G)$ is a normal subgroup of $\operatorname{Aut}(G)$.
3. The rule $g Z(G) \mapsto c_g$ is a well-defined isomorphism
$$G / Z(G) \;\xrightarrow{\ \cong\ }\; \operatorname{Inn}(G) .$$
In particular, if $G$ is finite then $|\operatorname{Inn}(G)| = |G| / |Z(G)|$; and $\operatorname{Inn}(G) \cong G$ when $Z(G)$ is trivial.

<!-- unit: kind=definition id=grp.homs.outer-automorphism-group check=attacked -->
**Definition (outer automorphism group).** Since $\operatorname{Inn}(G)$ is normal in $\operatorname{Aut}(G)$, the quotient

$$\operatorname{Out}(G) = \operatorname{Aut}(G) / \operatorname{Inn}(G)$$

is a group, the *outer automorphism group* of $G$. Its elements are cosets $f \operatorname{Inn}(G)$, not automorphisms: two automorphisms give the same element of $\operatorname{Out}(G)$ when they differ by an inner one. $\operatorname{Out}(G)$ is trivial exactly when every automorphism of $G$ is inner. If $G$ is abelian then $\operatorname{Inn}(G)$ is trivial and $\operatorname{Out}(G) \cong \operatorname{Aut}(G)$.

<!-- unit: kind=theorem id=grp.homs.automorphisms-permute-classes check=attacked -->
**Proposition (what an automorphism must preserve).** Let $f \in \operatorname{Aut}(G)$.

1. For each $n \ge 1$, $f$ permutes the elements of order $n$ among themselves, and $f(Z(G)) = Z(G)$.
2. $f$ carries the conjugacy class of each $x \in G$ onto the conjugacy class of $f(x)$. So $f$ permutes the conjugacy classes, and it carries elements to elements whose classes have the same size.
3. An inner automorphism carries every conjugacy class onto itself.

So an automorphism that carries some element out of its conjugacy class is outer.

<!-- unit: kind=theorem id=grp.homs.inn-not-cyclic check=attacked -->
**Theorem (the inner automorphism group is never non-trivial cyclic).** If $\operatorname{Inn}(G)$ is cyclic, then $\operatorname{Inn}(G)$ is trivial. Moreover $\operatorname{Inn}(G)$ is trivial exactly when $G$ is abelian. So no group $G$ has $\operatorname{Inn}(G) \cong C_n$ with $n \ge 2$, or $\operatorname{Inn}(G) \cong \mathbb{Z}$.

<!-- unit: kind=theorem id=grp.homs.inversion-automorphism check=attacked -->
**Theorem (inversion and squaring).**

1. The map $\iota \colon G \to G$, $\iota(x) = x^{-1}$, is a bijection equal to its own inverse. It is an automorphism of $G$ exactly when $G$ is abelian.
2. The map $x \mapsto x^2$ is an endomorphism of $G$ exactly when $G$ is abelian.

<!-- unit: kind=theorem id=grp.homs.aut-of-v4 check=attacked,script -->
**Theorem (automorphisms of the four-group).** Every permutation of the three non-identity elements $a, b, c$ of $V_4$, extended by $e \mapsto e$, is an automorphism of $V_4$, and every automorphism of $V_4$ arises in this way from exactly one permutation. Restricting an automorphism to $\lbrace a, b, c \rbrace$ is an isomorphism from $\operatorname{Aut}(V_4)$ onto the symmetric group on $\lbrace a, b, c \rbrace$. So $\operatorname{Aut}(V_4) \cong S_3$, a non-abelian group of order $6$, while $\operatorname{Inn}(V_4)$ is trivial.

<!-- unit: kind=theorem id=grp.homs.aut-of-s3 check=attacked,script -->
**Theorem (automorphisms of $S_3$).** Every automorphism of $S_3$ is inner, and $\sigma \mapsto c_\sigma$ is an isomorphism from $S_3$ onto $\operatorname{Aut}(S_3)$. So $\operatorname{Aut}(S_3) = \operatorname{Inn}(S_3) \cong S_3$ and $\operatorname{Out}(S_3)$ is trivial.

<!-- unit: kind=theorem id=grp.homs.fixed-point-free-automorphism check=attacked -->
**Theorem (automorphisms that fix only the identity).** Let $G$ be a finite group and $f$ an automorphism of $G$ such that $f(a) = a$ only for $a = e$.

1. The map $\varphi \colon G \to G$, $\varphi(a) = a^{-1} f(a)$, is a bijection. So every element of $G$ can be written as $a^{-1} f(a)$, for exactly one $a \in G$.
2. If moreover $f f = \mathrm{id}_G$, then $f(x) = x^{-1}$ for every $x \in G$, the group $G$ is abelian, and $|G|$ is odd.

Part 1 uses that $G$ is finite to pass from injective to bijective. Part 2 uses part 1, and the hypothesis $ff = \mathrm{id}_G$ in its first line.

## Proofs

<!-- unit: kind=proof id=grp.homs.automorphism-group.proof-subgroup-of-sym of=grp.homs.automorphism-group check=attacked -->
**Proof that $\operatorname{Aut}(G)$ is a group.**

*Idea.* An automorphism is in particular a bijection of the set $G$, so it is enough to check the three conditions of the subgroup test inside $\operatorname{Sym}(G)$, whose operation is composition.

Every automorphism is a bijection from $G$ to $G$, so $\operatorname{Aut}(G) \subseteq \operatorname{Sym}(G)$.

*Identity.* The identity map is a homomorphism, since $\mathrm{id}_G(xy) = xy = \mathrm{id}_G(x)\,\mathrm{id}_G(y)$, and it is a bijection. So $\mathrm{id}_G \in \operatorname{Aut}(G)$.

*Composites.* If $f, g \in \operatorname{Aut}(G)$, then $fg$ is a homomorphism by [[grp.homs.composite-of-homomorphisms]], and a composite of bijections is a bijection. So $fg \in \operatorname{Aut}(G)$.

*Inverses.* If $f \in \operatorname{Aut}(G)$, the inverse map $f^{-1}$ is a bijection, and it is a homomorphism by [[grp.homs.inverse-of-isomorphism]]. So $f^{-1} \in \operatorname{Aut}(G)$.

By the subgroup test, $\operatorname{Aut}(G)$ is a subgroup of $\operatorname{Sym}(G)$, and so a group under composition. $\blacksquare$

*Uses.* [[grp.foundations.symmetric-group-of-set]], [[grp.homs.composite-of-homomorphisms]], [[grp.homs.inverse-of-isomorphism]].
*Packaging.* Direct: the subgroup test.

The writer knows no second idea for this statement.

<!-- unit: kind=proof id=grp.homs.conjugation-automorphism.proof-compute of=grp.homs.conjugation-automorphism check=attacked -->
**Proof that conjugations are automorphisms.**

*Idea.* Insert $g^{-1} g = e$ between two factors: $g(xy)g^{-1} = (gxg^{-1})(gyg^{-1})$. Everything else is the associative law.

*1.* For $x, y \in G$,
$$c_g(x)\, c_g(y) = g x g^{-1} g y g^{-1} = g x e y g^{-1} = g (xy) g^{-1} = c_g(xy),$$
so $c_g$ is an endomorphism. Part 2, proved next without using part 1, gives $c_g c_{g^{-1}} = c_{gg^{-1}} = c_e = \mathrm{id}_G$ and likewise $c_{g^{-1}} c_g = \mathrm{id}_G$. So $c_g$ is a bijection with inverse $c_{g^{-1}}$, and therefore an automorphism.

*2.* For $x \in G$, $c_g(c_h(x)) = g(h x h^{-1})g^{-1} = (gh) x (gh)^{-1}$, using $(gh)^{-1} = h^{-1} g^{-1}$ ([[grp.foundations.inverse-of-product]]). So $c_g c_h = c_{gh}$. Also $c_e(x) = e x e = x$. The first equation says that $c(gh) = c(g)\,c(h)$, where the product on the right is the product of $\operatorname{Aut}(G)$, composition. So $c$ is a homomorphism.

*3.* $c_g = \mathrm{id}_G$ means $g x g^{-1} = x$ for every $x$, which, on multiplying on the right by $g$, is $g x = x g$ for every $x$. That is the definition of $g \in Z(G)$ ([[grp.cosets.centre]]). $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.foundations.inverse-of-product]], [[grp.cosets.centre]], and [[grp.homs.automorphism-group]] for the group in which $c$ takes its values.
*Packaging.* Direct computation.

This is one idea. The same computation appears as [[grp.cosets.conjugation-preserves-structure]]; what is added here is the reading of part 2 as a homomorphism into $\operatorname{Aut}(G)$, with kernel $Z(G)$. Part 3 also shows again that $Z(G)$ is a normal subgroup, as the kernel of $c$.

<!-- unit: kind=proof id=grp.homs.inner-automorphisms.proof-first-isomorphism of=grp.homs.inner-automorphisms check=attacked -->
**Proof A of the theorem on inner automorphisms: the first isomorphism theorem.**

*Idea.* $\operatorname{Inn}(G)$ is by definition the image of the homomorphism $c \colon G \to \operatorname{Aut}(G)$, and the kernel of $c$ is $Z(G)$; the first isomorphism theorem does the rest. Normality is a separate one-line computation: conjugating a conjugation by an automorphism gives a conjugation.

*1.* By [[grp.homs.conjugation-automorphism]], $c$ is a homomorphism, and $\operatorname{Inn}(G)$ is its image. The image of a homomorphism is a subgroup of the target ([[grp.homs.kernel-image-subgroups]]).

*2.* Let $f \in \operatorname{Aut}(G)$ and $a, x \in G$. Put $y = f^{-1}(x)$. Since $f$ is a homomorphism,
$$(f c_a f^{-1})(x) = f(a y a^{-1}) = f(a)\, f(y)\, f(a^{-1}) = f(a)\, x\, f(a)^{-1} = c_{f(a)}(x),$$
using $f(y) = x$ and $f(a^{-1}) = f(a)^{-1}$. So $f c_a f^{-1} = c_{f(a)} \in \operatorname{Inn}(G)$, and hence $f \operatorname{Inn}(G) f^{-1} \subseteq \operatorname{Inn}(G)$ for every automorphism $f$. Applying this to $f^{-1}$ in place of $f$ gives $f^{-1} \operatorname{Inn}(G) f \subseteq \operatorname{Inn}(G)$, that is $\operatorname{Inn}(G) \subseteq f \operatorname{Inn}(G) f^{-1}$. So $f \operatorname{Inn}(G) f^{-1} = \operatorname{Inn}(G)$ and $\operatorname{Inn}(G)$ is normal in $\operatorname{Aut}(G)$ ([[grp.cosets.normal-subgroup]]).

*3.* Regard $c$ as a map from $G$ onto its image $\operatorname{Inn}(G)$. It is a surjective homomorphism, and its kernel is $Z(G)$ by part 3 of [[grp.homs.conjugation-automorphism]]. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), the rule $g Z(G) \mapsto c_g$ is a well-defined isomorphism from $G / Z(G)$ onto $\operatorname{Inn}(G)$. For finite $G$, Lagrange's theorem ([[grp.cosets.lagrange]]) gives $|G/Z(G)| = |G| / |Z(G)|$. If $Z(G)$ is trivial, $c$ is injective and so is an isomorphism from $G$ onto $\operatorname{Inn}(G)$. $\blacksquare$

*Uses.* [[grp.homs.conjugation-automorphism]], [[grp.homs.kernel-image-subgroups]], [[grp.cosets.normal-subgroup]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.homs.inner-automorphisms.proof-cosets-of-centre of=grp.homs.inner-automorphisms check=attacked -->
**Proof B of part 3: build the map on cosets.**

*Idea.* Two conjugations $c_g$ and $c_h$ are equal exactly when $g$ and $h$ lie in the same coset of the centre. Read forwards, that makes the map on cosets well defined; read backwards, it makes the map injective.

Write $Z = Z(G)$. For $g, h \in G$, part 2 of [[grp.homs.conjugation-automorphism]] gives $c_h^{-1} c_g = c_{h^{-1}} c_g = c_{h^{-1} g}$. So

$$c_g = c_h \iff c_{h^{-1} g} = \mathrm{id}_G \iff h^{-1} g \in Z \iff gZ = hZ ,$$

where the second step is part 3 of [[grp.homs.conjugation-automorphism]] and the third is the criterion for equality of cosets ([[grp.cosets.coset-equality]]). Define $\theta(gZ) = c_g$.

*Well defined.* If $gZ = hZ$ then $c_g = c_h$, by the chain read from right to left.

*Injective.* If $c_g = c_h$ then $gZ = hZ$, by the chain read from left to right.

*Surjective.* Every element of $\operatorname{Inn}(G)$ is $c_g = \theta(gZ)$ for some $g$.

*A homomorphism.* $\theta(gZ \cdot hZ) = \theta(ghZ) = c_{gh} = c_g c_h = \theta(gZ)\,\theta(hZ)$, by the product in $G/Z$ ([[grp.cosets.quotient-group]]) and part 2 of [[grp.homs.conjugation-automorphism]].

So $\theta$ is an isomorphism. $\blacksquare$

*Uses.* [[grp.homs.conjugation-automorphism]], [[grp.cosets.coset-equality]], [[grp.cosets.quotient-group]].
*Packaging.* Direct: an explicit bijection.

**Comparing the two proofs.** They are one idea: Proof B is the proof of the first isomorphism theorem written out for the one homomorphism $c$, with the chain of equivalences doing the work that [[grp.homs.fibres-of-homomorphism]] does in general. Proof A is shorter and shows where the result sits: it is the first isomorphism theorem applied to the action of $G$ on itself by conjugation. Proof B shows the reason in the opening pair: the fibres of $c$ are the cosets of the centre, so counting different conjugations is counting cosets of $Z(G)$. The normality in part 2 is a separate idea, the identity $f c_a f^{-1} = c_{f(a)}$, and the writer knows no second proof of it.

<!-- unit: kind=proof id=grp.homs.outer-automorphism-group.proof-quotient-by-normal of=grp.homs.outer-automorphism-group check=attacked -->
**Proof of the claims in the definition of $\operatorname{Out}(G)$.**

*Idea.* Each claim is the definition of a quotient group read for this normal subgroup.

$\operatorname{Inn}(G)$ is normal in $\operatorname{Aut}(G)$ by part 2 of [[grp.homs.inner-automorphisms]], so the cosets form a group ([[grp.cosets.quotient-group]]). Two automorphisms $f, g$ give the same coset exactly when $g^{-1} f \in \operatorname{Inn}(G)$ ([[grp.cosets.coset-equality]]), that is, when $f = g k$ for an inner $k$. The quotient is trivial exactly when there is only one coset, that is when $\operatorname{Inn}(G) = \operatorname{Aut}(G)$. If $G$ is abelian, every conjugation is $\mathrm{id}_G$, so $\operatorname{Inn}(G)$ is trivial, and the projection $\operatorname{Aut}(G) \to \operatorname{Out}(G)$ is an isomorphism because its kernel is trivial. $\blacksquare$

*Uses.* [[grp.homs.inner-automorphisms]], [[grp.cosets.quotient-group]], [[grp.cosets.coset-equality]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.homs.automorphisms-permute-classes.proof-push-through-f of=grp.homs.automorphisms-permute-classes check=attacked -->
**Proof of the proposition on what an automorphism preserves.**

*Idea.* An automorphism carries the equation $y = g x g^{-1}$ to the equation $f(y) = f(g) f(x) f(g)^{-1}$; and every element of $G$ is some $f(g)$.

*1.* An automorphism is an isomorphism from $G$ to $G$, so by parts 2 and 4 of [[grp.homs.isomorphism-invariants]] it keeps the order of every element and carries $Z(G)$ onto $Z(G)$. Since $f$ is a bijection keeping orders, it maps the finite or infinite set of elements of order $n$ injectively into itself, and $f^{-1}$, also an automorphism, does the same; so $f$ maps that set onto itself.

*2.* Write $K(x) = \lbrace g x g^{-1} : g \in G \rbrace$ for the class of $x$. For $g \in G$, $f(g x g^{-1}) = f(g) f(x) f(g)^{-1} \in K(f(x))$, so $f(K(x)) \subseteq K(f(x))$. Conversely, an element of $K(f(x))$ is $h f(x) h^{-1}$ for some $h \in G$; as $f$ is surjective, $h = f(g)$ for some $g$, and then $h f(x) h^{-1} = f(g x g^{-1}) \in f(K(x))$. So $f(K(x)) = K(f(x))$. Since $f$ is a bijection, $K(x)$ and $K(f(x))$ have the same number of elements.

*3.* For an inner automorphism $c_g$, $c_g(x) = g x g^{-1}$ lies in $K(x)$, and conjugate elements have the same class; so part 2 gives $c_g(K(x)) = K(c_g(x)) = K(x)$. $\blacksquare$

*Uses.* [[grp.homs.isomorphism-invariants]], [[grp.homs.automorphism-group]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.homs.inn-not-cyclic.proof-through-central-quotient of=grp.homs.inn-not-cyclic check=attacked -->
**Proof A that $\operatorname{Inn}(G)$ is never non-trivial cyclic: carry the statement across the isomorphism.**

*Idea.* $\operatorname{Inn}(G)$ is a copy of $G/Z(G)$, and a group whose quotient by its centre is cyclic is abelian.

Suppose $\operatorname{Inn}(G)$ is cyclic. By [[grp.homs.inner-automorphisms]], $G / Z(G) \cong \operatorname{Inn}(G)$, and a group isomorphic to a cyclic group is cyclic ([[grp.homs.isomorphism-invariants]], part 3). So $G/Z(G)$ is cyclic, and by [[grp.cosets.quotient-by-centre-cyclic]] $G$ is abelian. Then $Z(G) = G$, and $\operatorname{Inn}(G) \cong G/G$ is trivial.

For the second sentence: $\operatorname{Inn}(G)$ is trivial exactly when $c_g = \mathrm{id}_G$ for every $g$, that is, by part 3 of [[grp.homs.conjugation-automorphism]], exactly when every $g$ lies in $Z(G)$, which says that $G$ is abelian. $\blacksquare$

*Uses.* [[grp.homs.inner-automorphisms]], [[grp.cosets.quotient-by-centre-cyclic]], [[grp.homs.isomorphism-invariants]].
*Packaging.* Direct, through an isomorphism.

<!-- unit: kind=proof id=grp.homs.inn-not-cyclic.proof-inside-inn of=grp.homs.inn-not-cyclic check=attacked -->
**Proof B: work with the conjugations themselves.**

*Idea.* If one conjugation $c_a$ generates all the others, every element of $G$ is a power of $a$ times a central element, and such elements commute.

Suppose $\operatorname{Inn}(G) = \langle c_a \rangle$ for some $a \in G$. Let $x, y \in G$. Then $c_x = c_a^m$ and $c_y = c_a^n$ for some integers $m, n$, and $c_a^m = c_{a^m}$ because $c$ is a homomorphism ([[grp.homs.conjugation-automorphism]], part 2, with [[grp.homs.hom-preserves-structure]]). So $c_{a^{-m} x} = c_{a^m}^{-1} c_x = \mathrm{id}_G$, and $z = a^{-m} x$ lies in $Z(G)$ by part 3. Likewise $w = a^{-n} y \in Z(G)$. Now $x = a^m z$ and $y = a^n w$, and since $z$ and $w$ commute with everything,

$$xy = a^m z a^n w = a^m a^n z w = a^{m+n} z w , \qquad yx = a^n w a^m z = a^{n+m} w z = a^{m+n} z w .$$

So $xy = yx$. As $x, y$ were arbitrary, $G$ is abelian, and so $Z(G) = G$ and every $c_g$ is $\mathrm{id}_G$ by part 3: $\operatorname{Inn}(G)$ is trivial.

The second sentence of the theorem needs no second idea, and is proved here as in Proof A. By part 3 of [[grp.homs.conjugation-automorphism]], $\operatorname{Inn}(G)$ is trivial exactly when every $g \in G$ has $c_g = \mathrm{id}_G$, that is, exactly when every $g$ lies in $Z(G)$, which says that $G$ is abelian. $\blacksquare$

*Uses.* [[grp.homs.conjugation-automorphism]], [[grp.homs.hom-preserves-structure]].
*Packaging.* Direct.

**Comparing the two proofs.** They are one idea, and they differ only in the proof of the first sentence. Proof B is the usual proof of [[grp.cosets.quotient-by-centre-cyclic]] carried out inside $\operatorname{Inn}(G)$ instead of inside $G/Z(G)$; the isomorphism of [[grp.homs.inner-automorphisms]] is what makes the two settings interchangeable. Proof A is the better habit: once $G/Z(G) \cong \operatorname{Inn}(G)$ is known, every fact about central quotients is a fact about inner automorphisms, and conversely.

<!-- unit: kind=proof id=grp.homs.inversion-automorphism.proof-cancel of=grp.homs.inversion-automorphism check=attacked -->
**Proof of the theorem on inversion and squaring.**

*Idea.* Each map always satisfies a twisted product rule ($\iota(ab) = \iota(b)\iota(a)$, $(ab)^2 = a(ba)b$), and cancelling shows that the plain product rule holds exactly when $a$ and $b$ commute.

*1.* $\iota(\iota(x)) = (x^{-1})^{-1} = x$, so $\iota \iota = \mathrm{id}_G$ and $\iota$ is a bijection equal to its own inverse. For $a, b \in G$, $\iota(ab) = (ab)^{-1} = b^{-1} a^{-1}$ ([[grp.foundations.inverse-of-product]]), while $\iota(a)\iota(b) = a^{-1} b^{-1}$. So $\iota$ is a homomorphism exactly when $b^{-1} a^{-1} = a^{-1} b^{-1}$ for all $a, b$. Taking inverses of both sides, this equation says $ab = ba$. So $\iota$ is an automorphism exactly when every two elements commute.

*2.* $(ab)^2 = abab$ and $a^2 b^2 = aabb$. Cancelling $a$ on the left and $b$ on the right, $abab = aabb$ exactly when $ba = ab$. So $x \mapsto x^2$ preserves every product exactly when every two elements commute. $\blacksquare$

*Uses.* [[grp.foundations.inverse-of-product]], cancellation in a group.
*Packaging.* Direct; each part is a chain of equivalences.

This is one idea in two places. Part 2 is also [[grp.foundations.square-law-abelian]], stated there as a criterion for commutativity.

<!-- unit: kind=proof id=grp.homs.aut-of-v4.proof-by-the-table of=grp.homs.aut-of-v4 check=attacked -->
**Proof A of the theorem on $\operatorname{Aut}(V_4)$: check the table.**

*Idea.* The multiplication of $V_4$ is described entirely by "equal non-identity elements multiply to $e$; two different ones multiply to the third". A permutation of $a, b, c$ preserves that description.

*Every permutation gives an automorphism.* Let $\pi$ be a permutation of $\lbrace a, b, c \rbrace$ and put $\pi(e) = e$; then $\pi$ is a bijection of $V_4$. Let $x, y \in V_4$. If $x = e$ then $\pi(xy) = \pi(y) = \pi(x)\pi(y)$, and likewise if $y = e$. If $x = y \ne e$ then $xy = e$, and $\pi(x)\pi(x) = e$ because $\pi(x)$ is a non-identity element and those have order $2$. If $x \ne y$ and neither is $e$, then $xy = z$, the third non-identity element; $\pi(x)$ and $\pi(y)$ are two different non-identity elements, so their product is the third one, which is $\pi(z)$ because $\pi$ is a bijection of $\lbrace a, b, c \rbrace$. In every case $\pi(xy) = \pi(x)\pi(y)$.

*Every automorphism arises once.* An automorphism $f$ fixes $e$ and is a bijection, so it permutes $\lbrace a, b, c \rbrace$, and $f$ is the extension of that permutation. Different permutations give different maps.

*The isomorphism.* Let $\rho(f)$ be the restriction of $f$ to $\lbrace a, b, c \rbrace$. Then $\rho(fg) = \rho(f)\rho(g)$, since both sides send $x$ to $f(g(x))$. By the two previous paragraphs $\rho$ is a bijection onto the symmetric group on $\lbrace a, b, c \rbrace$, which is a copy of $S_3$. $V_4$ is abelian, so $\operatorname{Inn}(V_4)$ is trivial by [[grp.homs.inn-not-cyclic]]. $\blacksquare$

*Uses.* [[grp.zoo.v4]], [[grp.homs.inn-not-cyclic]].
*Packaging.* Direct: a check of cases.

<!-- unit: kind=proof id=grp.homs.aut-of-v4.proof-linear-algebra of=grp.homs.aut-of-v4 check=attacked -->
**Proof B: $V_4$ is a plane over the field with two elements.**

*Idea.* Writing $V_4$ additively as pairs of bits makes it the vector space $\mathbb{F}_2^2$, and its automorphisms become the invertible $2 \times 2$ matrices, which are counted by choosing a basis.

Identify $V_4$ with $\mathbb{F}_2^2$, the pairs $(u, v)$ with $u, v \in \lbrace 0, 1 \rbrace$ added coordinatewise modulo $2$: $e = (0,0)$, $a = (1,0)$, $b = (0,1)$, $c = (1,1)$. The product of $V_4$ is this addition, so the identification is an isomorphism. A homomorphism $f$ of this group satisfies $f(x + y) = f(x) + f(y)$; it also satisfies $f(0 \cdot x) = f(0) = 0 = 0 \cdot f(x)$ and $f(1 \cdot x) = 1 \cdot f(x)$, so it is linear over $\mathbb{F}_2$. Conversely a linear map is additive. So $\operatorname{Aut}(V_4)$ is the group $\mathrm{GL}_2(\mathbb{F}_2)$ of invertible linear maps of $\mathbb{F}_2^2$.

An invertible linear map is fixed by the images of the basis vectors $a, b$, and these images must form a basis. Choose the image of $a$: any of the $3$ non-zero vectors. Choose the image of $b$: a non-zero vector that is not a multiple of the first; over $\mathbb{F}_2$ the only non-zero multiple of a vector is the vector itself, so there are $3 - 1 = 2$ choices. So $|\mathrm{GL}_2(\mathbb{F}_2)| = 3 \times 2 = 6$.

Each automorphism permutes the three non-zero vectors, and the restriction map $\rho$ of Proof A is a homomorphism into the symmetric group on them. It is injective, because an automorphism fixing $a$ and $b$ is the identity ([[grp.homs.determined-on-generators]]). An injective map between two sets of $6$ elements is a bijection, so $\rho$ is an isomorphism onto a copy of $S_3$. $\blacksquare$

*Uses.* [[grp.homs.determined-on-generators]], linear algebra over $\mathbb{F}_2$.
*Packaging.* Direct: count, then compare sizes.

**Comparing the two proofs.** Proof A shows directly that every permutation works, and needs nothing beyond the table; it does not generalise past $V_4$, since in $C_2^3$ the product of two different non-identity elements is not determined by being "the third". Proof B gives only an injection into $S_3$ and gets surjectivity from the count. It generalises at once: $\operatorname{Aut}(C_p^n) \cong \mathrm{GL}_n(\mathbb{F}_p)$, of order $(p^n - 1)(p^n - p)\cdots(p^n - p^{n-1})$ ([[grp.products.aut-of-elementary-abelian]]). For $C_2^3$ this gives $7 \cdot 6 \cdot 4 = 168$ automorphisms, far fewer than the $7! $ permutations of the non-identity elements.

<!-- unit: kind=proof id=grp.homs.aut-of-s3.proof-permute-transpositions of=grp.homs.aut-of-s3 check=attacked -->
**Proof A of the theorem on $\operatorname{Aut}(S_3)$: automorphisms permute the transpositions.**

*Idea.* An automorphism is fixed by how it permutes the three transpositions, so there are at most $3! = 6$ automorphisms; there are already $6$ different conjugations.

Let $T$ be the set of transpositions; they are exactly the elements of order $2$ in $S_3$, the other elements being $e$ and two $3$-cycles. By [[grp.homs.automorphisms-permute-classes]], part 1, each automorphism $f$ maps $T$ onto $T$. Let $\rho(f)$ be the permutation of $T$ that $f$ induces. Then $\rho(fg) = \rho(f)\rho(g)$, so $\rho$ is a homomorphism from $\operatorname{Aut}(S_3)$ into $\operatorname{Sym}(T)$, a group of order $6$.

$\rho$ is injective: if $\rho(f)$ is the identity, then $f$ fixes each transposition, and the transpositions generate $S_3$ (already $(1\,2)$ and $(1\,2)(2\,3) = (1\,2\,3)$ generate it, as in Proof B), so $f = \mathrm{id}$ by [[grp.homs.determined-on-generators]]. Hence $|\operatorname{Aut}(S_3)| \le 6$.

On the other hand $Z(S_3)$ is trivial: by the relabelling rule $\sigma (a\,b) \sigma^{-1} = (\sigma(a)\,\sigma(b))$, each $\sigma \ne e$ moves some transposition (the table of the opening pair lists them), so $c_\sigma \ne \mathrm{id}$. By [[grp.homs.inner-automorphisms]], $\sigma \mapsto c_\sigma$ is then an isomorphism from $S_3$ onto $\operatorname{Inn}(S_3)$, which has $6$ elements. So $\operatorname{Inn}(S_3) \subseteq \operatorname{Aut}(S_3)$ with $6 \le |\operatorname{Aut}(S_3)| \le 6$, and the two are equal. $\blacksquare$

*Uses.* [[grp.homs.automorphisms-permute-classes]], [[grp.homs.determined-on-generators]], [[grp.homs.inner-automorphisms]].
*Packaging.* Direct: an upper bound by a faithful action, a lower bound by inner automorphisms.

<!-- unit: kind=proof id=grp.homs.aut-of-s3.proof-generator-images of=grp.homs.aut-of-s3 check=attacked -->
**Proof B: count the possible images of two generators.**

*Idea.* $S_3$ is generated by $t = (1\,2)$ and $u = (1\,2\,3)$, and an automorphism must send them to elements of the same orders; that leaves at most $3 \times 2$ possibilities.

$S_3 = \langle t, u \rangle$: the powers of $u$ give the three even permutations and $t, tu, tu^2$ are the three odd ones. Let $f \in \operatorname{Aut}(S_3)$. By [[grp.homs.isomorphism-invariants]], part 2, $f(t)$ has order $2$, so it is one of the $3$ transpositions, and $f(u)$ has order $3$, so it is one of the $2$ three-cycles. By [[grp.homs.determined-on-generators]], $f$ is fixed by the pair $(f(t), f(u))$. So there are at most $3 \times 2 = 6$ automorphisms. As in Proof A, the $6$ conjugations are different automorphisms, so they are all of them. $\blacksquare$

*Uses.* [[grp.homs.isomorphism-invariants]], [[grp.homs.determined-on-generators]], [[grp.homs.inner-automorphisms]].
*Packaging.* Direct: count candidates, then compare sizes.

**Comparing the two proofs.** Both find an upper bound of $6$ and meet it with the inner automorphisms, so the existence half is shared; the two ideas are in the upper bound. Proof B counts candidate images of generators. It is the general method for small groups (see the example of $D_4$ and Exercises 11 and 12), but by itself it says nothing about which candidates are automorphisms. Proof A embeds $\operatorname{Aut}(S_3)$ in the symmetric group on a set that every automorphism must preserve. It shows more: the automorphism group acts faithfully on the transpositions, and that is the argument that generalises to $\operatorname{Aut}(S_n) = \operatorname{Inn}(S_n)$ for $n \ne 6$ ([[grp.permutations.automorphisms-preserving-transpositions]], [[grp.permutations.aut-of-sn]]).

<!-- unit: kind=proof id=grp.homs.fixed-point-free-automorphism.proof-injective-then-count of=grp.homs.fixed-point-free-automorphism check=attacked -->
**Proof A of the theorem on automorphisms fixing only $e$.**

*Idea.* If $a^{-1} f(a) = b^{-1} f(b)$, then rearranging gives an element $b a^{-1}$ that $f$ fixes; so it is $e$, and the map is injective. In a finite set, injective means bijective. For part 2, apply $f$ to $a^{-1} f(a)$.

*1.* Let $a, b \in G$ with $\varphi(a) = \varphi(b)$, that is $a^{-1} f(a) = b^{-1} f(b)$. Multiplying on the left by $b$ and on the right by $f(a)^{-1}$ gives $b a^{-1} = f(b) f(a)^{-1}$. Since $f$ is a homomorphism, $f(b) f(a)^{-1} = f(b a^{-1})$. So $f(ba^{-1}) = ba^{-1}$, and by the hypothesis $ba^{-1} = e$, that is $a = b$. So $\varphi$ is injective. An injective map from a finite set to itself is surjective. So $\varphi$ is a bijection, which is the claim.

*2.* Now suppose also $ff = \mathrm{id}_G$. Let $x \in G$. By part 1, $x = a^{-1} f(a)$ for some $a$. Then
$$f(x) = f(a^{-1})\, f(f(a)) = f(a)^{-1} a = \big(a^{-1} f(a)\big)^{-1} = x^{-1}.$$
So $f$ is the inversion map $\iota$. Since $f$ is an automorphism, $\iota$ is an automorphism, and $G$ is abelian by [[grp.homs.inversion-automorphism]]. If $|G|$ were even, $G$ would have an element $t$ of order $2$ ([[grp.foundations.even-order-involution]]); then $f(t) = t^{-1} = t$ with $t \ne e$, against the hypothesis. So $|G|$ is odd. $\blacksquare$

*Uses.* [[grp.homs.inversion-automorphism]], [[grp.foundations.even-order-involution]].
*Packaging.* Direct; part 1 is injective-plus-finite, part 2 a substitution.

<!-- unit: kind=proof id=grp.homs.fixed-point-free-automorphism.proof-fibres-of-phi of=grp.homs.fixed-point-free-automorphism check=attacked -->
**Proof B of part 1: the fibres of $\varphi$ are cosets.**

*Idea.* Drop the hypothesis and describe the fibres of $\varphi(a) = a^{-1} f(a)$ for any automorphism $f$: they are the right cosets of the subgroup of fixed points of $f$. Then $\varphi$ takes as many values as there are such cosets, and when only $e$ is fixed that is $|G|$.

Let $f$ be any automorphism of a group $G$, finite or not, and let $F = \lbrace x \in G : f(x) = x \rbrace$. $F$ is a subgroup ([[grp.foundations.subgroup]]): $f(e) = e$; if $f(x) = x$ and $f(y) = y$ then $f(xy^{-1}) = f(x)f(y)^{-1} = xy^{-1}$. The computation of Proof A, which uses no finiteness, shows, for $a, b \in G$,

$$\varphi(a) = \varphi(b) \iff b a^{-1} = f(b a^{-1}) \iff b a^{-1} \in F \iff b \in F a .$$

The last step is the criterion for right cosets: if $b a^{-1} = x \in F$ then $b = x a \in Fa$, and if $b = x a$ with $x \in F$ then $b a^{-1} = x \in F$. So the fibres of $\varphi$ are the right cosets of $F$, and $\varphi$ takes one value for each right coset of $F$. Now let $G$ be finite. Then $\varphi$ takes exactly $[G : F]$ values, the number of right cosets of $F$. Under the hypothesis of the theorem $F = \lbrace e \rbrace$, so $\varphi$ takes $|G|$ values and is a bijection. $\blacksquare$

*Uses.* [[grp.foundations.subgroup]].
*Packaging.* Direct: count the fibres.

**Comparing the two proofs.** Both turn on the same rearrangement, $a^{-1} f(a) = b^{-1} f(b) \iff ba^{-1} \in F$, so they are one idea. Proof A uses it only at $F = \lbrace e \rbrace$ and then counts. Proof B keeps $F$ general and gets a statement for every automorphism: the elements of the form $a^{-1} f(a)$ number $[G : F]$. Proof B also shows what survives for infinite groups: $\varphi$ is injective exactly when $F$ is trivial, with no finiteness used. Surjectivity is what needs finiteness, and the false statement below on $\mathbb{Z}$ shows that it can fail.

## Examples and false neighbours

<!-- unit: kind=example id=grp.homs.eg-aut-of-z check=attacked -->
**Example ($\operatorname{Aut}(\mathbb{Z})$ has two elements).** Let $f$ be an automorphism of the additive group $\mathbb{Z}$ and put $m = f(1)$. A homomorphism carries integer multiples to integer multiples ([[grp.homs.hom-preserves-structure]], written additively), so $f(n) = nm$ for every integer $n$. Since $f$ is surjective, $1 = f(n) = nm$ for some integer $n$, so $m = \pm 1$. Both values occur: $m = 1$ gives the identity, and $m = -1$ gives $n \mapsto -n$, which is the inversion map of an abelian group and so an automorphism by [[grp.homs.inversion-automorphism]]. So $\operatorname{Aut}(\mathbb{Z}) = \lbrace \mathrm{id}, -\mathrm{id} \rbrace \cong C_2$. As $\mathbb{Z}$ is abelian, $\operatorname{Inn}(\mathbb{Z})$ is trivial and $\operatorname{Out}(\mathbb{Z}) \cong C_2$.

<!-- unit: kind=example id=grp.homs.eg-aut-of-d4 check=attacked,script -->
**Example ($\operatorname{Aut}(D_4)$ has eight elements, two cosets of $\operatorname{Inn}(D_4)$).** In $D_4 = \langle r, s \rangle$ the conjugacy classes are

$$\lbrace e \rbrace,\quad \lbrace r^2 \rbrace,\quad \lbrace r, r^3 \rbrace,\quad \lbrace s, r^2 s \rbrace,\quad \lbrace rs, r^3 s \rbrace ,$$

and $Z(D_4) = \lbrace e, r^2 \rbrace$. By [[grp.homs.inner-automorphisms]], $|\operatorname{Inn}(D_4)| = 8 / 2 = 4$.

*At most eight automorphisms.* Let $f \in \operatorname{Aut}(D_4)$. The elements of order $4$ are $r$ and $r^3$, so $f(r) \in \lbrace r, r^3 \rbrace$ ([[grp.homs.isomorphism-invariants]]). Then $f$ carries $\langle r \rangle$ onto itself, and, being a bijection, carries the four elements outside $\langle r \rangle$, the reflections $s, rs, r^2 s, r^3 s$, onto themselves; so $f(s)$ is one of these four. By [[grp.homs.determined-on-generators]] there are at most $2 \times 4 = 8$ automorphisms.

*An outer automorphism.* Let $\tau(r^a s^\varepsilon) = r^{a + \varepsilon} s^\varepsilon$, so $\tau(r) = r$ and $\tau(s) = rs$. It is a bijection, with inverse $r^a s^\varepsilon \mapsto r^{a - \varepsilon} s^\varepsilon$. It respects products: in $D_4$, $r^a s^\varepsilon \cdot r^b s^\delta = r^{a + (-1)^\varepsilon b} s^{\varepsilon + \delta}$ (with $\varepsilon + \delta$ read modulo $2$), and the exponent of $r$ in $\tau$ of this product is $a + (-1)^\varepsilon b + [\varepsilon + \delta]$, where $[\varepsilon + \delta]$ is $\varepsilon + \delta$ modulo $2$; the exponent in $\tau(r^a s^\varepsilon)\,\tau(r^b s^\delta)$ is $a + \varepsilon + (-1)^\varepsilon (b + \delta)$. These agree modulo $4$ in each of the four cases for $(\varepsilon, \delta)$: $(0,0)$ and $(0,1)$ directly, $(1,0)$ gives $a - b + 1$ both times, and $(1,1)$ gives $a - b$ both times. So $\tau$ is an automorphism. It carries $s$ to $rs$, out of the class of $s$, so it is outer by [[grp.homs.automorphisms-permute-classes]]. In fact $\tau$ exchanges the classes $\lbrace s, r^2 s \rbrace$ and $\lbrace rs, r^3 s \rbrace$.

*Exactly eight.* $\operatorname{Aut}(D_4)$ contains the subgroup $\operatorname{Inn}(D_4)$ of order $4$ and the element $\tau$ outside it, so its order is a multiple of $4$ (Lagrange) larger than $4$ and at most $8$. So $|\operatorname{Aut}(D_4)| = 8$ and $\operatorname{Out}(D_4)$ has order $2$. The square $\tau^2$ sends $r \mapsto r$ and $s \mapsto r^2 s$, which is what $c_r$ does; so $\tau^2 = c_r$ is inner, as it must be in a quotient of order $2$. ([[grp.pgroups.aut-of-small-p-groups]] identifies $\operatorname{Aut}(D_4)$ with $D_4$.)

<!-- unit: kind=example id=grp.homs.eg-out-small-groups check=attacked,script -->
**Example (automorphism groups of some small groups).** The table is a selection, not a list of all groups up to order $10$: it leaves out, for instance, $C_7$, $C_8$, $C_2^3$ and $\mathbb{Z}/4 \times \mathbb{Z}/2$, the last of which is Exercise 4. The orders below come from this lesson and from the exercises named. For the cyclic rows: an automorphism $f$ of $C_n = \langle g \rangle$ is fixed by $f(g)$ ([[grp.homs.determined-on-generators]]), which has order $n$ ([[grp.homs.isomorphism-invariants]]). Conversely, if $g^k$ has order $n$, the power map $x \mapsto x^k$ is an endomorphism, because $C_n$ is abelian and so $(xy)^k = x^k y^k$; its image contains $\langle g^k \rangle$, which has $n$ elements and so is all of $C_n$; and a surjective map from a finite set to itself is a bijection. So $|\operatorname{Aut}(C_n)|$ is the number of elements of order $n$ in $C_n$: for $n = 2, 3, 4, 5, 6$ these are $g^k$ with $k = 1$; $1, 2$; $1, 3$; $1, 2, 3, 4$; $1, 5$. ([[grp.homs.aut-of-cyclic]] proves in general that $\operatorname{Aut}(C_n)$ has $\varphi(n)$ elements, $\varphi$ being Euler's function.)

| Group | order of Aut | order of Inn | order of Out | where |
|---|---|---|---|---|
| $C_2$ | $1$ | $1$ | $1$ | cyclic |
| $C_3$ | $2$ | $1$ | $2$ | cyclic |
| $C_4$ | $2$ | $1$ | $2$ | cyclic |
| $V_4$ | $6$ | $1$ | $6$ | theorem above |
| $C_5$ | $4$ | $1$ | $4$ | cyclic |
| $C_6$ | $2$ | $1$ | $2$ | cyclic |
| $S_3$ | $6$ | $6$ | $1$ | theorem above |
| $D_4$ | $8$ | $4$ | $2$ | example above |
| $Q_8$ | $24$ | $4$ | $6$ | Exercise 11 |
| $D_5$ | $20$ | $10$ | $2$ | Exercise 12 |

For abelian groups the middle column is $1$ and $\operatorname{Out} = \operatorname{Aut}$. Apart from $C_2$, whose only automorphism is the identity map $c_e$, $S_3$ is the only group in the table all of whose automorphisms are inner. $\operatorname{Aut}(V_4)$ and $\operatorname{Out}(Q_8)$ are non-abelian of order $6$; both are copies of $S_3$, by the theorem on $V_4$ and by Exercise 11.

<!-- unit: kind=example id=grp.homs.eg-fixed-point-free check=attacked,script -->
**Example (automorphisms fixing only $e$).** In $V_4 = \lbrace e, a, b, c \rbrace$, the automorphism $f$ with $a \mapsto b \mapsto c \mapsto a$ fixes only $e$. The values of $x^{-1} f(x)$ are $e \mapsto e$, $a \mapsto ab = c$, $b \mapsto bc = a$, $c \mapsto ca = b$: each element of $V_4$ once, as part 1 of [[grp.homs.fixed-point-free-automorphism]] says. Here $ff \ne \mathrm{id}$ ($f$ has order $3$), and part 2 does not apply. In $C_5$, written additively, inversion $x \mapsto -x$ fixes only $0$ and is its own inverse, and part 2 holds: $C_5$ is abelian of odd order.

<!-- unit: kind=false-statement id=grp.homs.false-every-automorphism-inner check=attacked,script -->
**False: "every automorphism is a conjugation."**

*Why it is tempting.* In $S_3$, the first non-abelian group, it is true, and conjugations are the only automorphisms that can be written down without knowing anything special about the group.

*Witness.* $C_3 = \lbrace e, g, g^2 \rbrace$. It is abelian, so every conjugation is the identity. But $x \mapsto x^{-1}$ is an automorphism ([[grp.homs.inversion-automorphism]]) and it exchanges $g$ and $g^2$.

*Where the argument fails.* Nothing in the definition of an automorphism refers to elements of $G$; a conjugation is built from one. Part 3 of [[grp.homs.automorphisms-permute-classes]] gives a test: an inner automorphism keeps every element inside its conjugacy class, and inversion on $C_3$ moves $g$ out of its class $\lbrace g \rbrace$. A non-abelian witness is $\tau$ in the example of $D_4$.

<!-- unit: kind=false-statement id=grp.homs.false-aut-of-abelian-is-abelian check=attacked,script -->
**False: "the automorphism group of an abelian group is abelian."**

*Why it is tempting.* For cyclic groups it holds. An automorphism $f$ of $C_n = \langle g \rangle$ has $f(g) = g^k$ for some $k$, so it agrees on $g$ with the power map $x \mapsto x^k$ and is that map ([[grp.homs.determined-on-generators]]); and power maps compose by multiplying exponents, $(x^l)^k = x^{kl} = (x^k)^l$, so any two commute. ([[grp.homs.aut-of-cyclic]] identifies $\operatorname{Aut}(C_n)$ with the multiplicative group of units modulo $n$.)

*Witness.* $V_4$. Let $f$ swap $a, b$ and fix $c$, and let $g$ swap $a, c$ and fix $b$; both are automorphisms by [[grp.homs.aut-of-v4]]. Then $fg(a) = f(c) = c$ but $gf(a) = g(b) = b$. So $fg \ne gf$; indeed $\operatorname{Aut}(V_4) \cong S_3$.

*Where the argument fails.* The argument for $C_n$ used that every automorphism is a power map $x \mapsto x^k$, and that needs a single generator. $V_4$ has none. On $V_4$ the power maps are only $\mathrm{id}$ (for odd $k$) and the map $x \mapsto e$ (for even $k$), since $x^2 = e$ for every $x$; the other five automorphisms are not power maps, and nothing makes them commute. A second confusion is also behind the statement: the automorphisms of $G$ are composed as maps, not multiplied as elements of $G$. Commutativity of $G$ says $f(x)g(x) = g(x)f(x)$, which is a different statement from $f(g(x)) = g(f(x))$.

<!-- unit: kind=false-statement id=grp.homs.false-same-aut-same-group check=attacked,script -->
**False: "groups with isomorphic automorphism groups are isomorphic."**

*Why it is tempting.* The automorphism group is built from the group by a definite rule, so it looks like a fingerprint of the group.

*Witness.* $C_3$, $C_4$ and $C_6$ each have exactly two automorphisms, so their automorphism groups are all copies of $C_2$. Among non-abelian automorphism groups, $\operatorname{Aut}(V_4) \cong S_3 \cong \operatorname{Aut}(S_3)$, though $V_4$ is abelian of order $4$ and $S_3$ is non-abelian of order $6$.

*Where the argument fails.* The rule $G \mapsto \operatorname{Aut}(G)$ sends isomorphic groups to isomorphic groups (Exercise 3), but nothing makes it injective on isomorphism classes; it forgets most of $G$.

<!-- unit: kind=false-statement id=grp.homs.false-automorphism-extends check=attacked,script -->
**False: "every automorphism of a subgroup extends to an automorphism of the whole group."**

*Why it is tempting.* A homomorphism can often be extended from a direct factor, and many first examples of subgroups are direct factors.

*Witness.* In $D_4$ let $W = \lbrace e, r^2, s, r^2 s \rbrace$, a copy of $V_4$. By [[grp.homs.aut-of-v4]] the map exchanging $r^2$ and $s$ and fixing $r^2 s$ is an automorphism of $W$. No automorphism $f$ of $D_4$ extends it, because $r^2$ is central in $D_4$ and $s$ is not, and $f(Z(D_4)) = Z(D_4)$ ([[grp.homs.automorphisms-permute-classes]], part 1); so $f(r^2) = r^2$ for every automorphism $f$ of $D_4$.

*Where the argument fails.* An automorphism of $D_4$ must preserve properties defined using all of $D_4$, such as being central, and these can single out elements that look alike inside $W$. For a direct factor, $G = W \times K$, the map $(w, k) \mapsto (\alpha(w), k)$ does extend $\alpha$; $W$ here is not a direct factor of $D_4$.

<!-- unit: kind=false-statement id=grp.homs.false-fixed-point-free-infinite check=attacked -->
**False: "part 1 of the theorem on automorphisms fixing only $e$ holds for infinite groups"** (the hypothesis "finite", dropped).

*Why it is tempting.* The proof that $a \mapsto a^{-1} f(a)$ is injective never uses finiteness.

*Witness.* $\mathbb{Z}$ under addition, with $f(a) = -a$. It is an automorphism, and $f(a) = a$ only for $a = 0$. In additive notation $a^{-1} f(a)$ is $-a + f(a) = -2a$, and the values $-2a$ are the even integers; $1$ is not of the form $-a + f(a)$. Part 2 survives here in the form that makes sense: $ff = \mathrm{id}$, $f$ is inversion and $\mathbb{Z}$ is abelian, while "odd order" has no meaning.

*Where the argument fails.* At "an injective map from a finite set to itself is surjective". The first part of Proof B uses no finiteness: for any group, the fibres of $\varphi$ are the right cosets of the fixed subgroup, so with only $e$ fixed $\varphi$ is injective. For an infinite group an injective map from $G$ to itself need not be onto, and here it is not.

<!-- unit: kind=false-statement id=grp.homs.false-fixed-point-free-any-order check=attacked,script -->
**False: "a finite group with an automorphism fixing only $e$ is abelian of odd order, and the automorphism is inversion"** (the hypothesis $ff = \mathrm{id}$, dropped).

*Why it is tempting.* Part 1 of the theorem has no hypothesis on the order of $f$, and part 2 looks as if it follows from part 1 alone.

*Witness.* $V_4$ with the automorphism $a \mapsto b \mapsto c \mapsto a$ of the example above. It fixes only $e$, but $|V_4| = 4$ is even and the automorphism is not inversion, which is the identity on $V_4$.

*Where the argument fails.* At $f(f(a)) = a$ in the first line of part 2: here $f(f(a)) = c \ne a$, and $f(x) = x^{-1}$ fails at $x = a$.

<!-- unit: kind=false-statement id=grp.homs.false-aut-of-product check=attacked,script -->
**False: "$\operatorname{Aut}(G \times H) \cong \operatorname{Aut}(G) \times \operatorname{Aut}(H)$."**

*Why it is tempting.* A pair $(\alpha, \beta)$ of automorphisms gives the automorphism $(g, h) \mapsto (\alpha(g), \beta(h))$ of $G \times H$, and different pairs give different automorphisms.

*Witness.* $G = H = C_2$. $\operatorname{Aut}(C_2)$ is trivial, so $\operatorname{Aut}(C_2) \times \operatorname{Aut}(C_2)$ has one element, but $C_2 \times C_2 \cong V_4$ has six automorphisms.

*Where the argument fails.* The automorphisms built from pairs are exactly those that carry $G \times 1$ to itself and $1 \times H$ to itself ([[grp.products.aut-of-product-factorwise]]). Other automorphisms can mix the factors: in $V_4$ the automorphism exchanging $a = (1, 0)$ and $b = (0, 1)$ swaps the two factors. When $|G|$ and $|H|$ are finite and coprime no mixing is possible and the statement holds, as for $C_6 \cong C_2 \times C_3$ (Exercise 14).

<!-- unit: kind=false-statement id=grp.homs.false-centreless-means-complete check=attacked,script -->
**False: "if the centre of $G$ is trivial, every automorphism of $G$ is inner."**

*Why it is tempting.* With trivial centre $g \mapsto c_g$ is injective, so $\operatorname{Inn}(G)$ is as large as it can be, a copy of $G$; and for $S_3$ that is all of $\operatorname{Aut}$.

*Witness.* $D_5$, of order $10$. Its centre is trivial, so $|\operatorname{Inn}(D_5)| = 10$, but $|\operatorname{Aut}(D_5)| = 20$ (Exercise 12); $r \mapsto r^2$, $s \mapsto s$ defines an outer automorphism (Exercise 5).

*Where the argument fails.* A trivial centre makes $\operatorname{Inn}(G) \cong G$, a statement about the size of $\operatorname{Inn}(G)$. It gives no upper bound on $\operatorname{Aut}(G)$. For $S_3$ the upper bound came from a separate argument, the faithful action on the three transpositions.

<!-- unit: kind=false-statement id=grp.homs.false-aut-not-cyclic check=attacked,script -->
**False: "the automorphism group, or the outer automorphism group, is never a non-trivial cyclic group."**

*Why it is tempting.* It is [[grp.homs.inn-not-cyclic]] with $\operatorname{Inn}$ replaced by a larger or a smaller group.

*Witness.* $\operatorname{Aut}(C_3) \cong C_2$, and $\operatorname{Out}(D_4) \cong C_2$ by the example of $D_4$.

*Where the argument fails.* The proof of [[grp.homs.inn-not-cyclic]] uses $\operatorname{Inn}(G) \cong G / Z(G)$, a quotient of $G$ by a central subgroup. Neither $\operatorname{Aut}(G)$ nor $\operatorname{Out}(G)$ is in general a quotient of $G$ by a central subgroup, so [[grp.cosets.quotient-by-centre-cyclic]] cannot be applied to them. (Sometimes one is: $\operatorname{Aut}(S_3) \cong S_3 / Z(S_3)$. But $\operatorname{Aut}(C_3)$ has $2$ elements and is not a quotient of $C_3$ at all, since a quotient of $C_3$ has $1$ or $3$ elements.)

## Exercises

<!-- unit: kind=exercise id=x.grp.homs.automorphisms.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$, with $i^2 = j^2 = k^2 = -1$, $ij = k = -ji$, $jk = i = -kj$ and $ki = j = -ik$, describe each conjugation $c_g$ by its effect on $i$, $j$ and $k$. Find the kernel of $g \mapsto c_g$, the order of $\operatorname{Inn}(Q_8)$, and the order of each of its elements.

<details>
<summary>Solution</summary>

**Answer.** $c_{\pm 1} = \mathrm{id}$; $c_{\pm i}$ fixes $i$ and sends $j \mapsto -j$, $k \mapsto -k$; $c_{\pm j}$ fixes $j$ and sends $i \mapsto -i$, $k \mapsto -k$; $c_{\pm k}$ fixes $k$ and sends $i \mapsto -i$, $j \mapsto -j$. The kernel is $\lbrace \pm 1 \rbrace$; $\operatorname{Inn}(Q_8)$ has order $4$, and each of its non-identity elements has order $2$, so it is a copy of $V_4$.

$-1$ is central, so $c_{-g}(x) = (-1)g x g^{-1}(-1)^{-1} = c_g(x)$ and only $g = 1, i, j, k$ need be done. Each of $i, j, k$ has inverse its negative. $c_i(i) = i$; $c_i(j) = i j (-i) = -(ij)i = -ki = -j$; $c_i(k) = i k (-i) = -(ik)i = -(-j)i = ji = -k$. The other two are the same computation with $i, j, k$ shifted cyclically, which preserves the multiplication rules. So $c_g = \mathrm{id}$ exactly for $g = \pm 1$, which is the kernel, and it equals $Z(Q_8)$ as [[grp.homs.conjugation-automorphism]] says. $\operatorname{Inn}(Q_8) = \lbrace \mathrm{id}, c_i, c_j, c_k \rbrace$, of order $8/2 = 4$ by [[grp.homs.inner-automorphisms]]. Each $c_g$ applied twice multiplies each of $i, j, k$ by $(\pm 1)^2 = 1$, so $c_g^2 = \mathrm{id}$.

**Techniques.** None from the registry. The conjugations are computed from the multiplication rules, and the theorem on inner automorphisms is applied directly.

**Where else.** [[grp.homs.eg-aut-of-d4]], where $\operatorname{Inn}(D_4)$ also has order $4$; [[grp.cosets.quotient-by-centre-cyclic]], which explains why $Q_8 / Z(Q_8)$ could not have been cyclic.

</details>

<!-- unit: kind=exercise id=x.grp.homs.automorphisms.02 form=true-false marking=rule level=2 check=attacked -->
**Exercise 2.** True or false? Give a proof or a witness for each.

(a) If $G$ is abelian then $\operatorname{Inn}(G)$ is trivial.
(b) If $\operatorname{Inn}(G)$ is trivial then $\operatorname{Aut}(G)$ is trivial.
(c) If $G$ is not abelian then $\operatorname{Inn}(G)$ has at least $4$ elements.
(d) The only automorphism of $S_3$ that fixes $(1\,2)$ is the identity.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False.

(a) In an abelian group $g x g^{-1} = x g g^{-1} = x$, so every $c_g$ is the identity.

(b) $C_3$: $\operatorname{Inn}(C_3)$ is trivial by (a), but inversion is an automorphism moving the generator.

(c) If $G$ is not abelian, $\operatorname{Inn}(G)$ is not trivial and not cyclic ([[grp.homs.inn-not-cyclic]]). A group with $2$ or $3$ elements has prime order and is cyclic ([[grp.cosets.prime-order-cyclic]]). So $\operatorname{Inn}(G)$ has at least $4$ elements, possibly infinitely many. Four is attained, by $D_4$ and $Q_8$.

(d) $c_{(1\,2)}$ fixes $(1\,2)$, but it sends $(1\,3)$ to $(2\,3)$ by relabelling, so it is not the identity. In fact the automorphisms fixing $(1\,2)$ are exactly the identity and $c_{(1\,2)}$. By [[grp.homs.aut-of-s3]] every automorphism is $c_\sigma$ for exactly one $\sigma \in S_3$, and by relabelling $c_\sigma$ fixes $(1\,2)$ exactly when $(\sigma(1)\,\sigma(2)) = (1\,2)$, that is when $\sigma$ maps $\lbrace 1, 2 \rbrace$ onto itself, so $\sigma = e$ or $\sigma = (1\,2)$.

**Techniques.** [[tech.rule-out-cyclic-central-quotient]], in (c); [[tech.conjugate-by-relabelling]], in (d).

**Where else.** [[grp.cosets.central-quotient-not-prime]], the same fact in the language of quotients; [[grp.pgroups.order-p-squared]], where it shows that a group of order $p^2$ is abelian.

</details>

<!-- unit: kind=exercise id=x.grp.homs.automorphisms.03 form=prove marking=judged level=1 check=attacked -->
**Exercise 3.** Let $\psi \colon G \to H$ be an isomorphism. Prove that $f \mapsto \psi f \psi^{-1}$ is an isomorphism from $\operatorname{Aut}(G)$ onto $\operatorname{Aut}(H)$, and that it carries $\operatorname{Inn}(G)$ onto $\operatorname{Inn}(H)$.

<details>
<summary>Solution</summary>

Write $\Psi(f) = \psi f \psi^{-1}$ for $f \in \operatorname{Aut}(G)$. It is a composite of three isomorphisms $H \to G \to G \to H$, so it is a bijective homomorphism from $H$ to $H$ ([[grp.homs.composite-of-homomorphisms]], [[grp.homs.inverse-of-isomorphism]]), that is $\Psi(f) \in \operatorname{Aut}(H)$.

*A homomorphism.* $\Psi(f)\Psi(g) = \psi f \psi^{-1} \psi g \psi^{-1} = \psi f g \psi^{-1} = \Psi(fg)$.

*A bijection.* The rule $k \mapsto \psi^{-1} k \psi$ from $\operatorname{Aut}(H)$ to $\operatorname{Aut}(G)$ is, by the same argument with $\psi^{-1}$ in place of $\psi$, well defined, and composing it with $\Psi$ either way gives the identity. So $\Psi$ is an isomorphism.

*Inner to inner.* For $g \in G$ and $y \in H$, with $x = \psi^{-1}(y)$,
$$\Psi(c_g)(y) = \psi(g x g^{-1}) = \psi(g)\, y\, \psi(g)^{-1} = c_{\psi(g)}(y).$$
So $\Psi(c_g) = c_{\psi(g)}$, and since $\psi$ is onto, every $c_h$ with $h \in H$ is of this form. So $\Psi(\operatorname{Inn}(G)) = \operatorname{Inn}(H)$.

*In consequence $\operatorname{Out}(G) \cong \operatorname{Out}(H)$.* Let $\pi \colon \operatorname{Aut}(H) \to \operatorname{Out}(H)$ be the projection onto the quotient. The composite $\pi \Psi$ is a homomorphism, and it is surjective because $\Psi$ and $\pi$ are. Its kernel is the set of $f$ with $\Psi(f) \in \operatorname{Inn}(H)$; since $\Psi$ is a bijection carrying $\operatorname{Inn}(G)$ onto $\operatorname{Inn}(H)$, that set is $\operatorname{Inn}(G)$. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $\operatorname{Out}(G) = \operatorname{Aut}(G)/\operatorname{Inn}(G) \cong \operatorname{Out}(H)$.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]]; [[tech.identify-a-quotient-by-a-surjection]] for $\operatorname{Out}(G) \cong \operatorname{Out}(H)$.

**Where else.** The computation for inner automorphisms is part 2 of [[grp.homs.inner-automorphisms]] with $\psi$ in place of $f$; [[grp.actions.stabilisers-conjugate]]; [[grp.permutations.conjugacy-is-cycle-type]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.automorphisms.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Let $G = \mathbb{Z}/4 \times \mathbb{Z}/2$, written additively, with $a = (1, 0)$ and $b = (0, 1)$. Find the number of automorphisms of $G$, decide whether $\operatorname{Aut}(G)$ is abelian, and find every element of $G$ fixed by all automorphisms.

<details>
<summary>Solution</summary>

**Answer.** $8$ automorphisms; $\operatorname{Aut}(G)$ is not abelian; the elements fixed by all automorphisms are $(0, 0)$ and $(2, 0)$.

*Orders.* $(x, y)$ has order $4$ when $x$ is odd: $(1,0), (3,0), (1,1), (3,1)$. The elements of order $2$ are $(2,0), (0,1), (2,1)$.

*At most eight.* $G$ is generated by $a$ and $b$, so an automorphism $f$ is fixed by $f(a)$ and $f(b)$. $f(a)$ has order $4$: $4$ choices. $f(b)$ has order $2$, and it is not in $\langle f(a) \rangle$, for otherwise $f(G) \subseteq \langle f(a) \rangle$ would have only $4$ elements. Whichever element of order $4$ $f(a)$ is, $2 f(a) = (2, 0)$, so $\langle f(a) \rangle$ contains $(2, 0)$ and $f(b) \in \lbrace (0,1), (2,1) \rbrace$: $2$ choices.

*All eight occur.* For such a choice $(u, v)$ put $F(x, y) = x u + y v$. It is well defined, since $4u = 0$ and $2v = 0$, so changing $x$ by a multiple of $4$ or $y$ by a multiple of $2$ does not change the value. It is additive because $G$ is abelian. Its image is a subgroup containing the $4$ elements of $\langle u \rangle$ and also $v \notin \langle u \rangle$, so it has more than $4$ elements; its order divides $8$, so it is all of $G$, and $F$ is a bijection.

*Not abelian.* Let $\alpha$ send $a \mapsto (1, 1)$, $b \mapsto b$ and $\beta$ send $a \mapsto a$, $b \mapsto (2, 1)$. Then $\alpha\beta(a) = \alpha(a) = (1, 1)$, while $\beta\alpha(a) = \beta(a) + \beta(b) = (1,0) + (2,1) = (3, 1)$.

*Fixed by all.* $f(2a) = 2 f(a) = (2, 0)$ for every $f$, so $(2,0)$ is fixed, and so is $(0,0)$. Every other element is moved by some automorphism: elements of order $4$ by $\alpha$ or by the automorphism $a \mapsto 3a$, $b \mapsto b$ (which sends $(x, y)$ to $(3x, y)$), and $(0, 1), (2, 1)$ by $\beta$, which exchanges them. ([[grp.pgroups.aut-of-small-p-groups]] identifies $\operatorname{Aut}(G)$ with $D_4$; the script finds the same orders of elements as in $D_4$.)

**Techniques.** [[tech.pin-down-a-map-by-generator-images]], [[tech.count-by-successive-choices]] ($4$ choices for $f(a)$, then $2$ for $f(b)$), [[tech.compare-sizes-to-force-equality]] (for surjectivity of $F$).

**Where else.** [[grp.homs.eg-aut-of-d4]]; [[grp.products.aut-of-product-factorwise]], since this group is a direct product whose factors have orders that are not coprime; [[grp.homs.aut-of-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.automorphisms.05 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 5.** Here is an argument that every automorphism of $D_5$ is inner. Exactly one step is wrong. Which, and why? What is the correct number of automorphisms?

1. The centre of $D_5$ is trivial, so $g \mapsto c_g$ is injective and $\operatorname{Inn}(D_5)$ has $10$ elements.
2. An automorphism $f$ of $D_5$ is fixed by $f(r)$ and $f(s)$, since $r$ and $s$ generate $D_5$.
3. $f(s)$ has order $2$, so it is one of the five reflections $r^a s$: at most $5$ choices.
4. $f(r)$ is conjugate to $r$, because an automorphism carries each conjugacy class to itself; the class of $r$ is $\lbrace r, r^4 \rbrace$, so there are at most $2$ choices.
5. So there are at most $5 \times 2 = 10$ automorphisms. Since $\operatorname{Inn}(D_5)$ already has $10$, every automorphism is inner.

<details>
<summary>Solution</summary>

**Answer.** Step 4 is wrong. An automorphism carries each conjugacy class onto *some* conjugacy class, the class of the image ([[grp.homs.automorphisms-permute-classes]], part 2); only inner automorphisms are known to keep each class. Correctly, $f(r)$ is any element of order $5$: $r, r^2, r^3, r^4$, which form two classes $\lbrace r, r^4 \rbrace$ and $\lbrace r^2, r^3 \rbrace$. The correct count is $4 \times 5 = 20$.

A witness that step 4 fails: $f(r^a s^\varepsilon) = r^{2a} s^\varepsilon$. It is a bijection because $2$ is invertible modulo $5$. It respects products: $r^a s^\varepsilon \cdot r^b s^\delta = r^{a + (-1)^\varepsilon b} s^{\varepsilon+\delta}$ is sent to $r^{2a + 2(-1)^\varepsilon b} s^{\varepsilon + \delta}$, and $r^{2a} s^\varepsilon \cdot r^{2b} s^\delta$ is the same element. It sends $r$ to $r^2$, outside the class of $r$.

The other steps are right. Step 1: a reflection $r^a s$ does not commute with $r$ (since $r \cdot r^a s = r^{a+1}s$ and $r^a s \cdot r = r^{a-1}s$), and a rotation $r^k$ with $k \ne 0$ does not commute with $s$, as $s r^k s^{-1} = r^{-k} \ne r^k$ because $5$ is odd. Step 3: the reflections are the elements of order $2$. That all $20$ candidates are automorphisms is Exercise 12.

**Techniques.** None from the registry. The flaw is found by comparing step 4 with what [[grp.homs.automorphisms-permute-classes]] actually says.

**Where else.** [[grp.homs.false-centreless-means-complete]], the false statement this argument would prove; [[grp.homs.false-every-automorphism-inner]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.automorphisms.06 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 6.** Find a non-abelian group $G$ and an automorphism of $G$ of order $3$ that is not inner. Prove both properties.

<details>
<summary>Solution</summary>

**Answer.** $G = Q_8$, with $\rho$ given by $\pm 1 \mapsto \pm 1$, $\pm i \mapsto \pm j$, $\pm j \mapsto \pm k$, $\pm k \mapsto \pm i$ (signs kept).

*An automorphism.* $\rho$ is a bijection. The multiplication of $Q_8$ is determined by: $-1$ is central with $(-1)^2 = 1$; $i^2 = j^2 = k^2 = -1$; and $ij = k$, $jk = i$, $ki = j$, $ji = -k$, $kj = -i$, $ik = -j$. Every product of two elements $\pm x$, $\pm y$ with $x, y \in \lbrace 1, i, j, k \rbrace$ is $\pm xy$ with the sign the product of the signs. The list of rules is carried to itself when $i, j, k$ are replaced by $j, k, i$; so for all $x, y$ the rule giving $xy$ becomes the rule giving $\rho(x)\rho(y)$, and $\rho(xy) = \rho(x)\rho(y)$.

*Order $3$.* $\rho^3$ sends $i \mapsto j \mapsto k \mapsto i$, so $\rho^3 = \mathrm{id}$, and $\rho \ne \mathrm{id}$.

*Not inner.* By Exercise 1 every inner automorphism sends $i$ to $\pm i$. $\rho(i) = j$. (Equivalently, $\rho$ carries $i$ out of its conjugacy class $\lbrace i, -i \rbrace$.)

So $\operatorname{Out}(Q_8)$ has an element of order $3$; since $\operatorname{Out}(D_4)$ has order $2$, $D_4$ could not have served.

*Marking.* Other answers are correct too (for example $Q_8 \times C_3$ with $\rho$ on the first factor and the identity on the second). Accept any non-abelian group $G$ with a map $f$ for which three things are shown: $f$ is an automorphism, $f^3 = \mathrm{id} \ne f$, and $f \ne c_g$ for every $g \in G$.

**Techniques.** [[tech.distinguish-by-an-invariant]] (the conjugacy class of $i$, preserved by inner automorphisms).

**Where else.** [[grp.homs.eg-aut-of-d4]], where an outer automorphism of order $2$ modulo inner ones is found the same way; [[grp.pgroups.automorphism-of-order-p]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.automorphisms.07 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 7.** Put the lines in order to prove that $\operatorname{Aut}(\mathbb{Q})$, the automorphism group of the additive group of rationals, is isomorphic to the multiplicative group $\mathbb{Q}^\times$ of non-zero rationals. Two lines do not belong.

- **A.** Then $f(nx) = n f(x)$ for every integer $n$ and every $x \in \mathbb{Q}$, because a homomorphism preserves sums, $0$ and negatives; in particular $f(n) = nc$ for every integer $n$.
- **B.** Let $f$ be an automorphism of $(\mathbb{Q}, +)$, and put $c = f(1)$.
- **C.** For integers $n$ and $m \ge 1$, the previous line gives $m f(n/m) = f(n) = nc$, so $f(n/m) = (n/m)c$. Thus $f(x) = cx$ for every $x \in \mathbb{Q}$.
- **D.** If $c$ were $0$, then $f(x) = cx$ would send every $x$ to $0$, which is not injective; so $c \ne 0$. Hence every automorphism is $\mu_c \colon x \mapsto cx$ for a non-zero rational $c$.
- **E.** Conversely, for each non-zero rational $c$ the map $\mu_c$ is additive, $c(x + y) = cx + cy$, and has inverse $\mu_{1/c}$, so it is an automorphism.
- **F.** Since $\mu_c \mu_d = \mu_{cd}$ and $\mu_c(1) = c$, the rule $c \mapsto \mu_c$ is an injective homomorphism from $\mathbb{Q}^\times$ to $\operatorname{Aut}(\mathbb{Q})$, and it is surjective by line D.
- **G.** Since $f$ is surjective, $f(1)$ generates $\mathbb{Q}$, and so $c = \pm 1$.
- **H.** $f(n/m) = f(n)/f(m)$ for all integers $n, m$ with $m \ne 0$.

<details>
<summary>Solution</summary>

**Answer.** B, A, C, D, E, F. Lines G and H do not belong.

B introduces $c$. A uses $c$ and gives $f(nx) = nf(x)$. C uses A with $x = n/m$ and with $x = 1$, and finds the formula $f(x) = cx$. D needs the formula of C. E is introduced by "conversely" to D and uses the notation $\mu_c$ defined there. F needs both directions, D for surjectivity and E for the maps to be automorphisms.

G is false. For any homomorphism, $f(\langle 1 \rangle) = \langle f(1) \rangle$. Surjectivity says $f(\mathbb{Q}) = \mathbb{Q}$. Since $f$ is injective, $\langle f(1) \rangle = f(\langle 1 \rangle)$ equals $f(\mathbb{Q}) = \mathbb{Q}$ only if $\langle 1 \rangle = \mathbb{Q}$; and no element generates $\mathbb{Q}$, since $\mathbb{Q}$ is not cyclic. So "$f(1)$ generates $\mathbb{Q}$" is a false sentence, and indeed $x \mapsto 2x$ is an automorphism with $c = 2$. G is the argument for $\mathbb{Z}$, which is generated by $1$ ([[grp.homs.eg-aut-of-z]]). H is false: for $f = \mu_2$ it gives $f(1/1) = 2/2 = 1$, but $f(1) = 2$; a homomorphism of the additive group need not respect quotients.

**Techniques.** [[tech.test-against-infinite-groups]] (the comparison of $\mathbb{Q}$ with $\mathbb{Z}$ that rules out line G).

**Where else.** [[grp.homs.eg-aut-of-z]]; [[grp.zoo.q-and-q-mod-z]]; the same computation shows that an additive map $\mathbb{R} \to \mathbb{R}$ is $\mathbb{Q}$-linear.

</details>

<!-- unit: kind=exercise id=x.grp.homs.automorphisms.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** Prove that if $\operatorname{Aut}(G)$ is cyclic then $G$ is abelian. Is the converse true?

<details>
<summary>Solution</summary>

$\operatorname{Inn}(G)$ is a subgroup of $\operatorname{Aut}(G)$ ([[grp.homs.inner-automorphisms]]), and every subgroup of a cyclic group is cyclic ([[grp.foundations.subgroups-of-cyclic]]). So $\operatorname{Inn}(G)$ is cyclic, hence trivial by [[grp.homs.inn-not-cyclic]], and so $G$ is abelian.

The converse is false: $V_4$ is abelian and $\operatorname{Aut}(V_4) \cong S_3$ is not cyclic, not even abelian.

The same argument with "abelian" in place of "cyclic" gives only that $\operatorname{Inn}(G) \cong G/Z(G)$ is abelian, which does not force $G$ to be abelian ($D_4$ has $G/Z(G) \cong V_4$).

**Techniques.** [[tech.rule-out-cyclic-central-quotient]].

**Where else.** [[grp.pgroups.order-p-squared]]; [[grp.classification.order-8]]; Exercise 2(c) of this lesson.

</details>

<!-- unit: kind=exercise id=x.grp.homs.automorphisms.09 form=fill-step marking=judged level=3 check=attacked -->
**Exercise 9.** Here is a proof, with one step missing, that a finite group $G$ whose only automorphism is the identity has at most two elements. Supply the missing step.

1. Every conjugation $c_g$ is an automorphism, hence the identity. So $\operatorname{Inn}(G)$ is trivial and $G$ is abelian.
2. Since $G$ is abelian, $x \mapsto x^{-1}$ is an automorphism, hence the identity: $x = x^{-1}$, that is $x^2 = e$, for every $x \in G$.
3. *(missing)*
4. So $|G| \le 2$.

<details>
<summary>Solution</summary>

**Missing step.** Suppose $|G| > 2$. Write $G$ additively. Since $G$ is abelian and $2x = 0$ for every $x$, $G$ is a vector space over the field $\mathbb{F}_2$ with $0 \cdot x = 0$ and $1 \cdot x = x$: the axioms of a vector space reduce to the group axioms and $(1 + 1)x = 2x = 0 = 0 \cdot x$. It is finite, so it has a finite basis $v_1, \dots, v_n$, and $|G| = 2^n$. As $|G| > 2$, $n \ge 2$. The linear map that exchanges $v_1$ and $v_2$ and fixes $v_3, \dots, v_n$ is invertible, hence an additive bijection, hence an automorphism of $G$; and it is not the identity because $v_1 \ne v_2$. This contradicts the hypothesis. So $|G| \le 2$.

Both groups of order at most $2$ do have only the identity automorphism: an automorphism fixes $e$, and in a group of order $2$ it must then fix the other element too.

Without linear algebra: pick $u \ne e$ and $v \notin \lbrace e, u \rbrace$; the hard part is to extend the exchange of $u$ and $v$ from $\langle u, v \rangle$ to $G$, which is what a basis does.

**Techniques.** [[tech.do-linear-algebra-over-fp]].

**Where else.** [[grp.pgroups.elementary-abelian]]; [[grp.homs.aut-of-v4]] (Proof B); for infinite groups of exponent $2$ the same argument needs a basis, found by [[tech.take-a-maximal-object-by-zorn]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.automorphisms.10 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 10.** (a) Find two non-isomorphic groups $G$ and $H$ with $\operatorname{Inn}(G) \cong \operatorname{Inn}(H)$ non-trivial. (b) Find a group $G$ with $\operatorname{Inn}(G)$ of order $2$, or show that none exists.

<details>
<summary>Solution</summary>

**Answer.** (a) $D_4$ and $Q_8$. (b) None exists.

(a) Both have order $8$ and centre of order $2$ ($\lbrace e, r^2 \rbrace$ and $\lbrace \pm 1 \rbrace$), so both inner automorphism groups have order $4$ ([[grp.homs.inner-automorphisms]]). In both groups every square is central: in $D_4$ the squares are $e$ and $r^2$, in $Q_8$ they are $\pm 1$. So $c_g^2 = c_{g^2} = \mathrm{id}$ for every $g$, and every non-identity element of $\operatorname{Inn}$ has order $2$. A group of order $4$ with no element of order $4$ is not cyclic, so it is a copy of $V_4$ ([[grp.zoo.v4]]). $D_4 \not\cong Q_8$, because $D_4$ has five elements of order $2$ and $Q_8$ has one ([[grp.homs.isomorphism-invariants]]).

Other answers to (a) are correct too, for example $S_3$ and $S_3 \times C_2$. Accept any pair of groups $G$, $H$ shown to be non-isomorphic (by an invariant such as the order or the number of elements of order $2$) with $G/Z(G) \cong H/Z(H)$ non-trivial; by [[grp.homs.inner-automorphisms]] that is the same as $\operatorname{Inn}(G) \cong \operatorname{Inn}(H)$.

(b) A group of order $2$ is cyclic ([[grp.cosets.prime-order-cyclic]]), and [[grp.homs.inn-not-cyclic]] says that $\operatorname{Inn}(G)$ is never non-trivial cyclic.

**Techniques.** [[tech.rule-out-cyclic-central-quotient]] in (b); [[tech.distinguish-by-an-invariant]] in (a).

**Where else.** [[grp.homs.false-same-aut-same-group]]; [[grp.cosets.central-quotient-not-prime]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.automorphisms.11 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 11.** Find the order of $\operatorname{Aut}(Q_8)$, with proof, and identify $\operatorname{Out}(Q_8)$.

<details>
<summary>Solution</summary>

**Answer.** $|\operatorname{Aut}(Q_8)| = 24$, and $\operatorname{Out}(Q_8) \cong S_3$.

*At most $24$.* $Q_8$ is generated by $i$ and $j$. An automorphism $f$ sends $i$ to one of the $6$ elements of order $4$, $\pm i, \pm j, \pm k$. It sends $j$ to an element of order $4$ other than $f(i)$ and $f(i)^{-1} = -f(i)$, since $f(j) \ne f(i)^{\pm 1} = f(i^{\pm 1})$ by injectivity: $4$ choices. By [[grp.homs.determined-on-generators]], at most $6 \times 4 = 24$.

*All $24$ occur.* Let $x, y$ be elements of order $4$ with $y \ne \pm x$, and put $z = xy$. Inspecting the rules of Exercise 1, two elements of order $4$ that are not $\pm$ each other anticommute and their product is $\pm$ the third; so $yx = -xy$, $x^2 = y^2 = -1$, and $z$ is $\pm$ the third letter, with $z^2 = xyxy = -x^2y^2 = -1$. Then $yz = yxy = -xy^2 = x$ and $zx = xyx = -x^2 y = y$, and $zy = -yz = -x$, $xz = -zx = -y$. So $x, y, z$ satisfy exactly the rules satisfied by $i, j, k$. Define $f(\pm 1) = \pm 1$, $f(\pm i) = \pm x$, $f(\pm j) = \pm y$, $f(\pm k) = \pm z$. It is a bijection, as $x, y, z$ are $\pm$ the three letters in some order, and it respects products because the rules that compute products in $Q_8$ are carried to rules that hold for the images. So $f$ is an automorphism with $f(i) = x$, $f(j) = y$, and there are $24$.

*$\operatorname{Out}(Q_8)$.* $|\operatorname{Inn}(Q_8)| = 4$ (Exercise 1), so $\operatorname{Out}(Q_8)$ has order $6$. Each automorphism permutes the three cyclic subgroups of order $4$, $\langle i \rangle, \langle j \rangle, \langle k \rangle$, since it keeps orders. This gives a homomorphism from $\operatorname{Aut}(Q_8)$ into the symmetric group on these three subgroups. Its kernel is the set of $f$ with $f(i) = \pm i$, $f(j) = \pm j$, which by the count above has $2 \times 2 = 4$ elements, and contains $\operatorname{Inn}(Q_8)$ (Exercise 1); so the kernel is $\operatorname{Inn}(Q_8)$. The first isomorphism theorem embeds $\operatorname{Out}(Q_8)$ in a copy of $S_3$, and as both have order $6$, $\operatorname{Out}(Q_8) \cong S_3$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]], [[tech.count-by-successive-choices]], [[tech.identify-by-a-faithful-action-and-order]], [[tech.identify-a-quotient-by-a-surjection]] (the kernel of the action is $\operatorname{Inn}(Q_8)$), [[tech.compare-sizes-to-force-equality]] (an embedding between groups of order $6$).

**Where else.** [[grp.pgroups.aut-of-small-p-groups]], where $\operatorname{Aut}(Q_8) \cong S_4$; [[grp.homs.aut-of-s3]] (Proof A); [[grp.zoo.q8]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.automorphisms.12 form=explore marking=judged level=3 check=attacked -->
**Exercise 12.** For $n = 3, 4, \dots, 8$ find $|\operatorname{Aut}(D_n)|$ and $|\operatorname{Out}(D_n)|$. Find formulas, prove them, and say what happens for $n = 2$.

<details>
<summary>Solution</summary>

*Table.* Computed by the script, and agreeing with the formulas proved below:

| $n$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ |
|---|---|---|---|---|---|---|
| order of Aut | $6$ | $8$ | $20$ | $12$ | $42$ | $32$ |
| order of Out | $1$ | $2$ | $2$ | $2$ | $3$ | $4$ |

The first row is $n \varphi(n)$, where $\varphi$ is Euler's function. The second is $\varphi(n)/2$ for odd $n$ and $\varphi(n)$ for even $n$.

*Claim: for $n \ge 3$ the automorphisms of $D_n$ are exactly the maps $f_{k,j}(r^a s^\varepsilon) = r^{ka + j\varepsilon} s^\varepsilon$ with $1 \le k < n$, $\gcd(k, n) = 1$ and $0 \le j < n$, and these $n\varphi(n)$ maps are all different; so $|\operatorname{Aut}(D_n)| = n\varphi(n)$.*

*All different.* $f_{k,j}(r) = r^k$ and $f_{k,j}(s) = r^j s$. With $k$ and $j$ in the stated ranges, two pairs with different $k$ give maps that differ at $r$, and two pairs with the same $k$ and different $j$ give maps that differ at $s$. There are $\varphi(n)$ choices of $k$ and $n$ of $j$.

*Every automorphism is one of these.* A reflection $r^a s$ has order $2$. So for $n \ge 3$ every element of order $n$ is a rotation, and $f(r)$, of order $n$, is $r^k$ with $1 \le k < n$ and $\gcd(k, n) = 1$. Then $f$ carries $\langle r \rangle$ onto itself and so carries the reflections onto the reflections: $f(s) = r^j s$. As $f$ is fixed by $f(r)$ and $f(s)$, it is $f_{k,j}$.

*Each of these is an automorphism.* In $D_n$, $r^a s^\varepsilon \cdot r^b s^\delta = r^{a + (-1)^\varepsilon b} s^{[\varepsilon + \delta]}$, with $[\varepsilon + \delta]$ the sum modulo $2$. The exponent of $r$ in $f_{k,j}$ of this product is $ka + (-1)^\varepsilon kb + j[\varepsilon + \delta]$, and in $f_{k,j}(r^a s^\varepsilon) f_{k,j}(r^b s^\delta)$ it is $ka + j\varepsilon + (-1)^\varepsilon (kb + j\delta)$. The difference is $j([\varepsilon + \delta] - \varepsilon - (-1)^\varepsilon \delta)$, which is $0$ when $\varepsilon = 0$ or $\delta = 0$, and $j(0 - 1 + 1) = 0$ when $\varepsilon = \delta = 1$. So $f_{k,j}$ is a homomorphism. Its kernel is trivial: $f_{k,j}(r^a s^\varepsilon) = e$ forces $\varepsilon = 0$ and then $ka \equiv 0$, so $a \equiv 0$ modulo $n$, as $k$ is invertible modulo $n$. An injective endomorphism of a finite group is bijective.

*Centre and $\operatorname{Out}$.* A reflection does not commute with $r$, as $r \cdot r^a s = r^{a+1} s \ne r^{a-1} s = r^a s \cdot r$ when $n \ge 3$. A rotation $r^a$ commutes with $s$ exactly when $r^{-a} = r^a$, that is $n \mid 2a$. So $Z(D_n)$ is trivial for odd $n$ and $\lbrace e, r^{n/2} \rbrace$ for even $n$, and by [[grp.homs.inner-automorphisms]], $|\operatorname{Inn}(D_n)| = 2n$ or $n$. Dividing, $|\operatorname{Out}(D_n)| = \varphi(n)/2$ for odd $n$ and $\varphi(n)$ for even $n$.

*$n = 2$.* $D_2$ has order $4$ and all its non-identity elements have order $2$, so $D_2 \cong V_4$ and $|\operatorname{Aut}(D_2)| = 6$, not $2\varphi(2) = 2$. The proof breaks at its first step: for $n = 2$ the rotation $r$ has order $2$, like the reflections, so $f(r)$ need not be a rotation.

Other things a reader might find: the subgroup of the $f_{1,j}$ is a copy of $C_n$, normal, and $\operatorname{Aut}(D_n)$ is a copy of the group of maps $x \mapsto kx + j$ of $\mathbb{Z}/n$, because $f_{k,j} f_{k',j'} = f_{kk',\, kj' + j}$, the rule for composing $x \mapsto k'x + j'$ and then $x \mapsto kx + j$.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.pin-down-a-map-by-generator-images]], [[tech.compare-sizes-to-force-equality]] (an injective endomorphism of a finite group is bijective).

**Where else.** [[grp.homs.eg-aut-of-d4]]; [[grp.products.holomorph-of-cyclic]], the group of maps $x \mapsto kx + j$; [[grp.homs.aut-of-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.automorphisms.13 form=prove marking=judged level=4 check=attacked -->
**Exercise 13.** Let $G$ be a finite group and $f$ an automorphism of $G$ with $f(x) = x^{-1}$ for more than three quarters of the elements $x$ of $G$. Prove that $G$ is abelian. Show that "three quarters" cannot be lowered.

<details>
<summary>Solution</summary>

Let $S = \lbrace x \in G : f(x) = x^{-1} \rbrace$, so $|S| > \tfrac{3}{4}|G|$.

*Elements of $S$ commute with many elements.* Fix $x \in S$. Let $y \in S$ be such that $xy \in S$ as well. Then $f(xy) = (xy)^{-1} = y^{-1} x^{-1}$, and also $f(xy) = f(x) f(y) = x^{-1} y^{-1}$. So $x^{-1}y^{-1} = y^{-1}x^{-1}$; taking inverses, $yx = xy$. The set of such $y$ is $S \cap x^{-1}S$, where $x^{-1}S = \lbrace x^{-1}s : s \in S \rbrace$ has $|S|$ elements. Two subsets of $G$ with $|S|$ elements each meet in at least $2|S| - |G| > \tfrac{1}{2}|G|$ elements. So the centraliser $C_G(x)$ has more than $\tfrac12 |G|$ elements; being a subgroup, its order divides $|G|$ ([[grp.cosets.lagrange]]), so $C_G(x) = G$.

*Conclusion.* So every element of $S$ is central: $S \subseteq Z(G)$. Then $|Z(G)| > \tfrac34|G| > \tfrac12|G|$, and by the same divisibility $Z(G) = G$. So $G$ is abelian.

*Sharpness.* In $D_4$ take $f = \mathrm{id}$. The elements with $x = x^{-1}$ are $e$, $r^2$ and the four reflections: exactly $6 = \tfrac34 \cdot 8$ of them. $D_4$ is not abelian.

**Techniques.** [[tech.evaluate-a-product-two-ways]] ($f(xy)$, once as an inverse and once as a product of images).

**Where else.** [[grp.cosets.commuting-probability]], the same counting with "more than half" forcing a subgroup to be everything; [[grp.homs.inversion-automorphism]], the case where $f$ inverts every element.

</details>

<!-- unit: kind=exercise id=x.grp.homs.automorphisms.14 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 14.** Find the number of automorphisms of each of $C_4$, $C_2 \times C_2$, $C_6$ and $C_2 \times C_3$. Then, for each of the two direct products $G \times H = C_2 \times C_2$ and $G \times H = C_2 \times C_3$, decide whether $|\operatorname{Aut}(G \times H)| = |\operatorname{Aut}(G)| \cdot |\operatorname{Aut}(H)|$.

<details>
<summary>Solution</summary>

**Answer.** $2$, $6$, $2$, $2$. The equation holds for $C_2 \times C_3$ ($2 = 1 \times 2$) and fails for $C_2 \times C_2$ ($6 \ne 1 \times 1$).

*$C_4 = \langle g \rangle$.* An automorphism sends $g$ to an element of order $4$, which is $g$ or $g^3$, and is fixed by that image. Both work: $g^3 = g^{-1}$, and inversion is an automorphism of an abelian group. So $2$.

*$C_2 \times C_2$.* This is $V_4$; $6$ by [[grp.homs.aut-of-v4]].

*$C_6 = \langle g \rangle$.* The elements of order $6$ are $g$ and $g^5 = g^{-1}$; as for $C_4$, there are $2$.

*$C_2 \times C_3$.* The element $(1, 1)$ (written additively) has order $\mathrm{lcm}(2, 3) = 6$, so the group is cyclic of order $6$, isomorphic to $C_6$, and by Exercise 3 its automorphism group is isomorphic to that of $C_6$: $2$.

For the factors: $\operatorname{Aut}(C_2)$ is trivial, since an automorphism fixes $e$ and, being a bijection, then also fixes the other element. $\operatorname{Aut}(C_3)$ has $2$ elements: an automorphism of $C_3 = \langle h \rangle$ is fixed by the image of $h$, which has order $3$ and so is $h$ or $h^2 = h^{-1}$; and both the identity and inversion are automorphisms, $C_3$ being abelian. (These are the cyclic rows of [[grp.homs.eg-out-small-groups]].)

**Techniques.** [[tech.pin-down-a-map-by-generator-images]]; [[tech.transport-structure-along-an-isomorphism]] (for $C_2 \times C_3$, through Exercise 3).

**Where else.** [[grp.products.aut-of-product-factorwise]], which proves the coprime case in general; [[grp.homs.false-aut-of-product]]; [[grp.homs.aut-of-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.automorphisms.15 form=true-false marking=rule level=3 check=attacked -->
**Exercise 15.** True or false? Give a proof or a witness for each.

(a) For a finite group $G$, the map $x \mapsto x^2$ is an automorphism exactly when $G$ is abelian of odd order.
(b) If $x \mapsto x^3$ is an endomorphism of $G$, then $G$ is abelian.
(c) In a non-trivial abelian group, inversion is never an inner automorphism.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False.

(a) If $x \mapsto x^2$ is an automorphism, it is an endomorphism, so $G$ is abelian ([[grp.homs.inversion-automorphism]], part 2). It is injective, so $x^2 = e$ only for $x = e$, so $G$ has no element of order $2$, and $|G|$ is odd ([[grp.foundations.even-order-involution]]). Conversely, if $G$ is abelian the map is an endomorphism; if $|G|$ is odd, no element has order $2$, since the order of an element divides $|G|$ ([[grp.cosets.order-of-element-divides]]); so the kernel is trivial and the map is injective, hence bijective because $G$ is finite.

(b) Let $H$ be the set of triples $(a, b, c)$ of integers modulo $3$ with product $(a, b, c)(a', b', c') = (a + a', b + b', c + c' + ab')$. This is the group of upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_3$, written in coordinates. It is not abelian: $(1,0,0)(0,1,0) = (1,1,1)$ but $(0,1,0)(1,0,0) = (1,1,0)$. Squaring gives $(a,b,c)^2 = (2a, 2b, 2c + ab)$ and then $(a,b,c)^3 = (3a, 3b, 3c + ab + 2ab) = (0,0,0)$. So $x \mapsto x^3$ is the map sending everything to $e$, which is an endomorphism.

(c) In $V_4$ (or $C_2$) every element is its own inverse, so inversion is the identity map, which is $c_e$. What is true: in an abelian group inversion is inner exactly when every element satisfies $x^2 = e$, since the only inner automorphism is the identity.

**Techniques.** [[tech.compare-sizes-to-force-equality]] in (a); [[tech.search-the-small-groups-first]] in (b) and (c).

**Where else.** [[grp.foundations.cube-law]], which says what does follow from $(ab)^3 = a^3 b^3$; [[grp.zoo.heisenberg-p]], the group of (b); [[grp.homs.fixed-point-free-automorphism]], where inversion is forced on a group of odd order.

</details>

## Techniques in this lesson

**[[tech.act-on-normal-subgroup-by-automorphisms]]: conjugation gives a homomorphism into the automorphism group, with the centraliser as kernel.** Here with the normal subgroup equal to $G$ itself: $g \mapsto c_g$ maps $G$ to $\operatorname{Aut}(G)$ with kernel $Z(G)$, in [[grp.homs.conjugation-automorphism]] and [[grp.homs.inner-automorphisms]]. The exercises only apply these theorems (Exercises 1 and 10 use that $g \mapsto c_g$ is a homomorphism with kernel $Z(G)$) and do not make the move again. Where else: [[grp.homs.n-over-c]], the same with a subgroup $H$ and its normaliser; [[grp.sylow.order-pq]].

**[[tech.show-normal-as-a-kernel]].** $Z(G)$ is normal because it is the kernel of $g \mapsto c_g$ (the remark after the proof of [[grp.homs.conjugation-automorphism]]). Normality of $\operatorname{Inn}(G)$ in $\operatorname{Aut}(G)$ is not shown this way; it comes from the identity $f c_a f^{-1} = c_{f(a)}$. Where else: [[grp.homs.kernel-normal]], [[grp.permutations.alternating-group]], [[grp.cosets.core]].

**[[tech.identify-a-quotient-by-a-surjection]].** Proof A that $G / Z(G) \cong \operatorname{Inn}(G)$; $\operatorname{Out}(G) \cong \operatorname{Out}(H)$ in Exercise 3; the identification of $\operatorname{Out}(Q_8)$ in Exercise 11. Where else: [[grp.homs.first-isomorphism]], [[grp.homs.second-isomorphism]], [[grp.homs.third-isomorphism]].

**[[tech.pin-down-a-map-by-generator-images]].** The opening pair; Proof A for $S_3$ (injectivity of $\rho$) and Proof B for $S_3$; Proof B for $V_4$ (injectivity of the restriction map); the upper bound in the example of $D_4$; the cyclic rows of [[grp.homs.eg-out-small-groups]]; the reason why $\operatorname{Aut}(C_n)$ is abelian in [[grp.homs.false-aut-of-abelian-is-abelian]]; Exercises 4, 11, 12 and 14. Where else: [[grp.homs.aut-of-cyclic]], [[grp.products.semidirect-isomorphism-criterion]].

**[[tech.rule-out-cyclic-central-quotient]].** [[grp.homs.inn-not-cyclic]] (Proof A), and through it Exercises 2(c), 8 and 10(b). Where else: [[grp.cosets.quotient-by-centre-cyclic]], [[grp.pgroups.order-p-squared]], [[grp.classification.order-8]].

**[[tech.identify-by-a-faithful-action-and-order]].** Proof A for $S_3$ (on the transpositions), Proof B for $V_4$ (on the non-zero vectors), and $\operatorname{Out}(Q_8)$ on the three subgroups of order $4$ in Exercise 11. Where else: [[grp.zoo.s4]], [[grp.sylow.simple-of-order-60]].

**[[tech.compare-sizes-to-force-equality]].** $\operatorname{Inn}(S_3) = \operatorname{Aut}(S_3)$ from an inclusion and equal orders (both proofs); Proof B for $V_4$ (an injection between two sets of $6$ elements); the step "exactly eight" in the example of $D_4$; the cyclic rows of [[grp.homs.eg-out-small-groups]] (a surjective power map); Proof A of [[grp.homs.fixed-point-free-automorphism]] (injective on a finite set); Exercises 4, 11 ($\operatorname{Out}(Q_8)$ embedded in a group of order $6$), 12 (an injective endomorphism of a finite group) and 15(a). Where else: [[grp.products.internal-direct-product]], [[grp.products.crt]].

**[[tech.do-linear-algebra-over-fp]].** Proof B for $V_4$; Exercise 9. Where else: [[grp.products.aut-of-elementary-abelian]], [[grp.pgroups.elementary-abelian]].

**[[tech.transport-structure-along-an-isomorphism]].** Exercise 3, Exercise 14 (the automorphism group of $C_2 \times C_3$ read off from that of $C_6$), and the proposition [[grp.homs.automorphisms-permute-classes]], which carries orders, centres and classes along an automorphism. Where else: [[grp.actions.stabilisers-conjugate]], [[grp.homs.characteristic-subgroup]].

**[[tech.test-against-infinite-groups]].** [[grp.homs.false-fixed-point-free-infinite]] on $\mathbb{Z}$; Exercise 7 on $\mathbb{Q}$, where the argument for $\mathbb{Z}$ breaks. Where else: [[grp.zoo.z]], [[grp.zoo.q-and-q-mod-z]].

**[[tech.fibres-are-cosets]].** Proof B of [[grp.homs.fixed-point-free-automorphism]]: the fibres of $a \mapsto a^{-1} f(a)$ are the right cosets of the fixed subgroup; Proof B of part 3 of [[grp.homs.inner-automorphisms]]: the fibres of $g \mapsto c_g$ are the cosets of $Z(G)$. Where else: [[grp.homs.fibres-of-homomorphism]], [[grp.actions.transporter-is-coset]].

**[[tech.conjugate-by-relabelling]].** The table of the opening pair, Proof A for $S_3$ and Exercise 2(d): $\sigma (a\,b) \sigma^{-1} = (\sigma(a)\,\sigma(b))$. Where else: [[grp.permutations.conjugacy-is-cycle-type]].

**[[tech.count-by-successive-choices]].** $|\mathrm{GL}_2(\mathbb{F}_2)| = 3 \times 2$ in Proof B for $V_4$; the upper bounds $3 \times 2$ in Proof B for $S_3$ and $2 \times 4$ in the example of $D_4$; $4 \times 2$ in Exercise 4 and $6 \times 4$ in Exercise 11. Where else: [[grp.products.aut-of-elementary-abelian]].

**[[tech.distinguish-by-an-invariant]].** The conjugacy class, kept by inner automorphisms, shows that $\tau$ on $D_4$ and $\rho$ on $Q_8$ (Exercise 6) are outer; the number of elements of order $2$ separates $D_4$ from $Q_8$ in Exercise 10. Where else: [[grp.homs.isomorphism-invariants]].

**[[tech.tabulate-and-guess]].** Exercise 12. Where else: [[grp.homs.aut-of-cyclic]].

**[[tech.evaluate-a-product-two-ways]].** Exercise 13, $f(xy)$ computed as $(xy)^{-1}$ and as $f(x)f(y)$; the same move proves [[grp.homs.inversion-automorphism]]. Where else: [[grp.foundations.exponent-two-abelian]].

**[[tech.drop-a-hypothesis]].** The two false statements on automorphisms fixing only $e$, which drop finiteness and $ff = \mathrm{id}$ in turn. Where else: every lesson's false statements.

**[[tech.search-the-small-groups-first]].** The witnesses $C_3$, $V_4$, $D_4$, $D_5$ to the false statements, and Exercise 15. Where else: [[grp.zoo.counterexamples]].

Exercises 1, 5 and parts of 2 use none of these; each solution says what it uses instead.

## Connections

- **What the results use.** The automorphism group is a subgroup of $\operatorname{Sym}(G)$, so it rests only on [[grp.homs.composite-of-homomorphisms]] and [[grp.homs.inverse-of-isomorphism]]. The isomorphism $G/Z(G) \cong \operatorname{Inn}(G)$ is the first isomorphism theorem ([[grp.homs.first-isomorphism]]) applied to $g \mapsto c_g$, whose kernel is the centre ([[grp.cosets.centre]]). That $\operatorname{Inn}(G)$ is never non-trivial cyclic is [[grp.cosets.quotient-by-centre-cyclic]] carried across that isomorphism.
- **The same computation elsewhere.** That $c_g$ preserves products is also [[grp.cosets.conjugation-preserves-structure]]; this lesson adds the homomorphism $g \mapsto c_g$ and its kernel.
- **What uses these results.** Lesson [[grp.homs.characteristic-subgroup]] needs that every $c_g$ is an automorphism: a subgroup carried to itself by every automorphism is in particular normal. The N/C theorem [[grp.homs.n-over-c]] generalises $G/Z(G) \cong \operatorname{Inn}(G)$ from $G$ acting on itself to a normaliser acting on a subgroup. [[grp.homs.aut-of-cyclic]] computes $\operatorname{Aut}(C_n)$, which this lesson only quotes. The holomorph ([[grp.products.holomorph]]) is a larger group in which every automorphism of $G$ becomes a conjugation ([[grp.products.automorphisms-become-inner]]), which is one way to understand why outer automorphisms exist at all.
- **What specialises or generalises them.** $\operatorname{Aut}(V_4) \cong \mathrm{GL}_2(\mathbb{F}_2)$ is the smallest case of $\operatorname{Aut}(C_p^n) \cong \mathrm{GL}_n(\mathbb{F}_p)$ ([[grp.products.aut-of-elementary-abelian]]). $\operatorname{Aut}(S_3) = \operatorname{Inn}(S_3)$ is the case $n = 3$ of [[grp.permutations.aut-of-sn]]; for $n = 6$ the analogue fails ([[grp.permutations.outer-automorphism-of-s6]]). The automorphism groups of $D_4$ and $Q_8$ are part of [[grp.pgroups.aut-of-small-p-groups]].
- **What they are easily confused with.** Not every automorphism is inner, even with trivial centre; the automorphism group of an abelian group need not be abelian; $\operatorname{Aut}$ of a direct product is not the product of the $\operatorname{Aut}$s unless the orders are coprime ([[grp.products.aut-of-product-factorwise]]); groups with isomorphic automorphism groups need not be isomorphic. Each is a false statement above with a witness.
- No connection was looked for outside group theory.

## Check record

**Written** on 4 December 2026.

**Attack, round 1 (5 December 2026).** An independent agent, given only this file, read and examined the whole lesson. It re-derived every proof and every exercise solution by hand (the table of conjugations of the opening pair, right to left; the classes of $D_4$; the four cases for $\tau$ and $\tau^2 = c_r$; the conjugations in $Q_8$; the exponent check for $f_{k,j}$; the counting in Exercise 13; the cubes in the Heisenberg group of Exercise 15(b)), and in throwaway scripts brute-forced $\operatorname{Aut}$ and $\operatorname{Inn}$ for $C_2$ to $C_6$, $V_4$, $C_2 \times C_3$, $S_3$, $D_4$, $Q_8$, $D_5$, $\mathbb{Z}/4 \times \mathbb{Z}/2$ and $D_n$ for $n = 2, \dots, 8$. Every number in the lesson matched. It raised sixteen objections: one false sentence, gaps in the bookkeeping of assumptions and techniques, a few unsupported steps, and wording. All sixteen were checked independently and found correct, and all sixteen were fixed: by changes to the text, and for objection 11 by changes to the marks. None is open, and no unit is disputed. Every unit was examined in this round, and every change below answers an objection on the unit changed, so every unit is marked `attacked`.

1. **`grp.homs.eg-out-small-groups`, error.** "$S_3$ is the only group in the table all of whose automorphisms are inner" is false: $C_2$ is in the table and its only automorphism, the identity, is $c_e$. *Fixed:* "Apart from $C_2$, whose only automorphism is the identity map $c_e$, $S_3$ is the only group in the table all of whose automorphisms are inner." The script now asserts that $C_2$ and $S_3$ are the only rows with $\operatorname{Out}$ trivial.
2. **Techniques section, `x.grp.homs.automorphisms.01`, `x.grp.homs.automorphisms.10`, gap.** The entry for [[tech.act-on-normal-subgroup-by-automorphisms]] said the technique was "used again in Exercises 1 and 10", while those exercises do not list it and the section ends by saying Exercise 1 uses no technique. *Fixed:* the exercises only apply the theorem that $g \mapsto c_g$ is a homomorphism with kernel $Z(G)$; they do not themselves let a group act on a normal subgroup. The entry now says so, and the exercises' lines and the closing sentence are unchanged.
3. **Front matter `assumes`, gap.** Eight results used as warrants were missing. *Fixed:* [[grp.homs.homomorphism]], [[grp.foundations.inverse-of-product]] (now also cited in the proof of $c_g c_h = c_{gh}$), [[grp.foundations.subgroup]], [[grp.cosets.prime-order-cyclic]], [[grp.foundations.subgroups-of-cyclic]], [[grp.cosets.order-of-element-divides]] and [[grp.cosets.centraliser]] (for Exercise 13) were added with reasons. [[grp.homs.aut-of-cyclic]] is the next lesson of the route, so it is not assumed; instead the table of small groups now derives its cyclic rows directly (an automorphism of $C_n = \langle g \rangle$ is fixed by $f(g)$, an element of order $n$, and each power map $x \mapsto x^k$ with $g^k$ of order $n$ is a surjective endomorphism), and the false statement on abelian automorphism groups gives its own reason why $\operatorname{Aut}(C_n)$ is abelian (every automorphism is a power map, and power maps commute). Both keep [[grp.homs.aut-of-cyclic]] only as a pointer forward. The script asserts the cyclic rows in the new form.
4. **Front matter, reasons of `assumes`, nit.** Several reasons understated where the result is used. *Fixed:* [[grp.cosets.lagrange]] now names Proof A on inner automorphisms, whose text and *Uses* line now cite it; [[grp.homs.determined-on-generators]] names the opening pair, Proof B for $V_4$, the cyclic rows and the false statement on abelian automorphism groups; [[grp.homs.hom-preserves-structure]] names Proof B that $\operatorname{Inn}(G)$ is never non-trivial cyclic; [[grp.homs.isomorphism-invariants]] names Proof A of that theorem, the opening pair, the cyclic rows and Exercises 4, 5, 12 and 14; [[grp.zoo.d4]] names the three false statements and Exercises 2(c) and 8. The attacker's doubt about Exercise 6 was right: its solution argues through Exercise 1 and conjugacy classes and does not use the invariants of an isomorphism, so Exercise 6 was removed from that reason.
5. **`grp.homs.inn-not-cyclic.proof-inside-inn`, gap.** Proof B proved only the first sentence of the theorem. *Fixed:* it now ends with the one-line proof of the second sentence from part 3 of [[grp.homs.conjugation-automorphism]], saying that it is the same as in Proof A; the comparison of the two proofs says that they differ only in the first sentence.
6. **`x.grp.homs.automorphisms.03`, gap.** "In consequence $\operatorname{Out}(G) \cong \operatorname{Out}(H)$" had no argument. *Fixed:* the solution now shows that the composite of $\Psi$ with the projection onto $\operatorname{Out}(H)$ is surjective with kernel $\operatorname{Inn}(G)$, and applies [[grp.homs.first-isomorphism]]; the Techniques line and the Techniques section now credit [[tech.identify-a-quotient-by-a-surjection]] to this step.
7. **`x.grp.homs.automorphisms.12`, unclear.** The range of $k$ was not given, so "all different" was false as written ($k$ and $k + n$ give one map), and it was not argued. *Fixed:* the claim now has $1 \le k < n$, and a paragraph shows that different pairs $(k, j)$ give maps that differ at $r$ or at $s$. The script asserts that the $n\varphi(n)$ maps are different and are all the automorphisms, for $n = 3, \dots, 8$.
8. **`grp.homs.false-aut-not-cyclic`, unclear.** "Neither $\operatorname{Aut}(G)$ nor $\operatorname{Out}(G)$ is of that form" is false in particular cases ($\operatorname{Aut}(S_3) \cong S_3 / Z(S_3)$). *Fixed:* "is in general a quotient of $G$ by a central subgroup", followed by the case $S_3$, where it is, and the witness $C_3$, where $\operatorname{Aut}(C_3)$ has $2$ elements and is not a quotient of $C_3$ at all.
9. **`x.grp.homs.automorphisms.07`, unclear.** The solution said that "$f(1)$ generates $\mathbb{Q}$" has no meaning; it has one, and is false. *Fixed:* the solution now says that surjectivity makes $f(1)$ a generator of $f(\langle 1 \rangle)$, which is all of $\mathbb{Q}$ only if $1$ generates $\mathbb{Q}$; no element does, as $\mathbb{Q}$ is not cyclic; and $x \mapsto 2x$ is an automorphism with $c = 2$.
10. **`x.grp.homs.automorphisms.14`, unclear.** For a rule-marked question, "In which cases" left open which groups count as products. *Fixed:* the exercise now asks, for each of the two direct products $C_2 \times C_2$ and $C_2 \times C_3$, whether the equation holds. The answer is unchanged.
11. **Marks of `x.grp.homs.automorphisms.02`, `.12`, `.13`, `.15`, unclear.** These carried `script` although parts of their answers are general theorems that a script checks only on instances; the record itself said so for Exercise 13. *Fixed:* following the rule below, the mark `script` was removed from Exercises 2, 12, 13 and 15, and, for the same reason, from Exercises 5 (the answer to a find-flaw is the wrong step) and 10 (part (b) is a proof). The script's output lines for these exercises say which parts are asserted.
12. **`x.grp.homs.automorphisms.02` (d), nit.** The citation of [[grp.homs.aut-of-s3]] for "they correspond to the permutations of the transpositions that fix $(1\,2)$" did not match the statement of that theorem. *Fixed:* the solution now argues from the statement: every automorphism is $c_\sigma$ for exactly one $\sigma$, and by relabelling $c_\sigma$ fixes $(1\,2)$ exactly when $\sigma$ maps $\lbrace 1, 2 \rbrace$ onto itself, that is $\sigma \in \lbrace e, (1\,2) \rbrace$. The script asserts this.
13. **`grp.homs.false-fixed-point-free-infinite`, nit.** It appealed to Proof B "in any case", while Proof B was stated for finite groups. *Fixed:* Proof B now describes the fibres for any group, finite or not, and brings in finiteness only for the count $[G : F]$; the false statement says that this first part uses no finiteness and gives injectivity only.
14. **`grp.homs.fixed-point-free-automorphism.proof-fibres-of-phi`, nit.** The step $ba^{-1} \in F \iff b \in Fa$ is about right cosets but cited the left-coset criterion. *Fixed:* the step is now proved in one line in the text, and the citation and the *Uses* entry were removed.
15. **`grp.homs.pair-s3-and-v4`, nit.** Case B checked products of two non-identity elements only. *Fixed:* it now adds that a product with $e$ as a factor is the other factor, and $\pi(e) = e$.
16. **Techniques section and the exercises' Techniques lines, nit.** The section credited [[tech.identify-a-quotient-by-a-surjection]] to Exercise 11, whose line did not list it, and credited [[tech.count-by-successive-choices]] to too few places. *Fixed:* Exercise 11's line now lists the first, and Exercise 4's line lists the second; the section's entry for the second now also names Proof B for $S_3$ ($3 \times 2$), the example of $D_4$ ($2 \times 4$) and Exercise 4 ($4 \times 2$).

**Found while answering.** The script's blocks for Exercises 5 and 6 checked the wrong objects: the block for Exercise 5 checked a count in $D_4$, not $D_5$, and the block for Exercise 6 checked $\tau^2$ in $D_4$, not the automorphism $\rho$ of $Q_8$. Both were rewritten: the first asserts the concrete parts of Exercise 5 in $D_5$ (trivial centre, the reflections as the elements of order $2$, the classes $\lbrace r, r^4 \rbrace$ and $\lbrace r^2, r^3 \rbrace$, the witness $r^a s^\varepsilon \mapsto r^{2a} s^\varepsilon$, the count $20$), the second asserts that $\rho$ is an automorphism of order $3$ that is not inner; $\tau^2 = c_r$ is now asserted under the example of $D_4$. The block for [[grp.homs.aut-of-v4]] was also made to assert the theorem's claims directly, the block for Exercise 4 now asserts that exactly $(0, 0)$ and $(2, 0)$ are fixed by all automorphisms and that $\alpha$, $\beta$ and $x \mapsto 3x$ move the rest, and the block for Exercise 11 asserts that the action on the three subgroups of order $4$ gives all six permutations.

**Attack, round 2 (5 December 2026).** An independent agent, given only this file, examined the units changed in round 1 and those that had an error or gap objection: the opening pair, the proof that conjugations are automorphisms, Proof A of the theorem on inner automorphisms, Proof B that $\operatorname{Inn}(G)$ is never non-trivial cyclic, Proof B (fibres of $\varphi$) of the theorem on automorphisms fixing only $e$, the table of small groups, the false statements on abelian automorphism groups, on infinite groups and on cyclic $\operatorname{Aut}$ or $\operatorname{Out}$, Exercises 1, 2, 3, 4, 7, 10, 11, 12 and 14, the Techniques section and the front matter. It redid the opening table, the conjugations in $Q_8$, the order of the lines in Exercise 7, the exponent identity for $f_{k,j}$ and the fibre equivalence by hand, and in a throwaway script brute-forced $\operatorname{Aut}$ and $\operatorname{Inn}$ for $D_n$ ($n = 2, \dots, 8$), $\mathbb{Z}/4 \times \mathbb{Z}/2$, $Q_8$, $\tau$ on $D_4$ and the Heisenberg group modulo $3$. Every number matched, and it found no mathematical error. It raised eleven objections, on bookkeeping, wording and marks: two unclear and nine nits. All eleven were checked and found correct, and all eleven were fixed by changes to the text (and, where a new concrete claim appeared, to the script). None is open, and no unit is disputed. Every changed unit had been examined in round 1 or 2 and was changed in direct answer to an objection on it, so it keeps the mark `attacked`.

1. **`grp.homs.eg-out-small-groups`, nit.** The title "the smallest groups" overstated the table, which is a selection. *Fixed:* retitled "automorphism groups of some small groups", with a sentence saying that the table is a selection and naming $C_7$, $C_8$, $C_2^3$ and $\mathbb{Z}/4 \times \mathbb{Z}/2$ (Exercise 4) among the groups it leaves out. No row was added.
2. **`grp.homs.false-aut-of-abelian-is-abelian`, unclear.** "Where the argument fails" answered a different confusion and did not say where the argument for $C_n$ breaks; the witness did not say why $f$ and $g$ are automorphisms. *Fixed:* the witness cites [[grp.homs.aut-of-v4]]; "Where the argument fails" now says that the argument needs every automorphism to be a power map, hence a single generator, that on $V_4$ the power maps are only $\mathrm{id}$ and $x \mapsto e$, and that the other five automorphisms are not power maps; the old sentence stays as a second remark. The script now asserts the power maps of $V_4$, the count five, and that $f$ and $g$ are automorphisms.
3. **`x.grp.homs.automorphisms.07`, nit.** The round-1 wording tied "$f(1)$ generates $f(\langle 1 \rangle)$" to surjectivity, though it holds for every homomorphism. *Fixed:* the solution now says that $f(\langle 1 \rangle) = \langle f(1) \rangle$ always, that surjectivity gives $f(\mathbb{Q}) = \mathbb{Q}$, and that by injectivity $\langle f(1) \rangle = \mathbb{Q}$ only if $\langle 1 \rangle = \mathbb{Q}$, which fails as $\mathbb{Q}$ is not cyclic.
4. **`x.grp.homs.automorphisms.02` and the Techniques section, nit.** Exercise 2(d) uses relabelling but its line did not list it, and the entries for [[tech.pin-down-a-map-by-generator-images]] and [[tech.compare-sizes-to-force-equality]] named too few places. *Fixed:* Exercise 2's line lists [[tech.conjugate-by-relabelling]] in (d), and that entry names 2(d). The entry for pinning down by generators now names the opening pair, both proofs for $S_3$, Proof B for $V_4$, the cyclic rows and the false statement on abelian $\operatorname{Aut}$. The entry for comparing sizes now names Proof B for $V_4$, the step "exactly eight" for $D_4$, the cyclic rows, and Exercises 11 and 12, whose Techniques lines now list it too.
5. **Front matter, reason for `grp.homs.first-isomorphism`, nit.** It named only Proof A. *Fixed:* it now names Exercise 3 ($\operatorname{Out}(G) \cong \operatorname{Out}(H)$) and Exercise 11 ($\operatorname{Out}(Q_8)$).
6. **Front matter, reason for `grp.homs.hom-preserves-structure`, nit.** The places that use $f(a^{-1}) = f(a)^{-1}$ or $f(a^k) = f(a)^k$ were mostly not named. *Fixed:* the reason now names, for powers, Exercise 4 ($f(2a) = 2f(a)$), the example of $D_4$ and Exercise 12 ($f(\langle r \rangle) = \langle r \rangle$), and, for inverses, part 2 of Proof A on inner automorphisms, the proof on conjugacy classes, both proofs on automorphisms fixing only $e$ and Exercise 3.
7. **Front matter, reason for `grp.cosets.lagrange`, nit.** Proof A uses the count $|G/H| = |G|/|H|$, not divisibility. *Fixed:* the reason now gives the count for Proof A and divisibility for the example of $D_4$ and Exercises 4 and 13.
8. **Front matter, other reasons, nit.** Three uses were not named. *Fixed:* [[grp.cosets.prime-order-cyclic]] names Exercise 10(b), whose solution now cites it; [[grp.foundations.inverse-of-product]] names Exercise 13; [[grp.zoo.q8]] names Exercise 2(c).
9. **`x.grp.homs.automorphisms.10` and `x.grp.homs.automorphisms.06`, unclear.** Both are rule-marked example hunts with many correct answers, and gave no rule for checking another one. *Fixed:* each solution now names a second correct answer ($S_3$ and $S_3 \times C_2$; $Q_8 \times C_3$ with $\rho$ on the first factor) and states what an answer must show to be accepted. The forms stay rule-marked: checking the stated properties of a given object is a fixed rule. The script asserts the new example of Exercise 6, which carries the mark `script`, and also the orders and centres for $S_3 \times C_2$.
10. **`grp.homs.false-same-aut-same-group`, nit.** The witness also claimed that $\operatorname{Aut}(\mathbb{Z})$ has two elements, which the script cannot assert, while the unit is marked `script`. *Fixed:* that clause was removed; the witness no longer needs it, and $\operatorname{Aut}(\mathbb{Z}) \cong C_2$ is stated and proved in [[grp.homs.eg-aut-of-z]]. The mark `script` is now accurate.
11. **`x.grp.homs.automorphisms.14`, nit.** "$\operatorname{Aut}(C_2)$ is trivial and $\operatorname{Aut}(C_3)$ has $2$ elements" had no argument, and the step for $C_2 \times C_3$ used transport along an isomorphism without listing it. *Fixed:* the solution now argues both facts and points to the cyclic rows of [[grp.homs.eg-out-small-groups]]; the Techniques line and the section entry list [[tech.transport-structure-along-an-isomorphism]]. The script asserts $|\operatorname{Aut}(C_2)| = 1$ and $\operatorname{Aut}(C_3) = \lbrace \mathrm{id}, \iota \rbrace$ separately.

**Script.** `checks/automorphisms.py` computes automorphism groups by brute force over the images of generators, checking every pair of elements, for $C_n$, $V_4$, $C_2 \times C_3$, $\mathbb{Z}/4 \times \mathbb{Z}/2$, $S_3$, $D_n$ ($n \le 8$), $Q_8$ and the Heisenberg group modulo $3$. It asserts every concrete claim of the opening pair (the table of conjugations on the transpositions, the six automorphisms of each group); of the theorems on $V_4$ and $S_3$; of the examples of $D_4$, of the table of small groups (with the elements of order $n$ in $C_n$ for $n \le 6$) and of automorphisms fixing only $e$; of the witnesses to every false statement except the one on $\mathbb{Z}$, where it checks a window of integers only; and the answers to Exercises 1, 4, 6, 11 and 14. For Exercises 2, 5, 10, 12, 13 and 15 it asserts the concrete parts named in its output: the witnesses in 2(b), (c) and (d); the facts about $D_5$ in 5; part (a) of 10; the table of 12 and the case $n = 2$; the sharpness witness of 13; the witnesses in 15(b) and (c). It also checks instances only: the general theorems on conjugation, on inner automorphisms (including $f c_a f^{-1} = c_{f(a)}$ for every automorphism of five groups), on $\operatorname{Inn}(G)$ never being non-trivial cyclic, on inversion and squaring, on automorphisms fixing only $e$ (including the count $[G : F]$ of Proof B for every automorphism of seven groups), and on conjugacy classes; 2(a) on $C_1$ to $C_7$; the formulas of 12 for $n = 3, \dots, 8$; the statement of 13 on every automorphism of $S_3$, $D_4$, $Q_8$ and $D_5$; and 15(a) on $C_n$ for $n < 16$. Exercises 3, 7, 8 and 9 have no concrete claims to check, apart from the small cases of Exercise 9, which the script checks.

**Marks.** A unit is marked `script` only where the script asserts every concrete claim in it; a general proof, a characterisation, and the answer to a find-flaw or order-lines exercise are not things a script asserts. So `script` is on the opening pair, the theorems on $V_4$ and $S_3$, the three examples with finite groups, the false statements other than the one on $\mathbb{Z}$ (each claims that a statement fails, and the witness settles it), and Exercises 1, 4, 6, 11 and 14. Every unit is marked `attacked`.
