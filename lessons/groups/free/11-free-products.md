---
id: lesson.grp.free.free-products
title: The free product, its normal form and its universal property
cluster: grp.free
state: draft
assumes:
  - id: grp.homs.homomorphism
    reason: The definition of a free product is a statement about homomorphisms; every proof uses that a homomorphism preserves products, inverses and the identity, and that its image is a subgroup.
  - id: grp.foundations.check-on-generators
    reason: Each uniqueness argument (the proof of the universal property of the group of reduced sequences, the proofs about retractions, the solutions of Exercises 4 and 12) uses that two homomorphisms agreeing on a generating set are equal.
  - id: grp.foundations.symmetric-group-of-set
    reason: Proof A of the normal form theorem makes each factor act by permutations of the set of reduced sequences and works inside the group of all permutations of that set.
  - id: grp.free.words-over-an-alphabet
    reason: Sequences are words over the alphabet of all letters of the factors; length, concatenation and subwords are taken from there.
  - id: grp.free.rewriting-system
    reason: The steps "delete an identity letter" and "merge two neighbours of one factor" are a rewriting system on sequences; the words terminating, locally confluent and irreducible are used as defined there.
  - id: grp.free.confluence-lemma
    reason: Proof B of the normal form theorem checks termination and local confluence and then quotes the lemma for the uniqueness of the reduced form.
  - id: grp.free.reduced-words
    reason: The normal form theorem is the analogue of the uniqueness of reduced words; its two proofs are compared with the two proofs there, and the example on free groups matches reduced sequences in a free product of infinite cyclic groups with reduced words.
  - id: grp.free.free-group
    reason: The corollaries of the presentation theorem and Exercise 12 identify free products of free groups with free groups, using the universal property of a free group.
  - id: grp.free.presentation
    reason: The presentation theorem is about groups <X | R>; the notation, the value of a word and the generators of a presented group are taken from there and from grp.free.presentation-is-largest-model.
  - id: grp.free.von-dyck
    reason: The proof of the presentation theorem defines every homomorphism out of a presented group by choosing images of generators and checking relators, and uses that the value of a word goes to the value of the word at the images.
  - id: grp.free.cyclic-and-abelian-presentations
    reason: Proof A of the theorem on the infinite dihedral group and the corollary on free products of cyclic groups use that <a | a^n> is cyclic of order n and <a | > is infinite cyclic.
  - id: grp.free.infinite-dihedral-presentation
    reason: Proof A of the theorem on the infinite dihedral group quotes the presentation <s, t | s^2, t^2> of the group of maps x -> x + n, x -> n - x of the integers; the notation tau_n, rho_n and the composition rules are taken from there.
  - id: grp.zoo.infinite-dihedral
    reason: The group C_2 * C_2 is identified with the infinite dihedral group as defined there.
  - id: grp.free.cyclically-reduced-word
    reason: The cyclically reduced sequences of this lesson are modelled on cyclically reduced words; the proof of the theorem on elements of finite order is compared with the proof that free groups are torsion-free.
  - id: grp.products.direct-product
    reason: The theorem on the factors maps G * H onto G x H; the pair, a non-example and two false statements compare the free product with the direct product.
  - id: grp.cosets.normal-closure
    reason: The theorem on the factors identifies the kernel of the retraction onto G with the normal closure of the image of H.
  - id: grp.homs.first-isomorphism
    reason: Used to pass from a surjective homomorphism with known kernel to an isomorphism of a quotient, in the theorem on the factors, the theorem on the infinite dihedral group and the solutions of Exercises 8, 13 and 17.
  - id: grp.homs.quotient-universal-property
    reason: Proof A of the theorem on the factors (statement 3) factors the retraction through the quotient by the normal closure of the other factor.
  - id: grp.homs.injective-iff-trivial-kernel
    reason: Statement 5 of the normal form theorem and Proof B of the theorem on the infinite dihedral group show that a homomorphism is injective by showing that its kernel is trivial.
  - id: grp.actions.action
    reason: Proof A of the normal form theorem is an action of each factor on the reduced sequences; Proof B of the theorem on the infinite dihedral group lets C_2 * C_2 act on the rational numbers.
  - id: grp.sylow.counting
    reason: The solution of Exercise 13 (parts d and e) counts Sylow 3-subgroups in a group of order 12 or 24; nothing on the default route through the Statements and Proofs uses it.
techniques: [tech.act-on-normal-forms, tech.diamond-lemma, tech.universal-property-uniqueness, tech.retract-onto-a-factor, tech.define-on-generators-and-check-relations, tech.cyclically-reduce-first, tech.play-ping-pong, tech.pin-down-a-map-by-generator-images, tech.detect-in-a-concrete-model, tech.distinguish-by-an-invariant, tech.abelianise, tech.rewrite-to-a-normal-form, tech.narrow-the-sylow-count, tech.do-linear-algebra-over-fp, tech.count-elements-by-order, tech.let-the-group-act, tech.extend-from-a-free-basis]
connections:
  - from: grp.free.free-product-normal-form
    rel: generalises
    to: grp.free.reduced-words
    reason: For a family of infinite cyclic groups, one for each symbol x, a reduced sequence is a list of non-zero powers of symbols with neighbouring symbols different, which is a reduced word with its runs of equal letters collected; the uniqueness of the reduced sequence is then the uniqueness of the reduced word.
  - from: grp.free.free-product-normal-form.proof-van-der-waerden-action
    rel: same-idea-as
    to: grp.free.reduced-words.proof-van-der-waerden-action
    reason: Both let the pieces of a word act on the set of normal forms and recover a normal form r as the image of the empty one under the permutation that r spells; here a whole factor acts at once, by multiplying into the first term.
  - from: grp.free.free-product-normal-form.proof-diamond-lemma
    rel: same-idea-as
    to: grp.free.reduced-words.proof-diamond-lemma
    reason: Both check that two one-step rewrites can be rejoined and conclude by termination; here the overlap of two merges is rejoined by the associative law of a factor, where for free groups the overlapping deletions gave equal words.
  - from: grp.free.free-product
    rel: contrasts-with
    to: grp.products.direct-product
    reason: A pair of homomorphisms out of G and H combines to one out of G x H only when the two images commute elementwise, and to one out of G * H always; a pair of homomorphisms into G and H always combines to one into G x H.
  - from: grp.free.free-product-presentation
    rel: generalises
    to: grp.free.free-group
    reason: With no relators the theorem says F(X) * F(Y) is free on the disjoint union of X and Y, so a free group on X is the free product of infinite cyclic groups, one for each element of X.
  - from: grp.free.infinite-dihedral-as-free-product
    rel: uses
    to: grp.free.infinite-dihedral-presentation
    reason: Proof A is the presentation theorem for C_2 = <s | s^2> twice, followed by the presentation <s, t | s^2, t^2> of the infinite dihedral group.
  - from: grp.free.torsion-in-free-products
    rel: generalises
    to: grp.free.free-groups-torsion-free
    reason: Both conjugate an element to a cyclically reduced form whose powers are reduced as written; when every factor is infinite cyclic no factor has an element of finite order other than e, and the theorem says the free group is torsion-free.
  - from: grp.free.ping-pong-for-free-products
    rel: uses
    to: grp.free.free-product-normal-form
    reason: The ping-pong lemma verifies the hypothesis of statement 5 (no non-empty reduced sequence has value e) by following a point through the terms of the sequence.
checks:
  scripts: [checks/free_products.py]
  attack: {date: 2026-12-10, objections: 5, open: 0, note: "Mathematical audit and SageMath checks of finite quotient census and dihedral kernels."}
---

# The free product, its normal form and its universal property

Throughout, $(G_i)_{i \in I}$ is a family of groups indexed by a set $I$; the identity of each group is written $e$. Most of the lesson can be read with two groups $G$ and $H$ in place of the family, and the examples have two factors. A homomorphism is as in [[grp.homs.homomorphism]]. The free group $F(X)$, reduced words and their reduced form $\rho$ are as in [[grp.free.free-group]] and [[grp.free.reduced-words]]; presentations $\langle X \mid R \rangle$ are as in [[grp.free.presentation]].

## Two cases first

<!-- unit: kind=pair id=grp.free.pair-commuting-pairs-and-all-pairs check=attacked,script -->
**Two groups built from two elements of order two, and the pairs each one receives.**

Let $K$ be a group. A homomorphism from $C_2 = \lbrace e, s \rbrace$ to $K$ is the choice of an element $x \in K$ with $x^2 = e$, the image of $s$. So a pair of homomorphisms, one from $C_2 = \lbrace e, s \rbrace$ and one from a second copy $C_2 = \lbrace e, t \rbrace$, is a pair $(x, y)$ of elements of $K$ with $x^2 = y^2 = e$. Call it a *pair of square roots of $e$ in $K$*.

*Case 1: the direct product.* In $V_4 = C_2 \times C_2$ the elements $(s, e)$ and $(e, t)$ have square $e$ and commute. Suppose a homomorphism $f \colon V_4 \to K$ sends $(s, e) \mapsto x$ and $(e, t) \mapsto y$. Then $xy = f\big((s, e)(e, t)\big) = f\big((e, t)(s, e)\big) = yx$. So the pair $(x, y)$ must commute. Conversely, if $x^2 = y^2 = e$ and $xy = yx$, then $(s^i, t^j) \mapsto x^i y^j$ is a homomorphism. In $K = S_3$ there are four elements with square $e$: the identity and the three transpositions. So there are $16$ pairs of square roots of $e$, and of these exactly $10$ commute: the $7$ in which $x = e$ or $y = e$, and the $3$ in which $x = y$ is a transposition. The pair $x = (1\,2)$, $y = (2\,3)$ is one of the six that do not: $xy = (1\,2\,3)$ and $yx = (1\,3\,2)$. No homomorphism out of $V_4$ carries $(s, e)$ to $(1\,2)$ and $(e, t)$ to $(2\,3)$.

*Case 2: the alternating words.* Let $P$ be the group $\langle s, t \mid s^2, t^2 \rangle$ of [[grp.free.infinite-dihedral-presentation]]. Each of its elements is the value of exactly one alternating word: a word in the letters $s$ and $t$ in which no two neighbouring letters are equal, such as $s$, $ts$, $ststs$, or the empty word. Two alternating words are multiplied by writing one after the other and deleting $ss$ or $tt$ wherever it appears: $sts \cdot st = st(ss)t = s(tt) = s$. Now take any pair $(x, y)$ of square roots of $e$ in any group $K$. Since the relators $s^2$ and $t^2$ have value $e$ under $s \mapsto x$, $t \mapsto y$, there is a homomorphism $P \to K$ with $s \mapsto x$ and $t \mapsto y$ ([[grp.free.von-dyck]]); it sends an alternating word to the same word in $x$ and $y$. For $x = (1\,2)$, $y = (2\,3)$ in $S_3$ the word $ststs$ goes to $(xy)^2 x = (1\,3\,2)(1\,2) = (2\,3)$. All $16$ pairs in $S_3$ are received, and so is every pair in every group.

**Prompt.** Each of $V_4$ and $P$ contains a copy of $\lbrace e, s \rbrace$ and a copy of $\lbrace e, t \rbrace$, and is generated by them. Which pairs $(x, y)$ of square roots of $e$ does each group receive? What does $V_4$ impose on a pair that $P$ does not? If a third group $P'$, generated by a copy of each $C_2$, also received every pair, each pair in exactly one way, how would $P'$ be related to $P$?

<details>
<summary>What the two cases share</summary>

Both groups are generated by a copy of each $C_2$, so a homomorphism out of either is known once the images $x$ and $y$ of $s$ and $t$ are known. The difference is which pairs occur. $V_4$ receives only commuting pairs, because in $V_4$ the two copies commute. $P$ receives every pair, because in $P$ nothing holds between $s$ and $t$ beyond what holds inside each copy: $s^2 = e$ and $t^2 = e$.

A group that receives every pair of homomorphisms out of two given groups, each in exactly one way, is a *free product* of the two groups. Apply the property of $P$ to the pair of copies inside $P'$, and the property of $P'$ to the pair of copies inside $P$: this gives homomorphisms $P \to P'$ and $P' \to P$ that undo each other. So $P'$ is isomorphic to $P$ by an isomorphism matching the copies. The lesson builds such a group for any family of groups, as the group of *reduced sequences*, of which the alternating words are the case $C_2$, $C_2$.

</details>

## Statements

<!-- unit: kind=definition id=grp.free.free-product check=attacked -->
**Definition (free product; sequences, reduced sequences, the group $\ast_{i} G_i$).** Let $(G_i)_{i \in I}$ be a family of groups.

*The universal property.* A *free product* of the family is a group $P$ together with homomorphisms $j_i \colon G_i \to P$, one for each $i \in I$, such that: for every group $K$ and every family of homomorphisms $f_i \colon G_i \to K$, $i \in I$, there is exactly one homomorphism $f \colon P \to K$ with $f \circ j_i = f_i$ for every $i \in I$. The homomorphisms $j_i$ are the *canonical maps*, and $f$ is the homomorphism *induced by* the $f_i$. For two groups: a free product of $G$ and $H$ is a group $P$ with homomorphisms $j_G \colon G \to P$ and $j_H \colon H \to P$ through which every pair of homomorphisms $f_G \colon G \to K$, $f_H \colon H \to K$ factors, by exactly one $f \colon P \to K$.

*Sequences.* A *letter* is a pair $(i, g)$ with $i \in I$ and $g \in G_i$; it is a *letter of $G_i$*, and it is an *identity letter* if $g = e$. Letters of different factors are different, even when the groups have elements in common, and even when $G_i$ and $G_j$ are the same group for $i \ne j$. A *sequence* is a word over the alphabet of all letters ([[grp.free.words-over-an-alphabet]]), written $[a_1, a_2, \dots, a_k]$; its length is $k$, the empty sequence is $[\,]$, and $uv$ is the concatenation of $u$ and $v$. When it is clear which factor each term belongs to, a letter $(i, g)$ is written $g$.

*Steps.* There are two kinds of rewriting step on sequences:

- (D) delete an identity letter;
- (M) replace two neighbouring letters $(i, g), (i, h)$ of the same factor by the one letter $(i, gh)$.

A sequence is *reduced* if no step applies to it: it has no identity letter, and no two neighbouring letters of the same factor. Write $w \to^\ast v$ if finitely many steps (possibly none) lead from $w$ to $v$, as in [[grp.free.rewriting-system]]. A subword of a reduced sequence is reduced. The *formal inverse* of $w = [(i_1, g_1), \dots, (i_k, g_k)]$ is $w^{-1} = [(i_k, g_k^{-1}), \dots, (i_1, g_1^{-1})]$; it is reduced when $w$ is.

*The group of reduced sequences.* By [[grp.free.free-product-normal-form]], every sequence $w$ rewrites to exactly one reduced sequence $\rho(w)$. The group $\ast_{i \in I}\, G_i$ is the set of reduced sequences with the product

$$u \cdot v = \rho(uv),$$

together with the maps $\iota_i \colon G_i \to \ast_{i}\, G_i$ given by $\iota_i(g) = [(i, g)]$ for $g \ne e$ and $\iota_i(e) = [\,]$. For two groups it is written $G \ast H$, with $\iota_G$ and $\iota_H$. That it is a group and a free product of the family is [[grp.free.free-product-normal-form]]. Since every free product of the family is isomorphic to it in exactly one way that respects the canonical maps ([[grp.free.free-product-unique]]), "the free product" is used for any of them.

<!-- unit: kind=theorem id=grp.free.free-product-unique check=attacked -->
**Theorem (a free product is determined by its universal property).** Let $(P, (j_i))$ and $(P', (j'_i))$ be free products of the same family $(G_i)_{i \in I}$.

1. There is exactly one homomorphism $\theta \colon P \to P'$ with $\theta \circ j_i = j'_i$ for every $i$, and it is an isomorphism.
2. $P$ is generated by the union of the images $j_i(G_i)$, $i \in I$.

Both statements use both halves of the universal property, existence and uniqueness. Neither uses reduced sequences.

<!-- unit: kind=theorem id=grp.free.free-product-normal-form check=attacked -->
**Theorem (the normal form theorem for free products).** Let $(G_i)_{i \in I}$ be a family of groups.

1. *(Unique reduced form.)* Every sequence $w$ rewrites to exactly one reduced sequence: there is a reduced $r$ with $w \to^\ast r$, and if $w \to^\ast r_1$ and $w \to^\ast r_2$ with $r_1, r_2$ reduced then $r_1 = r_2$. This $r$ is the *reduced form* $\rho(w)$. It does not depend on the order in which steps are made.
2. *(The group.)* The set of reduced sequences is a group under $u \cdot v = \rho(uv)$. Its identity is $[\,]$ and the inverse of a reduced sequence is its formal inverse. Each $\iota_i$ is an injective homomorphism, and a reduced sequence is the product of its terms: $[(i_1, g_1), \dots, (i_k, g_k)] = \iota_{i_1}(g_1) \cdot \iota_{i_2}(g_2) \cdots \iota_{i_k}(g_k)$. So the images $\iota_i(G_i)$ generate the group. If the last letter of $u$ and the first letter of $v$ belong to different factors, or one of $u, v$ is empty, then $u \cdot v = uv$.
3. *(It is a free product.)* For homomorphisms $f_i \colon G_i \to K$ into a group $K$, the map

$$f\big([(i_1, g_1), \dots, (i_k, g_k)]\big) = f_{i_1}(g_1)\, f_{i_2}(g_2) \cdots f_{i_k}(g_k), \qquad f([\,]) = e,$$

is a homomorphism $\ast_i\, G_i \to K$ with $f \circ \iota_i = f_i$ for every $i$, and it is the only one. So $(\ast_i\, G_i, (\iota_i))$ is a free product of the family.
4. *(Normal form in any free product.)* Let $(P, (j_i))$ be any free product of the family. Then each $j_i$ is injective, and every element of $P$ can be written as

$$j_{i_1}(g_1)\, j_{i_2}(g_2) \cdots j_{i_k}(g_k), \qquad k \ge 0,\quad g_m \in G_{i_m},\quad g_m \ne e,\quad i_m \ne i_{m+1},$$

in exactly one way. For two groups, identifying $G$ and $H$ with their images: every element of $G \ast H$ is a product $x_1 x_2 \cdots x_k$ of non-identity elements taken alternately from $G$ and from $H$, and the terms $x_1, \dots, x_k$ are determined by the element.
5. *(Recognising a free product.)* Let $K$ be a group with homomorphisms $f_i \colon G_i \to K$, and let $f \colon \ast_i\, G_i \to K$ be the induced homomorphism. Then $(K, (f_i))$ is a free product of the family if and only if $f$ is bijective, and that holds if and only if (a) the images $f_i(G_i)$ together generate $K$, and (b) for every non-empty reduced sequence, the product $f_{i_1}(g_1) \cdots f_{i_k}(g_k)$ is not $e$.

Condition (b) for sequences of length $1$ says that each $f_i$ is injective. Conditions (a) and (b) for length $1$ are not enough: [[grp.free.false-trivial-intersection-and-generation-suffice]].

<!-- unit: kind=theorem id=grp.free.free-product-presentation check=attacked -->
**Theorem (a presentation of a free product).** Let $(X_i)_{i \in I}$ be pairwise disjoint sets, let $R_i$ be a set of words in $X_i$ for each $i$, and put $G_i = \langle X_i \mid R_i \rangle$. Let

$$P = \Big\langle \bigcup_{i} X_i \ \Big|\ \bigcup_{i} R_i \Big\rangle .$$

For $x \in X_i$ write $\tilde x$ for its value in $G_i$ and $\bar x$ for its value in $P$. For each $i$ there is exactly one homomorphism $j_i \colon G_i \to P$ with $j_i(\tilde x) = \bar x$ for all $x \in X_i$, and $(P, (j_i))$ is a free product of the family $(G_i)$. For two groups: $\langle X \mid R \rangle \ast \langle Y \mid S \rangle \cong \langle X \cup Y \mid R \cup S \rangle$ when $X$ and $Y$ are disjoint, by an isomorphism matching the generators.

Consequences:

- (a) $F(X) \ast F(Y) \cong F(X \cup Y)$ for disjoint sets $X$, $Y$; so $F_m \ast F_n \cong F_{m+n}$. For any set $X$, the free group $F(X)$ is a free product of the family of infinite cyclic groups $\langle x \rangle$, $x \in X$. In particular a free group of rank $n$ is a free product of $n$ infinite cyclic groups, and $\mathbb{Z} \ast \mathbb{Z} \cong F_2$.
- (b) $C_m \ast C_n \cong \langle a, b \mid a^m, b^n \rangle$ for $m, n \ge 1$, and $C_m \ast \mathbb{Z} \cong \langle a, b \mid a^m \rangle$.
- (c) Every family of groups has a free product, by a proof that uses no normal form: each group has a presentation ([[grp.free.every-group-a-quotient]]), and the sets of generators can be chosen pairwise disjoint.

<!-- unit: kind=theorem id=grp.free.free-product-factors-embed check=attacked -->
**Theorem (the factors inside a free product).** Let $(P, j_G, j_H)$ be a free product of two groups $G$ and $H$.

1. *(Retraction.)* There is exactly one homomorphism $r_G \colon P \to G$ with $r_G \circ j_G = \mathrm{id}_G$ and $r_G(j_H(h)) = e$ for all $h \in H$. So $j_G$ is injective and $r_G$ is onto. In $G \ast H$, $r_G$ sends a reduced sequence to the product, in order, of its terms from $G$.
2. *(Trivial intersection.)* $j_G(G) \cap j_H(H) = \lbrace e \rbrace$.
3. *(Kernel.)* The kernel of $r_G$ is the normal closure of $j_H(H)$ in $P$ ([[grp.cosets.normal-closure]]). So the quotient of $P$ by the normal closure of $j_H(H)$ is isomorphic to $G$.
4. *(The direct product.)* There is exactly one homomorphism $\pi \colon P \to G \times H$ with $\pi(j_G(g)) = (g, e)$ and $\pi(j_H(h)) = (e, h)$. It is $\pi(z) = (r_G(z), r_H(z))$, and it is onto. If $g \ne e$ and $h \ne e$, the commutator $j_G(g)\, j_H(h)\, j_G(g)^{-1} j_H(h)^{-1}$ lies in the kernel of $\pi$ and is not $e$; so $\pi$ is injective only if $G$ or $H$ is trivial.

Statements 1 to 3, and all of 4 except "is not $e$", use only the universal property. The retraction and normal-closure statements hold for each factor of a free product of any family, where the kernel is the normal closure of the images of all the other factors: the retraction onto $G_i$ is induced by the identity of $G_i$ and the trivial homomorphisms on the other factors.

<!-- unit: kind=definition id=grp.free.cyclically-reduced-sequence check=attacked -->
**Definition (cyclically reduced sequence).** A reduced sequence $[a_1, \dots, a_k]$ is *cyclically reduced* if $k \le 1$, or $k \ge 2$ and its first letter $a_1$ and last letter $a_k$ belong to different factors.

With two factors, the letters of a reduced sequence alternate between $G$ and $H$, so a reduced sequence is cyclically reduced exactly when its length is $0$, $1$ or even. Compare cyclically reduced words, [[grp.free.cyclically-reduced-word]]: there the last letter must not cancel the first; here it must not even combine with it.

<!-- unit: kind=theorem id=grp.free.torsion-in-free-products check=attacked -->
**Theorem (elements of finite order in a free product).** Let $P = \ast_{i \in I}\, G_i$.

1. Every element $w$ of $P$ is conjugate to a cyclically reduced sequence: $w = u \cdot c \cdot u^{-1}$ with $c$ cyclically reduced and no longer than $w$.
2. If $c$ is cyclically reduced of length $k \ge 2$ then, for every $n \ge 1$, the power $c^n$ is the concatenation of $n$ copies of $c$, a reduced sequence of length $nk$. So $c$ has infinite order.
3. A non-identity element of $P$ has finite order if and only if it is conjugate to $\iota_i(g)$ for some $i \in I$ and some non-identity $g \in G_i$ of finite order; its order is then the order of $g$. The identity has order $1$, including for the empty family.
4. If $i \ne j$, $g \in G_i$, $h \in G_j$ and $g \ne e \ne h$, then $\iota_i(g)\, \iota_j(h)$ has infinite order. So if at least two of the groups $G_i$ are not trivial, $P$ is infinite.
5. If at least two of the groups $G_i$ are not trivial, the centre of $P$ is trivial.

For two groups: an element of finite order in $G \ast H$ is conjugate to an element of $G$ or of $H$; if $G$ and $H$ are not trivial then $gh$ has infinite order whenever $g \ne e \ne h$, and $G \ast H$ is infinite with trivial centre.

<!-- unit: kind=theorem id=grp.free.infinite-dihedral-as-free-product check=attacked -->
**Theorem ($C_2 \ast C_2$ is the infinite dihedral group).** Let $C_2 = \lbrace e, s \rbrace$ and a second copy $C_2 = \lbrace e, t \rbrace$, and let $P = C_2 \ast C_2$; write $s$ and $t$ also for the one-term sequences $[s]$ and $[t]$. Let $D_\infty$ be the group of the maps $\tau_n(x) = x + n$ and $\rho_n(x) = n - x$ of $\mathbb{Z}$, $n \in \mathbb{Z}$, as in [[grp.free.infinite-dihedral-presentation]].

1. The homomorphism $P \to D_\infty$ induced by $s \mapsto \rho_0$ and $t \mapsto \rho_1$ is an isomorphism.
2. The reduced sequences of $P$ are the alternating words in $s$ and $t$. The element $st$ has infinite order. The subgroup $\langle st \rangle$ is the set of elements of even length; it is normal of index $2$, and $s (st) s^{-1} = (st)^{-1}$. The elements of odd length are exactly the elements of order $2$.

## Proofs

<!-- unit: kind=proof id=grp.free.free-product-unique.proof-two-induced-maps-compose-to-the-identity of=grp.free.free-product-unique check=attacked -->
**Proof that a free product is determined by its universal property.**

*Idea.* Each free product receives the canonical maps of the other. The two induced homomorphisms compose to a map that fixes the canonical maps, and only the identity does that.

*A remark used twice.* Let $(P, (j_i))$ be a free product and $\alpha \colon P \to P$ a homomorphism with $\alpha \circ j_i = j_i$ for every $i$. Then $\alpha = \mathrm{id}_P$. Indeed, apply the universal property of $P$ to the group $K = P$ and the homomorphisms $f_i = j_i$: exactly one homomorphism $f \colon P \to P$ has $f \circ j_i = j_i$ for all $i$. Both $\alpha$ and $\mathrm{id}_P$ have this property, so they are equal.

*Statement 1.* The universal property of $P$, applied to $K = P'$ and $f_i = j'_i$, gives exactly one homomorphism $\theta \colon P \to P'$ with $\theta \circ j_i = j'_i$ for all $i$. This is the existence and uniqueness of $\theta$. In the same way the universal property of $P'$ gives a homomorphism $\theta' \colon P' \to P$ with $\theta' \circ j'_i = j_i$. Then $(\theta' \circ \theta) \circ j_i = \theta' \circ j'_i = j_i$ for every $i$, so $\theta' \circ \theta = \mathrm{id}_P$ by the remark. Likewise $(\theta \circ \theta') \circ j'_i = \theta \circ j_i = j'_i$, so $\theta \circ \theta' = \mathrm{id}_{P'}$ by the remark for $P'$. So $\theta$ is a bijection with inverse $\theta'$, and a bijective homomorphism is an isomorphism.

*Statement 2.* Let $Q$ be the subgroup of $P$ generated by the union of the $j_i(G_i)$, and let $\mathrm{inc} \colon Q \to P$ be the inclusion. Each $j_i$ takes its values in $Q$, so it is also a homomorphism $j_i^Q \colon G_i \to Q$, with $\mathrm{inc} \circ j_i^Q = j_i$. The universal property of $P$, applied to $K = Q$ and the $j_i^Q$, gives a homomorphism $h \colon P \to Q$ with $h \circ j_i = j_i^Q$. Then $(\mathrm{inc} \circ h) \circ j_i = \mathrm{inc} \circ j_i^Q = j_i$ for all $i$, so $\mathrm{inc} \circ h = \mathrm{id}_P$ by the remark. Hence $\mathrm{inc}$ is onto, that is, $Q = P$. $\blacksquare$

*Uses.* [[grp.free.free-product]], [[grp.homs.homomorphism]].
*Packaging.* Direct. It is the argument of [[grp.free.free-group-unique.proof-two-extensions-compose-to-the-identity]] with a family of homomorphisms in place of a map of sets; no second idea is offered, because the statement is about the universal property alone and that is all there is to use.

<!-- unit: kind=proof id=grp.free.free-product-normal-form.proof-van-der-waerden-action of=grp.free.free-product-normal-form check=attacked -->
**Proof A of statements 1 and 2 of the normal form theorem: let each factor act on the reduced sequences.**

*Idea.* Make every group $G_i$ act on the set of reduced sequences: an element multiplies into the first term if that term is from $G_i$, and is put in front otherwise. Then a sequence $w$ gives a permutation $\sigma_w$, the composite of the permutations of its letters. Steps do not change $\sigma_w$, and a reduced sequence $r$ can be read off from its permutation, as $\sigma_r([\,]) = r$. So the reduced sequence below $w$ is $\sigma_w([\,])$, whatever steps were taken.

Let $\mathcal{R}$ be the set of reduced sequences.

*Splitting off the head.* Fix $i \in I$. Let $\mathcal{R}_i \subseteq \mathcal{R}$ be the set of reduced sequences that do not begin with a letter of $G_i$ (the empty sequence is one). For $g \in G_i$ and $r \in \mathcal{R}_i$ put

$$\langle g; r \rangle = \begin{cases} r & \text{if } g = e, \\ [(i, g)]\, r & \text{if } g \ne e . \end{cases}$$

This is a reduced sequence: when $g \ne e$, the sequence $[(i,g)]\,r$ has no identity letter, and its only pair of neighbours not already in $r$ is $(i, g)$ followed by the first letter of $r$, which belongs to another factor. Moreover every reduced sequence $t$ is $\langle g; r \rangle$ for exactly one pair $(g, r) \in G_i \times \mathcal{R}_i$. If $t$ begins with a letter of $G_i$, say $t = [(i, g)]\, r$, then $g \ne e$ and $r \in \mathcal{R}_i$ because $t$ is reduced, so $t = \langle g; r \rangle$; and any pair $(g', r')$ with $\langle g'; r' \rangle = t$ has $g' \ne e$ (otherwise $t = r'$ would not begin with a letter of $G_i$), and then comparing first letters and the rest gives $g' = g$, $r' = r$. If $t$ does not begin with a letter of $G_i$, then $t = \langle e; t \rangle$, and $t \ne \langle g'; r' \rangle$ for $g' \ne e$, since the latter begins with a letter of $G_i$. So $(g, r) \mapsto \langle g; r \rangle$ is a bijection $G_i \times \mathcal{R}_i \to \mathcal{R}$.

*The action of $G_i$.* For $g \in G_i$ define $\sigma_i(g) \colon \mathcal{R} \to \mathcal{R}$ by

$$\sigma_i(g)\big(\langle h; r \rangle\big) = \langle gh; r \rangle \qquad (h \in G_i,\ r \in \mathcal{R}_i),$$

which is well defined because each reduced sequence is $\langle h; r \rangle$ for exactly one pair. In words: $\sigma_i(g)$ multiplies the first term by $g$ on the left if that term is from $G_i$, deleting it if the product is $e$, and otherwise puts $g$ in front. For $g, g' \in G_i$,

$$\sigma_i(g)\, \sigma_i(g') \langle h; r \rangle = \langle g(g'h); r \rangle = \langle (gg')h; r \rangle = \sigma_i(gg') \langle h; r \rangle, \qquad \sigma_i(e) \langle h; r \rangle = \langle h; r \rangle,$$

by the associative law and the identity law of $G_i$. So $\sigma_i(g) \circ \sigma_i(g^{-1}) = \sigma_i(e) = \mathrm{id} = \sigma_i(g^{-1}) \circ \sigma_i(g)$: each $\sigma_i(g)$ is a permutation of $\mathcal{R}$, and $\sigma_i$ is a homomorphism from $G_i$ to the group $\mathrm{Sym}(\mathcal{R})$ of all permutations of $\mathcal{R}$ ([[grp.foundations.symmetric-group-of-set]]); that is, an action of $G_i$ on $\mathcal{R}$ ([[grp.actions.action]]).

*Sequences.* For a letter $a = (i, g)$ put $\sigma_a = \sigma_i(g)$, and for a sequence $w = [a_1, \dots, a_n]$ put $\sigma_w = \sigma_{a_1} \circ \sigma_{a_2} \circ \cdots \circ \sigma_{a_n}$, with $\sigma_{[\,]} = \mathrm{id}$. Then $\sigma_{uv} = \sigma_u \circ \sigma_v$ for all sequences $u$, $v$. This definition needs no group structure on sequences: it is a composite of permutations.

*Steps do not change $\sigma_w$.* A step (D) deletes a letter $(i, e)$, and $\sigma_{(i, e)} = \sigma_i(e) = \mathrm{id}$. A step (M) replaces $(i, g), (i, h)$ by $(i, gh)$, and $\sigma_i(g) \circ \sigma_i(h) = \sigma_i(gh)$. So if $w = p\,\alpha\,q$ and the step replaces $\alpha$ by $\alpha'$, then $\sigma_w = \sigma_p \sigma_\alpha \sigma_q = \sigma_p \sigma_{\alpha'} \sigma_q = \sigma_{p \alpha' q}$. By induction on the number of steps, $w \to^\ast v$ implies $\sigma_w = \sigma_v$.

*Evaluating a reduced sequence at $[\,]$ recovers the sequence.* We show $\sigma_r([\,]) = r$ for $r \in \mathcal{R}$ by induction on the length of $r$. For $r = [\,]$ it holds. Let $r = [a_1]\, r''$ with $a_1 = (i, g)$. Then $r''$ is reduced, being a subword of $r$, and shorter, so $\sigma_{r''}([\,]) = r''$ and $\sigma_r([\,]) = \sigma_i(g)(r'')$. Since $r$ is reduced, $g \ne e$ and $r''$ does not begin with a letter of $G_i$; so $r'' = \langle e; r'' \rangle$ and $\sigma_i(g)(r'') = \langle g; r'' \rangle = [(i, g)]\, r'' = r$.

*Statement 1.* Every step shortens a sequence by one letter, so from $w$ at most $\ell(w)$ steps can be made in a row, and when no step applies the sequence is reduced: a reduced $r$ with $w \to^\ast r$ exists. If $w \to^\ast r_1$ and $w \to^\ast r_2$ with $r_1, r_2$ reduced, then $\sigma_{r_1} = \sigma_w = \sigma_{r_2}$, so

$$r_1 = \sigma_{r_1}([\,]) = \sigma_w([\,]) = \sigma_{r_2}([\,]) = r_2 .$$

So $\rho(w)$ is defined, $\rho(w) = \sigma_w([\,])$, and $\sigma_w = \sigma_{\rho(w)}$.

*Statement 2.* Let $\Sigma = \lbrace \sigma_w : w \text{ a sequence} \rbrace \subseteq \mathrm{Sym}(\mathcal{R})$. It contains $\mathrm{id} = \sigma_{[\,]}$, it is closed under composition because $\sigma_u \sigma_v = \sigma_{uv}$, and it is closed under inverses because $\sigma_{(i, g)}^{-1} = \sigma_{(i, g^{-1})}$, whence $\sigma_w^{-1} = \sigma_{w^{-1}}$ for the formal inverse $w^{-1}$. So $\Sigma$ is a subgroup of $\mathrm{Sym}(\mathcal{R})$. The map $\Phi \colon \mathcal{R} \to \Sigma$, $r \mapsto \sigma_r$, is injective, because $r = \sigma_r([\,])$, and onto, because $\sigma_w = \sigma_{\rho(w)}$. For reduced $u$ and $v$,

$$\Phi(u \cdot v) = \sigma_{\rho(uv)} = \sigma_{uv} = \sigma_u \circ \sigma_v = \Phi(u) \circ \Phi(v) .$$

So the bijection $\Phi$ carries the product $\cdot$ to the composition of the group $\Sigma$, and therefore $(\mathcal{R}, \cdot)$ is a group and $\Phi$ an isomorphism: for instance $\Phi((u \cdot v) \cdot w) = \Phi(u)\Phi(v)\Phi(w) = \Phi(u \cdot (v \cdot w))$ and $\Phi$ is injective, which gives the associative law; the identity is $\Phi^{-1}(\mathrm{id}) = [\,]$; and the inverse of $r$ is $\Phi^{-1}(\sigma_r^{-1}) = \Phi^{-1}(\sigma_{r^{-1}}) = r^{-1}$, the formal inverse, which is reduced.

For $g \in G_i$ we have $\Phi(\iota_i(g)) = \sigma_i(g)$: for $g \ne e$ because $\iota_i(g) = [(i, g)]$, and for $g = e$ because both sides are the identity. Since $\sigma_i$ and $\Phi^{-1}$ are homomorphisms, so is $\iota_i = \Phi^{-1} \circ \sigma_i$. It is injective, because the sequences $[(i, g)]$, $g \ne e$, are different from one another and from $[\,]$. For a reduced sequence $r = [(i_1, g_1), \dots, (i_k, g_k)]$,

$$\Phi\big(\iota_{i_1}(g_1) \cdots \iota_{i_k}(g_k)\big) = \sigma_{i_1}(g_1) \circ \cdots \circ \sigma_{i_k}(g_k) = \sigma_r = \Phi(r),$$

so $r$ is the product of its terms. Finally, if $u$ and $v$ are reduced and the last letter of $u$ and the first of $v$ belong to different factors (or one of them is empty), then $uv$ has no identity letter and no two neighbours of one factor, so it is reduced and $u \cdot v = \rho(uv) = uv$. $\blacksquare$

*Uses.* [[grp.foundations.symmetric-group-of-set]], [[grp.actions.action]], [[grp.free.words-over-an-alphabet]]; the group axioms of each $G_i$.
*Packaging.* Direct: an invariant of steps (the permutation $\sigma_w$) that can be read off a reduced sequence; the step $\sigma_r([\,]) = r$ is an induction on length. The group structure is carried over from a group of permutations ([[tech.act-on-normal-forms]]).

<!-- unit: kind=proof id=grp.free.free-product-normal-form.proof-diamond-lemma of=grp.free.free-product-normal-form check=attacked -->
**Proof B of statements 1 and 2 of the normal form theorem: two steps can always be rejoined.**

*Idea.* The steps (D) and (M) form a rewriting system in which every chain of steps stops. If two different steps are possible on one sequence, the two results can be brought together again: at once when the steps touch different letters, and by the laws of one factor when they overlap. The confluence lemma then gives one reduced form, and associativity of the product follows because both bracketings of $u \cdot v \cdot w$ are the reduced form of the one sequence $uvw$.

*Termination.* Each step shortens a sequence by exactly one letter, so there is no infinite chain of steps: the system is terminating in the sense of [[grp.free.rewriting-system]]. Its irreducible elements are the reduced sequences, by definition.

*Local confluence.* Let $w \to u_1$ and $w \to u_2$ be two steps. Call the *site* of a step the position of the identity letter it deletes, for (D), or the two neighbouring positions it merges, for (M). A step is determined by its kind and its site.

- *The sites are disjoint.* Then $w = p\, \alpha\, q\, \beta\, r$, where $\alpha$ and $\beta$ are the letters at the two sites, and the steps replace $\alpha$ by $\alpha'$ and $\beta$ by $\beta'$ (each of $\alpha'$, $\beta'$ is empty or one letter). So $u_1 = p\, \alpha'\, q\, \beta\, r$ and $u_2 = p\, \alpha\, q\, \beta'\, r$, and one further step on each gives the common sequence $p\, \alpha'\, q\, \beta'\, r$.
- *A deletion inside a merge.* The site of the (M) step is two neighbours $(i, g), (i, h)$ and the (D) step deletes one of them. If $g = e$ is deleted, the results are $(i, h)$ in place of the two letters, from (D), and $(i, eh) = (i, h)$, from (M). If $h = e$ is deleted, they are $(i, g)$ and $(i, ge) = (i, g)$. In both cases $u_1 = u_2$, by the identity law of $G_i$.
- *Two merges sharing one letter.* Then three neighbouring letters $(i, g), (i, h), (i, k)$ belong to one factor, and the results contain $(i, gh), (i, k)$ and $(i, g), (i, hk)$ in their place. One more (M) step on each gives $(i, (gh)k)$ and $(i, g(hk))$, which are the same letter by the associative law of $G_i$.
- *The same site.* Two (D) steps at one position are the same step, and so are two (M) steps at the same two positions; then $u_1 = u_2$.

Two sites that are not disjoint share a position, and the cases above list every way that can happen: a one-position site and a two-position site containing it; two two-position sites sharing one position; equal sites. (A merge may produce an identity letter, when $gh = e$. That is not an overlap: it only means that a (D) step is possible afterwards.) So the system is locally confluent.

*Statement 1.* By the confluence lemma [[grp.free.confluence-lemma]], every sequence has exactly one irreducible form, which is statement 1.

*Statement 2.* If $p \to^\ast p'$ then $p\,q \to^\ast p'\,q$ and $q\,p \to^\ast q\,p'$, since a step on a subword is a step on the word. So $\rho(p)\, q$ is reached from $pq$ by steps, and then $\rho(\rho(p)\, q)$ is a reduced sequence reached from $pq$; by statement 1,

$$\rho(\rho(p)\, q) = \rho(pq), \qquad \text{and likewise} \qquad \rho(p\, \rho(q)) = \rho(pq) . \qquad (\ast)$$

For reduced $u, v, w$ this gives $(u \cdot v) \cdot w = \rho(\rho(uv)\, w) = \rho(uvw) = \rho(u\, \rho(vw)) = u \cdot (v \cdot w)$. The empty sequence is an identity because $\rho([\,]\,u) = \rho(u) = u$ for reduced $u$. For a reduced $u = [a_1, \dots, a_k]$ with $a_m = (i_m, g_m)$, the sequence $u\,u^{-1}$ has the neighbours $(i_k, g_k), (i_k, g_k^{-1})$ in the middle; merging them gives $(i_k, e)$, deleting it brings $(i_{k-1}, g_{k-1})$ next to $(i_{k-1}, g_{k-1}^{-1})$, and so on: after $2k$ steps the empty sequence is reached. So $u \cdot u^{-1} = [\,]$, and in the same way $u^{-1} \cdot u = [\,]$. Hence the reduced sequences form a group.

For $g, h \in G_i$: $\iota_i(g) = \rho([(i, g)])$ whether or not $g = e$, so by $(\ast)$ twice and one (M) step, $\iota_i(g) \cdot \iota_i(h) = \rho([(i, g), (i, h)]) = \rho([(i, gh)]) = \iota_i(gh)$. So $\iota_i$ is a homomorphism, injective as in Proof A. For a reduced $r = [a_1, \dots, a_k]$, repeated use of $(\ast)$ gives $\iota_{i_1}(g_1) \cdots \iota_{i_k}(g_k) = \rho([a_1, \dots, a_k]) = r$. The last claim of statement 2 is proved as in Proof A. $\blacksquare$

*Uses.* [[grp.free.rewriting-system]], [[grp.free.confluence-lemma]]; the identity and associative laws of each $G_i$.
*Packaging.* Local confluence by cases on how two sites meet, then the confluence lemma (itself a well-founded induction); associativity as a chain of equalities ([[tech.diamond-lemma]]).

**Comparing Proofs A and B.** They have different ideas. Proof A finds an invariant: a permutation $\sigma_w$ that steps do not change and from which the reduced sequence can be read. It needs no earlier result, and it gives more than uniqueness: the group of reduced sequences appears as a group of permutations, so its associative law costs nothing. Proof B looks only at the steps. It uses the confluence lemma, and then has to prove the group laws by hand, though each is short. What Proof B shows that A hides is exactly where the group laws of the factors enter: the identity law rejoins a deletion with a merge, and the associative law rejoins two merges. The same two laws are what make $\sigma_i$ an action in Proof A.

Both are the proofs of [[grp.free.reduced-words]] carried from letters to factors. In [[grp.free.reduced-words.proof-van-der-waerden-action]] a letter is put in front or cancels the first letter; here an element of $G_i$ is put in front, combines with the first term, or cancels it, and writing a reduced sequence as $\langle h; r \rangle$ turns the three cases into one multiplication. In [[grp.free.reduced-words.proof-diamond-lemma]] two overlapping deletions give equal words outright; here two overlapping merges give different sequences that need one more step each. Proof B generalises further: for a terminating rewriting system, checking that every overlap can be rejoined proves uniqueness of irreducible forms. Proof A generalises to free products with a subgroup amalgamated, where a set to act on is still easy to write down; that is outside this lesson.

<!-- unit: kind=proof id=grp.free.free-product-normal-form.proof-evaluate-sequences of=grp.free.free-product-normal-form check=attacked -->
**Proof of statements 3, 4 and 5 of the normal form theorem: evaluate the sequences.**

*Idea.* Send a sequence to the product of the images of its letters. Neither kind of step changes that product, because each $f_i$ is a homomorphism; so evaluating respects the product of reduced sequences. Statements 4 and 5 then follow from the uniqueness of free products.

This proof uses statements 1 and 2, by either proof.

*Statement 3.* Let $f_i \colon G_i \to K$ be homomorphisms. For any sequence $w = [(i_1, g_1), \dots, (i_n, g_n)]$ put $\mathrm{val}(w) = f_{i_1}(g_1) \cdots f_{i_n}(g_n)$, and $\mathrm{val}([\,]) = e$. Then $\mathrm{val}(uv) = \mathrm{val}(u)\, \mathrm{val}(v)$. A step (D) deletes a letter $(i, e)$, whose value is $f_i(e) = e$; a step (M) replaces letters of values $f_i(g), f_i(h)$ by one of value $f_i(gh) = f_i(g) f_i(h)$. So steps do not change the value, and $\mathrm{val}(w) = \mathrm{val}(\rho(w))$ for every sequence $w$. Let $f$ be $\mathrm{val}$ restricted to reduced sequences; this is the formula of statement 3. For reduced $u$, $v$,

$$f(u \cdot v) = \mathrm{val}(\rho(uv)) = \mathrm{val}(uv) = \mathrm{val}(u)\, \mathrm{val}(v) = f(u)\, f(v),$$

so $f$ is a homomorphism. For $g \in G_i$, $f(\iota_i(g)) = \mathrm{val}(\rho([(i, g)])) = \mathrm{val}([(i, g)]) = f_i(g)$. If $f'$ is another homomorphism with $f' \circ \iota_i = f_i$ for all $i$, then $f$ and $f'$ agree on every $\iota_i(G_i)$; these sets generate the group by statement 2, so $f = f'$ ([[grp.foundations.check-on-generators]]).

*Statement 4.* Write $W = \ast_i\, G_i$. By statement 3 and [[grp.free.free-product-unique]], there is an isomorphism $\theta \colon W \to P$ with $\theta \circ \iota_i = j_i$ for all $i$. So $j_i$ is injective, being the composite of the injective maps $\iota_i$ and $\theta$. For a reduced sequence $r = [(i_1, g_1), \dots, (i_k, g_k)]$, statement 2 gives $\theta(r) = \theta(\iota_{i_1}(g_1)) \cdots \theta(\iota_{i_k}(g_k)) = j_{i_1}(g_1) \cdots j_{i_k}(g_k)$. Since $\theta$ is a bijection from the set of reduced sequences to $P$, every element of $P$ is such a product for exactly one reduced sequence.

*Statement 5.* Suppose $f \colon W \to K$ is bijective, hence an isomorphism. Given homomorphisms $h_i \colon G_i \to L$ into a group $L$, let $h \colon W \to L$ be induced by them. Then $h \circ f^{-1} \colon K \to L$ satisfies $(h \circ f^{-1}) \circ f_i = h \circ f^{-1} \circ f \circ \iota_i = h \circ \iota_i = h_i$. If $k \colon K \to L$ also has $k \circ f_i = h_i$ for all $i$, then $(k \circ f) \circ \iota_i = h_i$, so $k \circ f = h$ by the uniqueness in statement 3, and $k = h \circ f^{-1}$. So $(K, (f_i))$ is a free product. Conversely, if $(K, (f_i))$ is a free product, then by [[grp.free.free-product-unique]] the only homomorphism $\theta \colon W \to K$ with $\theta \circ \iota_i = f_i$ is an isomorphism; $f$ is such a homomorphism, so $f = \theta$ is bijective.

It remains to say when $f$ is bijective. Its image is a subgroup of $K$ containing every $f_i(G_i)$, and every value of $f$ is a product of elements of these sets; so the image is the subgroup they generate, and $f$ is onto exactly when (a) holds. A homomorphism is injective exactly when its kernel is trivial ([[grp.homs.injective-iff-trivial-kernel]]), and the kernel of $f$ is trivial exactly when no reduced sequence other than $[\,]$ has value $e$, which is (b). $\blacksquare$

*Uses.* Statements 1 and 2; [[grp.free.free-product-unique]], [[grp.foundations.check-on-generators]], [[grp.homs.injective-iff-trivial-kernel]].
*Packaging.* Direct: an explicit formula, uniqueness on generators, then transport along the isomorphism of [[grp.free.free-product-unique]]. It follows [[grp.free.universal-property.proof-evaluate-words]] step for step.

<!-- unit: kind=proof id=grp.free.free-product-presentation.proof-check-the-universal-property-of-the-union of=grp.free.free-product-presentation check=attacked -->
**Proof of the presentation theorem: check the universal property of the union.**

*Idea.* By von Dyck's theorem, a homomorphism out of $P$ is a choice of images for all the generators such that all the relators hold; because each relator involves the generators of one $G_i$ only, that is the same as one homomorphism out of each $G_i$.

For a word $w$ in $X_i$ write $\tilde w$ for its value in $G_i$ and $\bar w$ for its value in $P$.

*The maps $j_i$.* Apply [[grp.free.von-dyck]] to $G_i = \langle X_i \mid R_i \rangle$ and the map $X_i \to P$, $x \mapsto \bar x$. The value of a relator $r \in R_i$ under this map is $\bar r$, which is $e$ because $r$ is one of the relators of $P$ ([[grp.free.presentation-is-largest-model]], statement 2). So there is exactly one homomorphism $j_i \colon G_i \to P$ with $j_i(\tilde x) = \bar x$ for $x \in X_i$, and $j_i(\tilde w) = \bar w$ for every word $w$ in $X_i$.

*Existence of the induced map.* Let $f_i \colon G_i \to K$ be homomorphisms. Each symbol $x$ of $X = \bigcup_i X_i$ lies in exactly one $X_i$, because the sets are pairwise disjoint; define $\varphi \colon X \to K$ by $\varphi(x) = f_i(\tilde x)$ for $x \in X_i$. Let $r \in R_i$. The value of $r$ under $\varphi$ involves only symbols of $X_i$, and it equals $f_i(\tilde r)$, because a homomorphism sends the value of a word to the value of the word at the images ([[grp.free.von-dyck]], statement 2, for $f_i$). Since $\tilde r = e$ in $G_i$, this value is $e$. So every relator of $P$ has value $e$ under $\varphi$, and von Dyck's theorem gives a homomorphism $f \colon P \to K$ with $f(\bar x) = \varphi(x)$ for all $x \in X$. For $x \in X_i$, $f(j_i(\tilde x)) = f(\bar x) = \varphi(x) = f_i(\tilde x)$. So $f \circ j_i$ and $f_i$ agree on the elements $\tilde x$, which generate $G_i$ ([[grp.free.presentation-is-largest-model]], statement 1); hence $f \circ j_i = f_i$ ([[grp.foundations.check-on-generators]]).

*Uniqueness.* If $f' \colon P \to K$ has $f' \circ j_i = f_i$ for all $i$, then $f'(\bar x) = f'(j_i(\tilde x)) = f_i(\tilde x) = \varphi(x)$ for every $x \in X$, so $f' = f$ by the uniqueness in von Dyck's theorem. So $(P, (j_i))$ is a free product. By [[grp.free.free-product-unique]] it is isomorphic to $\ast_i\, G_i$ by the isomorphism carrying $\bar x$ to $\iota_i(\tilde x)$.

*Consequence (a).* The group $\langle X \mid \ \rangle$ is $F(X)$ modulo the trivial subgroup, and the quotient map $F(X) \to \langle X \mid \ \rangle$ is an isomorphism carrying $x$ to $\bar x$. So the theorem with $R = S = \emptyset$, together with the remark on isomorphic factors under (b) below, says that $F(X \cup Y)$, with the homomorphisms $F(X) \to F(X \cup Y)$ and $F(Y) \to F(X \cup Y)$ that are the identity on symbols, is a free product of $F(X)$ and $F(Y)$. With one-element sets $X_x = \lbrace x \rbrace$ for $x \in X$ it says that $F(X)$ is a free product of the groups $F(\lbrace x \rbrace)$, each infinite cyclic by [[grp.free.cyclic-and-abelian-presentations]], statement 2. This is the theorem for a family; no iteration over two factors at a time is used, and $X$ may be infinite.

*Consequence (b).* $C_m \cong \langle a \mid a^m \rangle$ and $\mathbb{Z} \cong \langle b \mid \ \rangle$ by [[grp.free.cyclic-and-abelian-presentations]]. If $\theta_i \colon G_i \to G_i'$ are isomorphisms and $(P, (j_i))$ is a free product of the $G_i'$, then $(P, (j_i \circ \theta_i))$ is a free product of the $G_i$: a family $f_i$ out of the $G_i$ corresponds to the family $f_i \circ \theta_i^{-1}$ out of the $G_i'$, and $f \circ j_i = f_i \circ \theta_i^{-1}$ exactly when $f \circ j_i \circ \theta_i = f_i$. So the theorem for $\langle a \mid a^m \rangle$ and $\langle b \mid b^n \rangle$ gives (b).

*Consequence (c).* Each $G_i$ has a presentation ([[grp.free.every-group-a-quotient]]). Replacing each symbol $x$ of the $i$-th presentation by the pair $(i, x)$ makes the sets of symbols pairwise disjoint without changing the groups presented. The theorem and the remark under (b) then give a free product of the family. $\blacksquare$

*Uses.* [[grp.free.von-dyck]], [[grp.free.presentation-is-largest-model]], [[grp.foundations.check-on-generators]], [[grp.free.free-product-unique]], [[grp.free.cyclic-and-abelian-presentations]], [[grp.free.every-group-a-quotient]].
*Packaging.* Direct: the universal property is verified, and uniqueness of free products does the identification ([[tech.universal-property-uniqueness]]). Only one proof is given. A second would define mutually inverse homomorphisms between $P$ and the group of reduced sequences on generators; it rests on the same two facts (von Dyck's theorem one way, the universal property of the free product the other way), so it is the same idea in other packaging.

<!-- unit: kind=proof id=grp.free.free-product-factors-embed.proof-retract-onto-a-factor of=grp.free.free-product-factors-embed check=attacked -->
**Proof A of the theorem on the factors: map back onto a factor.**

*Idea.* The identity of $G$ and the trivial homomorphism of $H$ are a pair of homomorphisms into $G$, so they combine to a homomorphism $P \to G$ that undoes $j_G$. A map with a left inverse is injective, and everything else is read off from this one homomorphism.

*Statement 1.* The universal property of $P$, applied to $K = G$, $f_G = \mathrm{id}_G$ and $f_H$ the trivial homomorphism $h \mapsto e$, gives exactly one $r_G \colon P \to G$ with $r_G \circ j_G = \mathrm{id}_G$ and $r_G \circ j_H$ trivial. If $j_G(g) = j_G(g')$ then $g = r_G(j_G(g)) = r_G(j_G(g')) = g'$; so $j_G$ is injective. Every $g \in G$ is $r_G(j_G(g))$; so $r_G$ is onto. In $G \ast H$ the formula of statement 3 of the normal form theorem gives $r_G$ on a reduced sequence as the product of the values of its letters, which are $g$ for a letter $g$ of $G$ and $e$ for a letter of $H$.

*Statement 2.* Let $z = j_G(g) = j_H(h)$. Then $g = r_G(j_G(g)) = r_G(j_H(h)) = e$, so $z = j_G(e) = e$.

*Statement 3.* Let $N$ be the normal closure of $j_H(H)$ in $P$, and $q \colon P \to P/N$ the quotient map. The kernel of $r_G$ is a normal subgroup containing $j_H(H)$, so it contains $N$. Hence $r_G$ induces a homomorphism $\bar r \colon P/N \to G$ with $\bar r \circ q = r_G$ ([[grp.homs.quotient-universal-property]]). Consider $q \circ j_G \colon G \to P/N$. First, $\bar r \circ (q \circ j_G) = r_G \circ j_G = \mathrm{id}_G$. Second, $q \circ j_G$ is onto: $P$ is generated by $j_G(G) \cup j_H(H)$ ([[grp.free.free-product-unique]], statement 2), so $P/N$ is generated by $q(j_G(G)) \cup q(j_H(H))$; the second set is $\lbrace e \rbrace$ because $j_H(H) \subseteq N$, and the first is the image of the homomorphism $q \circ j_G$, a subgroup; so that image is all of $P/N$. A map that is onto and has a left inverse is a bijection, and its left inverse is its inverse; so $\bar r$ is a bijection. In particular $\bar r$ is injective, which says that $r_G(z) = e$ only if $q(z) = e$, that is, $\ker r_G \subseteq N$. So $\ker r_G = N$, and $\bar r \colon P/N \to G$ is an isomorphism.

*Statement 4.* The homomorphisms $g \mapsto (g, e)$ and $h \mapsto (e, h)$ into $G \times H$ induce exactly one $\pi$ with the stated property. Let $p_G \colon G \times H \to G$ be the projection. Then $p_G \circ \pi$ is a homomorphism $P \to G$ with $p_G \pi j_G = \mathrm{id}_G$ and $p_G \pi j_H$ trivial, so $p_G \circ \pi = r_G$ by the uniqueness in statement 1; likewise for $H$. So $\pi(z) = (r_G(z), r_H(z))$. It is onto because $(g, h) = (g, e)(e, h) = \pi(j_G(g)\, j_H(h))$. For the commutator $c = j_G(g)\, j_H(h)\, j_G(g)^{-1} j_H(h)^{-1}$ we get $\pi(c) = (g, e)(e, h)(g^{-1}, e)(e, h^{-1}) = (e, e)$. That $c \ne e$ when $g \ne e \ne h$ needs the normal form: by statement 4 of [[grp.free.free-product-normal-form]], $c$ is the product belonging to the reduced sequence $[g, h, g^{-1}, h^{-1}]$ of length $4$, and only the empty sequence gives $e$. $\blacksquare$

*Uses.* [[grp.free.free-product]], [[grp.free.free-product-unique]], [[grp.homs.quotient-universal-property]], [[grp.cosets.normal-closure]], [[grp.products.direct-product]]; for the last sentence of statement 4, [[grp.free.free-product-normal-form]].
*Packaging.* Direct; each statement is a consequence of the existence and uniqueness of one induced homomorphism ([[tech.retract-onto-a-factor]]).

<!-- unit: kind=proof id=grp.free.free-product-factors-embed.proof-read-off-the-normal-form of=grp.free.free-product-factors-embed check=attacked -->
**Proof B of statements 1 to 3 of the theorem on the factors, in $G \ast H$: read them off the reduced sequences.**

*Idea.* In the group of reduced sequences the factors are the sequences of length at most $1$, and a sequence determines its terms. So injectivity and trivial intersection are visible, and the kernel of $r_G$ can be found by moving the terms from $G$ to the front.

By [[grp.free.free-product-unique]] it is enough to treat $P = G \ast H$. *Statements 1 and 2.* $\iota_G(g) = [g]$ for $g \ne e$: different elements give different sequences, none of them empty, so $\iota_G$ is injective. A sequence of length $1$ whose letter belongs to $G$ is not a sequence whose letter belongs to $H$, so $\iota_G(G) \cap \iota_H(H) = \lbrace [\,] \rbrace$. The map $r_G$, "multiply the terms from $G$", is a homomorphism by statement 3 of the normal form theorem.

*Statement 3.* Let $N$ be the normal closure of $\iota_H(H)$; as before $N \subseteq \ker r_G$. We show by induction on the length $k$ of a reduced sequence $z$ that $z \in \iota_G(r_G(z)) \cdot N$. For $k = 0$: $z = [\,] = \iota_G(e) \cdot e$ and $r_G(z) = e$. Let $z = [x]\, z'$ with $z'$ reduced of length $k - 1$, so $z = [x] \cdot z'$ and, by induction, $z' = \iota_G(g') \cdot n'$ with $g' = r_G(z')$ and $n' \in N$. If $x$ is a letter of $G$, then $z = \iota_G(x g') \cdot n'$ and $r_G(z) = x g'$. If $x$ is a letter of $H$, then

$$z = [x] \cdot \iota_G(g') \cdot n' = \iota_G(g') \cdot \big(\iota_G(g')^{-1} \cdot [x] \cdot \iota_G(g')\big) \cdot n',$$

the bracket is a conjugate of an element of $\iota_H(H)$, so it lies in $N$, and $r_G(z) = g'$. This proves the claim. If now $r_G(z) = e$ then $z \in \iota_G(e) \cdot N = N$. So $\ker r_G = N$. $\blacksquare$

*Uses.* [[grp.free.free-product-normal-form]], [[grp.cosets.normal-closure]].
*Packaging.* Direct, with an induction on the length of a reduced sequence for statement 3.

**Comparing Proofs A and B.** Proof A uses only the universal property, so it applies to a free product however it was obtained, for instance to $\langle X \cup Y \mid R \cup S \rangle$, where it shows that $\langle X \mid R \rangle$ embeds without any normal form for the larger group. It also carries over word for word to other constructions with a universal property of the same shape. Proof B needs the normal form and gives a picture in return: every element is an element of $G$ times a product of conjugates of elements of $H$. Only the normal form can show that an element is *not* the identity, which is why the last claim of statement 4 is beyond Proof A.

<!-- unit: kind=proof id=grp.free.torsion-in-free-products.proof-cyclically-reduce-the-sequence of=grp.free.torsion-in-free-products check=attacked -->
**Proof of the theorem on elements of finite order: cyclically reduce the sequence.**

*Idea.* If the two ends of a reduced sequence belong to one factor, conjugating by the first term brings them together and shortens the sequence. When that is no longer possible, either the sequence has length at most $1$ and lies in a factor, or its ends belong to different factors, and then its powers are reduced as written and grow in length.

Write $x \cdot y$ for the product in $P$ and identify $g \in G_i$, $g \ne e$, with $\iota_i(g) = [(i, g)]$.

*Statement 1.* By induction on the length $k$ of the reduced sequence $w = [a_1, \dots, a_k]$. If $w$ is cyclically reduced, take $u = [\,]$ and $c = w$. Otherwise $k \ge 2$ and $a_1 = (i, g)$, $a_k = (i, h)$ belong to the same factor; since neighbours in $w$ belong to different factors, $k \ge 3$, and neither $a_2$ nor $a_{k-1}$ is a letter of $G_i$. Put $x = [a_1]$. Then

$$x^{-1} \cdot w \cdot x = \rho\big([(i, g^{-1}), (i, g), a_2, \dots, a_{k-1}, (i, h), (i, g)]\big) .$$

Merging the first two letters gives $(i, e)$, which is deleted. Merging the last two gives $(i, hg)$. If $hg = e$ it is deleted and $[a_2, \dots, a_{k-1}]$ remains, a subword of $w$, so reduced, of length $k - 2$. If $hg \ne e$, the sequence $[a_2, \dots, a_{k-1}, (i, hg)]$ remains; it has no identity letter, and its new pair of neighbours is $a_{k-1}, (i, hg)$, of different factors; so it is reduced, of length $k - 1$. In both cases $w' = x^{-1} \cdot w \cdot x$ is shorter than $w$. By induction $w' = u' \cdot c \cdot u'^{-1}$ with $c$ cyclically reduced and no longer than $w'$, and then $w = (x \cdot u') \cdot c \cdot (x \cdot u')^{-1}$.

The second case has no counterpart in a free group: the ends combine without cancelling, and the sequence loses one letter, not two.

*Statement 2.* Let $c = [a_1, \dots, a_k]$ be cyclically reduced with $k \ge 2$. The concatenation of $n$ copies of $c$ has no identity letter; two neighbours inside one copy belong to different factors because $c$ is reduced; and the neighbours at a junction are $a_k, a_1$, which belong to different factors because $c$ is cyclically reduced. So the concatenation is reduced. By statement 2 of [[grp.free.free-product-normal-form]] and induction on $n$, $c^n = c^{n-1} \cdot c$ is this concatenation, of length $nk \ge 2$. It is not the empty sequence, so $c^n \ne e$ for all $n \ge 1$.

*Statement 3.* Let $w = u \cdot c \cdot u^{-1}$ as in statement 1. Then $w^n = u \cdot c^n \cdot u^{-1}$, so $w^n = e$ exactly when $c^n = e$, and $w$ and $c$ have the same order. If $c$ has length at least $2$, the order is infinite by statement 2. If $c = [(i, g)]$ has length $1$, then $c = \iota_i(g)$ has the order of $g$, because $\iota_i$ is an injective homomorphism. If $c = [\,]$ then $w=e$ and has order $1$. Thus a non-identity element has finite order exactly when it is conjugate to a non-identity $\iota_i(g)$ with $g$ of finite order, and the orders agree.

*Statement 4.* $\iota_i(g) \cdot \iota_j(h) = [(i, g), (j, h)]$ is reduced, of length $2$, with ends in different factors. By statement 2 it has infinite order, and a group with an element of infinite order is infinite.

*Statement 5.* Let $z \ne e$, $z = [a_1, \dots, a_k]$ with $k \ge 1$, and let $a_1$ be a letter of $G_i$. At least two factors are not trivial, so there is $j \ne i$ and $h \in G_j$ with $h \ne e$; put $y = [(j, h)]$. Then $y \cdot z = [(j, h), a_1, \dots, a_k]$, reduced because $j \ne i$, of length $k + 1$, with first letter $(j, h)$. If $a_k$ is not a letter of $G_j$, then $z \cdot y = [a_1, \dots, a_k, (j, h)]$ has first letter $a_1 \ne (j, h)$. If $a_k = (j, h')$, then $z \cdot y$ is $[a_1, \dots, a_{k-1}, (j, h'h)]$ or $[a_1, \dots, a_{k-1}]$, of length at most $k$. In both cases $z \cdot y \ne y \cdot z$. So no element other than $e$ is central. $\blacksquare$

*Uses.* [[grp.free.free-product-normal-form]], [[grp.free.cyclically-reduced-sequence]].
*Packaging.* Statement 1 by induction on length; the rest direct ([[tech.cyclically-reduce-first]]). It is the proof [[grp.free.free-groups-torsion-free.proof-powers-of-a-cyclically-reduced-word]] with one new case and one new outcome: a cyclically reduced element of length $1$ can have finite order. Only one proof is given. A second, by letting $P$ act on a tree and showing that a finite subgroup fixes a vertex, needs the tree of a free product, which this lesson does not build; the free-group version of that idea is [[grp.free.free-groups-torsion-free.proof-finite-order-fixes-a-point-of-a-tree]].

<!-- unit: kind=proof id=grp.free.infinite-dihedral-as-free-product.proof-compare-presentations of=grp.free.infinite-dihedral-as-free-product check=attacked -->
**Proof A of the theorem on $C_2 \ast C_2$: compare presentations.**

*Idea.* $C_2$ is $\langle s \mid s^2 \rangle$. Putting two presentations side by side presents the free product, and $\langle s, t \mid s^2, t^2 \rangle$ is already known to be $D_\infty$.

*Statement 1.* By [[grp.free.cyclic-and-abelian-presentations]], statement 1, $\langle s \mid s^2 \rangle \cong C_2$ by $\bar s \mapsto s$, and the same for $t$. By [[grp.free.free-product-presentation]] and the remark on isomorphic factors in its proof, $Q = \langle s, t \mid s^2, t^2 \rangle$ with the homomorphisms $C_2 \to Q$, $s \mapsto \bar s$ and $t \mapsto \bar t$, is a free product of the two copies of $C_2$. By [[grp.free.infinite-dihedral-presentation]], statement 1, there is an isomorphism $\psi \colon Q \to D_\infty$ with $\bar s \mapsto \rho_0$, $\bar t \mapsto \rho_1$. Composing the canonical maps of $Q$ with $\psi$ shows that $D_\infty$ with $s \mapsto \rho_0$, $t \mapsto \rho_1$ is a free product of the two copies of $C_2$ (it has the universal property because $Q$ does and $\psi$ is an isomorphism). By statement 5 of [[grp.free.free-product-normal-form]], the induced homomorphism $P \to D_\infty$ is bijective.

*Statement 2.* The only non-identity letters are $s$ (of the first factor) and $t$ (of the second), so a reduced sequence is a word in $s$ and $t$ in which neighbours differ. By statement 4 of [[grp.free.torsion-in-free-products]], $st$ has infinite order. The homomorphisms $C_2 \to C_2$ that are the identity on each copy (sending $s$ and $t$ to the generator) induce a homomorphism $\varepsilon \colon P \to C_2$, which sends a reduced sequence to the generator raised to its length; so $\ker \varepsilon$ is the set of elements of even length, a normal subgroup, of index $2$ because $\varepsilon$ is onto ([[grp.homs.first-isomorphism]]). An alternating word of even length $2k \ge 2$ is $(st)^k$ if it begins with $s$ and $(ts)^k$ if it begins with $t$, and $ts = t^{-1} s^{-1} = (st)^{-1}$. So $\ker \varepsilon = \langle st \rangle$. Also $s \cdot (st) \cdot s^{-1} = s\,s\,t\,s = ts = (st)^{-1}$. An alternating word of odd length $2k + 1$ reads the same backwards (its first and last letters are equal, and so on inwards), so it is $v\, x\, v^{-1}$ with $x$ its middle letter and $v$ its first $k$ letters, because the formal inverse of $v$ is $v$ reversed. It is a conjugate of $x$, so it has order $2$. An element of even length is a power of $st$, of infinite order or equal to $e$. So the elements of order $2$ are exactly those of odd length. $\blacksquare$

*Uses.* [[grp.free.cyclic-and-abelian-presentations]], [[grp.free.free-product-presentation]], [[grp.free.infinite-dihedral-presentation]], [[grp.free.free-product-normal-form]], [[grp.free.torsion-in-free-products]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct: three known isomorphisms composed.

<!-- unit: kind=proof id=grp.free.infinite-dihedral-as-free-product.proof-reflections-play-ping-pong of=grp.free.infinite-dihedral-as-free-product check=attacked,script -->
**Proof B of statement 1: two reflections throw a point back and forth.**

*Idea.* Let $s$ act on the line as $x \mapsto -x$ and $t$ as $x \mapsto 1 - x$. The first sends everything to the right of $\tfrac12$ to the left of $0$; the second sends everything to the left of $0$ to the right of $\tfrac12$. A point between, such as $\tfrac13$, is thrown out by the first letter applied and can never come back while the letters alternate. So no non-empty alternating word acts as the identity.

*The induced homomorphism is onto.* $\rho_0^2 = \rho_1^2 = \tau_0$, so $s \mapsto \rho_0$ and $t \mapsto \rho_1$ define homomorphisms $C_2 \to D_\infty$; let $f \colon P \to D_\infty$ be induced by them. From the composition rules of [[grp.free.infinite-dihedral-presentation]], $\rho_1 \rho_0 = \tau_1$, so the image of $f$ contains $\tau_n = \tau_1^n$ and $\rho_n = \tau_n \rho_0$ for all $n \in \mathbb{Z}$. So $f$ is onto.

*An action on $\mathbb{Q}$.* The maps $\alpha(x) = -x$ and $\beta(x) = 1 - x$ are permutations of $\mathbb{Q}$ with $\alpha^2 = \beta^2 = \mathrm{id}$. So $s \mapsto \alpha$, $t \mapsto \beta$ induce a homomorphism $F \colon P \to \mathrm{Sym}(\mathbb{Q})$. Every $F(w)$ is a composite of copies of $\alpha$ and $\beta$, hence a map $x \mapsto mx + c$ with $m \in \lbrace 1, -1 \rbrace$ and $c \in \mathbb{Z}$ (such maps are closed under composition). It maps $\mathbb{Z}$ to $\mathbb{Z}$, and its restriction to $\mathbb{Z}$ is $f(w)$: restriction is compatible with composition, and the restrictions of $\alpha$ and $\beta$ are $\rho_0$ and $\rho_1$. A map $x \mapsto mx + c$ that is the identity on $\mathbb{Z}$ has $c = 0$ (look at $x = 0$) and $m = 1$ (look at $x = 1$). So if $f(w)$ is the identity of $\mathbb{Z}$, then $F(w)$ is the identity of $\mathbb{Q}$.

*The game.* Let $A = \lbrace x \in \mathbb{Q} : x < 0 \rbrace$ and $B = \lbrace x \in \mathbb{Q} : x > \tfrac12 \rbrace$, and $p = \tfrac13$, which lies in neither. Then:

- $\alpha(B) \subseteq A$, since $x > \tfrac12$ gives $-x < -\tfrac12 < 0$; and $\alpha(p) = -\tfrac13 \in A$;
- $\beta(A) \subseteq B$, since $x < 0$ gives $1 - x > 1 > \tfrac12$; and $\beta(p) = \tfrac23 \in B$.

Let $w = [a_1, \dots, a_k]$ be a non-empty reduced sequence, an alternating word, and put $p_m = F([a_m, \dots, a_k])(p)$ for $1 \le m \le k$. We claim $p_m \in A$ if $a_m = s$ and $p_m \in B$ if $a_m = t$, by downward induction on $m$. For $m = k$ this is $\alpha(p) \in A$ and $\beta(p) \in B$. For $m < k$: $p_m$ is $\alpha(p_{m+1})$ or $\beta(p_{m+1})$. If $a_m = s$ then $a_{m+1} = t$, so $p_{m+1} \in B$ and $p_m = \alpha(p_{m+1}) \in A$. If $a_m = t$ then $a_{m+1} = s$, so $p_{m+1} \in A$ and $p_m = \beta(p_{m+1}) \in B$. Hence $F(w)(p) = p_1 \in A \cup B$, and $p \notin A \cup B$; so $F(w) \ne \mathrm{id}$, and therefore $f(w) \ne \mathrm{id}$.

So the kernel of $f$ is trivial, $f$ is injective ([[grp.homs.injective-iff-trivial-kernel]]), and with the first paragraph $f$ is an isomorphism. $\blacksquare$

*Uses.* [[grp.free.free-product-normal-form]] (statements 3 and 4: the induced homomorphisms, and the reduced sequences as the elements), [[grp.free.infinite-dihedral-presentation]] (only the group $D_\infty$ and its composition rules, not the presentation), [[grp.homs.injective-iff-trivial-kernel]].
*Packaging.* Direct, with a downward induction along the word ([[tech.play-ping-pong]]).

**Comparing Proofs A and B.** Proof A is bookkeeping: it uses the presentation theorem and the earlier determination of $\langle s, t \mid s^2, t^2 \rangle$, where the work was done by listing the values of all alternating words. Proof B uses neither. It needs the normal form theorem, to know that the elements of $P$ are the alternating words, and then a single picture: two regions of the line and a point outside both. It never computes the value of a word. That is the method that survives when values cannot be listed: with a set for each factor such that the non-identity elements of each factor throw the other sets into its own, the same game shows that subgroups of any group generate their free product ([[grp.free.ping-pong-for-free-products]]). Proof A, on the other hand, generalises to every pair of presented groups at once.

## Examples and false neighbours

<!-- unit: kind=example id=grp.free.eg-multiplying-reduced-sequences check=attacked,script -->
**Example (multiplying reduced sequences in $C_2 \ast C_3$ and in $\mathbb{Z} \ast C_2$).**

*$C_2 \ast C_3$.* Let $C_2 = \lbrace e, a \rbrace$ and $C_3 = \lbrace e, b, b^2 \rbrace$. A reduced sequence alternates between the letter $a$ and a letter from $\lbrace b, b^2 \rbrace$. There are $1, 3, 4, 6, 8, 12, 16$ reduced sequences of lengths $0, 1, \dots, 6$: after the first term, a term $a$ can be followed in two ways and a term $b$ or $b^2$ in one. Take $u = [a, b, a, b^2]$ and $v = [b, a, b]$. To find $u \cdot v$, concatenate and make steps, here always at the junction:

$$[a, b, a, b^2, b, a, b] \to [a, b, a, e, a, b] \to [a, b, a, a, b] \to [a, b, e, b] \to [a, b, b] \to [a, b^2] .$$

The first step merges $b^2, b$ into the identity letter of $C_3$, the second deletes it, the third merges $a, a$ into the identity letter of $C_2$, the fourth deletes it, and the fifth merges $b, b$ into $b^2$. That last merge does not cancel: the two letters combine into a non-identity letter and the sequence stops shrinking. So $u \cdot v = [a, b^2]$. The inverse of $u$ is its formal inverse $[b^{-2}, a^{-1}, b^{-1}, a^{-1}] = [b, a, b^2, a]$.

*$\mathbb{Z} \ast C_2$.* Write $\mathbb{Z}$ multiplicatively as $\lbrace x^n \rbrace$ and $C_2 = \lbrace e, c \rbrace$. A reduced sequence alternates between non-zero powers of $x$ and the letter $c$. For $u = [x^2, c, x^{-3}]$ and $v = [x^3, c, x]$:

$$u \cdot v:\ [x^2, c, x^{-3}, x^3, c, x] \to^\ast [x^2, c, c, x] \to^\ast [x^2, x] \to [x^3], \qquad v \cdot u = [x^3, c, x^3, c, x^{-3}] .$$

In $v \cdot u$ one merge, $x \cdot x^2 = x^3$, is made and nothing cancels. The lengths of $u \cdot v$ and $v \cdot u$ are $1$ and $5$: the length of a product is not determined by the lengths of the factors, and $u \cdot v \ne v \cdot u$.

<!-- unit: kind=example id=grp.free.eg-alternating-words-and-symmetries-of-the-integers check=attacked,script -->
**Example ($C_2 \ast C_2$ as alternating words and as symmetries of $\mathbb{Z}$).** With $C_2 = \lbrace e, s \rbrace$ and $C_2 = \lbrace e, t \rbrace$, the only non-identity letters are $s$ and $t$, so there are exactly two reduced sequences of each length $k \ge 1$: the alternating word of length $k$ beginning with $s$ and the one beginning with $t$. Under the isomorphism $s \mapsto \rho_0$, $t \mapsto \rho_1$ of [[grp.free.infinite-dihedral-as-free-product]], where $\rho_n(x) = n - x$ is the reflection of the line in the point $n/2$ and $\tau_n(x) = x + n$:

| Alternating word | Length | Its image |
|---|---|---|
| $(st)^k$ | $2k$ | $\tau_{-k}$ |
| $(ts)^k$ | $2k$ | $\tau_{k}$ |
| $(st)^k s$ | $2k+1$ | $\rho_{-k}$ |
| $(ts)^k t$ | $2k+1$ | $\rho_{k+1}$ |

In the first two rows take $k\ge 1$ and include the empty word separately for $\tau_0$. In the last two rows take $k\ge 0$. Thus each translation and each reflection appears exactly once. The word $sts$ is the reflection $\rho_{-1}$ in the point $-\tfrac12$: it is the conjugate of $t$, the reflection in $\tfrac12$, by $s$, the reflection in $0$, and $s$ carries $\tfrac12$ to $-\tfrac12$.

Following the point $\tfrac13$ through the word $ststs$, as in Proof B of that theorem (letters are applied from the right): $\tfrac13 \mapsto -\tfrac13 \mapsto \tfrac43 \mapsto -\tfrac43 \mapsto \tfrac73 \mapsto -\tfrac73$. After each $s$ the point is negative; after each $t$ it is greater than $\tfrac12$.

<!-- unit: kind=example id=grp.free.eg-free-groups-as-free-products check=attacked,script -->
**Example ($\mathbb{Z} \ast \mathbb{Z} = F_2$, and $F_m \ast F_n = F_{m+n}$).** Let the two copies of $\mathbb{Z}$ be $\lbrace x^n \rbrace$ and $\lbrace y^n \rbrace$. A reduced sequence in $\mathbb{Z} \ast \mathbb{Z}$ alternates between non-zero powers of $x$ and non-zero powers of $y$, such as $[x^2, y^{-1}, x]$. Writing each power out as a run of equal letters turns it into the reduced word $x\,x\,y^{-1}x$ of $F(x, y)$, and collecting the runs of a reduced word turns it back. Under this matching the product of reduced sequences is the product of reduced words: a merge $x^m, x^n \mapsto x^{m+n}$ is $\min(|m|, |n|)$ cancellations of inverse pairs when $m$ and $n$ have opposite signs and none when they have the same sign. This is consequence (a) of [[grp.free.free-product-presentation]] seen on normal forms.

In the same way $F(x_1, \dots, x_m) \ast F(y_1, \dots, y_n)$ is free on the $m + n$ symbols together, so $F_m \ast F_n \cong F_{m+n}$. The free product keeps what the direct product loses: $\mathbb{Z} \times \mathbb{Z}$ is abelian and is not a free group ([[grp.free.false-z-squared-is-free]]).

<!-- unit: kind=example id=grp.free.eg-homomorphisms-out-of-c2-c3 check=attacked,script -->
**Example (homomorphisms from $C_2 \ast C_3$ to $S_3$ and to $C_6$).** Keep $C_2 = \lbrace e, a \rbrace$ and $C_3 = \lbrace e, b, b^2 \rbrace$. A homomorphism out of $C_2 \ast C_3$ into a group $K$ is a pair: an element $x$ with $x^2 = e$ (the image of $a$) and an element $y$ with $y^3 = e$ (the image of $b$). No condition links $x$ and $y$.

*Into $S_3$.* The inclusion $a \mapsto (1\,2)$ and $b \mapsto (1\,2\,3)$ induce $f \colon C_2 \ast C_3 \to S_3$, which is onto because a transposition and a $3$-cycle generate $S_3$. It evaluates sequences: $f([a, b]) = (1\,2)(1\,2\,3) = (2\,3)$ and $f([a, b, a, b^2]) = (1\,2)(1\,2\,3)(1\,2)(1\,3\,2) = (1\,2\,3)$. Since $(2\,3)$ has order $2$, the element $[a, b, a, b] = [a, b]^2$ lies in the kernel of $f$. It is not the identity, and it has infinite order. So $f$ is far from injective: $S_3$ satisfies the extra relation $(ab)^2 = e$, and indeed $S_3 \cong D_3 \cong \langle a, b \mid a^2, b^3, (ab)^2 \rangle$ ([[grp.homs.d3-is-s3]]; [[grp.free.dihedral-presentation]], statement 1, with $n = 3$, $s = a$, $r = b$).

*Into $C_6 = \langle z \rangle$.* The pair $a \mapsto z^3$, $b \mapsto z^2$ induces $f' \colon C_2 \ast C_3 \to C_6$. It is onto, since $f'([a, b]) = z^5$ generates $C_6$. Here $f'([a, b, a, b^2]) = z^{3 + 2 + 3 + 4} = z^{12} = e$: the commutator of $a$ and $b$ is in the kernel, as it must be for an abelian target. The map $f'$ is the map $\pi$ onto $C_2 \times C_3 \cong C_6$ of [[grp.free.free-product-factors-embed]].

<!-- unit: kind=example id=grp.free.eg-finite-order-in-c2-c3 check=attacked,script -->
**Example (the elements of finite order in $C_2 \ast C_3$).** By [[grp.free.torsion-in-free-products]], an element of finite order other than $e$ is a conjugate of $a$ (order $2$) or of $b$ or $b^2$ (order $3$), and every other element except $e$ has infinite order. With two factors, a reduced sequence of even length $\ge 2$ is cyclically reduced, so it has infinite order. A reduced sequence of odd length $\ge 3$ has both ends in the same factor and is not cyclically reduced. In length $3$:

| Sequence | Conjugate by the first term | Order |
|---|---|---|
| $[a, b, a]$, $[a, b^2, a]$ | ends cancel; $[b]$, $[b^2]$ remain | $3$ |
| $[b, a, b^2]$, $[b^2, a, b]$ | ends cancel; $[a]$ remains | $2$ |
| $[b, a, b]$, $[b^2, a, b^2]$ | ends combine; $[a, b^2]$, $[a, b]$ remain | infinite |

For instance $b^{-1} \cdot [b, a, b] \cdot b = [a, b \cdot b] = [a, b^2]$, cyclically reduced of length $2$. Counting all reduced sequences by length (the script does this up to length $8$):

| Length | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Sequences | 1 | 3 | 4 | 6 | 8 | 12 | 16 | 24 |
| of order $2$ | 0 | 1 | 0 | 2 | 0 | 2 | 0 | 4 |
| of order $3$ | 0 | 2 | 0 | 2 | 0 | 4 | 0 | 4 |
| of infinite order | 0 | 0 | 4 | 2 | 8 | 6 | 16 | 16 |

There are infinitely many elements of order $2$ and of order $3$, none of any other finite order except $e$, and no element of order $6$, although $C_2 \times C_3$ has one.

<!-- unit: kind=example id=grp.free.eg-direct-product-is-not-a-free-product check=attacked,script -->
**Non-example (the direct product with its two inclusions is not a free product).** Let $G$ and $H$ be groups, and consider $G \times H$ with $j_G(g) = (g, e)$ and $j_H(h) = (e, h)$. If a homomorphism $f \colon G \times H \to K$ has $f \circ j_G = f_G$ and $f \circ j_H = f_H$, then for all $g, h$

$$f_G(g)\, f_H(h) = f\big((g, e)(e, h)\big) = f\big((e, h)(g, e)\big) = f_H(h)\, f_G(g) .$$

So only pairs with commuting images factor through $G \times H$. For $G = \lbrace e, s \rbrace$, $H = \lbrace e, t \rbrace$ and $K = S_3$, the pair $s \mapsto (1\,2)$, $t \mapsto (2\,3)$ does not factor: of the homomorphisms $V_4 \to S_3$, none sends $(s, e)$ to $(1\,2)$ and $(e, t)$ to $(2\,3)$. In general, if $G$ and $H$ are both non-trivial, the pair $\iota_G, \iota_H$ into $K = G \ast H$ does not factor, because $[g, h] \ne [h, g]$ for $g \ne e \ne h$. So $G \times H$ with these maps is a free product of $G$ and $H$ only if one factor is trivial.

If $H$ is trivial it is one: a pair $(f_G, f_H)$ then has $f_H$ trivial, and $f = f_G \circ p_G$ is the only homomorphism with $f(g, e) = f_G(g)$. So $G \ast \lbrace e \rbrace \cong G \cong G \times \lbrace e \rbrace$.

<!-- unit: kind=false-statement id=grp.free.false-free-product-of-finite-groups-is-finite check=attacked,script -->
**False: "the free product of two finite groups is finite."**

*Why it is tempting.* Direct products, semidirect products and quotients of finite groups are finite, and a free product of $G$ and $H$ is generated by a copy of $G$ and a copy of $H$. For a product of groups of orders $m$ and $n$ one expects order $mn$.

*Witness.* $C_2 \ast C_2$ with $C_2 = \lbrace e, s \rbrace$ and $C_2 = \lbrace e, t \rbrace$: the element $st$ has infinite order, since $(st)^n$ is the reduced sequence $[s, t, s, t, \dots, s, t]$ of length $2n$.

*Where the argument fails.* A group generated by finite subgroups $A$ and $B$ consists of products $a_1 b_1 a_2 b_2 \cdots$ of any length. It is finite of order at most $|A| \cdot |B|$ when every such product can be rewritten as a single $ab$, which needs a rule for moving elements of $B$ past elements of $A$. In a free product there is no such rule. By [[grp.free.torsion-in-free-products]], statement 4, the free product of two non-trivial groups is never finite.

<!-- unit: kind=false-statement id=grp.free.false-finite-order-elements-lie-in-the-factors check=attacked,script -->
**False: "every element of finite order in $G \ast H$ lies in $G$ or in $H$."**

*Why it is tempting.* The elements of $G$ and $H$ of finite order are the visible ones, and a reduced sequence of length at least $2$ looks as if its powers must keep growing.

*Witness.* In $C_2 \ast C_2$ the element $sts = [s, t, s]$ has length $3$, so it lies in neither factor, and $(sts)^2 = st(ss)ts = s(tt)s = ss = e$. It is $s\,t\,s^{-1}$, a conjugate of $t$.

*Where the argument fails.* Powers of $w$ are reduced as written only when the last and first letters of $w$ belong to different factors. For $[s, t, s]$ they belong to the same factor, and here they cancel. The true statement is [[grp.free.torsion-in-free-products]], statement 3: an element of finite order is *conjugate* to an element of a factor.

<!-- unit: kind=false-statement id=grp.free.false-free-product-is-direct-product check=attacked,script -->
**False: "$G \ast H$ is isomorphic to $G \times H$."**

*Why it is tempting.* Both contain a copy of $G$ and a copy of $H$ meeting only in $e$, and both are generated by the two copies. The notations are alike, and for sets the "sum" and the "product" of two finite sets differ only in size.

*Witnesses.* $C_2 \ast C_2$ is infinite and $C_2 \times C_2$ has order $4$. $\mathbb{Z} \ast \mathbb{Z} \cong F_2$ is not abelian ([[grp.free.free-group-small-rank]]) and $\mathbb{Z} \times \mathbb{Z}$ is.

*Where the argument fails.* In $G \times H$ the two copies commute: $(g, e)(e, h) = (e, h)(g, e)$. In $G \ast H$ they do not: $[g, h] \ne [h, g]$ for $g \ne e \ne h$. The canonical map $\pi \colon G \ast H \to G \times H$ is onto, and its kernel contains every commutator $[g, h, g^{-1}, h^{-1}]$ ([[grp.free.free-product-factors-embed]], statement 4).

*What is true.* If $H$ is trivial then $G \ast H \cong G \cong G \times H$ ([[grp.free.eg-direct-product-is-not-a-free-product]]). If $G$ and $H$ are both non-trivial, then $\pi$ is not injective, and no isomorphism of any kind exists in the following cases, which are proved in this lesson: when $G$ and $H$ are finite (then $G \times H$ is finite and $G \ast H$ is infinite), and when $G$ or $H$ has a non-trivial centre, for instance is abelian (then $G \times H$ has a non-trivial centre, as $Z(G \times H) = Z(G) \times Z(H)$, and $G \ast H$ has trivial centre by [[grp.free.torsion-in-free-products]], statement 5). That $G \ast H \not\cong G \times H$ for *all* non-trivial $G$ and $H$ is also true: [a theorem of Baer and Levi](https://discovery.ucl.ac.uk/id/eprint/1445592/1/U592916.pdf#page=84) says that no group is both a free product of two non-trivial groups and a direct product of two non-trivial groups. It is stated here without proof and is not used.

<!-- unit: kind=false-statement id=grp.free.false-subgroups-of-free-products-are-free-products-of-subgroups check=attacked,script -->
**False: "every subgroup of $G \ast H$ is the free product of a subgroup of $G$ and a subgroup of $H$."**

*Why it is tempting.* Subgroups of free groups are free ([[grp.free.nielsen-schreier]]), so one expects a subgroup of a free product to have the shape of the whole; and the subgroup generated by $A \le G$ and $B \le H$ inside $G \ast H$ really is a free product of $A$ and $B$, by statement 5 of [[grp.free.free-product-normal-form]], since a non-empty reduced sequence with terms in $A$ and $B$ is a non-empty reduced sequence of $G \ast H$.

*Witness.* In $C_2 \ast C_2$ the subgroup $\langle st \rangle$ is infinite cyclic. The subgroups of $C_2$ are $\lbrace e \rbrace$ and $C_2$, so the free products of a subgroup of the first factor and a subgroup of the second are, up to isomorphism, the trivial group, $C_2$ and $C_2 \ast C_2$. The first two are finite, and the third has an element of order $2$; an infinite cyclic group is none of these.

*Where the argument fails.* An element of a subgroup $S$ is a product of terms from $G$ and $H$, but the terms need not lie in $S$: $st \in \langle st \rangle$ while $s, t \notin \langle st \rangle$. So $S$ need not be generated by $S \cap G$ and $S \cap H$. The [Kurosh subgroup theorem](https://math.uchicago.edu/~kach/mathematics/theory.pdf#page=19) states: every subgroup of a free product is a free product of a free group and of groups each conjugate to a subgroup of a factor. It is stated here without proof and is not used. In the witness, $\langle st \rangle$ is the free part and no conjugate of a factor contributes.

<!-- unit: kind=false-statement id=grp.free.false-free-product-of-cyclic-groups-is-free check=attacked,script -->
**False: "a free product of cyclic groups is a free group."**

*Why it is tempting.* A free group of rank $n$ is a free product of $n$ cyclic groups ([[grp.free.free-product-presentation]], consequence (a)), and the word "free" appears on both sides.

*Witness.* $C_2 \ast C_3$ has an element of order $2$ and elements of order $3$, and a free group has no element of finite order other than $e$ ([[grp.free.free-groups-torsion-free]]).

*Where the argument fails.* Consequence (a) is about *infinite* cyclic groups. A free product of cyclic groups is free exactly when every non-trivial factor is infinite: if some factor is finite and non-trivial, the product has an element of finite order; if not, deleting the trivial factors (which changes nothing, by the universal property) leaves a free product of infinite cyclic groups.

<!-- unit: kind=false-statement id=grp.free.false-trivial-intersection-and-generation-suffice check=attacked,script -->
**False: "if a group $K$ is generated by subgroups $A$ and $B$ with $A \cap B = \lbrace e \rbrace$, then $K$, with the two inclusions, is a free product of $A$ and $B$."**

*Why it is tempting.* These are the properties of the factors proved in [[grp.free.free-product-factors-embed]] together with generation, and for direct products a short list of this kind is enough: if $A$ and $B$ generate $K$, meet only in $e$ and are both normal, then $K$ is their internal direct product and is isomorphic to $A \times B$ ([[grp.products.internal-direct-product]]).

*Witness.* $K = S_3$, $A = \langle (1\,2) \rangle$, $B = \langle (1\,2\,3) \rangle$: they generate $S_3$ and meet in $\lbrace e \rbrace$. But $A \ast B \cong C_2 \ast C_3$ is infinite and $S_3$ is not.

*Where the argument fails.* Statement 5 of [[grp.free.free-product-normal-form]] asks that *every* non-empty reduced sequence have a value other than $e$. Trivial intersection and injectivity are that condition for sequences of length $1$ and for the sequences $[x, y]$ of length $2$ (since $xy = e$ would put $x = y^{-1}$ in both subgroups). The sequence $[a, b, a, b]$ of length $4$ has value $\big((1\,2)(1\,2\,3)\big)^2 = (2\,3)^2 = e$.

<!-- unit: kind=false-statement id=grp.free.false-existence-without-uniqueness-defines-the-free-product check=attacked -->
**False: "a group $P$ with homomorphisms $j_G$, $j_H$ through which every pair of homomorphisms out of $G$ and $H$ factors in at least one way is a free product of $G$ and $H$."**

*Why it is tempting.* The existence half of the universal property is the half that gets used when a homomorphism is to be built; the uniqueness half looks like a formality.

*Witness.* Let $G$ and $H$ be trivial and $P = \mathbb{Z}$, with the only possible $j_G$, $j_H$. A pair of homomorphisms out of $G$ and $H$ into a group $K$ is the pair of trivial maps, and it factors through $P$ by the trivial homomorphism $\mathbb{Z} \to K$. But it also factors through any other homomorphism $\mathbb{Z} \to K$, so the factorisation is not unique, and $\mathbb{Z}$ is not a free product of two trivial groups: that is the trivial group. More generally $(G \ast H) \times \mathbb{Z}$, with the canonical maps into the first coordinate, receives every pair at least once.

*Where the argument fails.* Uniqueness is what forces $P$ to be generated by the two images ([[grp.free.free-product-unique]], statement 2); without it $P$ can be too large. Dropping existence instead allows $P$ to be too small, as $G \times H$ is ([[grp.free.eg-direct-product-is-not-a-free-product]]). Existence without uniqueness fails in the same way for free groups: [[grp.free.false-free-on-image-of-a-non-injective-map]].

## Exercises

In the exercises $C_2 \ast C_3$ is written with $C_2 = \lbrace e, a \rbrace$ and $C_3 = \lbrace e, b, b^2 \rbrace$; $C_2 \ast C_2$ with $\lbrace e, s \rbrace$ and $\lbrace e, t \rbrace$; and $\mathbb{Z} \ast C_2$ with $\mathbb{Z} = \lbrace x^n : n \in \mathbb{Z} \rbrace$ and $C_2 = \lbrace e, c \rbrace$. In $G \ast H$ the elements of $G$ and $H$ are identified with their images, so $g$ also stands for $\iota_G(g)$.

<!-- unit: kind=exercise id=x.grp.free.free-products.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $C_2 \ast C_3$ let $u = [b, a, b^2, a]$, $v = [a, b^2, a, b]$ and $w = [b, a, b, a, b]$. Find, as reduced sequences: (a) $u \cdot v$; (b) $v \cdot u$; (c) $u^{-1}$; (d) a cyclically reduced sequence $c$ and an element $y$ with $w = y \cdot c \cdot y^{-1}$.

<details>
<summary>Solution</summary>

**Answer.** (a) $[b, a, b, a, b]$. (b) $[a, b^2, a, b^2, a, b^2, a]$. (c) $[a, b, a, b^2]$. (d) $c = [a, b, a, b^2]$ with $y = [b]$.

(a) Concatenate and make steps: $[b, a, b^2, a, a, b^2, a, b] \to [b, a, b^2, e, b^2, a, b] \to [b, a, b^2, b^2, a, b] \to [b, a, b, a, b]$, since $b^2 b^2 = b^4 = b$. The last sequence is reduced. By statement 1 of [[grp.free.free-product-normal-form]] the order of the steps does not matter.

(b) $[a, b^2, a, b, b, a, b^2, a] \to [a, b^2, a, b^2, a, b^2, a]$, since $b \cdot b = b^2$; this is reduced.

(c) The inverse is the formal inverse: reverse the sequence and invert each letter. $a^{-1} = a$, $b^{-1} = b^2$ and $(b^2)^{-1} = b$, so $u^{-1} = [a, b, a, b^2]$. (Check: it is the sequence $c$ of part (d), and $u \cdot c = [b, a, b^2, a, a, b, a, b^2] \to^\ast [\,]$.)

(d) The ends of $w$ are both $b$, in the same factor. Conjugating by the first term: $b^{-1} \cdot w \cdot b = \rho([b^2, b, a, b, a, b, b]) = [a, b, a, b^2]$, of even length, so cyclically reduced ([[grp.free.cyclically-reduced-sequence]]). Hence $w = b \cdot [a, b, a, b^2] \cdot b^{-1}$. Other answers are possible: any conjugate of $c$ that is cyclically reduced will do, for instance $[b, a, b^2, a]$ with $y = [b, a]$.

**Techniques.** None from the registry. The solution applies the definitions of the product, the inverse and a cyclically reduced sequence.

**Where else.** The same computation with letters in place of terms is [[grp.free.eg-computing-in-f2]]; conjugating by the first term until the ends differ is the proof of statement 1 of [[grp.free.torsion-in-free-products]].

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Find the order of each element.

(a) $[a, b, a]$, (b) $[b, a, b, a, b^2]$, (c) $[b, a, b^2, a, b]$, (d) $[b^2, a, b, a, b^2, a, b]$ in $C_2 \ast C_3$;
(e) $[s, t, s, t, s]$, (f) $[s, t, s, t]$ in $C_2 \ast C_2$;
(g) $[x^2, c, x^{-2}]$, (h) $[x^2, c, x^{-1}]$ in $\mathbb{Z} \ast C_2$.

<details>
<summary>Solution</summary>

**Answer.** (a) $3$. (b) $3$. (c) infinite. (d) $2$. (e) $2$. (f) infinite. (g) $2$. (h) infinite.

In each case conjugate by the first term until the sequence is cyclically reduced; the order does not change under conjugation. By [[grp.free.torsion-in-free-products]], a cyclically reduced sequence of length at least $2$ has infinite order, and one of length $1$ has the order of its term in its factor.

(a) $a^{-1} \cdot [a, b, a] \cdot a = [b]$, of order $3$.

(b) $b^{-1} \cdot [b, a, b, a, b^2] \cdot b = [a, b, a, b^2 b] = [a, b, a]$, since $b^2 b = e$; then (a) gives order $3$. So the element is $(ba)\, b\, (ba)^{-1}$.

(c) $b^{-1} \cdot [b, a, b^2, a, b] \cdot b = [a, b^2, a, b \cdot b] = [a, b^2, a, b^2]$: here the ends combine into $b^2$ and do not cancel. The result has length $4$ and is cyclically reduced, so the order is infinite.

(d) Conjugating by $b^2$: $[a, b, a, b^2, a, b \cdot b^2] = [a, b, a, b^2, a]$; by $a$: $[b, a, b^2]$; by $b$: $[a]$. Order $2$.

(e) The word is $v\,s\,v^{-1}$ with $v = st$, a conjugate of $s$: order $2$. (f) Even length, so cyclically reduced of length $4$: infinite order; it is $(st)^2$.

(g) $x^2\, c\, x^{-2}$ is a conjugate of $c$: order $2$. (h) $x^{-2} \cdot [x^2, c, x^{-1}] \cdot x^2 = [c, x^{-1} x^2] = [c, x]$, cyclically reduced of length $2$: infinite order.

**Techniques.** [[tech.cyclically-reduce-first]].

**Where else.** Orders of elements of a free group are settled the same way in [[grp.free.free-groups-torsion-free]], where every non-identity element has infinite order; deciding conjugacy by cyclic reduction is [[grp.free.conjugacy-in-free-groups]].

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.03 form=example-hunt marking=rule level=1 check=attacked,script -->
**Exercise 3.** (a) Give a group of order $10$ that is the image of a homomorphism from $C_2 \ast C_2$, with the homomorphism. (b) Give a group of order $9$ that is the image of a homomorphism from $C_2 \ast C_2$, or show that there is none.

<details>
<summary>Solution</summary>

**Answer.** (a) $D_5$, with $s$ and $t$ sent to two reflections whose product is a rotation of order $5$. (b) There is none.

(a) A homomorphism out of $C_2 \ast C_2$ is a pair of elements $x, y$ with $x^2 = y^2 = e$, by the universal property ([[grp.free.free-product]]), and its image is $\langle x, y \rangle$. In $D_5$, with $\rho$ a rotation of order $5$ and $\sigma$ a reflection, take $x = \sigma$ and $y = \sigma\rho$. Both are reflections, so both have order $2$; their product $\sigma \cdot \sigma\rho = \rho$ has order $5$; so $\langle x, y \rangle$ contains $\rho$ and $\sigma$ and is all of $D_5$, of order $10$.

(b) Let $f \colon C_2 \ast C_2 \to K$ be a homomorphism onto a group $K$ of order $9$. Then $f(s)^2 = e$, so the order of $f(s)$ is $1$ or $2$; it divides $9$ by Lagrange's theorem ([[grp.cosets.order-of-element-divides]]); so it is $1$. Likewise $f(t) = e$. Since $s$ and $t$ generate $C_2 \ast C_2$, the image is trivial, not of order $9$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]].

**Where else.** The same restriction on where a generator of finite order can go counts homomorphisms out of a cyclic group in [[grp.homs.homs-from-cyclic]] and out of a presented group in [[grp.free.homs-out-of-a-presentation]]. The groups that do occur as images are found in Exercise 17: every group generated by two elements of order at most $2$ is dihedral or of order at most $2$ ([[grp.zoo.dn-two-involutions]]).

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.04 form=prove marking=judged level=2 check=attacked -->
**Exercise 4.** Let $G$, $H$, $K$ be groups. Prove that $G \ast H \cong H \ast G$ and that $(G \ast H) \ast K \cong G \ast (H \ast K)$, in each case by an isomorphism that is the identity on (the images of) the factors.

<details>
<summary>Solution</summary>

*$G \ast H \cong H \ast G$.* The definition of a free product of the family consisting of $G$ and $H$ does not mention an order of the two groups: $(H \ast G, \iota_G, \iota_H)$, with $\iota_G$ and $\iota_H$ the canonical maps of $H \ast G$, is a group with a homomorphism from $G$ and one from $H$ through which every pair $(f_G, f_H)$ factors uniquely. So it is a free product of $G$ and $H$, as $G \ast H$ is. By [[grp.free.free-product-unique]] there is exactly one isomorphism $G \ast H \to H \ast G$ compatible with the canonical maps. On reduced sequences it is the identity: the two groups have the same reduced sequences, since the order of the index set plays no part in the definition.

*$(G \ast H) \ast K \cong G \ast (H \ast K)$.* We show that $Q = (G \ast H) \ast K$, with suitable maps, is a free product of the family $G, H, K$. Let $\iota_G, \iota_H$ be the canonical maps of $G \ast H$ and $\kappa_1 \colon G \ast H \to Q$, $\kappa_2 \colon K \to Q$ those of $Q$. Put $j_G = \kappa_1 \circ \iota_G$, $j_H = \kappa_1 \circ \iota_H$, $j_K = \kappa_2$.

Existence. Let $f_G, f_H, f_K$ be homomorphisms into a group $L$. The pair $f_G, f_H$ induces $f_{GH} \colon G \ast H \to L$ with $f_{GH} \circ \iota_G = f_G$ and $f_{GH} \circ \iota_H = f_H$. The pair $f_{GH}, f_K$ induces $f \colon Q \to L$ with $f \circ \kappa_1 = f_{GH}$ and $f \circ \kappa_2 = f_K$. Then $f \circ j_G = f \circ \kappa_1 \circ \iota_G = f_{GH} \circ \iota_G = f_G$, likewise $f \circ j_H = f_H$, and $f \circ j_K = f_K$.

Uniqueness. Let $f' \colon Q \to L$ also satisfy $f' \circ j_G = f_G$, $f' \circ j_H = f_H$, $f' \circ j_K = f_K$. The homomorphism $f' \circ \kappa_1 \colon G \ast H \to L$ satisfies $(f' \circ \kappa_1) \circ \iota_G = f_G$ and $(f' \circ \kappa_1) \circ \iota_H = f_H$, so $f' \circ \kappa_1 = f_{GH}$ by the uniqueness for $G \ast H$. Together with $f' \circ \kappa_2 = f_K$ this gives $f' = f$ by the uniqueness for $Q$.

So $(Q, j_G, j_H, j_K)$ is a free product of the three groups. The same argument, with the brackets on the other side, shows that $G \ast (H \ast K)$ is one too. By [[grp.free.free-product-unique]] the two are isomorphic by an isomorphism compatible with the maps from $G$, $H$ and $K$; and both are isomorphic in this way to the group of reduced sequences of the family of three.

**Techniques.** [[tech.universal-property-uniqueness]].

**Where else.** The same argument shows that a free group is determined by its basis ([[grp.free.free-group-unique]]) and that the direct product is determined by its projections ([[grp.products.product-universal-property]]). Exercise 12 uses it to compare a free product with a free group.

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** For each of $K = S_3$, $S_4$, $A_4$: how many homomorphisms are there from $C_2 \ast C_3$ to $K$, and how many of them are onto?

<details>
<summary>Solution</summary>

**Answer.** $S_3$: $12$, of which $6$ are onto. $S_4$: $90$, of which $24$ are onto. $A_4$: $36$, of which $24$ are onto.

A homomorphism $C_2 \ast C_3 \to K$ is a pair $(x, y)$ with $x^2 = e$ and $y^3 = e$, with no further condition ([[grp.free.free-product]]); its image is $\langle x, y \rangle$. So the number of homomorphisms is the number of solutions of $x^2 = e$ times the number of solutions of $y^3 = e$.

*Counting.* In $S_3$: $x^2 = e$ for $e$ and the $3$ transpositions; $y^3 = e$ for $e$ and the $2$ three-cycles. $4 \times 3 = 12$. In $S_4$: $x^2 = e$ for $e$, the $6$ transpositions and the $3$ products of two disjoint transpositions; $y^3 = e$ for $e$ and the $8$ three-cycles. $10 \times 9 = 90$. In $A_4$: $x^2 = e$ for $e$ and the $3$ products of two disjoint transpositions; $y^3 = e$ for $e$ and the $8$ three-cycles. $4 \times 9 = 36$.

*Onto $S_3$.* If $x = e$ or $y = e$ the image is cyclic. If $x$ is a transposition and $y$ a three-cycle, $\langle x, y \rangle$ has order divisible by $2$ and by $3$, so it is $S_3$. $3 \times 2 = 6$.

*Onto $S_4$.* The image must contain an odd permutation, and $y$ is even, so $x$ is odd: a transposition. Also $y \ne e$, or the image would have order at most $2$. Let $y$ be a three-cycle fixing the point $d$. If $x$ fixes $d$ too, then $\langle x, y \rangle$ fixes $d$ and is not $S_4$. So $x = (c\,d)$ for one of the three points $c \ne d$. Then $H = \langle x, y \rangle$ is transitive on the four points ($x$ moves $d$ to $c$, and $y$ moves $c$ to the other two), and the stabiliser of $d$ in $H$ contains $y$; by the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]) $|H| = 4 \cdot |H_d|$ is divisible by $12$. So $|H|$ is $12$ or $24$. The only subgroup of order $12$ in $S_4$ is $A_4$ ([[grp.zoo.a4-unique-subgroup-of-order-12-in-s4]]), and $H$ contains the odd permutation $x$. So $H = S_4$. There are $8$ choices of $y$ and then $3$ of $x$: $24$.

*Onto $A_4$.* As before $x \ne e \ne y$, so $x$ is one of the $3$ products of two disjoint transpositions and $y$ one of the $8$ three-cycles. Then $|\langle x, y \rangle|$ is divisible by $6$ and divides $12$, and $A_4$ has no subgroup of order $6$ ([[grp.cosets.false-converse-of-lagrange]]); so $\langle x, y \rangle = A_4$ for all $3 \times 8 = 24$ pairs.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]]; [[tech.count-elements-by-order]] for the numbers of solutions of $x^2 = e$ and $y^3 = e$.

**Where else.** Counting homomorphisms out of a presented group by counting solutions of the relators is [[grp.free.homs-out-of-a-presentation]] and is used to tell groups apart in [[grp.free.invariants-from-presentations]]. Homomorphisms out of a free group are counted in [[grp.free.homs-from-a-free-group]]: there, even the conditions $x^2 = e$, $y^3 = e$ are absent.

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.06 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 6.** Let $G$ and $H$ be groups. Prove: (a) $G \ast H$ is abelian if and only if one of the two groups is trivial and the other is abelian; (b) $G \ast H$ is finite if and only if one of the two groups is trivial and the other is finite.

<details>
<summary>Solution</summary>

*If both are non-trivial.* Choose $g \in G$ and $h \in H$ other than $e$. Then $g \cdot h = [g, h]$ and $h \cdot g = [h, g]$ are different reduced sequences, so $G \ast H$ is not abelian. And $[g, h]$ has infinite order, since $[g, h]^n$ is the reduced sequence $[g, h, g, h, \dots, g, h]$ of length $2n$ ([[grp.free.torsion-in-free-products]], statements 2 and 4); so $G \ast H$ is not finite.

*If one is trivial*, say $H = \lbrace e \rbrace$. Then there are no non-identity letters of $H$, so a reduced sequence has only letters of $G$, and since neighbours belong to different factors its length is at most $1$. So $\iota_G \colon G \to G \ast H$ is onto, and it is an injective homomorphism by [[grp.free.free-product-normal-form]], statement 2. Hence $G \ast H \cong G$, which is abelian exactly when $G$ is and finite exactly when $G$ is.

Together: $G \ast H$ is abelian (finite) exactly when one group is trivial and the other is abelian (finite); this includes the case that both are trivial.

**Techniques.** [[tech.rewrite-to-a-normal-form]], used to tell elements apart: two elements are different because their reduced sequences are.

**Where else.** The same reading of the normal form shows that a free group of rank at least $2$ is not abelian ([[grp.free.free-group-small-rank]]). Part (b) is the reason behind [[grp.free.false-free-product-of-finite-groups-is-finite]].

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.07 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 7.** Let $G$ and $H$ be groups and let $g \in G$, $g \ne e$. (a) Prove that the centraliser of $g$ in $G \ast H$ is $C_G(g)$: an element of $G \ast H$ commutes with $g$ only if it lies in $G$. (b) Suppose $G$ is non-trivial. Which elements of $G \ast H$ commute with every element of $G$?

<details>
<summary>Solution</summary>

(a) Elements of $G$ commuting with $g$ are in the centraliser, since $\iota_G$ is a homomorphism. Conversely let $w = [x_1, \dots, x_k]$ be a reduced sequence with $g \cdot w = w \cdot g$, and suppose $w \notin G$; so $k \ge 1$, and either $k \ge 2$ or $x_1$ is a letter of $H$. Compute both products by the rule: a letter of $G$ multiplied onto an end of $w$ is added there if that end is a letter of $H$, and merged into it (and deleted if the result is $e$) if that end is a letter of $G$.

*Case 1: $x_1$ is a letter of $H$.* Then $g \cdot w = [g, x_1, \dots, x_k]$ has length $k + 1$ and first letter $g$. If $x_k$ is a letter of $G$, then $w \cdot g$ has length at most $k$. If $x_k$ is a letter of $H$, then $w \cdot g = [x_1, \dots, x_k, g]$ has first letter $x_1$, a letter of $H$. Either way $g \cdot w \ne w \cdot g$.

*Case 2: $x_1$ is a letter of $G$*, so $k \ge 2$ and $x_2$ is a letter of $H$. Then $g \cdot w$ is $[g x_1, x_2, \dots, x_k]$ if $g x_1 \ne e$ and $[x_2, \dots, x_k]$ if $g x_1 = e$; its length is at most $k$. If $x_k$ is a letter of $H$, then $w \cdot g = [x_1, \dots, x_k, g]$ has length $k + 1$: not equal. If $x_k$ is a letter of $G$ (so $k \ge 3$), then $w \cdot g$ is $[x_1, \dots, x_{k-1}, x_k g]$ or $[x_1, \dots, x_{k-1}]$. Compare with $g \cdot w$. If both have length $k$, their first letters are $g x_1$ and $x_1$, which differ because $g \ne e$. If both have length $k - 1$, they are $[x_2, \dots, x_k]$ and $[x_1, \dots, x_{k-1}]$, whose first letters $x_2$ and $x_1$ belong to different factors. If the lengths differ, the sequences differ. So again $g \cdot w \ne w \cdot g$.

Both cases contradict $g \cdot w = w \cdot g$. So $w \in G$, and then $w \in C_G(g)$.

(b) By (a), an element commuting with every $g \in G$, $g \ne e$, lies in $G$ (one such $g$ exists) and commutes with all of $G$; so it lies in the centre $Z(G)$. Conversely every element of $Z(G)$ commutes with every element of $G$. The answer is $Z(G)$, more exactly $\iota_G(Z(G))$.

**Techniques.** [[tech.rewrite-to-a-normal-form]]: the two products are compared through their reduced sequences, by first letters and lengths.

**Where else.** Statement 5 of [[grp.free.torsion-in-free-products]] is proved by the same comparison. In a free group the centraliser of a non-identity element is infinite cyclic ([[grp.free.centralisers-cyclic]]); here the centraliser can be any group with non-trivial centre: take it as $G$ and choose $g$ in $Z(G)\setminus \lbrace e \rbrace$. Every $C_G(g)$ with $g\ne e$ has non-trivial centre, since it contains $g$ in its centre. Part (b) shows again that the centre of $G \ast H$ is trivial when both factors are non-trivial: a central element lies in $Z(G)$ and, by symmetry, in $Z(H)$, and $G \cap H = \lbrace e \rbrace$.

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** In $P = C_2 \ast C_2$: (a) how many conjugacy classes of elements of order $2$ are there? Give a rule that reads the class of such an element from its reduced sequence. (b) How many subgroups of index $2$ are there? Give generators for each.

<details>
<summary>Solution</summary>

**Answer.** (a) Two: the class of $s$ and the class of $t$. An element of order $2$ is an alternating word of odd length, and its class is given by its middle letter. (b) Three: $\langle st \rangle$, $\langle t, sts \rangle$ and $\langle s, tst \rangle$.

(a) By [[grp.free.infinite-dihedral-as-free-product]], statement 2, the elements of order $2$ are the alternating words of odd length, and such a word is $v\,x\,v^{-1}$ with $x$ its middle letter. So each is conjugate to $s$ or to $t$, according to its middle letter. It remains to see that $s$ and $t$ are not conjugate. The pair $s \mapsto 1$, $t \mapsto 0$ induces a homomorphism $\varepsilon_s \colon P \to \mathbb{Z}/2$. Conjugate elements have the same image in an abelian group, and $\varepsilon_s(s) = 1 \ne 0 = \varepsilon_s(t)$.

(b) A subgroup $N$ of index $2$ is normal ([[grp.cosets.index-two-normal]]) and $P/N$ has order $2$, so $N$ is the kernel of a homomorphism from $P$ onto $\mathbb{Z}/2$, namely the quotient map followed by the only isomorphism $P/N \to \mathbb{Z}/2$. Conversely the kernel of a homomorphism onto $\mathbb{Z}/2$ has index $2$ ([[grp.homs.first-isomorphism]]), and it determines the homomorphism: the value is $0$ on the kernel and $1$ off it. So subgroups of index $2$ correspond to homomorphisms onto $\mathbb{Z}/2$. A homomorphism $P \to \mathbb{Z}/2$ is a pair of images of $s$ and $t$, with no condition, since every element of $\mathbb{Z}/2$ has square $e$: there are $4$, and all but the trivial one are onto. So there are $3$ subgroups of index $2$.

- $s, t \mapsto 1$: the kernel is the set of words of even length, which is $\langle st \rangle$, infinite cyclic.
- $s \mapsto 1$, $t \mapsto 0$: the kernel $N_s$ is the set of alternating words with an even number of letters $s$. It contains $t$ and $sts$. Conversely, in such a word pair the first letter $s$ with the second, the third with the fourth, and so on; between the two letters of a pair stands exactly one $t$, so each pair with that $t$ is a block $sts$, and between two blocks, and possibly before the first and after the last, stands a single $t$. So the word is a product of copies of $sts$ and $t$, and $N_s = \langle t, sts \rangle$.
- $s \mapsto 0$, $t \mapsto 1$: by the same argument with the letters exchanged, the kernel is $\langle s, tst \rangle$.

The second and third are themselves isomorphic to $C_2 \ast C_2$. For $\langle t, sts \rangle$: put $u = sts$, of order $2$. A non-empty alternating word in $t$ and $u$, written out in $s$ and $t$, is again an alternating word, because $u$ begins and ends with $s$ and its neighbours are $t$; it is not empty, so its value is not $e$. By statement 5 of [[grp.free.free-product-normal-form]], $\langle t, u \rangle$ with the inclusions of $\lbrace e, t \rbrace$ and $\lbrace e, u \rbrace$ is a free product of two groups of order $2$.

**Techniques.** [[tech.abelianise]] (a homomorphism to an abelian group separates the two classes, and index $2$ means a homomorphism onto $\mathbb{Z}/2$); [[tech.pin-down-a-map-by-generator-images]].

**Where else.** Subgroups of index $2$ of a free group are counted the same way, as the non-zero homomorphisms to $\mathbb{Z}/2$, in [[grp.free.rank]] (the proof by counting homomorphisms to $C_2$). In the finite dihedral group $D_n$ with $n$ even the reflections likewise fall into two classes and there are three subgroups of index $2$ ([[grp.zoo.dn-conjugacy-classes]], [[grp.zoo.dn-normal-subgroups]]); for $n$ odd there is one of each, because the relation $(st)^n = e$ with $n$ odd makes $s$ and $t$ conjugate.

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.09 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 9.** (a) Give two non-trivial finite groups $G$ and $H$ such that $G \ast H$ has an element of order $6$. (b) Give two groups $G$ and $H$, neither of which has an element of order $6$, such that $G \ast H$ has an element of order $6$, or show that there are none.

<details>
<summary>Solution</summary>

**Answer.** (a) For example $G = C_6$, $H = C_2$: a generator of $C_6$ has order $6$ in $C_6 \ast C_2$. (b) There are none.

(a) $\iota_G$ is an injective homomorphism ([[grp.free.free-product-normal-form]], statement 2), so it preserves orders of elements.

(b) By [[grp.free.torsion-in-free-products]], statement 3, an element of finite order in $G \ast H$ is conjugate to an element of $G$ or of $H$ and has the same order as that element. So an element of order $6$ in $G \ast H$ gives an element of order $6$ in $G$ or in $H$. In particular $C_2 \ast C_3$ has elements of orders $1$, $2$, $3$ and infinite order only, although it has $C_6$ as a quotient ([[grp.free.eg-homomorphisms-out-of-c2-c3]]).

**Techniques.** [[tech.cyclically-reduce-first]], through the theorem.

**Where else.** In a direct product the orders of elements are least common multiples ([[grp.products.direct-product]]), which is how $C_2 \times C_3$ gets an element of order $6$; the contrast is drawn in [[grp.free.false-free-product-is-direct-product]]. That a group generated by elements of orders $2$ and $3$ can have an element of infinite order is [[grp.free.false-orders-two-and-three-generate-a-finite-group]].

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** For a finitely generated group $G$ let $d(G)$ be the least number of elements in a generating set ([[grp.free.finitely-generated-group]]). Let $G$ and $H$ be groups. Prove:

(a) if $G$ and $H$ are finitely generated, so is $G \ast H$, and $d(G \ast H) \le d(G) + d(H)$;
(b) if $G \ast H$ is finitely generated, so are $G$ and $H$, and $d(G) \le d(G \ast H)$;
(c) if $G$ and $H$ are finitely presented, so is $G \ast H$;
(d) $d(C_2 \ast C_2 \ast C_2) = 3$.

<details>
<summary>Solution</summary>

(a) Let $S$ generate $G$ and $T$ generate $H$, with $|S| = d(G)$ and $|T| = d(H)$. The subgroup of $G \ast H$ generated by $\iota_G(S) \cup \iota_H(T)$ contains $\iota_G(G) = \langle \iota_G(S) \rangle$ and $\iota_H(H)$, and these two generate $G \ast H$ ([[grp.free.free-product-normal-form]], statement 2). So $G \ast H$ is generated by $|S| + |T|$ elements.

(b) The retraction $r_G \colon G \ast H \to G$ of [[grp.free.free-product-factors-embed]] is onto, and the image of a generating set under a surjective homomorphism is a generating set ([[grp.free.fg-quotients-and-extensions]]). So a generating set of $G \ast H$ with $d(G \ast H)$ elements gives one of $G$ with at most that many. The same holds for $H$.

(c) Let $G \cong \langle X \mid R \rangle$ and $H \cong \langle Y \mid S \rangle$ with $X, Y, R, S$ finite; rename the symbols of $Y$, if necessary, so that $X$ and $Y$ are disjoint. By [[grp.free.free-product-presentation]], with the remark on isomorphic factors in its proof, $\langle X \cup Y \mid R \cup S \rangle$ is a free product of $G$ and $H$, hence isomorphic to $G \ast H$ ([[grp.free.free-product-unique]]). Its sets of generators and relators are finite.

(d) By (a), applied twice (or by the same argument for three factors), $d \le 3$. For the lower bound, the three homomorphisms $C_2 \to C_2 \times C_2 \times C_2$ onto the three coordinates induce a homomorphism from $C_2 \ast C_2 \ast C_2$ onto $E = C_2 \times C_2 \times C_2$; so $d(E) \le d(C_2 \ast C_2 \ast C_2)$, as in (b). Now $E$ is a vector space of dimension $3$ over the field with two elements, and the subgroup generated by a set of elements of $E$ is its linear span, because the only scalars are $0$ and $1$. A space of dimension $3$ is not spanned by fewer than $3$ vectors. So $d(E) = 3$ and $d(C_2 \ast C_2 \ast C_2) \ge 3$.

*Remark.* In (a) equality always holds: $d(G \ast H) = d(G) + d(H)$. This is [Grushko’s theorem](https://www.math.uni-bielefeld.de/~bux/texts/ggt_notes.pdf#page=54); it is stated here without proof and is not used. Part (d) proves one instance by hand. The method of (d) works whenever $G \times H$ needs $d(G) + d(H)$ generators, for instance for elementary abelian $p$-groups for one prime $p$; it gives nothing for $C_2 \ast C_3$, where $C_2 \times C_3$ is cyclic, although $d(C_2 \ast C_3) = 2$ because $C_2 \ast C_3$ is not abelian.

**Techniques.** [[tech.retract-onto-a-factor]] in (b); [[tech.do-linear-algebra-over-fp]] in (d); (c) applies the presentation theorem directly.

**Where else.** The lower bound in (d) is the argument that a free group of rank $n$ needs $n$ generators ([[grp.free.free-group-needs-rank-generators]]). That finitely generated and finitely presented groups are closed under other constructions is [[grp.free.fg-quotients-and-extensions]] and [[grp.free.finitely-presented-on-any-generators]].

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.11 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 11.** The following paragraph treats one case in a proof that any two steps on a sequence can be rejoined. One sentence is missing. Supply it, with its reason.

> Suppose the sequence has three neighbouring letters $(i, g), (i, h), (i, k)$ of one factor $G_i$, and that one step merges the first two of them and the other step merges the last two. The two results have $(i, gh), (i, k)$ and $(i, g), (i, hk)$ in place of the three letters and agree everywhere else. $\underline{\qquad\qquad\qquad}$ So the two results can be rewritten to a common sequence.

<details>
<summary>Solution</summary>

**Answer.** "One more step (M) on each result replaces the two letters by $(i, (gh)k)$ and by $(i, g(hk))$, and these are the same letter because the product of $G_i$ is associative."

In the first result $(i, gh)$ and $(i, k)$ are neighbours of the same factor, so a step (M) applies and gives $(i, (gh)k)$; in the second, $(i, g)$ and $(i, hk)$ give $(i, g(hk))$. The associative law of the group $G_i$ says $(gh)k = g(hk)$. Nothing else is needed: it does not matter whether any of $g$, $h$, $k$, $gh$, $hk$ or $ghk$ is the identity, because a step (M) is allowed for any two neighbouring letters of one factor.

**Techniques.** [[tech.diamond-lemma]].

**Where else.** The whole argument is [[grp.free.free-product-normal-form.proof-diamond-lemma]]. For free groups the overlapping case needed no further step ([[grp.free.reduced-words.proof-diamond-lemma]]); a system in which an overlap cannot be rejoined is [[grp.free.false-terminating-rewriting-has-unique-normal-forms]].

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $P = \mathbb{Z} \ast \mathbb{Z}$, and let $x$ and $y$ be the images in $P$ of the generator $1$ of the first and of the second copy of $\mathbb{Z}$. Prove that for every group $K$ and every pair of elements $k_1, k_2 \in K$ there is exactly one homomorphism $f \colon P \to K$ with $f(x) = k_1$ and $f(y) = k_2$. What does this say about $P$?

<details>
<summary>Solution</summary>

*Homomorphisms out of $\mathbb{Z}$.* For $k \in K$ the map $n \mapsto k^n$ is a homomorphism $\mathbb{Z} \to K$, by the law of exponents $k^{m+n} = k^m k^n$, and it is the only homomorphism sending $1$ to $k$, because $1$ generates $\mathbb{Z}$ ([[grp.foundations.check-on-generators]]).

*Existence.* Let $f_1, f_2 \colon \mathbb{Z} \to K$ be the homomorphisms with $f_1(1) = k_1$, $f_2(1) = k_2$. By the universal property of the free product there is a homomorphism $f \colon P \to K$ with $f \circ \iota_1 = f_1$ and $f \circ \iota_2 = f_2$. Then $f(x) = f(\iota_1(1)) = k_1$ and $f(y) = k_2$.

*Uniqueness.* Let $f' \colon P \to K$ be a homomorphism with $f'(x) = k_1$, $f'(y) = k_2$. Then $f' \circ \iota_1$ is a homomorphism $\mathbb{Z} \to K$ sending $1$ to $k_1$, so $f' \circ \iota_1 = f_1$; likewise $f' \circ \iota_2 = f_2$. By the uniqueness half of the universal property of the free product, $f' = f$.

*What it says.* The map from the two-element set $\lbrace x, y \rbrace$ to $P$ has the property that every map from $\lbrace x, y \rbrace$ to a group extends to exactly one homomorphism out of $P$. (The elements $x = [x]$ and $y = [y]$ of $P$ are different, being different reduced sequences.) That is the definition of a group that is free on $\lbrace x, y \rbrace$ ([[grp.free.free-group]]). By [[grp.free.free-group-unique]], $P \cong F(x, y)$ by an isomorphism fixing $x$ and $y$: $\mathbb{Z} \ast \mathbb{Z}$ is a free group of rank $2$.

**Techniques.** [[tech.universal-property-uniqueness]]; [[tech.extend-from-a-free-basis]] for the homomorphisms out of $\mathbb{Z}$.

**Where else.** The presentation theorem gives the same conclusion through presentations ([[grp.free.free-product-presentation]], consequence (a)), and [[grp.free.eg-free-groups-as-free-products]] shows it on normal forms. A third route would be the criterion [[grp.free.basis-criterion]]: $x$ and $y$ generate $P$, and no non-empty reduced word in them has value $e$.

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.13 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 13.** This exercise studies the groups $Q$ for which there is a homomorphism from $C_2 \ast C_3$ onto $Q$.

(a) Describe these groups without mentioning $C_2 \ast C_3$.
(b) Which abelian groups occur?
(c) Show that if $Q$ occurs and is finite and not abelian, then $6$ divides $|Q|$.
(d) Find all $Q$ of order at most $12$ that occur.
(e) Find examples of orders $18$ and $24$. How far can you go towards a complete list for orders up to $24$?

<details>
<summary>Solution</summary>

(a) A homomorphism $C_2 \ast C_3 \to Q$ is a pair $x, y \in Q$ with $x^2 = e$ and $y^3 = e$, and its image is $\langle x, y \rangle$ ([[grp.free.free-product]]; [[grp.free.free-product-normal-form]], statement 3). So the groups that occur are exactly the groups generated by an element $x$ with $x^2 = e$ and an element $y$ with $y^3 = e$. Call such a pair a *generating pair*.

(b) Let $Q$ be abelian with generating pair $x, y$. Then $(xy)^3 = x^3 y^3 = x$ and $(xy)^4 = x^4 y^4 = y$, so $Q = \langle xy \rangle$ is cyclic, and $(xy)^6 = e$. So $Q$ is cyclic of order $1$, $2$, $3$ or $6$. All four occur: take $x$ and $y$ of orders $(1,1)$, $(2,1)$, $(1,3)$ in $C_1, C_2, C_3$, and $x = z^3$, $y = z^2$ in $C_6 = \langle z \rangle$.

(c) If $x = e$ then $Q = \langle y \rangle$ is cyclic, and if $y = e$ then $Q = \langle x \rangle$ is cyclic. So if $Q$ is not abelian, $x$ has order exactly $2$ and $y$ order exactly $3$, and both orders divide $|Q|$ by Lagrange's theorem.

(d) By (b) and (c), the orders to examine are $6$ and $12$, and $Q$ is not abelian with $|x| = 2$, $|y| = 3$.

*Order $6$.* The subgroup $\langle y \rangle$ has index $2$, so it is normal, and $x y x^{-1}$ is $y$ or $y^{-1}$. It is not $y$, since $Q$ is not abelian. So $xyx = y^{-1}$, that is, $(xy)^2 = e$. Then $x, y$ satisfy the relators $a^2, b^3, (ab)^2$ and generate $Q$, so $Q$ is an image of $\langle a, b \mid a^2, b^3, (ab)^2 \rangle$, which is $D_3 \cong S_3$, of order $6$ ([[grp.free.dihedral-presentation]], statement 1, with $s = a$, $r = b$). A map from a set of $6$ elements onto a set of $6$ elements is a bijection. So $Q \cong S_3$, and $S_3$ occurs ([[grp.free.eg-homomorphisms-out-of-c2-c3]]).

*Order $12$.* The number $n_3$ of Sylow $3$-subgroups divides $4$ and is congruent to $1$ modulo $3$ ([[grp.sylow.counting]]), so it is $1$ or $4$. If $n_3 = 1$ then $\langle y \rangle$ is normal, $\langle y \rangle \langle x \rangle$ is a subgroup containing $x$ and $y$, and $|Q| \le 6$: impossible. So $n_3 = 4$. Let $Q$ act by conjugation on the set of its four Sylow $3$-subgroups; the action is transitive ([[grp.sylow.conjugacy]]), so the stabiliser of each, its normaliser, has index $4$, hence order $3$, hence is the Sylow subgroup itself. The kernel of the action lies in all four stabilisers, which are four different subgroups of order $3$; two different subgroups of prime order meet in $\lbrace e \rbrace$; so the kernel is trivial. So $Q$ is isomorphic to a subgroup of order $12$ of $S_4$, which is $A_4$ ([[grp.zoo.a4-unique-subgroup-of-order-12-in-s4]]). And $A_4$ occurs, with $x = (1\,2)(3\,4)$ and $y = (1\,2\,3)$ (Exercise 5).

So the groups of order at most $12$ that occur are $C_1$, $C_2$, $C_3$, $C_6$, $S_3$ and $A_4$. In particular $D_4$, $Q_8$, $D_5$, $D_6$ and the dicyclic group of order $12$ do not occur.

(e) *Examples.* Order $18$: $C_3 \times S_3$ with $x = (e, (1\,2))$ and $y = (z, (1\,2\,3))$, where $C_3 = \langle z \rangle$. Indeed $x y x^{-1} = (z, (1\,3\,2))$ and $y \cdot xyx^{-1} = (z^2, e)$, so $\langle x, y \rangle$ contains $(z, e)$, hence $(e, (1\,2\,3))$ and $x$, hence everything. Order $24$: $S_4$ with $x = (1\,2)$, $y = (2\,3\,4)$ (Exercise 5), and $C_2 \times A_4$ with $x = (c, (1\,2)(3\,4))$, $y = (e, (1\,2\,3))$, where $C_2 = \lbrace e, c \rbrace$. For the last: $M = \langle x, y \rangle$ projects onto $\langle (1\,2)(3\,4), (1\,2\,3) \rangle = A_4$, so $|M|$ is $12$ or $24$. If it were $12$, the projection $M \to A_4$ would be a bijection, and $M$ would be the graph of a homomorphism $A_4 \to C_2$ sending $(1\,2)(3\,4)$ to $c$; but a non-trivial homomorphism $A_4 \to C_2$ would have a kernel of order $6$, and $A_4$ has no subgroup of order $6$ ([[grp.cosets.false-converse-of-lagrange]]). So $M = C_2 \times A_4$.

*Completeness.* The list for orders up to $24$ is: $C_1, C_2, C_3, C_6, S_3, A_4, C_3 \times S_3, S_4, C_2 \times A_4$. By (b), (c) only the orders $18$ and $24$ remain, with $|x| = 2$, $|y| = 3$. The check script confirms the list independently of what follows: it enumerates all normal subgroups $N$ of index $6$, $12$, $18$, $24$ in $C_2 \ast C_3$ with $a, b \notin N$ and finds $2$, $1$, $1$, $2$ of them, with the quotients named above.

*Order $18$.* A Sylow $3$-subgroup $T$ has order $9$ and index $2$, so it is normal, it contains $y$ and $y' = xyx^{-1}$, and it is abelian ([[grp.pgroups.order-p-squared]]). The subgroup $M = \langle y, y' \rangle$ of $T$ is normalised by $y$ and by $x$ (which exchanges $y$ and $y'$), so it is normal in $Q$, and $M \langle x \rangle$ is a subgroup containing $x$ and $y$. So $|Q| \le 2|M|$, whence $M = T$. A cyclic group of order $9$ is not generated by elements of order $3$, so $T = \langle y \rangle \times \langle y' \rangle \cong C_3 \times C_3$. Put $z = y y'$ and $w = y y'^{-1}$. Then $xzx^{-1} = y'y = z$ and $xwx^{-1} = y'y^{-1} = w^{-1}$. So $z$, of order $3$, commutes with $x$ and with $T$: it is central. And $S = \langle w, x \rangle$ has order $6$ and is not abelian, so $S \cong S_3$ by the case of order $6$. Now $S \cap T$ has order dividing both $6$ and $9$ and contains $w$, so it is $\langle w \rangle = \lbrace e,\ y y'^{-1},\ y^2 y' \rbrace$, which does not contain $z = y y'$ because $T = \langle y \rangle \times \langle y' \rangle$. So $\langle z \rangle \cap S = \lbrace e \rbrace$, and $Q = \langle z \rangle \times S \cong C_3 \times S_3$ by counting.

*Order $24$.* $n_3$ divides $8$ and is $1$ modulo $3$: it is $1$ or $4$, and $n_3 = 1$ gives $|Q| \le 6$ as before. Let $n_3 = 4$ and let $\varphi \colon Q \to S_4$ be the action on the four Sylow $3$-subgroups, with kernel $K$. Each stabiliser has order $6$, so $|K|$ divides $6$. If $3$ divided $|K|$, then $K$ would contain a subgroup of order $3$ ([[grp.actions.cauchy]]), which is a Sylow $3$-subgroup of $Q$, hence, being normal, all four, hence $8$ elements of order $3$: impossible in a group of order at most $6$. So $|K|$ is $1$ or $2$. If $|K| = 1$, $Q \cong S_4$. Let $|K| = 2$, $K = \lbrace e, k \rbrace$; then $k$ is central, and $\varphi(Q)$ has order $12$, so it is $A_4$. Since $\varphi(x), \varphi(y)$ generate $A_4$, $x \notin K$, and $\varphi(x)$ lies in the normal subgroup $V$ of order $4$ of $A_4$, while $\varphi(y)$ is a $3$-cycle, which permutes the three non-identity elements of $V$ cyclically under conjugation. Let $E = \varphi^{-1}(V)$, normal of order $8$. The elements $x_m = y^m x y^{-m}$, $m = 0, 1, 2$, have order $2$ and lie over the three non-identity elements of $V$, so $E = \lbrace e, k, x_m, k x_m \rbrace$, and $(k x_m)^2 = k^2 x_m^2 = e$. Every element of $E$ has square $e$, so $E$ is abelian. Define $\nu \colon E \to E$ by $\nu(v) = v \cdot yvy^{-1} \cdot y^2 v y^{-2}$; it is a homomorphism because $E$ is abelian and normal. Now $\nu(k) = k^3 = k$, and $\varphi(\nu(x_m))$ is the product of the three non-identity elements of $V$, which is $e$; so $\nu$ maps $E$ onto $K$, and $A_0 = \ker \nu$ has order $4$ and meets $K$ only in $e$. Since $\nu(yvy^{-1}) = \nu(v)$, $y$ normalises $A_0$, and $A = A_0 \langle y \rangle$ is a subgroup of order $12$ with $A \cap E = A_0$, so $A \cap K = \lbrace e \rbrace$. Then $Q = K \times A$ with $A \cong Q/K \cong A_4$: $Q \cong C_2 \times A_4$.

*What else a reader might find.* Every finite non-abelian group on the list has order divisible by $6$, but not every multiple of $6$ occurs as often as one might guess: $D_6$ and the dicyclic group of order $12$ fail because their elements of order $3$ lie in one normal subgroup of order $3$, and the same reason ("$n_3 = 1$ forces order at most $6$") removes nine of the twelve non-abelian groups of order $24$. The alternating group $A_5$ occurs, with $x = (1\,2)(3\,4)$, $y = (1\,3\,5)$. The group $C_2 \ast C_3$ is itself a group of matrices up to sign, $PSL_2(\mathbb{Z})$ ([[grp.free.psl2z-is-free-product]]), and its finite quotients are much studied.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]] in (a) to (c); [[tech.narrow-the-sylow-count]] and [[tech.let-the-group-act]] (on the Sylow $3$-subgroups) in (d) and (e); [[tech.define-on-generators-and-check-relations]] for order $6$.

**Where else.** Groups generated by an element of order $2$ and one of order $3$ whose product has a given order are quotients of the corresponding triangle groups of [[grp.free.triangle-presentation]] and [[grp.free.polyhedral-presentations]]: $S_3$, $A_4$, $S_4$, $A_5$ are the cases where the product has order $2, 3, 4, 5$. Acting on the Sylow subgroups to embed a group in a symmetric group is used the same way in [[grp.sylow.simple-embeds-in-alternating]].

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.14 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 14.** The following argument claims to show that the element $w = [s, t, s]$ of $C_2 \ast C_2$ has infinite order. Exactly one step is wrong. Which, and why?

> (1) The sequence $[s, t, s]$ is reduced, of length $3$.
> (2) By the definition of the product, $w^2$ is the reduced form of the concatenation $[s, t, s, s, t, s]$.
> (3) That concatenation is reduced, because each of its two halves is reduced.
> (4) Hence $w^2 = [s, t, s, s, t, s]$, of length $6$; in the same way $w^n$ is the concatenation of $n$ copies of $w$, of length $3n$.
> (5) A sequence of positive length is not the empty sequence. So $w^n \ne e$ for every $n \ge 1$.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

A concatenation of two reduced sequences is reduced only if, in addition, the last letter of the first and the first letter of the second belong to different factors. Here both are $s$, letters of the same factor, so a step (M) applies at the junction. Steps (1) and (2) are correct, and (4) and (5) follow correctly from (3). In fact the reduced form of $[s, t, s, s, t, s]$ is $[\,]$: $ss$ merges to an identity letter, which is deleted, then $tt$, then $ss$. So $w^2 = e$ and $w$ has order $2$.

The argument is the proof of statement 2 of [[grp.free.torsion-in-free-products]] applied to a sequence that is not cyclically reduced. For a cyclically reduced sequence of length at least $2$, such as $[s, t]$, step (3) is correct and so is the conclusion.

**Techniques.** None from the registry. Each step is tested against the definition of a reduced sequence.

**Where else.** The same slip for free groups is the false statement [[grp.free.false-length-of-a-power]]; the false statement [[grp.free.false-finite-order-elements-lie-in-the-factors]] has the same witness.

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.15 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 15.** Let $(P, j_G, j_H)$ and $(P', j'_G, j'_H)$ both be free products of the groups $G$ and $H$. The lines below, put in the right order, prove that $P \cong P'$. Two lines do not belong to the proof. Give the order and name the two lines that do not belong.

- **A.** By the same reasoning with the two free products exchanged, there is a homomorphism $\theta' \colon P' \to P$ with $\theta' \circ j'_G = j_G$ and $\theta' \circ j'_H = j_H$.
- **B.** Hence $\theta$ is a bijection with inverse $\theta'$, and a bijective homomorphism is an isomorphism.
- **C.** Since $j_G$ and $j_H$ are injective, $\theta$ is injective on $j_G(G) \cup j_H(H)$, and therefore on all of $P$.
- **D.** The identity map of $P$ has the same two properties as the composite of the previous line: $\mathrm{id}_P \circ j_G = j_G$ and $\mathrm{id}_P \circ j_H = j_H$.
- **E.** Because $(P, j_G, j_H)$ is a free product, the pair $j'_G, j'_H$ of homomorphisms into $P'$ factors through $P$: there is a homomorphism $\theta \colon P \to P'$ with $\theta \circ j_G = j'_G$ and $\theta \circ j_H = j'_H$.
- **F.** The composite $\theta' \circ \theta \colon P \to P$ satisfies $(\theta' \circ \theta) \circ j_G = \theta' \circ j'_G = j_G$, and likewise $(\theta' \circ \theta) \circ j_H = j_H$.
- **G.** In the same way, comparing $\theta \circ \theta'$ with the identity map of $P'$, we get $\theta \circ \theta' = \mathrm{id}_{P'}$.
- **H.** Since $P$ and $P'$ have the same number of elements, the surjective map $\theta$ is a bijection.
- **I.** By the uniqueness half of the universal property of $P$, applied to the pair $j_G, j_H$ of homomorphisms into $P$ itself, only one homomorphism $P \to P$ has these two properties. So $\theta' \circ \theta = \mathrm{id}_P$.

<details>
<summary>Solution</summary>

**Answer.** E, A, F, D, I, G, B. Lines C and H do not belong.

E constructs $\theta$ and must come first, since A refers to "the same reasoning" and to exchanging the two free products. F needs both $\theta$ and $\theta'$. D refers to "the composite of the previous line", so it follows F directly, and I, which speaks of "these two properties" and concludes $\theta' \circ \theta = \mathrm{id}_P$, follows D. G says "in the same way" and gives the other composite, and B draws the conclusion from both.

Line C is not valid: a homomorphism that is injective on a generating set need not be injective (the map $C_2 \ast C_2 \to V_4$ is injective on each factor and on their union), and the proof does not need the injectivity of $j_G$ and $j_H$ at all. Line H is not valid either: nothing has shown that $\theta$ is onto or that $P$ and $P'$ have the same number of elements, and for infinite sets a surjection between sets of the same size need not be a bijection.

**Techniques.** [[tech.universal-property-uniqueness]].

**Where else.** This is [[grp.free.free-product-unique.proof-two-induced-maps-compose-to-the-identity]] for two factors. The same seven lines, with a map of sets in place of the pair of homomorphisms, prove [[grp.free.free-group-unique]]; with the arrows reversed they prove that a direct product is determined by its projections ([[grp.products.product-universal-property]]).

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.16 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 16.** Let $\pi \colon G \ast H \to G \times H$ be the homomorphism with $\pi(g) = (g, e)$ for $g \in G$ and $\pi(h) = (e, h)$ for $h \in H$. (a) Prove that the only element of finite order in the kernel of $\pi$ is $e$. (b) Find the kernel of $\pi$ when $G = \lbrace e, s \rbrace$ and $H = \lbrace e, t \rbrace$ have order $2$.

<details>
<summary>Solution</summary>

(a) Let $z \ne e$ have finite order. By [[grp.free.torsion-in-free-products]], statement 3, $z = u \cdot x \cdot u^{-1}$ for some $u \in G \ast H$ and some $x$ in $G$ or in $H$; and $x \ne e$ because $z \ne e$. Then $\pi(z) = \pi(u)\, \pi(x)\, \pi(u)^{-1}$. Now $\pi(x)$ is $(x, e)$ or $(e, x)$, which is not the identity of $G \times H$, and a conjugate of a non-identity element is not the identity. So $\pi(z) \ne e$, and $z$ is not in the kernel.

(b) **Answer.** The kernel is $\langle (st)^2 \rangle$, infinite cyclic, of index $4$.

For an alternating word $w$ let $m$ and $n$ be its numbers of letters $s$ and $t$. Then $\pi(w) = (s^m, t^n)$, so $w \in \ker \pi$ exactly when $m$ and $n$ are both even. In an alternating word $m$ and $n$ differ by at most $1$, so both are even only if $m = n$ is even: the word has length $2m$ and is $(st)^m$ or $(ts)^m = (st)^{-m}$ with $m$ even. So $\ker \pi = \lbrace (st)^{2j} : j \in \mathbb{Z} \rbrace = \langle (st)^2 \rangle$. It is infinite cyclic because $st$ has infinite order, and its index is $|G \times H| = 4$ because $\pi$ is onto ([[grp.homs.first-isomorphism]]). In agreement with (a), it has no element of finite order other than $e$.

**Techniques.** [[tech.cyclically-reduce-first]], through the theorem, in (a); [[tech.abelianise]] in (b), where $\pi$ is the map to the largest abelian quotient and membership in the kernel is read off exponent sums.

**Where else.** The kernel of $\pi$ is in fact a free group for every $G$ and $H$, freely generated by the commutators $g h g^{-1} h^{-1}$ with $g \ne e \ne h$; that is [[grp.free.kernel-of-free-product-to-direct-product]], proved later in the cluster. Part (a) is the easy half of that statement, since free groups have no elements of finite order ([[grp.free.free-groups-torsion-free]]); for $C_2 \ast C_2$ part (b) shows the kernel is free of rank $1$, generated by $(st)^2 = s\,t\,s^{-1}t^{-1}$.

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.17 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 17.** Let $P = C_2 \ast C_2$ and $r = st$. (a) For every $n \ge 1$, find a subgroup of index $n$ in $P$ that is isomorphic to $P$. (b) Let $N \ne \lbrace e \rbrace$ be a normal subgroup of $P$. Prove that $P/N$ is finite, and that it is a quotient of the dihedral group $D_m$ of order $2m$ for some $m \ge 1$.

<details>
<summary>Solution</summary>

*Preliminaries.* By [[grp.free.infinite-dihedral-as-free-product]], statement 2: $r$ has infinite order; $\langle r \rangle$ is the set of elements of even length and has index $2$; $s r s^{-1} = r^{-1}$. So every element of $P$ is $r^k$ or $r^k s$ for exactly one $k \in \mathbb{Z}$ (the coset $\langle r \rangle s$ consists of the elements of odd length), and $s r^k = r^{-k} s$ for all $k$. Every $r^k s$ has odd length, hence order $2$.

(a) Let $H_n = \lbrace r^{nq} : q \in \mathbb{Z} \rbrace \cup \lbrace r^{nq} s : q \in \mathbb{Z} \rbrace$. It is closed under products, by the rule $s r^{nq} = r^{-nq} s$: for instance $(r^{na} s)(r^{nb} s) = r^{n(a - b)}$ and $(r^{na} s)\, r^{nb} = r^{n(a-b)} s$. It contains inverses: $(r^{nq})^{-1} = r^{-nq}$ and $(r^{nq} s)^{-1} = r^{nq} s$. So it is a subgroup, and $H_n = \langle r^n, s \rangle$.

*Index.* Every element $r^k s^\epsilon$ of $P$, with $k = j + nq$ and $0 \le j < n$, equals $r^j \cdot r^{nq} s^\epsilon \in r^j H_n$. And $r^j H_n = r^{j'} H_n$ exactly when $r^{j - j'} \in H_n$; the elements of $H_n$ of even length are the $r^{nq}$, and $r$ has infinite order, so this happens exactly when $n$ divides $j - j'$. So $H_n$ has exactly the $n$ cosets $r^j H_n$, $0 \le j < n$.

*Isomorphism.* Put $u = s$ and $v = r^n s$; both have order $2$, and $v u = r^n$, $u v = s r^n s = r^{-n}$. The homomorphisms $\lbrace e, s \rbrace \to H_n$, $s \mapsto u$ and $\lbrace e, t \rbrace \to H_n$, $t \mapsto v$ induce $f \colon P \to H_n$. It is onto, since $u$ and $vu = r^n$ generate $H_n$. A non-empty alternating word of even length is $(st)^k$ or $(ts)^k$ with $k \ge 1$, with image $(uv)^k = r^{-nk}$ or $(vu)^k = r^{nk}$, not $e$ because $r$ has infinite order and $nk \ne 0$. An alternating word of odd length goes to a product of an odd number of elements, each of odd length in $P$; its length is odd (lengths add modulo $2$, because length modulo $2$ is the homomorphism $\varepsilon$ of the proof of that theorem), so it is not $e$. So $f$ has trivial kernel and is an isomorphism $P \to H_n$.

(b) *$N$ contains a non-trivial power of $r$.* If $N$ contains some $r^k$ with $k \ne 0$, there is nothing to do. Otherwise $N$ contains some $z = r^k s$. Since $N$ is normal it contains $r z r^{-1} = r^{k+1} s\, r^{-1} = r^{k+2} s$, and then also $(r^{k+2} s)(r^k s) = r^{k+2} r^{-k} s s = r^2$. So in every case $r^m \in N$ for some $m \ge 1$.

*The quotient by $\langle r^m \rangle$.* The subgroup $\langle r^m \rangle$ is normal in $P$: $r$ commutes with it and $s r^m s^{-1} = r^{-m}$. It has index $m$ in $\langle r \rangle$, which has index $2$ in $P$, so $|P / \langle r^m \rangle| = 2m$. The images $\bar r, \bar s$ generate $P/\langle r^m \rangle$ and satisfy $\bar r^m = e$, $\bar s^2 = e$ and $\bar s \bar r \bar s \bar r = e$. By von Dyck's theorem ([[grp.free.von-dyck]]) there is a homomorphism from $\langle r, s \mid r^m, s^2, srsr \rangle$ onto $P/\langle r^m \rangle$. The presented group is $D_m$, of order $2m$ ([[grp.free.dihedral-presentation]], statement 1), and a map from a set of $2m$ elements onto a set of $2m$ elements is a bijection. So $P/\langle r^m \rangle \cong D_m$.

*Conclusion.* Since $\langle r^m \rangle \le N$, the third isomorphism theorem ([[grp.homs.third-isomorphism]]) gives $P/N \cong (P/\langle r^m \rangle) / (N/\langle r^m \rangle)$, a quotient of $D_m$. It is finite, of order at most $2m$.

**Techniques.** [[tech.rewrite-to-a-normal-form]] (the forms $r^k s^\epsilon$); [[tech.define-on-generators-and-check-relations]] for the map from $D_m$; the recognition of $H_n$ as a free product checks statement 5 of the normal form theorem directly.

**Where else.** A free group of rank $2$ has subgroups of finite index that are free of *larger* rank ([[grp.free.schreier-index-formula]]), so it is not isomorphic to its proper subgroups of finite index; $\mathbb{Z}$ and $C_2 \ast C_2$ are. That every proper quotient is finite also holds for $\mathbb{Z}$ and fails for $F_2$, which has $\mathbb{Z}$ as a quotient. The description of $D_m$ as the group generated by two involutions with product of order $m$ is [[grp.zoo.dn-two-involutions]].

</details>

<!-- unit: kind=exercise id=x.grp.free.free-products.18 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 18.** True or false? Give a proof or a witness for each.

(a) If $G$ and $H$ are finite groups, then $G \ast H$ is finite.
(b) If neither $G$ nor $H$ has an element of finite order other than $e$, then neither has $G \ast H$.
(c) $C_2 \ast C_3 \cong C_2 \ast C_5$.
(d) $C_2 \ast C_2 \ast C_2 \cong C_2 \ast C_4$.
(e) If $g \in G$ and $h \in H$ are not $e$, then the subgroup of $G \ast H$ generated by $g$ and $h$, with the inclusions of $\langle g \rangle$ and $\langle h \rangle$, is a free product of $\langle g \rangle$ and $\langle h \rangle$.
(f) Every element of order $2$ in $C_2 \ast C_3$ is conjugate to $a$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False. (d) False. (e) True. (f) True.

(a) $C_2 \ast C_2$ is infinite: $st$ has infinite order ([[grp.free.false-free-product-of-finite-groups-is-finite]]).

(b) By [[grp.free.torsion-in-free-products]], statement 3, an element of finite order in $G \ast H$ is conjugate to an element of finite order of $G$ or of $H$, which is $e$ by hypothesis; and the only conjugate of $e$ is $e$.

(c) Isomorphic groups have the same number of homomorphisms into any given group. A homomorphism from $C_m \ast C_n$ to $C_3$ is a pair $(x, y)$ with $x^m = e$, $y^n = e$. For $C_2 \ast C_3$ there are $1 \times 3 = 3$; for $C_2 \ast C_5$ there are $1 \times 1 = 1$. (Another witness: $C_2 \ast C_3$ has an element of order $3$ and $C_2 \ast C_5$ has none, by the theorem used in (b).)

(d) Count homomorphisms to $C_2$: from $C_2 \ast C_2 \ast C_2$ there are $2^3 = 8$, from $C_2 \ast C_4$ there are $2 \times 2 = 4$.

(e) Let $f \colon \langle g \rangle \ast \langle h \rangle \to G \ast H$ be induced by the two inclusions. A non-empty reduced sequence of $\langle g \rangle \ast \langle h \rangle$ has terms that are alternately non-identity powers of $g$ and of $h$; these are non-identity elements alternately of $G$ and of $H$, so its value under $f$ is given by a non-empty reduced sequence of $G \ast H$, and is not $e$. The image of $f$ is $\langle g, h \rangle$. By statement 5 of [[grp.free.free-product-normal-form]], applied with $K = \langle g, h \rangle$, the claim holds.

(f) By statement 3 of the theorem, an element of order $2$ is conjugate to an element of order $2$ of $C_2$ or of $C_3$; $C_3$ has none, and the only one in $C_2$ is $a$.

**Techniques.** [[tech.distinguish-by-an-invariant]] in (c) and (d); [[tech.cyclically-reduce-first]], through the theorem, in (b) and (f); (e) applies the recognition statement directly.

**Where else.** Counting homomorphisms into a small group to tell presented groups apart is [[grp.free.invariants-from-presentations]]. Statement (e) is the simplest case of finding a free product inside a group; when the two subgroups do not come from different factors, a set on which they act is used instead ([[grp.free.ping-pong-for-free-products]]). More than (c) and (d) is true: a free product of finite non-trivial groups determines its factors up to isomorphism and order. That follows from the Kurosh subgroup theorem and is stated here without proof.

</details>

## Techniques in this lesson

**[[tech.act-on-normal-forms]]: let the group act on its normal forms.** To show that different normal forms are different elements, make each generating piece act on the set of normal forms and check that the element spelled by a normal form carries the empty form to that form. Used here in Proof A of the normal form theorem, where a whole factor $G_i$ acts at once and writing a reduced sequence as $\langle h; r \rangle$ makes the action a left multiplication. Where else: [[grp.free.reduced-words.proof-van-der-waerden-action]] for free groups; [[grp.free.quaternion-presentation.proof-act-on-the-normal-forms]] for a finite presented group; Cayley's theorem [[grp.permutations.cayley]] is the same action for a group already known.

**[[tech.diamond-lemma]]: join two one-step rewrites.** To show a terminating rewriting system has unique irreducible forms, show that any two single steps on one element can be continued to a common element. Used here in Proof B of the normal form theorem and in Exercise 11. Where else: [[grp.free.reduced-words.proof-diamond-lemma]]; the lemma itself is [[grp.free.confluence-lemma]], and [[grp.free.false-local-confluence-suffices]] shows why termination is needed.

**[[tech.universal-property-uniqueness]]: identify a group by what it receives.** To show that a group is the free product (or free group, or product) one expects, check that it has the universal property; two groups with the same universal property are isomorphic by exactly one isomorphism compatible with the canonical maps. Used here in the proof of [[grp.free.free-product-unique]], in the proof of the presentation theorem, in statement 4 of the normal form theorem and in Exercises 4, 12 and 15. Where else: [[grp.free.free-group-unique]]; [[grp.products.product-universal-property]]; [[grp.homs.quotient-universal-property]]. This technique is proposed in the cluster's `proposals.yaml`.

**[[tech.retract-onto-a-factor]]: map back onto the piece.** To show that a piece embeds in a larger group and to compute modulo the rest, build a homomorphism from the larger group back onto the piece that restricts to the identity on it. Used here in Proof A of the theorem on the factors (injectivity, trivial intersection, the kernel as a normal closure, the map to the direct product) and in Exercise 10(b). Where else: the projections of a direct product restricted to a factor ([[grp.products.direct-product]]); a semidirect product $N \rtimes H$ retracts onto $H$ ([[grp.products.semidirect-product]]); a free group $F(X \cup Y)$ retracts onto $F(X)$ by killing $Y$ ([[grp.free.maps-between-free-groups]]). This technique is proposed in the cluster's `proposals.yaml`; its nearest registered neighbour is [[tech.split-with-a-section]], which is the same pair of maps read from the other side.

**[[tech.define-on-generators-and-check-relations]]: von Dyck's theorem as a habit.** Used here in the proof of the presentation theorem (twice: for the maps $j_i$ and for the induced map), in Exercise 13 (order $6$) and in Exercise 17 (the map from $D_m$). Where else: [[grp.free.von-dyck]] and every recognition of a presented group in [[grp.free.presentation-recognition]].

**[[tech.cyclically-reduce-first]]: conjugate until the ends cannot combine.** Before asking about the order of an element, conjugate it to a cyclically reduced form, whose powers are reduced as written. Used here in the proof of [[grp.free.torsion-in-free-products]] and in Exercises 2, 9, 16 and 18. Where else: [[grp.free.free-groups-torsion-free]], [[grp.free.conjugacy-in-free-groups]], [[grp.free.commuting-elements]].

**[[tech.play-ping-pong]]: follow a point through the word.** Find disjoint sets such that each non-identity element of one factor throws the other set into its own; then a non-empty reduced sequence moves a point outside both sets, so it is not the identity. Used here in Proof B of [[grp.free.infinite-dihedral-as-free-product]]. Where else: [[grp.free.ping-pong]], [[grp.free.ping-pong-for-free-products]], [[grp.free.sanov-subgroup]], [[grp.free.psl2z-is-free-product]].

**[[tech.pin-down-a-map-by-generator-images]]: a homomorphism is where the generators go.** Used here in Exercises 3, 5, 8 and 13: a homomorphism out of $C_m \ast C_n$ is a pair $(x, y)$ with $x^m = y^n = e$, and nothing else. Where else: [[grp.homs.homs-from-cyclic]], [[grp.free.homs-out-of-a-presentation]].

**[[tech.rewrite-to-a-normal-form]], used to tell elements apart.** Used here in Exercises 6, 7 and 17: two elements are compared through their reduced sequences, or through the forms $r^k s^\epsilon$. Where else: [[grp.free.free-group-small-rank]], [[grp.free.dihedral-presentation]].

**[[tech.abelianise]] and [[tech.distinguish-by-an-invariant]].** A homomorphism to $\mathbb{Z}/2$ separates the two classes of involutions in Exercise 8 and lists the subgroups of index $2$; exponent sums describe the kernel in Exercise 16(b); counts of homomorphisms tell free products apart in Exercise 18. Where else: [[grp.free.rank]], [[grp.free.invariants-from-presentations]].

**[[tech.detect-in-a-concrete-model]].** The examples map $C_2 \ast C_3$ to $S_3$ and $C_6$ and $C_2 \ast C_2$ to the symmetries of $\mathbb{Z}$; the false statement [[grp.free.false-trivial-intersection-and-generation-suffice]] is a model that is too small. Where else: [[grp.free.presentation-recognition]].

**Used once each.** [[tech.narrow-the-sylow-count]] and [[tech.let-the-group-act]] in Exercise 13, where a group of order $12$ or $24$ acts on its Sylow $3$-subgroups (where else: [[grp.sylow.counting]], [[grp.sylow.simple-embeds-in-alternating]]); [[tech.do-linear-algebra-over-fp]] in Exercise 10(d) (where else: [[grp.free.free-group-needs-rank-generators]]); [[tech.count-elements-by-order]] in Exercise 5, for the numbers of solutions of $x^2 = e$ and $y^3 = e$ (where else: [[grp.free.homs-out-of-a-presentation]]); [[tech.extend-from-a-free-basis]] in Exercise 12, for the homomorphisms out of $\mathbb{Z}$ (where else: [[grp.free.universal-property]]).

Exercises 1 and 14 use none of these; each says so in its solution.

## Connections

- **What the lesson uses.** From this cluster: words over an alphabet and rewriting systems ([[grp.free.words-over-an-alphabet]], [[grp.free.rewriting-system]], [[grp.free.confluence-lemma]]) for the normal form; von Dyck's theorem ([[grp.free.von-dyck]]) for the presentation theorem; the presentation of the infinite dihedral group ([[grp.free.infinite-dihedral-presentation]]) for Proof A of the last theorem. From elsewhere: homomorphisms, generation, normal closures, quotients and the first isomorphism theorem.
- **What it generalises.** The normal form theorem generalises the uniqueness of reduced words ([[grp.free.reduced-words]]), and both of its proofs are the proofs given there, carried from letters to factors. The free group on $X$ is the free product of infinite cyclic groups, one for each element of $X$ ([[grp.free.free-product-presentation]], consequence (a)); the theorem on elements of finite order then specialises to [[grp.free.free-groups-torsion-free]].
- **What it contrasts with.** The direct product ([[grp.products.direct-product]]). Both have a universal property, with the arrows in opposite directions: pairs of homomorphisms *into* $G$ and $H$ combine to one into $G \times H$ ([[grp.products.product-universal-property]]); pairs of homomorphisms *out of* $G$ and $H$ combine to one out of $G \ast H$. The canonical map $G \ast H \to G \times H$ is onto, and its kernel is free ([[grp.free.kernel-of-free-product-to-direct-product]]).
- **What uses it.** The ping-pong lemma for free products ([[grp.free.ping-pong-for-free-products]]) verifies condition (b) of statement 5 of the normal form theorem; [[grp.free.psl2z-is-free-product]] identifies $C_2 \ast C_3$ with a group of matrices up to sign; [[grp.free.free-product-contains-free-group]] finds free subgroups of rank $2$ in free products; the mixed sheet returns to the kernel of $G \ast H \to G \times H$.
- **What it is easily confused with.** A free product of finite groups is not finite; elements of finite order need not lie in the factors, only in their conjugates; subgroups are not free products of subgroups of the factors; generation and trivial intersection do not make a free product; a free product of cyclic groups is not a free group unless the factors are infinite. Each is a false statement above with a witness.
- **Stated without proof, and not used.** The subgroup theorem of Kurosh (every subgroup of a free product is a free product of a free group and of conjugates of subgroups of the factors), the theorem of Grushko ($d(G \ast H) = d(G) + d(H)$), and the theorem of Baer and Levi (no group is both a non-trivial free product and a non-trivial direct product). None has a unit in the library at the time of writing.
- **Outside group theory.** One connection is known to the writer and is not developed: in topology, the fundamental group of two spaces joined at one point is the free product of their fundamental groups. The library has fundamental groups only as a picture, in [[grp.free.eg-fundamental-groups-stated-without-proof]], and this fact is not stated there. No other connection outside group theory was looked for.

## Check record

**Mathematical audit, 10 December 2026.** Re-derived the normal form and torsion arguments and the exercise solutions. Ran the existing Python check and an independent SageMath census of the small quotients and dihedral kernels. The writer's doubts are in `notes/11-free-products.writer.md`.

**What the script checks.** `checks/free_products.py` runs in a few seconds and recomputes concrete claims; it proves no general statement. It implements sequences over a family of small groups, the two kinds of step, an exhaustive search for all irreducible forms of a sequence, the action $\sigma$ of Proof A, the product, inverse, powers and cyclic reduction of reduced sequences, permutation groups, and an enumeration of the regular permutation actions of $C_2 \ast C_3$ of a given degree. It asserts:

- [[grp.free.pair-commuting-pairs-and-all-pairs]]: the counts $4$, $16$, $10$ in $S_3$, the products $(1\,2)(2\,3)$ and $(2\,3)(1\,2)$, and the value of $ststs$.
- The six examples: every product, inverse and chain of steps shown; the counts of reduced sequences by length; the table of images of alternating words, for all words of length at most $14$, and the path of the point $\tfrac13$; the values in $S_3$ and $C_6$; the table of orders in $C_2 \ast C_3$ for all reduced sequences of length at most $8$; that no homomorphism $V_4 \to S_3$ sends the two generators to $(1\,2)$ and $(2\,3)$, by listing all maps.
- [[grp.free.infinite-dihedral-as-free-product.proof-reflections-play-ping-pong]]: for every alternating word of length at most $14$, the position of the point $\tfrac13$ after each letter (in $A$ after $s$, in $B$ after $t$), and that the images of these words in the group of maps $x \mapsto \pm x + c$ are pairwise different.
- The false statements, except the last: the lengths of $(st)^n$ for $n \le 11$, $(sts)^2 = e$, the non-commuting pairs, the orders used, and the value of $[a, b, a, b]$ in $S_3$.
- Exercises 1, 2, 3, 5, 9, 14: every stated answer. Exercise 13: the regular actions of degrees $6, 12, 18, 24$ are enumerated and each is matched with one of $C_6, S_3, A_4, C_3 \times S_3, S_4, C_2 \times A_4$ by an explicit isomorphism on generators; the numbers of generating pairs in these six groups; that $D_6$ has no generating pair; that the pair given generates $A_5$. Exercise 18: the four counts of homomorphisms.
- Instances only, for general statements: the normal form theorem (every sequence of length at most $6$, $7$, $5$, $4$ over the letters of $C_2 \ast C_3$, $C_2 \ast C_2$, $C_3 \ast C_3$ and a window of $\mathbb{Z} \ast C_2$ has exactly one irreducible form, equal to $\sigma_w([\,])$; $\sigma_i$ is a homomorphism on all reduced sequences of length at most $4$; associativity on all triples of reduced sequences of length at most $3$); the retraction and the map to the direct product (on balls of radius $4$); the theorem on finite order (ball of radius $8$ in $C_2 \ast C_3$); the centre and the centralisers of Exercises 6 and 7 (balls of radius $4$ to $7$ in $C_2 \ast C_3$, $C_2 \ast C_2$, $C_3 \ast C_3$, $S_3 \ast C_2$); Exercises 8, 16 and 17 (words of bounded length: the three kernels of Exercise 8 against the subgroups generated by the stated elements, the kernel of Exercise 16(b), and for Exercise 17 the subgroup generated by $s$ and $r^n s$ for $n \le 5$, its cosets, and the injectivity of the map from alternating words). Exercises 6, 7, 8, 16 and 17 carry `check=script` for these instances; their general arguments are not checked by the script.

**Units without a `script` mark.** The two definitions, the six theorems and all their proofs except one (Proof B of the theorem on $C_2 \ast C_2$, the ping-pong proof, whose concrete claims the script asserts on words up to length $14$), the false statement [[grp.free.false-existence-without-uniqueness-defines-the-free-product]], and Exercises 4, 10, 11, 12 and 15: these are general arguments. The theorems are tested on instances as listed, which is not a check of the statements.

**Objections resolved.** Included the empty family in the torsion statement, corrected the centraliser claim and the dihedral normal-form ranges, and distinguished the triangle groups from their quotients. Made the termination hypothesis explicit in the rewriting remark.

**Departures from the plan.**

1. *A theorem added:* [[grp.free.free-product-unique]] (uniqueness up to a unique isomorphism, and generation by the images). The plan has it only as an exercise theme, but the planned proof of the presentation theorem quotes it, so it is a unit with a proof; Exercise 15 (order the lines) is what remains of the theme.
2. *A definition added:* [[grp.free.cyclically-reduced-sequence]].
3. *The normal form theorem has five statements.* The plan's gist is statements 1, 2, 3 and 4. Statement 5 (recognising a free product) is added, because Proof A of the last theorem, Exercises 8, 17 and 18 and the later ping-pong lemma need it. A third proof unit, `proof-evaluate-sequences`, proves statements 3 to 5; the two planned proofs prove statements 1 and 2.
4. *Proof A is not worded as the plan words it.* The plan says "these are actions of $G$ and of $H$, so every product acts". Before the theorem there is no group in which to take products, so the proof defines $\sigma_w$ for a sequence as a composite of permutations, shows that steps do not change it, and obtains the group afterwards as a group of permutations.
5. *Families.* The definition, the normal form theorem, the presentation theorem and the theorem on finite order are stated for a family of groups; the theorem on the factors is stated for two groups with a remark on families. "A free group of rank $n$ is a free product of $n$ infinite cyclic groups" is proved through the family version of the presentation theorem, not by iterating.
6. *The plan's false statement "$G \ast H \cong G \times H$ ... holds only when a factor is trivial".* That no isomorphism exists for any two non-trivial groups is a theorem (Baer and Levi) that the lesson does not prove. The unit proves the cases of finite groups and of a factor with non-trivial centre, proves that the canonical map is never injective for non-trivial factors, and states the general result without proof.
7. *Proof B of the last theorem* does not show that "an alternating word moves the point $\tfrac13$ by a distance growing with its length", as the plan's idea line says. It shows that the point lands in one of two sets not containing $\tfrac13$, which is all that is needed; the growth is visible in the example. The maps act on $\mathbb{Q}$, since on $\mathbb{Z}$ there is no point between $0$ and $\tfrac12$, and a paragraph ties the action on $\mathbb{Q}$ to the group of maps of $\mathbb{Z}$.
8. *Units added:* a second proof of the theorem on the factors (`proof-read-off-the-normal-form`); two false statements ([[grp.free.false-trivial-intersection-and-generation-suffice]], [[grp.free.false-existence-without-uniqueness-defines-the-free-product]]).
9. *Techniques.* The plan lists `tech.universal-property-uniqueness`, `tech.cyclic-reduction`, `tech.define-a-map-on-generators` and `tech.retract-onto-a-factor`, none of which is in the registry. The lesson uses [[tech.cyclically-reduce-first]] (already proposed by this cluster) and the registry's [[tech.define-on-generators-and-check-relations]] for the second and third, and proposes the first and fourth under the plan's ids.
10. *Exercise themes.* All fifteen themes are covered, with these changes: the theme "true or false: ... $G \ast H$ determines the pair" is not set as a statement to settle, since its proof is out of reach here; Exercise 18 settles two instances and states the general fact without proof. The theme "the kernel of $G \ast H \to G \times H$ is free" is set only as "has no element of finite order" plus the case $C_2 \ast C_2$. The explore exercise gives the complete list of quotients of $C_2 \ast C_3$ of order at most $24$, with a proof by hand and an independent enumeration in the script. Added beyond the themes: Exercise 3 and Exercise 14.
11. *Assumed units.* The `assumes` list is longer than the plan's; each addition has its reason in the front matter. The plan's `grp.free.reduced-words` and `grp.free.cyclically-reduced-word` are assumed only for comparison: no proof here uses them.
