---
id: lesson.grp.homs.kernels-and-projections
title: "Kernels are the normal subgroups; images and preimages of subgroups"
cluster: grp.homs
state: draft
assumes:
  - id: grp.homs.homomorphism
    reason: "Every statement is about a homomorphism, its kernel or its image. The proofs use that a homomorphism sends e to e and an inverse to the inverse of the image."
  - id: grp.cosets.normal-subgroup
    reason: "Proof A that a kernel is normal checks that g K g^{-1} lies in K for every g; Proof B checks that every left coset of K is a right coset. Both are descriptions of normality given there."
  - id: grp.cosets.quotient-group
    reason: "The projection onto G/N is a homomorphism because the product in G/N is (aN)(bN) = abN; the lesson does not construct G/N again."
  - id: grp.cosets.coset-equality
    reason: "The kernel of the projection is found from aN = N if and only if a lies in N, and the fibres of a homomorphism from f(x) = f(a) if and only if a^{-1}x lies in the kernel."
  - id: grp.foundations.subgroup
    reason: "The proofs that a preimage and an image of a subgroup are subgroups check the conditions of the subgroup test."
  - id: grp.cosets.index-two-normal
    reason: "The solution of Exercise 8 uses that a subgroup of index 2 is normal."
  - id: grp.cosets.lagrange
    reason: "The solutions of Exercises 3 and 13 use that the order of a subgroup of a finite group divides the order of the group."
  - id: grp.foundations.subgroups-of-cyclic
    reason: "The example of reduction modulo 12 and Exercises 1, 14 and 15(c) use that the subgroups of Z are the sets dZ and that a cyclic group of order n has exactly one subgroup of each order dividing n."
  - id: grp.foundations.even-order-involution
    reason: "Part (c) of Exercise 3 uses that a group of even order has an element of order 2, to show that every non-trivial subgroup of Q_8 contains -1."
  - id: grp.cosets.normaliser
    reason: "Exercise 9 compares the normaliser of a subgroup of H with the normaliser of its preimage."
  - id: grp.cosets.abelian-all-normal
    reason: "Several places use that every subgroup of an abelian group is normal: the opening pair (6Z in Z), Exercise 3(b) (the subgroups of the abelian quotient Q_8/Z), Exercise 8(b) (a subgroup of V), Exercise 11, and three false statements (T normal in the abelian group T, twice; the image normal because the codomain {1, -1} is abelian)."
  - id: grp.permutations.sign
    reason: "A forward reference, used only as a concrete homomorphism: the example of the sign on S_3, the witness of one false statement and Exercises 6, 8, 10 and 15 use that the sign is a surjective homomorphism onto {1, -1} with kernel A_n."
  - id: grp.products.direct-product
    reason: "A forward reference, used only as a concrete group: part (a) of Exercise 12 maps into G/M x G/N with the product taken coordinate by coordinate."
  - id: grp.zoo.d4
    reason: "The opening pair and Exercises 2, 8, 13 and 15 use D_4 with its ten subgroups."
  - id: grp.zoo.s3
    reason: "Most witnesses to false statements live in S_3."
  - id: grp.zoo.v4
    reason: "The witnesses that images do not preserve intersections and that f^{-1}(f(A)) need not be A use a homomorphism from V_4 onto a group of order 2; Exercise 14 contrasts with it."
  - id: grp.zoo.q8
    reason: "Exercise 3 projects Q_8 onto its quotient by the centre."
techniques: [tech.show-normal-as-a-kernel, tech.fibres-are-cosets, tech.turn-coset-equality-into-membership, tech.lift-from-a-quotient, tech.multiply-by-a-normal-subgroup, tech.map-into-a-product-by-components, tech.dualise-the-statement, tech.drop-a-hypothesis, tech.ask-for-the-converse]
connections:
  - from: grp.homs.kernel-normal
    rel: equivalent-to
    to: grp.cosets.normal-subgroup
    reason: "The theorem adds one more description to the list of equivalent descriptions of a normal subgroup: a subgroup of G is normal exactly when it is the kernel of a homomorphism defined on G."
  - from: grp.homs.canonical-projection
    rel: uses
    to: grp.cosets.quotient-group
    reason: "That the projection a -> aN preserves products is the definition of the product of cosets in G/N."
  - from: grp.homs.first-isomorphism
    rel: uses
    to: grp.homs.kernel-normal
    reason: "The first isomorphism theorem forms the quotient of G by ker f, which is a group only because ker f is normal."
  - from: grp.homs.correspondence
    rel: uses
    to: grp.homs.image-preimage-formulas
    reason: "Applied to the projection G -> G/N, the formulas say that taking the image of a subgroup containing N and then the preimage gives the subgroup back, and that taking a preimage and then the image gives back any subgroup of G/N; these are the two halves of the correspondence."
  - from: grp.homs.image-preimage-formulas
    rel: illuminates
    to: grp.cosets.subgroup-times-normal
    reason: "With f the projection onto G/N, the first formula says that AN is the preimage of the subgroup π(A), so AN is a subgroup for every subgroup A, without a computation with products."
  - from: grp.homs.preimage-of-subgroup
    rel: contrasts-with
    to: grp.homs.image-of-normal-subgroup
    reason: "Preimages carry normal subgroups to normal subgroups for every homomorphism; images do so only onto the image of the map, and the inclusion of a subgroup of order 2 in S_3 shows that surjectivity cannot be dropped."
checks:
  scripts: [checks/kernels_and_projections.py]
  attack: {date: 2026-12-04, objections: 17, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the units changed in round 1 and the rest of the lesson"}
---

# Kernels are the normal subgroups; images and preimages of subgroups

Throughout, $G$ and $H$ are groups, each with identity written $e$, and $f : G \to H$ is a homomorphism with kernel $\ker f = \lbrace x \in G : f(x) = e \rbrace$ and image $\operatorname{im} f = \lbrace f(x) : x \in G \rbrace$ ([[grp.homs.homomorphism]]). Recall from [[grp.cosets.normal-subgroup]] that a subgroup $N$ of $G$ is normal, written $N \trianglelefteq G$, when $aN = Na$ for every $a \in G$; equivalently, when $a N a^{-1} \subseteq N$ for every $a \in G$. For $N \trianglelefteq G$ the cosets of $N$ form the quotient group $G/N$ with product $(aN)(bN) = abN$ ([[grp.cosets.quotient-group]]).

## Two cases first

<!-- unit: kind=pair id=grp.homs.pair-projections-of-z-and-d4 check=attacked,script -->
**Two projections onto a quotient.**

*Case 1: the integers modulo $6$.* The group $\mathbb{Z}$ is written additively, and $6\mathbb{Z}$ is a normal subgroup because $\mathbb{Z}$ is abelian. Send each integer $a$ to its coset $a + 6\mathbb{Z}$ in $\mathbb{Z}/6\mathbb{Z}$. Adding two integers and then taking the coset gives the same as taking the cosets and adding them, so this rule is a homomorphism. The integers sent to the zero coset $6\mathbb{Z}$ are exactly the multiples of $6$: the kernel is $6\mathbb{Z}$ itself. Now take the subgroup of $\mathbb{Z}/6\mathbb{Z}$ consisting of the three cosets $6\mathbb{Z}$, $2 + 6\mathbb{Z}$, $4 + 6\mathbb{Z}$, and collect every integer sent into it. These are the integers whose remainder on division by $6$ is $0$, $2$ or $4$, that is the even integers: the set collected is the subgroup $2\mathbb{Z}$, and it is the union of the three cosets that were chosen.

*Case 2: the symmetries of a square modulo the half turn.* Let $D_4$ act on the corners $1, 2, 3, 4$ of a square, with $r = (1\,2\,3\,4)$ and $s = (2\,4)$, so that $D_4 = \lbrace e, r, r^2, r^3, s, rs, r^2 s, r^3 s \rbrace$ and $s r s^{-1} = r^{-1}$. The half turn $r^2$ commutes with every element, so $N = \lbrace e, r^2 \rbrace$ is normal. The quotient $D_4/N$ has four elements:

$$N = \lbrace e, r^2 \rbrace, \quad rN = \lbrace r, r^3 \rbrace, \quad sN = \lbrace s, r^2 s \rbrace, \quad rsN = \lbrace rs, r^3 s \rbrace .$$

Send each $g \in D_4$ to its coset $gN$. The elements sent to the identity coset $N$ are exactly $e$ and $r^2$: the kernel is $N$. The two cosets $N$ and $rN$ form a subgroup of $D_4/N$, since $(rN)(rN) = r^2 N = N$. The elements of $D_4$ sent into it are $e, r^2, r, r^3$: the rotation subgroup $\langle r \rangle$, the union of the two cosets chosen.

**Prompt.** In each case a group is sent to its quotient by a normal subgroup. What is the kernel, compared with the subgroup used to form the quotient? When a subgroup of the quotient is pulled back, what kind of subset of the original group comes out, and how is it built from cosets?

<details>
<summary>What the two cases share</summary>

In both cases the kernel of the map $a \mapsto$ (coset of $a$) is the very subgroup used to form the quotient. So every normal subgroup turns up as a kernel; the lesson shows that, conversely, every kernel is a normal subgroup.

In both cases pulling back a subgroup of the quotient gives a subgroup of the original group ($2\mathbb{Z}$, and $\langle r \rangle$). It contains the kernel, and it is a union of cosets of the kernel, one coset for each element of the subgroup of the quotient that was pulled back: three cosets of $6\mathbb{Z}$, two cosets of $N$. Pulling back along any homomorphism gives a subgroup in the same way; that and its companions for images are the second half of the lesson.

</details>

## Statements

<!-- unit: kind=theorem id=grp.homs.canonical-projection check=attacked -->
**Proposition (the projection onto a quotient).** Let $N \trianglelefteq G$. The map

$$\pi : G \to G/N, \qquad \pi(a) = aN$$

is a surjective homomorphism, and $\ker \pi = N$. Its fibre over the coset $aN$, that is the set of elements sent to $aN$, is the coset $aN$ itself. The map $\pi$ is called the *canonical projection* (or *quotient map*) of $G$ onto $G/N$.

<!-- unit: kind=theorem id=grp.homs.kernel-normal check=attacked -->
**Theorem (kernels are exactly the normal subgroups).**

1. The kernel of every homomorphism $f : G \to H$ is a normal subgroup of $G$.
2. Every normal subgroup $N$ of $G$ is the kernel of a homomorphism defined on $G$, namely the projection $\pi : G \to G/N$.
3. Every nonempty fibre of a homomorphism $f : G \to H$ is a coset of its kernel $K$, on either side: for $a, x \in G$, $\ f(x) = f(a)$ if and only if $x \in aK$, if and only if $x \in Ka$. So $f^{-1}(\lbrace f(a) \rbrace) = aK = Ka$.

So a subgroup of $G$ is normal if and only if it is the kernel of some homomorphism from $G$ to some group.

<!-- unit: kind=definition id=grp.homs.image-and-preimage check=attacked -->
**Definition (image and preimage of a subset).** Let $f : S \to T$ be any map of sets. For a subset $X \subseteq S$, the *image* of $X$ is

$$f(X) = \lbrace f(x) : x \in X \rbrace \subseteq T ,$$

and for a subset $Y \subseteq T$, the *preimage* of $Y$ is

$$f^{-1}(Y) = \lbrace x \in S : f(x) \in Y \rbrace \subseteq S .$$

The notation $f^{-1}(Y)$ does not ask $f$ to be invertible; it names a subset of $S$ for every map $f$. So $f$ gives two maps between families of subsets: $X \mapsto f(X)$ from subsets of $S$ to subsets of $T$, and $Y \mapsto f^{-1}(Y)$ from subsets of $T$ to subsets of $S$. The *fibre* of $f$ over $t \in T$ is $f^{-1}(\lbrace t \rbrace)$. For a homomorphism, $\operatorname{im} f = f(G)$ and $\ker f = f^{-1}(\lbrace e \rbrace)$. A subset $X \subseteq S$ is a *union of fibres* when $X = f^{-1}(f(X))$, that is, when any element of $S$ with the same value as an element of $X$ lies in $X$.

<!-- unit: kind=theorem id=grp.homs.image-preimage-set-rules check=attacked -->
**Proposition (images and preimages against the set operations).** Let $f : S \to T$ be a map of sets, let $(X_i)_{i \in I}$ be a family of subsets of $S$ and $(Y_i)_{i \in I}$ a family of subsets of $T$, with $I$ not empty, and let $A, B \subseteq S$ and $Y \subseteq T$.

1. Preimages preserve everything: $f^{-1}\big(\bigcup_i Y_i\big) = \bigcup_i f^{-1}(Y_i)$, $\ f^{-1}\big(\bigcap_i Y_i\big) = \bigcap_i f^{-1}(Y_i)$, and $f^{-1}(T \setminus Y) = S \setminus f^{-1}(Y)$.
2. Images preserve unions, $f\big(\bigcup_i X_i\big) = \bigcup_i f(X_i)$, but for intersections only an inclusion holds: $f\big(\bigcap_i X_i\big) \subseteq \bigcap_i f(X_i)$.
3. $A \subseteq f^{-1}(f(A))$, and $f(f^{-1}(Y)) = Y \cap f(S)$.
4. If $A$ is a union of fibres, then $f(A \cap B) = f(A) \cap f(B)$. If $f$ is injective, every subset is a union of fibres, so then $f(A \cap B) = f(A) \cap f(B)$ for all $A$ and $B$.

Both $X \mapsto f(X)$ and $Y \mapsto f^{-1}(Y)$ preserve inclusion.

<!-- unit: kind=theorem id=grp.homs.preimage-of-subgroup check=attacked -->
**Theorem (preimages of subgroups).** Let $f : G \to H$ be a homomorphism and $L \le H$.

1. $f^{-1}(L)$ is a subgroup of $G$ that contains $\ker f$, and it is a union of cosets of $\ker f$: if $x \in f^{-1}(L)$ then $x \ker f \subseteq f^{-1}(L)$.
2. If $L \trianglelefteq H$ then $f^{-1}(L) \trianglelefteq G$.

No hypothesis on $f$ is needed beyond its being a homomorphism.

<!-- unit: kind=theorem id=grp.homs.image-of-normal-subgroup check=attacked -->
**Theorem (images of subgroups and of normal subgroups).** Let $f : G \to H$ be a homomorphism.

1. If $A \le G$ then $f(A) \le H$.
2. If $N \trianglelefteq G$ then $f(N) \trianglelefteq \operatorname{im} f$.
3. So if $f$ is surjective and $N \trianglelefteq G$, then $f(N) \trianglelefteq H$.

Part 1 was met with the definition of a homomorphism ([[grp.homs.homomorphism]]); it is proved again below because part 2 rests on it. Part 3 needs surjectivity: see [[grp.homs.false-image-of-normal-is-normal]].

<!-- unit: kind=theorem id=grp.homs.image-preimage-formulas check=attacked -->
**Theorem (going down and back up).** Let $f : G \to H$ be a homomorphism with kernel $K$.

1. For every subset $X$ of $G$, $\ f^{-1}(f(X)) = XK = KX$, where $XK = \lbrace xk : x \in X,\ k \in K \rbrace$.
2. For every subset $Y$ of $H$, $\ f(f^{-1}(Y)) = Y \cap \operatorname{im} f$.
3. For a subgroup $A$ of $G$ the following are equivalent: $A$ is the preimage of some subset of $H$; $K \subseteq A$; $A = f^{-1}(f(A))$. When they hold, $A$ is the preimage of the subgroup $f(A)$.
4. For every subgroup $A$ of $G$, the set $AK$ is a subgroup of $G$: it is the preimage of the subgroup $f(A)$, and it is the smallest subgroup of $G$ that contains both $A$ and $K$.

In words: going down to $H$ and back up adds the kernel; going up to $G$ and back down cuts down to the image.

## Proofs

<!-- unit: kind=proof id=grp.homs.canonical-projection.proof-read-off-the-quotient of=grp.homs.canonical-projection check=attacked -->
**Proof that the projection is a surjective homomorphism with kernel $N$.**

*Idea.* The product in $G/N$ was defined so that this map preserves products; the kernel is read off the criterion for a coset to equal $N$.

*Homomorphism.* For $a, b \in G$, $\pi(a)\pi(b) = (aN)(bN) = abN = \pi(ab)$, by the definition of the product in $G/N$ ([[grp.cosets.quotient-group]]).

*Surjective.* Every element of $G/N$ is a coset $aN$ for some $a \in G$, and $aN = \pi(a)$.

*Kernel.* The identity of $G/N$ is the coset $eN = N$. For $a \in G$, $aN = N$ holds if and only if $a \in N$, by the criterion for equality of cosets ([[grp.cosets.coset-equality]]): $aN = eN$ if and only if $e^{-1}a = a \in N$. So $\ker \pi = N$.

*Fibres.* For $a, b \in G$, $\pi(b) = \pi(a)$ means $bN = aN$, which holds if and only if $b \in aN$, again by [[grp.cosets.coset-equality]]. So the fibre over $aN$ is $aN$. $\blacksquare$

*Uses.* [[grp.cosets.quotient-group]], [[grp.cosets.coset-equality]].
*Packaging.* Direct. There is one idea here; no second proof is offered, since every step is a definition read off.

<!-- unit: kind=proof id=grp.homs.kernel-normal.proof-conjugate-lands-in-kernel of=grp.homs.kernel-normal check=attacked -->
**Proof A that kernels are exactly the normal subgroups: conjugate an element of the kernel.**

*Idea.* A homomorphism sends a conjugate $g k g^{-1}$ to the conjugate $f(g) f(k) f(g)^{-1}$; if $f(k) = e$, that conjugate is $f(g) f(g)^{-1} = e$.

*Part 1.* Write $K = \ker f$. It is a subgroup of $G$ ([[grp.homs.homomorphism]]); the proof is also the case $L = \lbrace e \rbrace$ of [[grp.homs.preimage-of-subgroup]], whose proof does not use this theorem for the subgroup part. Let $g \in G$ and $k \in K$. Since $f$ is a homomorphism, applied twice,

$$f(g k g^{-1}) = f(g)\, f(k)\, f(g^{-1}) = f(g)\, e\, f(g)^{-1} = e ,$$

where the middle step uses $f(k) = e$ and $f(g^{-1}) = f(g)^{-1}$, which holds because $f(g) f(g^{-1}) = f(g g^{-1}) = f(e) = e$. So $g k g^{-1} \in K$. Since $g$ and $k$ were arbitrary, $g K g^{-1} \subseteq K$ for every $g \in G$, and this is one of the descriptions of a normal subgroup in [[grp.cosets.normal-subgroup]]. (Applying it with $g^{-1}$ in place of $g$ gives $g^{-1} K g \subseteq K$, that is $K \subseteq g K g^{-1}$, so in fact $g K g^{-1} = K$.)

*Part 2.* Let $N \trianglelefteq G$. By [[grp.homs.canonical-projection]], $\pi : G \to G/N$ is a homomorphism with kernel $N$.

*Part 3.* Let $a, x \in G$. Multiplying $f(x) = f(a)$ on the left by $f(a)^{-1}$, and the result on the left by $f(a)$ for the converse, shows that $f(x) = f(a)$ if and only if $f(a)^{-1} f(x) = e$. Since $f(a)^{-1} f(x) = f(a^{-1}) f(x) = f(a^{-1} x)$, this says $a^{-1} x \in K$, that is $x \in aK$. By part 1, $K$ is normal, so $aK = Ka$.

*The final sentence.* Part 1 says every kernel of a homomorphism on $G$ is normal, and part 2 that every normal subgroup is such a kernel. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.cosets.normal-subgroup]], [[grp.homs.canonical-projection]].
*Packaging.* Direct, in both parts.

<!-- unit: kind=proof id=grp.homs.kernel-normal.proof-left-and-right-fibres of=grp.homs.kernel-normal check=attacked -->
**Proof B of parts 1 and 3: a nonempty fibre is a left coset and a right coset at once.**

*Idea.* The set of elements with the same value as $a$ can be described from the left, as $a \ker f$, and from the right, as $(\ker f)\, a$. One set, two descriptions: so the left coset equals the right coset.

Write $K = \ker f$, a subgroup of $G$ ([[grp.homs.homomorphism]]), and fix $a \in G$. For $x \in G$:

- $f(x) = f(a)$ holds if and only if $f(a^{-1} x) = f(a)^{-1} f(x) = e$, that is $a^{-1} x \in K$, that is $x \in aK$. (Multiply both sides of $f(x) = f(a)$ on the left by $f(a)^{-1}$ for one direction, by $f(a)$ for the other.)
- $f(x) = f(a)$ holds if and only if $f(x a^{-1}) = f(x) f(a)^{-1} = e$, that is $x a^{-1} \in K$, that is $x \in Ka$. (The same, multiplying on the right.)

So the fibre $f^{-1}(\lbrace f(a) \rbrace)$ equals both $aK$ and $Ka$, which is part 3, and therefore $aK = Ka$. This holds for every $a \in G$, so $K \trianglelefteq G$ by the description of normality by cosets in [[grp.cosets.normal-subgroup]], which is part 1. Part 2 is proved as in Proof A. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct.

**Comparing the two proofs.** They have different ideas, and both reach part 3, by opposite routes. Proof A works one element at a time: it pushes a conjugate through $f$, using only that $f$ respects products and inverses, and gets normality; then it finds each fibre as a left coset and uses normality to make it a right coset as well. Proof B works with whole fibres: it finds each fibre as a left coset and, separately, as a right coset, and reads normality off the equality of the two. What Proof B shows and Proof A hides is the reason the left and right cosets of a kernel agree: each is the set of elements with one value. Part 3 is what the first isomorphism theorem needs ([[grp.homs.first-isomorphism]]), and its left-coset form is enough there: it says that $f(a)$ depends only on the coset $aK$ and that different cosets have different values. Proof A generalises in another direction: the same computation shows that the preimage of any normal subgroup is normal (Proof A of [[grp.homs.preimage-of-subgroup]] below). Neither proof can be run for a map that does not respect products, and the set of elements sent to $e$ by such a map need not be a subgroup at all.

<!-- unit: kind=proof id=grp.homs.image-preimage-set-rules.proof-chase-elements of=grp.homs.image-preimage-set-rules check=attacked -->
**Proof of the set rules: chase one element.**

*Idea.* Membership of $x$ in a preimage is a statement about the single point $f(x)$, so preimages pass through every set operation. Membership of $t$ in an image says that some point is sent to $t$, and "some point of $A$" and "some point of $B$" need not be the same point.

1. $x \in f^{-1}\big(\bigcup_i Y_i\big)$ iff $f(x) \in Y_i$ for some $i$ iff $x \in f^{-1}(Y_i)$ for some $i$. The same with "for every $i$" gives intersections. And $x \in f^{-1}(T \setminus Y)$ iff $f(x) \notin Y$ iff $x \notin f^{-1}(Y)$.
2. $t \in f\big(\bigcup_i X_i\big)$ iff $t = f(x)$ for some $x$ lying in some $X_i$ iff $t \in f(X_i)$ for some $i$. If $t \in f\big(\bigcap_i X_i\big)$ then $t = f(x)$ with $x$ in every $X_i$, so $t$ lies in every $f(X_i)$. The converse step would need one $x$ that serves for all $i$ at once, and nothing provides it.
3. If $a \in A$ then $f(a) \in f(A)$, so $a \in f^{-1}(f(A))$. If $t \in f(f^{-1}(Y))$ then $t = f(x)$ with $f(x) \in Y$, so $t \in Y \cap f(S)$; conversely if $t \in Y \cap f(S)$ then $t = f(x)$ for some $x \in S$, and $x \in f^{-1}(Y)$ because $f(x) = t \in Y$, so $t \in f(f^{-1}(Y))$.
4. The inclusion $f(A \cap B) \subseteq f(A) \cap f(B)$ is part 2. Conversely, let $t \in f(A) \cap f(B)$, and choose $b \in B$ with $f(b) = t$. Since $t \in f(A)$, the point $b$ lies in $f^{-1}(f(A))$, which is $A$ because $A$ is a union of fibres. So $b \in A \cap B$ and $t = f(b) \in f(A \cap B)$. If $f$ is injective, each fibre has at most one point, so $f^{-1}(f(A)) = A$ for every $A$.

Preserving inclusion: if $X \subseteq X'$ then each $f(x)$ with $x \in X$ lies in $f(X')$; if $Y \subseteq Y'$ then $f(x) \in Y$ implies $f(x) \in Y'$. $\blacksquare$

*Uses.* [[grp.homs.image-and-preimage]].
*Packaging.* Direct; chains of equivalences. One idea throughout.

<!-- unit: kind=proof id=grp.homs.preimage-of-subgroup.proof-subgroup-test-and-conjugate of=grp.homs.preimage-of-subgroup check=attacked -->
**Proof A of the theorem on preimages: test the conditions directly.**

*Idea.* Whether $x$ lies in $f^{-1}(L)$ is decided by $f(x)$, and $f$ carries products, inverses and conjugates in $G$ to products, inverses and conjugates in $H$. So each closure property of $L$ is pulled back to $f^{-1}(L)$.

Write $P = f^{-1}(L)$ and $K = \ker f$.

*Subgroup.* $f(e) = e \in L$, so $e \in P$. If $x, y \in P$ then $f(xy) = f(x) f(y) \in L$ because $L$ is closed under products, so $xy \in P$. If $x \in P$ then $f(x^{-1}) = f(x)^{-1} \in L$ because $L$ is closed under inverses, so $x^{-1} \in P$. By the subgroup test ([[grp.foundations.subgroup]]), $P \le G$.

*Contains the kernel, and is a union of its cosets.* If $k \in K$ then $f(k) = e \in L$, so $K \subseteq P$. If $x \in P$ and $k \in K$ then $f(xk) = f(x) e = f(x) \in L$, so $xK \subseteq P$.

*Normal case.* Let $L \trianglelefteq H$, $g \in G$ and $x \in P$. Then $f(g x g^{-1}) = f(g) f(x) f(g)^{-1}$, a conjugate of the element $f(x)$ of $L$ by an element of $H$, so it lies in $L$ because $L$ is normal. So $g x g^{-1} \in P$, and $g P g^{-1} \subseteq P$ for every $g$, which makes $P$ normal by [[grp.cosets.normal-subgroup]]. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.foundations.subgroup]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.homs.preimage-of-subgroup.proof-kernel-of-composite of=grp.homs.preimage-of-subgroup check=attacked -->
**Proof B of part 2: the preimage is a kernel.**

*Idea.* A normal subgroup $L$ of $H$ is the kernel of the projection $H \to H/L$. Follow $f$ by that projection: the elements of $G$ killed by the composite are those whose image lies in $L$.

Let $L \trianglelefteq H$ and let $\pi_L : H \to H/L$ be the projection, a homomorphism with kernel $L$ by [[grp.homs.canonical-projection]]. The composite $\pi_L \circ f : G \to H/L$ is a homomorphism, since $\pi_L(f(xy)) = \pi_L(f(x) f(y)) = \pi_L(f(x))\, \pi_L(f(y))$. Its kernel is

$$\lbrace x \in G : f(x) L = L \rbrace = \lbrace x \in G : f(x) \in L \rbrace = f^{-1}(L),$$

the first equality by the definition of the kernel and the second because $hL = L$ if and only if $h \in L$ ([[grp.cosets.coset-equality]]). A kernel is normal by [[grp.homs.kernel-normal]], so $f^{-1}(L) \trianglelefteq G$. $\blacksquare$

*Uses.* [[grp.homs.canonical-projection]], [[grp.homs.kernel-normal]], [[grp.cosets.coset-equality]].
*Packaging.* Direct: the subgroup is exhibited as a kernel.

**Comparing the two proofs.** Proof A repeats, for an arbitrary normal $L$, the computation that proved the kernel normal; it needs nothing but the definitions. Proof B does no computation at all: it reuses [[grp.homs.kernel-normal]] by making the preimage into a kernel, and it gives more, namely a homomorphism $G \to H/L$ whose kernel is $f^{-1}(L)$, which the first isomorphism theorem turns into an embedding of $G/f^{-1}(L)$ in $H/L$. Proof B is the habit worth keeping: to prove a subgroup normal, look for a homomorphism that kills exactly it. Proof B covers only the normal case; for the subgroup part a subgroup $L$ that is not normal is not a kernel, and Proof A is the only route given here.

<!-- unit: kind=proof id=grp.homs.image-of-normal-subgroup.proof-push-conjugates-forward of=grp.homs.image-of-normal-subgroup check=attacked -->
**Proof of the theorem on images.**

*Idea.* An element of $\operatorname{im} f$ has the form $f(g)$, and conjugating $f(n)$ by $f(g)$ is the image of conjugating $n$ by $g$. Elements of $H$ outside the image are not of this form, and nothing controls conjugation by them.

*Part 1.* Let $A \le G$. $e = f(e) \in f(A)$. If $f(a), f(b) \in f(A)$ with $a, b \in A$, then $f(a) f(b) = f(ab) \in f(A)$ and $f(a)^{-1} = f(a^{-1}) \in f(A)$, since $ab$ and $a^{-1}$ lie in $A$. By the subgroup test ([[grp.foundations.subgroup]]), $f(A) \le H$. Taking $A = G$ shows $\operatorname{im} f \le H$.

*Part 2.* Let $N \trianglelefteq G$. By part 1, $f(N)$ is a subgroup of $H$ lying inside $\operatorname{im} f$. Let $y \in \operatorname{im} f$, say $y = f(g)$ with $g \in G$, and let $f(n) \in f(N)$ with $n \in N$. Then

$$y\, f(n)\, y^{-1} = f(g) f(n) f(g)^{-1} = f(g n g^{-1}) \in f(N),$$

because $g n g^{-1} \in N$ by normality of $N$. So $y f(N) y^{-1} \subseteq f(N)$ for every $y \in \operatorname{im} f$, and $f(N) \trianglelefteq \operatorname{im} f$ by [[grp.cosets.normal-subgroup]].

*Part 3.* If $f$ is surjective then $\operatorname{im} f = H$, and part 2 is the claim. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.foundations.subgroup]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct. One idea; no proof by another idea is known to the writer. The step that needs surjectivity is the choice of $g$ with $y = f(g)$.

<!-- unit: kind=proof id=grp.homs.image-preimage-formulas.proof-same-value-same-coset of=grp.homs.image-preimage-formulas check=attacked -->
**Proof of the formulas: two elements have the same value exactly when they differ by the kernel.**

*Idea.* $f(x) = f(a)$ if and only if $x \in aK$ (part 3 of [[grp.homs.kernel-normal]]). So $x$ has the same value as some element of $X$ exactly when $x$ lies in $aK$ for some $a \in X$.

*Part 1.* For $x \in G$: $x \in f^{-1}(f(X))$ iff $f(x) = f(a)$ for some $a \in X$ iff $x \in aK$ for some $a \in X$ (part 3 of [[grp.homs.kernel-normal]]) iff $x \in XK$. Since $K$ is normal, $aK = Ka$ for every $a$, and taking the union over $a \in X$ gives $XK = KX$.

*Part 2.* This is part 3 of [[grp.homs.image-preimage-set-rules]], with $f(S) = \operatorname{im} f$.

*Part 3.* If $A = f^{-1}(Y)$ for some $Y \subseteq H$, then $e \in A$ since $A$ is a subgroup, so $e = f(e) \in Y$, and every $k \in K$ has $f(k) = e \in Y$; so $K \subseteq A$. If $K \subseteq A$ then $AK \subseteq A$, because $A$ is closed under products, and $A = Ae \subseteq AK$; so $A = AK = f^{-1}(f(A))$ by part 1. If $A = f^{-1}(f(A))$ then $A$ is the preimage of the subset $f(A)$, which closes the cycle. The subset $f(A)$ is a subgroup by [[grp.homs.image-of-normal-subgroup]].

*Part 4.* By part 1, $AK = f^{-1}(f(A))$; $f(A)$ is a subgroup of $H$ ([[grp.homs.image-of-normal-subgroup]]), so its preimage $AK$ is a subgroup of $G$ ([[grp.homs.preimage-of-subgroup]]). It contains $A = Ae$ and $K = eK$. Any subgroup containing $A$ and $K$ contains every product $ak$, so it contains $AK$. $\blacksquare$

*Uses.* [[grp.homs.kernel-normal]] (parts 1 and 3), [[grp.homs.image-preimage-set-rules]], [[grp.homs.image-of-normal-subgroup]], [[grp.homs.preimage-of-subgroup]].
*Packaging.* Direct. One idea, that $f(x) = f(a)$ iff $x \in aK$; the four parts are that idea read four ways.

## Examples and false neighbours

<!-- unit: kind=example id=grp.homs.eg-reduction-mod-12 check=attacked,script -->
**Example (reduction modulo $12$).** Let $f : \mathbb{Z} \to \mathbb{Z}/12\mathbb{Z}$ send $a$ to $a + 12\mathbb{Z}$, written $\bar a$. It is the projection of $\mathbb{Z}$ onto its quotient by $12\mathbb{Z}$, so its kernel is $12\mathbb{Z}$. The subgroups of $\mathbb{Z}/12\mathbb{Z}$ are the six subgroups $\langle \bar d \rangle$ for $d = 1, 2, 3, 4, 6, 12$ ([[grp.foundations.subgroups-of-cyclic]]), and $\langle \bar d \rangle$ consists of the classes of the multiples of $d$. So the preimage of $\langle \bar d \rangle$ is $d\mathbb{Z}$: the six preimages are $\mathbb{Z}, 2\mathbb{Z}, 3\mathbb{Z}, 4\mathbb{Z}, 6\mathbb{Z}, 12\mathbb{Z}$, exactly the subgroups of $\mathbb{Z}$ that contain $12\mathbb{Z}$, as part 3 of [[grp.homs.image-preimage-formulas]] says they must be. Going the other way, $f(m\mathbb{Z}) = \langle \bar m \rangle = \langle \overline{\gcd(m, 12)} \rangle$, and part 1 reads $f^{-1}(f(m\mathbb{Z})) = m\mathbb{Z} + 12\mathbb{Z} = \gcd(m, 12)\,\mathbb{Z}$. For instance $f(9\mathbb{Z}) = \lbrace \bar 0, \bar 3, \bar 6, \bar 9 \rbrace$ and its preimage is $3\mathbb{Z}$.

<!-- unit: kind=example id=grp.homs.eg-sign-on-s3 check=attacked,script -->
**Example (the sign on $S_3$).** Let $\operatorname{sgn} : S_3 \to \lbrace 1, -1 \rbrace$ be the sign, a surjective homomorphism onto a group of order $2$ under multiplication ([[grp.permutations.sign]]). Its kernel is $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, which is therefore normal, by [[grp.homs.kernel-normal]] and without any conjugation. The two subgroups of $\lbrace 1, -1 \rbrace$ have preimages $A_3$ and $S_3$. The subgroup $T = \lbrace e, (1\,2) \rbrace$ has image $\lbrace 1, -1 \rbrace$, so $\operatorname{sgn}^{-1}(\operatorname{sgn}(T)) = S_3$, which is $T A_3$, as part 1 of [[grp.homs.image-preimage-formulas]] predicts: going down and back up added the kernel.

<!-- unit: kind=false-statement id=grp.homs.false-every-subgroup-is-a-kernel check=attacked,script -->
**False: "every subgroup of $G$ is the kernel of some homomorphism defined on $G$" (normality dropped from part 2 of [[grp.homs.kernel-normal]]).**

*Why it is tempting.* Part 2 builds a homomorphism with kernel $N$ out of the cosets of $N$, and every subgroup has cosets.

*Witness.* $T = \lbrace e, (1\,2) \rbrace$ in $S_3$. It is not normal: $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3) \notin T$. A kernel is normal, so $T$ is not a kernel.

*Where the argument fails.* The proof of [[grp.homs.canonical-projection]] uses the product $(aN)(bN) = abN$ on the set of cosets. For $T$ that rule does not give a well-defined product. In fact, if any group structure on the left cosets made the coset map a homomorphism, its kernel would be $T$, which is not normal.

<!-- unit: kind=false-statement id=grp.homs.false-image-of-normal-is-normal check=attacked,script -->
**False: "the image of a normal subgroup is a normal subgroup of the codomain" (surjectivity dropped from part 3 of [[grp.homs.image-of-normal-subgroup]]).**

*Why it is tempting.* Preimages of normal subgroups are normal for every homomorphism, and the computation $f(g) f(n) f(g)^{-1} = f(g n g^{-1})$ looks as if it settles images as well.

*Witness.* Let $f$ be the inclusion of $T = \lbrace e, (1\,2) \rbrace$ in $S_3$. The subgroup $T$ is normal in $T$, since $T$ is abelian, but its image $T$ is not normal in $S_3$, as in the previous witness.

*Where the argument fails.* To conjugate $f(n)$ by an element $y$ of $H$, the proof writes $y = f(g)$. For $y = (1\,3)$ there is no such $g$: $(1\,3)$ is not in the image. What survives is part 2: $f(N)$ is normal in $\operatorname{im} f$.

<!-- unit: kind=false-statement id=grp.homs.false-normal-image-means-normal check=attacked,script -->
**False: "if $f(A)$ is normal in $H$, then $A$ is normal in $G$" (the converse of part 3 of [[grp.homs.image-of-normal-subgroup]]).**

*Why it is tempting.* For preimages, normality passes from $L$ to $f^{-1}(L)$, and when $f$ is an isomorphism normality passes both ways.

*Witness.* The sign $S_3 \to \lbrace 1, -1 \rbrace$ and $A = T = \lbrace e, (1\,2) \rbrace$. The image $\lbrace 1, -1 \rbrace$ is normal, since the codomain is abelian; $T$ is not normal in $S_3$.

*Where the argument fails.* To pull normality back one would write $A$ as $f^{-1}(f(A))$ and use [[grp.homs.preimage-of-subgroup]]. But $f^{-1}(f(A)) = A \ker f$ by [[grp.homs.image-preimage-formulas]], which is $T A_3 = S_3$, not $T$. Exercise 10 asks whether one extra hypothesis on $A$ rescues the converse.

<!-- unit: kind=false-statement id=grp.homs.false-normal-preimage-means-normal check=attacked,script -->
**False: "if $f^{-1}(L)$ is normal in $G$, then $L$ is normal in $H$" (the converse of part 2 of [[grp.homs.preimage-of-subgroup]]).**

*Why it is tempting.* It is the converse of a theorem that needs no hypothesis on $f$.

*Witness.* The inclusion $f$ of $T = \lbrace e, (1\,2) \rbrace$ in $S_3$, and $L = T$. Then $f^{-1}(L) = T$, normal in the abelian group $T$, while $L$ is not normal in $S_3$.

*Where the argument fails.* To push normality forward from $f^{-1}(L)$ to $L$ one would take the image, $f(f^{-1}(L)) = L \cap \operatorname{im} f$, and use part 3 of [[grp.homs.image-of-normal-subgroup]], which needs $f$ surjective. When $f$ is surjective the converse holds: $L = f(f^{-1}(L))$ is then the image of a normal subgroup under a surjection.

<!-- unit: kind=false-statement id=grp.homs.false-image-of-intersection check=attacked,script -->
**False: "for subgroups $A$ and $B$ of $G$, $f(A \cap B) = f(A) \cap f(B)$."**

*Why it is tempting.* Preimages commute with intersections (part 1 of [[grp.homs.image-preimage-set-rules]]), and images commute with unions; the statement is the mirror image of a true rule. It also holds whenever $f$ is injective.

*Witness.* Let $V_4 = \lbrace e, a, b, ab \rbrace$ with $a^2 = b^2 = e$ and $ab = ba$, and let $f : V_4 \to C_2 = \lbrace e, c \rbrace$ send $e, ab \mapsto e$ and $a, b \mapsto c$. It is a homomorphism with kernel $\langle ab \rangle$ (it is the projection of $V_4$ onto $V_4/\langle ab \rangle$, followed by the isomorphism of that quotient with $C_2$). Take $A = \langle a \rangle$ and $B = \langle b \rangle$. Then $A \cap B = \lbrace e \rbrace$, so $f(A \cap B) = \lbrace e \rbrace$, while $f(A) = f(B) = C_2$.

*Where the argument fails.* An element $t$ of $f(A) \cap f(B)$ is $f(x)$ for some $x \in A$ and $f(y)$ for some $y \in B$, and nothing makes $x = y$. Here $t = c$, $x = a$, $y = b$. The step goes through when $A$ is a union of fibres, as in part 4 of [[grp.homs.image-preimage-set-rules]]: then $y$ itself lies in $A$. Here $A$ does not contain the kernel. Surjectivity does not help: this $f$ is onto.

<!-- unit: kind=false-statement id=grp.homs.false-preimage-of-image check=attacked,script -->
**False: "for a subgroup $A$ of $G$, $f^{-1}(f(A)) = A$."**

*Why it is tempting.* For bijections, $f^{-1}$ undoes $f$, and the notation suggests it always does.

*Witness.* The same $f : V_4 \to C_2$ and $A = \langle a \rangle$: $f(A) = C_2$, whose preimage is all of $V_4$, of order $4$, while $A$ has order $2$.

*Where the argument fails.* $f^{-1}(f(A))$ collects every element with the same value as some element of $A$, and $ab$ has the same value as $e$. In general $f^{-1}(f(A)) = A \ker f$ by [[grp.homs.image-preimage-formulas]], and that equals $A$ exactly when $\ker f \subseteq A$.

<!-- unit: kind=false-statement id=grp.homs.false-union-of-cosets-is-subgroup check=attacked,script -->
**False: "a union of cosets of a normal subgroup $N$ that includes $N$ itself is a subgroup."**

*Why it is tempting.* Preimages of subgroups of $G/N$ are subgroups and are unions of cosets of $N$ that include $N$; this looks like a description of them.

*Witness.* In $\mathbb{Z}$ with $N = 4\mathbb{Z}$, the union $U = 4\mathbb{Z} \cup (1 + 4\mathbb{Z})$ contains $1$ but not $1 + 1 = 2$.

*Where the argument fails.* $U$ is the preimage of the set $\lbrace \bar 0, \bar 1 \rbrace$ of cosets, and that set is not a subgroup of $\mathbb{Z}/4\mathbb{Z}$. A union of cosets of $N$ is a subgroup exactly when the cosets it is made of form a subgroup of $G/N$ (Exercise 13).

## Exercises

<!-- unit: kind=exercise id=x.grp.homs.kernels-and-projections.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $f : \mathbb{Z} \to \mathbb{Z}/18\mathbb{Z}$ be reduction modulo $18$, $f(a) = \bar a$. (a) For each subgroup of $\mathbb{Z}/18\mathbb{Z}$, give its preimage. (b) For $m = 8, 12, 15$, list the elements of $f(m\mathbb{Z})$ and give $f^{-1}(f(m\mathbb{Z}))$ in the form $d\mathbb{Z}$.

<details>
<summary>Solution</summary>

**Answer.** (a) $\lbrace \bar 0 \rbrace \mapsto 18\mathbb{Z}$; $\ \lbrace \bar 0, \bar 9 \rbrace \mapsto 9\mathbb{Z}$; $\ \lbrace \bar 0, \bar 6, \overline{12} \rbrace \mapsto 6\mathbb{Z}$; $\ \lbrace \bar 0, \bar 3, \bar 6, \bar 9, \overline{12}, \overline{15} \rbrace \mapsto 3\mathbb{Z}$; $\ \lbrace \bar 0, \bar 2, \dots, \overline{16} \rbrace \mapsto 2\mathbb{Z}$; $\ \mathbb{Z}/18\mathbb{Z} \mapsto \mathbb{Z}$. (b) $f(8\mathbb{Z}) = \lbrace \bar 0, \bar 2, \bar 4, \bar 6, \bar 8, \overline{10}, \overline{12}, \overline{14}, \overline{16} \rbrace$ with preimage $2\mathbb{Z}$; $\ f(12\mathbb{Z}) = \lbrace \bar 0, \bar 6, \overline{12} \rbrace$ with preimage $6\mathbb{Z}$; $\ f(15\mathbb{Z}) = \lbrace \bar 0, \bar 3, \bar 6, \bar 9, \overline{12}, \overline{15} \rbrace$ with preimage $3\mathbb{Z}$.

(a) A cyclic group of order $18$ has exactly one subgroup of each order dividing $18$, the subgroup generated by $\overline{18/k}$ for order $k$ ([[grp.foundations.subgroups-of-cyclic]]). So the subgroups are $\langle \bar d \rangle$ for $d = 1, 2, 3, 6, 9, 18$. The subgroup $\langle \bar d \rangle$ is the set of classes of multiples of $d$, so an integer lies in its preimage exactly when its remainder modulo $18$ is a multiple of $d$, which for $d$ dividing $18$ happens exactly when the integer is a multiple of $d$.

(b) The multiples of $8$ reduce to $\bar 8, \overline{16}, \bar 6, \overline{14}, \bar 4, \overline{12}, \bar 2, \overline{10}, \bar 0$ (from $8, 16, \dots, 72$), the nine even classes, so $f(8\mathbb{Z}) = \langle \bar 2 \rangle$, whose preimage is $2\mathbb{Z}$ by (a). The multiples of $12$ give $\overline{12}, \bar 6, \bar 0$, so $f(12\mathbb{Z}) = \langle \bar 6 \rangle$; the multiples of $15$ give $\overline{15}, \overline{12}, \bar 9, \bar 6, \bar 3, \bar 0$, so $f(15\mathbb{Z}) = \langle \bar 3 \rangle$. In each case the preimage is $m\mathbb{Z} + 18\mathbb{Z}$, and $m\mathbb{Z} + 18\mathbb{Z} = \gcd(m, 18)\mathbb{Z}$: the gcds are $2$, $6$, $3$. Going down and back up has added the kernel $18\mathbb{Z}$.

**Techniques.** None from the registry. The preimages are read off from the list of subgroups of a cyclic group and the definition of a preimage.

**Where else.** The same list, read as a correspondence between subgroups of $\mathbb{Z}$ containing $18\mathbb{Z}$ and subgroups of $\mathbb{Z}/18\mathbb{Z}$, is an instance of [[grp.homs.correspondence]]. The identity $m\mathbb{Z} + 18\mathbb{Z} = \gcd(m, 18)\mathbb{Z}$ is the subgroup form of Bézout's lemma: $m\mathbb{Z} + 18\mathbb{Z}$ is a subgroup of $\mathbb{Z}$, so by [[grp.foundations.subgroups-of-cyclic]] it is $d\mathbb{Z}$ for its least positive element $d$, and that element is $\gcd(m, 18)$.

</details>

<!-- unit: kind=exercise id=x.grp.homs.kernels-and-projections.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $N = \lbrace e, r^2 \rbrace$ in $D_4$, with $r = (1\,2\,3\,4)$ and $s = (2\,4)$ as in the opening pair, and let $\pi : D_4 \to D_4/N$ be the projection. $D_4$ has ten subgroups: $\lbrace e \rbrace$; the five subgroups of order $2$ generated by $r^2$, $s$, $r^2 s$, $rs$, $r^3 s$; the three subgroups of order $4$, namely $\langle r \rangle$, $V = \lbrace e, r^2, s, r^2 s \rbrace$ and $W = \lbrace e, r^2, rs, r^3 s \rbrace$; and $D_4$. Find the image of each under $\pi$. Which subgroups have the same image, and which subgroup is the largest in each group of subgroups with a common image?

<details>
<summary>Solution</summary>

**Answer.** Writing $\bar g$ for $gN$:

| Subgroup of $D_4$ | Image in $D_4/N$ |
|---|---|
| $\lbrace e \rbrace$, $\langle r^2 \rangle$ | $\lbrace \bar e \rbrace$ |
| $\langle r \rangle$ | $\lbrace \bar e, \bar r \rbrace$ |
| $\langle s \rangle$, $\langle r^2 s \rangle$, $V$ | $\lbrace \bar e, \bar s \rbrace$ |
| $\langle rs \rangle$, $\langle r^3 s \rangle$, $W$ | $\lbrace \bar e, \overline{rs} \rbrace$ |
| $D_4$ | $D_4/N$ |

There are five images. The largest subgroup in each row is $\langle r^2 \rangle$, $\langle r \rangle$, $V$, $W$, $D_4$: the five subgroups containing $N$.

The cosets are $N$, $rN = \lbrace r, r^3 \rbrace$, $sN = \lbrace s, r^2 s \rbrace$ and $rsN = \lbrace rs, r^3 s \rbrace$. The image of a subgroup is the set of cosets it meets. For instance $\langle r^2 s \rangle = \lbrace e, r^2 s \rbrace$ meets $N$ and $sN$, so its image is $\lbrace \bar e, \bar s \rbrace$.

Each row is the set of subgroups $A$ with one value of $\pi(A)$, and by [[grp.homs.image-preimage-formulas]] all of them lie in $\pi^{-1}(\pi(A)) = AN$, which has the same image. So the largest member of each row is $AN$, a subgroup containing $N$, and each subgroup containing $N$ is the largest member of its row because it equals its own $AN$. The order of $\pi(A)$ is $|AN| / 2$: every coset has two elements.

**Techniques.** [[tech.multiply-by-a-normal-subgroup]].

**Where else.** The five images are all the subgroups of $D_4/N$, a group of order $4$ with every element of order at most $2$, that is a copy of $V_4$; that every subgroup of a quotient is an image of a subgroup containing $N$ is [[grp.homs.correspondence]]. Multiplying a subgroup by a normal subgroup to reach the largest subgroup with the same image is the step that starts [[grp.homs.second-isomorphism]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.kernels-and-projections.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** Let $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ with $i^2 = j^2 = k^2 = ijk = -1$, and let $Z = \lbrace 1, -1 \rbrace$, its centre. (a) Show that $Q_8/Z$ has four elements, each with square equal to the identity, and list its subgroups. (b) Find the preimage of each of them in $Q_8$, and say which of the preimages are normal. (c) Find all subgroups of $Q_8$ and decide which are normal.

<details>
<summary>Solution</summary>

**Answer.** (a) $Q_8/Z = \lbrace Z, iZ, jZ, kZ \rbrace$; its subgroups are the trivial one, $\lbrace Z, iZ \rbrace$, $\lbrace Z, jZ \rbrace$, $\lbrace Z, kZ \rbrace$ and the whole group. (b) The preimages are $Z$, $\langle i \rangle = \lbrace \pm 1, \pm i \rbrace$, $\langle j \rangle$, $\langle k \rangle$ and $Q_8$, all normal. (c) $Q_8$ has six subgroups, $\lbrace 1 \rbrace$ and the five in (b), and all six are normal.

(a) $Z$ is central, so normal. Its cosets have two elements each, $xZ = \lbrace x, -x \rbrace$, so there are $8/2 = 4$ of them. For each $x \in Q_8$, $x^2 \in \lbrace 1, -1 \rbrace = Z$, so $(xZ)^2 = x^2 Z = Z$. A group of order $4$ in which every element squares to the identity has, besides itself and the trivial subgroup, exactly the three subgroups $\lbrace Z, xZ \rbrace$ with $x \in \lbrace i, j, k \rbrace$: by [[grp.cosets.lagrange]] a subgroup has order $1$, $2$ or $4$, a subgroup of order $2$ is the identity together with one element of order $2$, and a subgroup of order $4$ is the whole group.

(b) The preimage of $\lbrace Z, iZ \rbrace$ under the projection $\pi$ is the union of the cosets $Z$ and $iZ$, that is $\lbrace 1, -1, i, -i \rbrace = \langle i \rangle$; likewise for $j$ and $k$; the trivial subgroup and the whole group pull back to $Z$ and $Q_8$. The quotient is abelian, since $xZ \cdot yZ$ and $yZ \cdot xZ$ are $xyZ$ and $yxZ$, and $yx = \pm xy$. So every subgroup of the quotient is normal, and its preimage is normal by [[grp.homs.preimage-of-subgroup]].

(c) Let $A \ne \lbrace 1 \rbrace$ be a subgroup. Its order divides $8$ ([[grp.cosets.lagrange]]), so it is even, and a group of even order has an element of order $2$ ([[grp.foundations.even-order-involution]]). The only element of $Q_8$ of order $2$ is $-1$: the elements $\pm i, \pm j, \pm k$ have square $-1$. So $-1 \in A$, that is $Z \subseteq A$, and by [[grp.homs.image-preimage-formulas]] $A$ is the preimage of the subgroup $\pi(A)$ of $Q_8/Z$. So $A$ is one of the five subgroups in (b). Together with $\lbrace 1 \rbrace$, which is normal, that gives six subgroups, all normal.

**Techniques.** [[tech.lift-from-a-quotient]].

**Where else.** Part (c) shows that $Q_8$ is a non-abelian group in which every subgroup is normal ([[grp.cosets.dedekind-group]]). Finding all subgroups that contain a given normal subgroup by listing the subgroups of the quotient is [[grp.homs.correspondence]]; the same move, lifting subgroups from the quotient by a central subgroup, gives a $p$-group subgroups of every order dividing its order once [[grp.pgroups.centre-nontrivial]] is known.

</details>

<!-- unit: kind=exercise id=x.grp.homs.kernels-and-projections.04 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 4.** Here is a proof that the kernel $K$ of a homomorphism $f : G \to H$ is normal. The reason for one equality is missing: it is a fact about $f$ that the proof uses without saying so. State that fact as an equation, prove it from the definition of a homomorphism, and then explain why the last sentence is enough for normality.

> Let $g \in G$ and $k \in K$. Then
> $f(g k g^{-1}) = f(g) f(k) f(g^{-1})$, since $f$ is a homomorphism;
> $\quad = f(g) f(g^{-1})$, since $f(k) = e$;
> $\quad = f(g) f(g)^{-1}$, since $\ ?$
> $\quad = e$, by the definition of an inverse.
> So $g k g^{-1} \in K$. Hence $g K g^{-1} \subseteq K$ for every $g \in G$, and $K$ is normal.

<details>
<summary>Solution</summary>

**Answer.** The missing fact is $f(g^{-1}) = f(g)^{-1}$: a homomorphism sends the inverse of $g$ to the inverse of $f(g)$.

*Proof of the fact.* First $f(e) = e$: from $f(e) = f(ee) = f(e) f(e)$, multiplying on the left by $f(e)^{-1}$ gives $e = f(e)$. Then $f(g) f(g^{-1}) = f(g g^{-1}) = f(e) = e$, so $f(g^{-1})$ is an element whose product with $f(g)$ is $e$. Multiplying $f(g) f(g^{-1}) = e$ on the left by $f(g)^{-1}$ gives $f(g^{-1}) = f(g)^{-1}$; this is the uniqueness of inverses in $H$.

The third line uses nothing else: it replaces the factor $f(g^{-1})$ by $f(g)^{-1}$ and leaves $f(g)$ alone.

The last sentence is enough: if $g K g^{-1} \subseteq K$ for every $g$, then in particular $g^{-1} K g \subseteq K$, and conjugating that inclusion by $g$ gives $K \subseteq g K g^{-1}$. So $g K g^{-1} = K$ for every $g$, and multiplying on the right by $g$ gives $gK = Kg$ for every $g$, which is the definition of normality in [[grp.cosets.normal-subgroup]].

**Techniques.** None from the registry. The step is the rule that a homomorphism carries inverses to inverses, applied inside a conjugate.

**Where else.** The same computation, with a normal subgroup $L$ of $H$ in place of $\lbrace e \rbrace$, proves that preimages of normal subgroups are normal (Proof A of [[grp.homs.preimage-of-subgroup]]). Proof B of [[grp.homs.kernel-normal]] reaches the same conclusion by another route, through left and right cosets.

</details>

<!-- unit: kind=exercise id=x.grp.homs.kernels-and-projections.05 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 5.** Let $f : G \to H$ be a homomorphism and $L \le H$. Put the lines below in order to prove that $f^{-1}(L)$ is a subgroup of $G$ containing $\ker f$. Two lines do not belong. Give the order and name the two lines that do not belong.

- **A.** In particular the identity of $G$, which lies in $\ker f$, lies in $f^{-1}(L)$.
- **B.** Next, let $x, y \in f^{-1}(L)$, so that $f(x), f(y) \in L$.
- **C.** Then $f(xy) = f(x) f(y)$, which lies in $L$ because $L$ is closed under products; so $xy \in f^{-1}(L)$.
- **D.** Likewise, for the same $x$, $f(x^{-1}) = f(x)^{-1}$, which lies in $L$ because $L$ is closed under inverses; so $x^{-1} \in f^{-1}(L)$.
- **E.** By the subgroup test, $f^{-1}(L)$ is a subgroup of $G$.
- **F.** If $k \in \ker f$ then $f(k) = e$, and $e \in L$ because $L$ is a subgroup; so $\ker f \subseteq f^{-1}(L)$.
- **G.** Since $f$ is surjective, every element of $L$ is $f(x)$ for some $x \in G$.
- **H.** Since $L$ is normal in $H$, $f(g) f(x) f(g)^{-1} \in L$ for every $g \in G$.

<details>
<summary>Solution</summary>

**Answer.** F, A, B, C, D, E. Lines G and H do not belong.

F must come before A, because A uses the inclusion of $\ker f$ in $f^{-1}(L)$ that F proves; and A must come right after F, since "in particular" draws on the line before it. B opens with "Next", so it follows that pair. B introduces $x$ and $y$, which C uses, and D refers back to "the same $x$" after C. E draws the conclusion from the three conditions of the subgroup test (identity, products, inverses), so it comes last. Line G assumes that $f$ is surjective, which is not given and not needed. Line H assumes that $L$ is normal, which is not given; it belongs to the proof that the preimage of a normal subgroup is normal.

**Techniques.** None from the registry. Each line applies the definition of a preimage and one closure property of $L$.

**Where else.** The same pattern of pulling each closure property back through $f$ shows that the kernel is a subgroup (the case $L = \lbrace e \rbrace$, [[grp.homs.homomorphism]]), and, with images in place of preimages, that $f(A)$ is a subgroup ([[grp.homs.image-of-normal-subgroup]]).

</details>

<!-- unit: kind=exercise id=x.grp.homs.kernels-and-projections.06 form=true-false marking=rule level=1 check=attacked -->
**Exercise 6.** True or false: for every map of sets $f : S \to T$ and every subset $X \subseteq S$, $\ f(S \setminus X) = T \setminus f(X)$. If false, give a witness; then, for each of the two inclusions between the two sides, say for which maps $f$ it holds for every $X$, and say for which maps the equality holds for every $X$.

<details>
<summary>Solution</summary>

**Answer.** False.

*Witness.* The sign $S_3 \to \lbrace 1, -1 \rbrace$ and $X = \lbrace e \rbrace$. Then $S_3 \setminus X$ contains $(1\,2\,3)$, of sign $1$, and $(1\,2)$, of sign $-1$, so $f(S_3 \setminus X) = \lbrace 1, -1 \rbrace$. But $T \setminus f(X) = \lbrace 1, -1 \rbrace \setminus \lbrace 1 \rbrace = \lbrace -1 \rbrace$.

*The two inclusions.* $f(S \setminus X) \subseteq T \setminus f(X)$ for every $X$ holds exactly when $f$ is injective. If $f$ is injective and $t = f(s)$ with $s \notin X$, then $t \ne f(x)$ for every $x \in X$, because $f(x) = f(s)$ would give $x = s$. If $f$ is not injective, say $f(s) = f(s')$ with $s \ne s'$, take $X = \lbrace s \rbrace$: then $f(s') \in f(S \setminus X)$ and $f(s') = f(s) \in f(X)$.

$T \setminus f(X) \subseteq f(S \setminus X)$ for every $X$ holds exactly when $f$ is surjective. If $f$ is surjective and $t \notin f(X)$, write $t = f(s)$; then $s \notin X$, so $t \in f(S \setminus X)$. If $f$ is not surjective, take $X = S$: the left side is $T \setminus f(S)$, which is not empty, and the right side is $f(\varnothing) = \varnothing$.

So the equality holds for every $X$ exactly when $f$ is a bijection. For preimages the corresponding rule $f^{-1}(T \setminus Y) = S \setminus f^{-1}(Y)$ holds for every map ([[grp.homs.image-preimage-set-rules]]).

**Techniques.** [[tech.dualise-the-statement]].

**Where else.** Mirroring a true rule about preimages into a statement about images, and testing it, is how [[grp.homs.false-image-of-intersection]] arises. Injectivity and surjectivity playing complementary parts recurs in [[grp.homs.first-isomorphism]], where the induced map on $G/\ker f$ is injective because the whole kernel is collapsed, and onto the image by construction.

</details>

<!-- unit: kind=exercise id=x.grp.homs.kernels-and-projections.07 form=find-flaw marking=rule level=1 check=attacked -->
**Exercise 7.** The following argument claims that $f(f^{-1}(L)) = L$ for every homomorphism $f : G \to H$ and every subgroup $L$ of $H$. Exactly one step is wrong. Which, and why? Give a witness against the claim, and state the correct formula.

> (1) Let $y \in f(f^{-1}(L))$. Then $y = f(x)$ for some $x \in f^{-1}(L)$.
> (2) By the definition of a preimage, $f(x) \in L$, so $y \in L$. Hence $f(f^{-1}(L)) \subseteq L$.
> (3) Conversely, let $y \in L$. Since $L \subseteq H$ and $f$ maps $G$ to $H$, $y = f(x)$ for some $x \in G$.
> (4) Then $f(x) = y \in L$, so $x \in f^{-1}(L)$.
> (5) Hence $y = f(x) \in f(f^{-1}(L))$, and $L \subseteq f(f^{-1}(L))$.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

That $f$ maps $G$ to $H$ says every value of $f$ lies in $H$; it does not say every element of $H$ is a value. Step (3) needs $y \in \operatorname{im} f$.

*Witness.* The inclusion $f$ of $\lbrace e, (1\,2) \rbrace$ in $S_3$, and $L = \lbrace e, (1\,3) \rbrace$. Then $f^{-1}(L) = \lbrace e \rbrace$ and $f(f^{-1}(L)) = \lbrace e \rbrace \ne L$: no element of the domain is sent to $(1\,3)$.

*Correct formula.* $f(f^{-1}(L)) = L \cap \operatorname{im} f$ ([[grp.homs.image-preimage-formulas]]). Steps (1) and (2) prove $\subseteq L$, and they also show $y = f(x) \in \operatorname{im} f$; steps (3) to (5) are correct once $y$ is taken in $L \cap \operatorname{im} f$. So the claim holds when $f$ is surjective.

**Techniques.** None from the registry. Each step is tested against the definitions of image and preimage.

**Where else.** The same missing hypothesis, an element of the codomain assumed to be a value, is the flaw in [[grp.homs.false-image-of-normal-is-normal]]. The surjective case of the formula is half of [[grp.homs.correspondence]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.kernels-and-projections.08 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 8.** (a) Find a group $G$, a homomorphism $f : G \to G$ and a normal subgroup $N$ of $G$ such that $f(N)$ is not normal in $G$. (b) Find a homomorphism $f : G \to H$ and $N \trianglelefteq G$ such that $f(G)$ is normal in $H$ but $f(N)$ is not. (c) Explain why no example for (a) or (b) can have $f$ surjective.

<details>
<summary>Solution</summary>

**Answer.** (a) $G = S_3$, $f(\sigma) = e$ for even $\sigma$ and $f(\sigma) = (1\,2)$ for odd $\sigma$, and $N = S_3$. (b) The inclusion of $V = \lbrace e, r^2, s, r^2 s \rbrace$ in $D_4$, with $N = \lbrace e, s \rbrace$.

(a) $f$ is the sign $S_3 \to \lbrace 1, -1 \rbrace$ followed by the map $\lbrace 1, -1 \rbrace \to S_3$ sending $1 \mapsto e$ and $-1 \mapsto (1\,2)$. The second map is a homomorphism because $(1\,2)^2 = e$, and a composite of homomorphisms is a homomorphism. The whole group $N = S_3$ is normal in itself, and $f(S_3) = \lbrace e, (1\,2) \rbrace$, which is not normal: $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3)$. So even the image of a group need not be normal in the codomain.

(b) $V$ has index $2$ in $D_4$, so it is normal ([[grp.cosets.index-two-normal]]). $V$ is abelian, so its subgroup $N = \lbrace e, s \rbrace$ is normal in $V$. But in $D_4$, $r s r^{-1} = r \cdot s r^3 = r \cdot r s = r^2 s \notin N$, using $s r^3 = r^{-3} s = r s$. So $N = f(N)$ is normal in the normal subgroup $f(G) = V$ and not normal in $D_4$.

(c) If $f$ is surjective then $f(N) \trianglelefteq H$ for every $N \trianglelefteq G$, by part 3 of [[grp.homs.image-of-normal-subgroup]]: an element $y$ of $H$ is $f(g)$ for some $g$, and $y f(n) y^{-1} = f(g n g^{-1}) \in f(N)$. In both examples $f$ misses elements of the codomain, $(1\,3)$ in (a) and $r$ in (b), and conjugating by those is what moves $f(N)$.

**Techniques.** [[tech.drop-a-hypothesis]].

**Where else.** Part (b) is the failure of transitivity of normality ([[grp.cosets.false-normality-transitive]]) seen through an inclusion; it is repaired by characteristic subgroups ([[grp.homs.characteristic-subgroup]]). Part (a) shows that images of homomorphisms are not the same thing as normal subgroups, the asymmetry recorded in [[grp.homs.false-image-of-normal-is-normal]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.kernels-and-projections.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $f : G \to H$ be a homomorphism, let $L \le H$ and put $P = f^{-1}(L)$. (a) Prove that $f^{-1}(N_H(L)) \subseteq N_G(P)$. (b) Deduce that $P \trianglelefteq G$ whenever $L \trianglelefteq H$. (c) Prove that equality holds in (a) when $f$ is surjective. (d) Give an example in which the inclusion in (a) is strict.

<details>
<summary>Solution</summary>

Recall that $N_G(P) = \lbrace g \in G : g P g^{-1} = P \rbrace$ ([[grp.cosets.normaliser]]).

(a) Let $g \in f^{-1}(N_H(L))$, so that $f(g) L f(g)^{-1} = L$. For $x \in P$, $f(g x g^{-1}) = f(g) f(x) f(g)^{-1}$ lies in $f(g) L f(g)^{-1} = L$, so $g x g^{-1} \in P$; hence $g P g^{-1} \subseteq P$. Since $N_H(L)$ is a subgroup, $f(g^{-1}) = f(g)^{-1}$ also lies in it, so the same argument with $g^{-1}$ gives $g^{-1} P g \subseteq P$, that is $P \subseteq g P g^{-1}$. So $g P g^{-1} = P$ and $g \in N_G(P)$.

(b) If $L \trianglelefteq H$ then $N_H(L) = H$, so $f^{-1}(N_H(L)) = G$, and (a) gives $N_G(P) = G$: $P$ is normal.

(c) Let $f$ be surjective and $g \in N_G(P)$. By [[grp.homs.image-preimage-formulas]], $f(P) = L \cap \operatorname{im} f = L$. Then

$$f(g) L f(g)^{-1} = f(g) f(P) f(g)^{-1} = f(g P g^{-1}) = f(P) = L ,$$

so $f(g) \in N_H(L)$, that is $g \in f^{-1}(N_H(L))$.

(d) Let $f$ be the inclusion of $G = \lbrace e, (1\,2) \rbrace$ in $S_3$ and $L = \lbrace e, (1\,3) \rbrace$. Then $P = \lbrace e \rbrace$, whose normaliser is all of $G$. The normaliser contains $L$, so by Lagrange its order is $2$ or $6$. Conjugating $(1\,3)$ by $(1\,2)$ moves it outside $L$, ruling out order $6$. Hence $N_{S_3}(L) = L$, and $f^{-1}(N_{S_3}(L)) = f^{-1}(L) = \lbrace e \rbrace \ne G = N_G(P)$.

**Techniques.** None from the registry. The solution pushes a conjugate through $f$ and reads off the definition of a normaliser.

**Where else.** Part (b) is the second part of [[grp.homs.preimage-of-subgroup]], obtained here as a special case of a statement about normalisers. Normalisers measure how far a subgroup is from normal, and the same measure is passed along homomorphisms in [[grp.homs.n-over-c]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.kernels-and-projections.10 form=true-false marking=rule level=2 check=attacked -->
**Exercise 10.** True or false: let $f : G \to H$ be a homomorphism and $A$ a subgroup of $G$ that contains $\ker f$; if $f(A)$ is normal in $H$, then $A$ is normal in $G$. If true, prove it and say whether the hypothesis $\ker f \subseteq A$ can be dropped; if false, give a witness.

<details>
<summary>Solution</summary>

**Answer.** True.

*Proof.* Since $\ker f \subseteq A$, [[grp.homs.image-preimage-formulas]] gives $A = f^{-1}(f(A))$. So $A$ is the preimage of the normal subgroup $f(A)$ of $H$, and is normal by [[grp.homs.preimage-of-subgroup]].

The same argument works if $f(A)$ is only normal in $\operatorname{im} f$: apply it to $f$ regarded as a homomorphism from $G$ onto $\operatorname{im} f$, which has the same kernel and the same value on $A$.

*The hypothesis cannot be dropped.* For the sign $S_3 \to \lbrace 1, -1 \rbrace$ and $A = \lbrace e, (1\,2) \rbrace$, the image $\lbrace 1, -1 \rbrace$ is normal, the kernel $A_3$ is not inside $A$, and $A$ is not normal ([[grp.homs.false-normal-image-means-normal]]).

**Techniques.** [[tech.ask-for-the-converse]].

**Where else.** The statement is one half of the fact that the projection $G \to G/N$ matches the normal subgroups of $G$ containing $N$ with the normal subgroups of $G/N$, part of [[grp.homs.correspondence]]. Asking for the converse and finding the extra hypothesis that rescues it is also how [[grp.homs.false-normal-preimage-means-normal]] is repaired, there by surjectivity.

</details>

<!-- unit: kind=exercise id=x.grp.homs.kernels-and-projections.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $f : G \to M$ be a homomorphism into an abelian group $M$. Prove that every subgroup of $G$ that contains $\ker f$ is normal in $G$. Deduce that in the group $GL_2(\mathbb{R})$ of invertible real $2 \times 2$ matrices, the matrices of positive determinant form a normal subgroup, and so do the matrices of determinant $1$ or $-1$.

<details>
<summary>Solution</summary>

Let $A \le G$ with $K = \ker f \subseteq A$. The image $f(A)$ is a subgroup of $M$ ([[grp.homs.image-of-normal-subgroup]]), and it is normal in $M$ because every subgroup of an abelian group is normal ([[grp.cosets.abelian-all-normal]]): $m x m^{-1} = x m m^{-1} = x$. So the quotient $M/f(A)$ is a group, and the projection $\pi : M \to M/f(A)$ is a homomorphism with kernel $f(A)$ ([[grp.homs.canonical-projection]]). The composite $\varphi = \pi \circ f : G \to M/f(A)$ is a homomorphism, and its kernel is

$$\ker \varphi = \lbrace x \in G : f(x) \in f(A) \rbrace = f^{-1}(f(A)) = AK = A ,$$

the first equality because $f(x) f(A) = f(A)$ exactly when $f(x) \in f(A)$ ([[grp.cosets.coset-equality]]), the third by part 1 of [[grp.homs.image-preimage-formulas]], and the last because $K \subseteq A$ and $A$ is closed under products. So $A$ is the kernel of a homomorphism defined on $G$, and it is normal by [[grp.homs.kernel-normal]].

For the matrices, take $f = \det : GL_2(\mathbb{R}) \to \mathbb{R}^\times$, a homomorphism into the abelian group of non-zero reals under multiplication, since $\det(XY) = \det X \det Y$. Its kernel is the set of matrices of determinant $1$. The matrices of positive determinant, and the matrices of determinant $\pm 1$, are the preimages of the subgroups $\mathbb{R}_{>0}$ and $\lbrace 1, -1 \rbrace$ of $\mathbb{R}^\times$, so they are subgroups containing the kernel, and by the first part they are normal. Each is also a kernel directly: the matrices of positive determinant are the kernel of $X \mapsto \det X / \lvert \det X \rvert$, a homomorphism onto $\lbrace 1, -1 \rbrace$, and the matrices of determinant $\pm 1$ are the kernel of $X \mapsto \lvert \det X \rvert$, a homomorphism into the positive reals under multiplication; both are homomorphisms because $\lvert st \rvert = \lvert s \rvert \lvert t \rvert$ for real $s, t$.

**Techniques.** [[tech.show-normal-as-a-kernel]].

**Where else.** The same argument with $f$ the projection onto $G/G'$, where $G'$ is the subgroup generated by commutators, shows that every subgroup containing $G'$ is normal; see [[grp.solvable.commutator]]. With the sign in place of the determinant it gives nothing new for $S_n$, where the only subgroups containing $A_n$ are $A_n$ and $S_n$.

</details>

<!-- unit: kind=exercise id=x.grp.homs.kernels-and-projections.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** (a) Let $M$ and $N$ be normal subgroups of $G$. Prove that $M \cap N$ is normal in $G$ without conjugating any element. (b) Let $N \trianglelefteq G$ and $A \le G$. Prove in the same spirit that $A \cap N$ is normal in $A$.

<details>
<summary>Solution</summary>

(a) Let $\varphi : G \to G/M \times G/N$ be $\varphi(g) = (gM, gN)$, into the direct product, whose product is taken coordinate by coordinate ([[grp.products.direct-product]]). Each coordinate is a projection, which is a homomorphism by [[grp.homs.canonical-projection]], so $\varphi$ is a homomorphism: $\varphi(gh) = (ghM, ghN) = (gM \cdot hM,\ gN \cdot hN) = \varphi(g)\varphi(h)$. Its kernel is the set of $g$ with $gM = M$ and $gN = N$, that is with $g \in M$ and $g \in N$. So $\ker \varphi = M \cap N$, which is normal by [[grp.homs.kernel-normal]].

(b) Let $\pi : G \to G/N$ be the projection and $\pi|_A$ its restriction to $A$, which is a homomorphism from $A$ because $\pi$ is. Its kernel is the set of $a \in A$ with $aN = N$, that is $A \cap N$. So $A \cap N$ is a kernel of a homomorphism defined on $A$, hence normal in $A$ by [[grp.homs.kernel-normal]].

**Techniques.** [[tech.show-normal-as-a-kernel]], [[tech.map-into-a-product-by-components]].

**Where else.** The homomorphism in (a) embeds $G/(M \cap N)$ in $G/M \times G/N$ by [[grp.homs.first-isomorphism]]; this is the start of [[grp.products.crt]] for cyclic groups. The restriction in (b) is the map whose image is $AN/N$ in [[grp.homs.second-isomorphism]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.kernels-and-projections.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $N \trianglelefteq G$ and let $\pi : G \to G/N$ be the projection. (a) In $D_4$ with $N = \lbrace e, r^2 \rbrace$, show that the union of the three cosets $N$, $rN$, $sN$ is not a subgroup. (b) Let $\mathcal{S}$ be a subgroup of $G/N$, and let $U$ be the union of the cosets that are elements of $\mathcal{S}$. Prove that $U$ is a subgroup of $G$ containing $N$. (c) Conversely, let $U$ be a union of cosets of $N$ that is a subgroup of $G$. Prove that the set of cosets contained in $U$ is a subgroup of $G/N$. (d) How many of the unions of cosets of $N = \lbrace e, r^2 \rbrace$ in $D_4$ are subgroups?

<details>
<summary>Solution</summary>

(a) The union is $\lbrace e, r^2, r, r^3, s, r^2 s \rbrace$, with $6$ elements. A subgroup of $D_4$ has order dividing $8$ ([[grp.cosets.lagrange]]), so this is not a subgroup. Directly: $r$ and $s$ lie in it and $rs$ does not.

(b) An element $x \in G$ lies in $U$ exactly when its coset $xN$ is one of the cosets in $\mathcal{S}$, since the cosets partition $G$ and $x \in xN$. That is, $U = \lbrace x : \pi(x) \in \mathcal{S} \rbrace = \pi^{-1}(\mathcal{S})$. By [[grp.homs.preimage-of-subgroup]], the preimage of a subgroup is a subgroup containing $\ker \pi$, and $\ker \pi = N$ by [[grp.homs.canonical-projection]].

(c) Let $\mathcal{S}$ be the set of cosets of $N$ contained in $U$. Since $U$ is a union of cosets, an element $x$ lies in $U$ exactly when $xN \subseteq U$, so $\mathcal{S} = \lbrace xN : x \in U \rbrace = \pi(U)$, the image of a subgroup, which is a subgroup of $G/N$ by [[grp.homs.image-of-normal-subgroup]].

So a union of cosets of $N$ is a subgroup if and only if the cosets it consists of form a subgroup of $G/N$; in particular it then contains $N$, the identity of $G/N$.

(d) $D_4$ has four cosets of $N$, so there are $2^4 = 16$ unions of cosets (the empty union included). By (b) and (c) the subgroups among them correspond to the subgroups of $D_4/N$. That quotient has order $4$ and every element squares into $N$ (the squares in $D_4$ are $e$ and $r^2$), so it has five subgroups: the trivial one, three of order $2$, and itself. So exactly $5$ of the $16$ unions are subgroups: $N$, $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$, $\lbrace e, r^2, rs, r^3 s \rbrace$ and $D_4$.

**Techniques.** [[tech.lift-from-a-quotient]].

**Where else.** Parts (b) and (c) together are the bijection of [[grp.homs.correspondence]] between the subgroups of $G/N$ and the subgroups of $G$ containing $N$. The false statement [[grp.homs.false-union-of-cosets-is-subgroup]] is part (a) in $\mathbb{Z}$.

</details>

<!-- unit: kind=exercise id=x.grp.homs.kernels-and-projections.14 form=true-false marking=rule level=3 check=attacked -->
**Exercise 14.** Let $n \ge 1$ and let $f : \mathbb{Z} \to \mathbb{Z}/n\mathbb{Z}$ be reduction modulo $n$. True or false: $f(A \cap B) = f(A) \cap f(B)$ for all subgroups $A$ and $B$ of $\mathbb{Z}$.

<details>
<summary>Solution</summary>

**Answer.** True.

The subgroups of $\mathbb{Z}$ are the sets $a\mathbb{Z}$ with $a \ge 0$ ([[grp.foundations.subgroups-of-cyclic]]). If $a = 0$ then $A \cap B = \lbrace 0 \rbrace$ and $f(A) = \lbrace \bar 0 \rbrace$, so both sides are $\lbrace \bar 0 \rbrace$; likewise if $b = 0$. So let $a, b \ge 1$.

Since $f$ is surjective, $f(f^{-1}(Y)) = Y$ for every subset $Y$ of $\mathbb{Z}/n\mathbb{Z}$ ([[grp.homs.image-preimage-set-rules]]), so two subsets of $\mathbb{Z}/n\mathbb{Z}$ are equal as soon as their preimages are. Compute the preimages, using [[grp.homs.image-preimage-formulas]] and part 1 of [[grp.homs.image-preimage-set-rules]], and the facts $a\mathbb{Z} + n\mathbb{Z} = \gcd(a, n)\mathbb{Z}$ (Bézout) and $a\mathbb{Z} \cap b\mathbb{Z} = \operatorname{lcm}(a, b)\mathbb{Z}$:

$$\begin{aligned} f^{-1}\big(f(a\mathbb{Z} \cap b\mathbb{Z})\big) &= \operatorname{lcm}(a, b)\mathbb{Z} + n\mathbb{Z} = \gcd(\operatorname{lcm}(a, b), n)\,\mathbb{Z}, \\ f^{-1}\big(f(a\mathbb{Z}) \cap f(b\mathbb{Z})\big) &= (a\mathbb{Z} + n\mathbb{Z}) \cap (b\mathbb{Z} + n\mathbb{Z}) = \operatorname{lcm}(\gcd(a, n), \gcd(b, n))\,\mathbb{Z}. \end{aligned}$$

So the claim is the identity $\gcd(\operatorname{lcm}(a, b), n) = \operatorname{lcm}(\gcd(a, n), \gcd(b, n))$. Compare the exponent of each prime $p$ on the two sides. If $p$ occurs to the powers $\alpha, \beta, \nu$ in $a, b, n$, the left side has exponent $\min(\max(\alpha, \beta), \nu)$ and the right side $\max(\min(\alpha, \nu), \min(\beta, \nu))$. Say $\alpha \le \beta$ (the other case is symmetric). Then the left side is $\min(\beta, \nu)$, and on the right $\min(\alpha, \nu) \le \min(\beta, \nu)$, so the right side is $\min(\beta, \nu)$ too. The identity holds, and so does the claim.

The contrast with [[grp.homs.false-image-of-intersection]] is that there the domain $V_4$ has three subgroups of order $2$, none containing another, while the subgroups of $\mathbb{Z}$ obey the arithmetic of gcd and lcm.

**Techniques.** None from the registry. The solution decides an equality of images by comparing preimages, which is not a registry move (in particular it is not dualising, since no mirrored statement is asked), and then turns the question into arithmetic of exponents.

**Where else.** The identity is the distributive law for gcd and lcm; the subgroups of every cyclic group obey it, which Exercise 15 uses. The formula $a\mathbb{Z} + n\mathbb{Z} = \gcd(a, n)\mathbb{Z}$ comes from [[grp.foundations.subgroups-of-cyclic]]: the subgroup $a\mathbb{Z} + n\mathbb{Z}$ is generated by its least positive element, which is $\gcd(a, n)$.

</details>

<!-- unit: kind=exercise id=x.grp.homs.kernels-and-projections.15 form=explore marking=judged level=4 check=attacked -->
**Exercise 15.** Call a homomorphism $f : G \to H$ *intersection-preserving* if $f(A \cap B) = f(A) \cap f(B)$ for all subgroups $A$ and $B$ of $G$. (a) Rewrite the condition as a condition on the subgroups of $G$ and on $K = \ker f$ alone. (b) Decide which of these are intersection-preserving: the sign on $S_3$; the sign on $S_4$; the projections of $D_4$ and of $Q_8$ onto their quotients by the centre; the reductions $\mathbb{Z}/4\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$, $\mathbb{Z}/6\mathbb{Z} \to \mathbb{Z}/3\mathbb{Z}$ and $\mathbb{Z}/6\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$. (c) Find a condition on $K$ that makes $f$ intersection-preserving, prove it, and test whether it is necessary.

<details>
<summary>Solution</summary>

**One line of development.**

(a) Both $f(A \cap B)$ and $f(A) \cap f(B)$ lie in $\operatorname{im} f$, and on subsets $Y$ of $\operatorname{im} f$ the preimage loses nothing: $f(f^{-1}(Y)) = Y$ ([[grp.homs.image-preimage-set-rules]]). So the two sides are equal if and only if their preimages are. By [[grp.homs.image-preimage-formulas]] and the rule that preimages commute with intersections, the preimages are $(A \cap B)K$ and $AK \cap BK$. So $f$ is intersection-preserving if and only if

$$(A \cap B)K = AK \cap BK \quad \text{for all subgroups } A, B \text{ of } G .$$

The inclusion $\subseteq$ always holds; the question is the other one.

(b) Not intersection-preserving: the sign on $S_3$ ($A = \langle (1\,2) \rangle$, $B = \langle (1\,3) \rangle$ meet in $\lbrace e \rbrace$ and both map onto $\lbrace 1, -1 \rbrace$); the sign on $S_4$ (the same two subgroups); $D_4 \to D_4/Z(D_4)$ ($A = \langle s \rangle$ and $B = \langle r^2 s \rangle$ meet in $\lbrace e \rbrace$ and have the same image of order $2$). Intersection-preserving: $Q_8 \to Q_8/Z(Q_8)$, and the three reductions between cyclic groups. A script checks all pairs of subgroups in each case.

(c) *A sufficient condition: every subgroup of $G$ either contains $K$ or lies inside $K$.* Let $A, B$ be subgroups. If $K \subseteq A$, then $A$ is a union of fibres ([[grp.homs.image-preimage-formulas]]), and part 4 of [[grp.homs.image-preimage-set-rules]] gives $f(A \cap B) = f(A) \cap f(B)$; likewise if $K \subseteq B$. Otherwise $A \subseteq K$ and $B \subseteq K$, so all of $f(A \cap B)$, $f(A)$, $f(B)$ are $\lbrace e \rbrace$. This covers: injective maps ($K = \lbrace e \rbrace$), trivial maps ($K = G$), $\mathbb{Z}/4\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$ (the subgroups of a cyclic group of prime power order form a chain), and $Q_8 \to Q_8/Z$, since every subgroup of $Q_8$ other than $\lbrace 1 \rbrace$ contains $-1$ (Exercise 3).

*It is not necessary.* For $\mathbb{Z}/6\mathbb{Z} \to \mathbb{Z}/3\mathbb{Z}$ the kernel is $\lbrace \bar 0, \bar 3 \rbrace$, and the subgroup $\lbrace \bar 0, \bar 2, \bar 4 \rbrace$ neither contains it nor lies in it; yet the map is intersection-preserving. The reason is the one in Exercise 14: in a cyclic group the subgroups match the divisors of the order, with intersection given by lcm and the product $AK$ by gcd, and the distributive identity of Exercise 14 is exactly the condition in (a).

**What else a reader might find.** The condition in (a) says that the map $A \mapsto AK$ on subgroups commutes with intersections. It holds for every $K$ when the lattice of subgroups of $G$ is distributive, as for cyclic groups, and it fails as soon as $G$ has two subgroups $A, B$ with $A \cap B \subseteq K$ whose products with $K$ coincide and are larger than $K$, as in every non-intersection-preserving example in (b). A reader might also ask the dual question, whether $f^{-1}$ preserves products $AB$ of subgroups, and find that $f^{-1}(LM) = f^{-1}(L) f^{-1}(M)$ whenever $L$ and $M$ lie in $\operatorname{im} f$.

**Techniques.** [[tech.dualise-the-statement]], in the last paragraph: having settled when images preserve intersections, the development asks the mirrored question, whether preimages preserve products. Deciding equalities of images by comparing preimages, in (a), is the same step as in Exercise 14 and is not tagged.

**Where else.** Rewriting a statement about images as one about preimages, which are better behaved, is the method of [[grp.homs.correspondence]]. The modular law for subgroups, a weaker relative of the distributive law met here, is [[grp.cosets.dedekind-law]].

</details>

## Techniques in this lesson

**[[tech.show-normal-as-a-kernel]]: prove a subgroup normal by exhibiting a homomorphism that kills exactly it.** Used in Proof B of [[grp.homs.preimage-of-subgroup]] (the composite $G \to H \to H/L$), in the example of the sign on $S_3$ (where $A_3$ is normal because it is a kernel), in Exercise 11 (a subgroup containing $\ker f$ is the kernel of $G \to M \to M/f(A)$, and the subgroups of $GL_2(\mathbb{R})$ are kernels of the sign and the absolute value of the determinant) and in Exercise 12 (a map into a product, and a restricted projection). Where else: the alternating group as the kernel of the sign ([[grp.permutations.alternating-group]]); the centre as the kernel of the map to inner automorphisms ([[grp.homs.inner-automorphisms]]); $SL_n$ as the kernel of the determinant.

**[[tech.fibres-are-cosets]]: the elements with a given value form a coset of the kernel.** Used in both proofs of part 3 of [[grp.homs.kernel-normal]] (Proof A finds each fibre as a left coset and uses normality to make it a right coset; Proof B finds it as a left coset and a right coset at once and reads normality off), and in the proof of [[grp.homs.image-preimage-formulas]], where it gives $f^{-1}(f(X)) = XK$. Where else: [[grp.homs.first-isomorphism]]; the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]).

**[[tech.turn-coset-equality-into-membership]]: rewrite $aN = bN$ as $a^{-1}b \in N$.** Used in the proof of [[grp.homs.canonical-projection]] (the kernel is $N$, the fibres are the cosets) and in Proof B of [[grp.homs.preimage-of-subgroup]] ($hL = L$ iff $h \in L$). Where else: [[grp.cosets.coset-equality]]; the well-definedness checks of [[grp.homs.first-isomorphism]].

**[[tech.lift-from-a-quotient]]: solve the problem in $G/N$ and take the full preimage.** Used in Exercise 3 (the subgroups of $Q_8$ found from the subgroups of $Q_8/Z$) and in Exercise 13 (unions of cosets that are subgroups are preimages of subgroups of $G/N$). Where else: [[grp.homs.correspondence]]; the existence of subgroups of every order dividing the order of a $p$-group, by lifting from the quotient by a central subgroup of order $p$, once [[grp.pgroups.centre-nontrivial]] is known.

**[[tech.multiply-by-a-normal-subgroup]]: form $AN$.** Used in part 4 of [[grp.homs.image-preimage-formulas]] ($AK$ is a subgroup because it is a preimage) and in Exercise 2 (the largest subgroup with a given image is $AN$). Where else: [[grp.cosets.subgroup-times-normal]]; [[grp.homs.second-isomorphism]].

**[[tech.map-into-a-product-by-components]]: a homomorphism into a product is given by its components, and its kernel is the intersection of theirs.** Used in Exercise 12(a). Where else: [[grp.products.crt]]; [[grp.products.goursat]].

**[[tech.dualise-the-statement]]: exchange images with preimages, and test the mirrored statement.** Used in the false statement on intersections, in Exercise 6 (complements) and in Exercise 15 (the dual question on products of subgroups). Where else: [[grp.homs.correspondence]], where subgroups of a quotient and subgroups containing a kernel are exchanged.

**[[tech.drop-a-hypothesis]]: remove a hypothesis and look for a witness.** Used in the false statements that drop normality from [[grp.homs.kernel-normal]] and surjectivity from [[grp.homs.image-of-normal-subgroup]], and in Exercise 8. Where else: [[grp.cosets.false-normality-transitive]]; the hypotheses of [[grp.homs.second-isomorphism]], where the normality of $N$ is needed for $HN$ to be a subgroup.

**[[tech.ask-for-the-converse]]: state the converse and find what rescues it.** Used in the two false converses ([[grp.homs.false-normal-image-means-normal]], whose rescue is Exercise 10; [[grp.homs.false-normal-preimage-means-normal]], rescued by surjectivity) and in Exercise 10. Where else: [[grp.cosets.false-converse-of-lagrange]].

Exercises 1, 4, 5, 7, 9 and 14 use none of these techniques; each says so in its solution, with what it does instead.

## Connections

- **What the lesson uses.** The description of normal subgroups by conjugates and by cosets ([[grp.cosets.normal-subgroup]]), the construction of $G/N$ ([[grp.cosets.quotient-group]]), the criterion for two cosets to be equal ([[grp.cosets.coset-equality]]), and the subgroup test ([[grp.foundations.subgroup]]). Nothing beyond the definition of a homomorphism is needed from the earlier lessons of the cluster. Examples and exercises also use Lagrange's theorem ([[grp.cosets.lagrange]]), that a subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]), the subgroups of a cyclic group ([[grp.foundations.subgroups-of-cyclic]]), that a group of even order has an element of order $2$ ([[grp.foundations.even-order-involution]]), normalisers ([[grp.cosets.normaliser]]), that subgroups of abelian groups are normal ([[grp.cosets.abelian-all-normal]]), and, as forward references used only as concrete objects, the sign of a permutation ([[grp.permutations.sign]]) and the direct product ([[grp.products.direct-product]]).
- **What it adds to normality.** [[grp.homs.kernel-normal]] is one more equivalent description of a normal subgroup: the kernels of homomorphisms out of $G$. It is often the quickest way to prove a subgroup normal (the alternating group, $SL_n$, the preimage of a normal subgroup, an intersection of normal subgroups).
- **What uses it.** The first isomorphism theorem ([[grp.homs.first-isomorphism]]) needs the kernel to be normal in order to form $G/\ker f$, and it uses part 3 of [[grp.homs.kernel-normal]], that every nonempty fibre is a coset of the kernel. The formulas of [[grp.homs.image-preimage-formulas]], read for the projection $G \to G/N$, are the two halves of the correspondence theorem ([[grp.homs.correspondence]]): a subgroup containing $N$ is recovered from its image, and a subgroup of $G/N$ from its preimage. The second isomorphism theorem ([[grp.homs.second-isomorphism]]) restricts the projection to a subgroup $A$ and uses that the preimage of its image is $AN$.
- **What it illuminates.** With $f$ the projection, part 4 of [[grp.homs.image-preimage-formulas]] shows that $AN$ is a subgroup ([[grp.cosets.subgroup-times-normal]]) without computing a product of cosets.
- **What it is easily confused with.** Images behave worse than preimages: preimages of normal subgroups are always normal, images only onto the image of the map; preimages commute with intersections, images do not; $f(f^{-1}(L))$ is $L \cap \operatorname{im} f$, and $f^{-1}(f(A))$ is $A \ker f$. Each of these is a false statement or an exercise above, with a witness. The set rules hold for every map of sets; only the formulas with the kernel use the group structure.
- No connection outside group theory was looked for, beyond the remark that the set rules are those of any map of sets.

## Check record

**Written** on 4 December 2026.

**Attack, round 1 (4 December 2026).** A second agent, given only this file, re-derived every proof and solution by hand, recomputed the $D_4$ claims (ten subgroups, the images in Exercise 2, the five subgroups among the sixteen unions of cosets in Exercise 13, $r s r^{-1} = r^2 s$), checked the identity of Exercise 14 for $a, b, n < 40$ and the permutation products right to left. It found no false mathematics and no wrong answer. It raised ten objections, about how exercises are posed, the front matter and tags. All ten were answered by changes to the text; objection 2 was only partly resolved, as round 2 found (round-2 objection 3). Every unit then in the lesson was examined. Part 3 of [[grp.homs.kernel-normal]] and the parts of its two proofs that prove it were added after this round, and were attacked in round 2.

1. **`x.grp.homs.kernels-and-projections.04`, gap.** The fill-step was not determined: between $f(g)\, e\, f(g^{-1})$ and $e$, the expressions $f(g) f(g^{-1})$, $f(g g^{-1})$ and $f(e)$ are correct fills as well as $f(g) f(g)^{-1}$, so rule-marking against one answer would reject correct work. *Fixed:* every line of the chain is now given, and what is missing is the reason for the line $f(g) f(g^{-1}) = f(g) f(g)^{-1}$; that line changes exactly one factor, so the answer is forced to be the equation $f(g^{-1}) = f(g)^{-1}$, which the reader also proves.
2. **`x.grp.homs.kernels-and-projections.10`, gap.** The answer was printed earlier, in [[grp.homs.false-normal-image-means-normal]] ("with the kernel inside $A$ the converse holds"), and repeated in the Techniques section. *Fixed in part:* the false statement was made to end "Exercise 10 asks what rescues the converse", and the Techniques entry for asking for the converse no longer states the rescue. Round 2 found that the false statement still gave the rescue away; see round-2 objection 3.
3. **`x.grp.homs.kernels-and-projections.01`, gap.** The exercise repeated [[grp.homs.eg-reduction-mod-12]]: the example lists all six preimages and the case $m = 9$. *Fixed:* the exercise now uses reduction modulo $18$ with $m = 8, 12, 15$; the script was rewritten to assert the new answers.
4. **Front matter `assumes`, gap.** Six ids used in examples and solutions were missing: [[grp.foundations.subgroups-of-cyclic]], [[grp.permutations.sign]], [[grp.cosets.normaliser]], [[grp.cosets.abelian-all-normal]], [[grp.foundations.even-order-involution]], [[grp.products.direct-product]]; the Connections line "What the lesson uses" was incomplete in the same way. *Fixed:* all six are in `assumes` with reasons (the sign and the direct product marked as forward references used only as concrete objects, as the cluster plan allows), and the Connections line lists them.
5. **`x.grp.homs.kernels-and-projections.11`, unclear.** The exercise was tagged [[tech.show-normal-as-a-kernel]], but the solution showed the subgroups normal as preimages of normal subgroups, not as kernels. *Fixed:* the solution now exhibits a subgroup $A$ containing $\ker f$ as the kernel of the composite $G \to M \to M/f(A)$, and the two matrix subgroups as the kernels of $X \mapsto \det X / \lvert \det X \rvert$ and $X \mapsto \lvert \det X \rvert$; the Techniques section says so.
6. **`grp.homs.image-preimage-formulas.proof-same-value-same-coset`, unclear.** The key fact "$f(x) = f(a)$ iff $x \in aK$" was cited from inside Proof B of [[grp.homs.kernel-normal]] and was not stated in any theorem. *Fixed:* it is now part 3 of [[grp.homs.kernel-normal]] (every fibre is $aK = Ka$); Proof A proves it from part 1, Proof B proves it first and derives part 1 from it, the comparison of the two proofs says so, and the proof of the formulas cites part 3. The added part 3 and its two proofs were written after round 1 and were attacked in round 2 (objections 1 and 2 of that round).
7. **Front matter, reason for `grp.zoo.d4`, nit.** It said two false-statement witnesses use $D_4$; none does, and Exercise 15 does but was not listed. *Fixed:* "The opening pair and Exercises 2, 8, 13 and 15 use $D_4$".
8. **`x.grp.homs.kernels-and-projections.06`, nit.** "Say which inclusion can fail in each direction" was muddled. *Fixed:* the exercise now asks, for each of the two inclusions, for which maps it holds for every $X$, which is what the solution answers.
9. **`x.grp.homs.kernels-and-projections.14`, nit.** Exercise 14 said it used no registry technique while Exercise 15, which makes the same move of deciding an equality of images by comparing preimages, was tagged [[tech.dualise-the-statement]]. *Fixed:* the comparison of preimages is not the registry's dualising move, so neither exercise is tagged for it; Exercise 15 keeps the tag only for its last paragraph, which asks the mirrored question (do preimages preserve products?), and both solutions now say this.
10. **`x.grp.homs.kernels-and-projections.09`, nit.** In (d), "$f^{-1}(L) = \lbrace e \rbrace \ne G$" compared the right sets only because $N_{S_3}(L) = L$. *Fixed:* it now reads $f^{-1}(N_{S_3}(L)) = f^{-1}(L) = \lbrace e \rbrace \ne G = N_G(P)$.

**Attack, round 2 (4 December 2026).** A third agent, given only this file, re-derived the units changed in round 1 and the rest of the lesson: part 3 of [[grp.homs.kernel-normal]] and both of its proofs, the proof of [[grp.homs.image-preimage-formulas]] (checking that its citation of part 3 is not circular), the false statement [[grp.homs.false-normal-image-means-normal]], and Exercises 1, 4, 6, 9, 10, 11, 14 and 15, with throwaway scripts for the cyclic reductions in Exercise 15 and the permutation products right to left. It found no false mathematics and no wrong answer, and judged nine of the ten round-1 objections properly resolved. It raised seven objections. All seven were fixed; none is open, and no unit is disputed. The units changed in round 1 and the units changed now were all examined in this round.

1. **`grp.homs.kernel-normal.proof-left-and-right-fibres`, gap.** Proof B concluded $K \trianglelefteq G$ from $aK = Ka$ without saying that $K$ is a subgroup, and normality is a property of subgroups. *Fixed:* the proof now opens "Write $K = \ker f$, a subgroup of $G$ ([[grp.homs.homomorphism]])".
2. **Comparison of the proofs of [[grp.homs.kernel-normal]], Connections, and the Techniques entry for [[tech.fibres-are-cosets]], unclear.** Since round 1 both proofs reach part 3, but the comparison still credited Proof B alone with "that stronger fact" needed by the first isomorphism theorem, and Connections and Techniques attributed the fibres to Proof B; the first isomorphism theorem needs only the left-coset form. *Fixed:* the comparison now says that both proofs reach part 3 by opposite routes, that what Proof B adds is the reason the left and right cosets agree, and that the first isomorphism theorem needs part 3 in its left-coset form; Connections cites part 3 of [[grp.homs.kernel-normal]], and the Techniques entry names both proofs.
3. **[[grp.homs.false-normal-image-means-normal]] with `x.grp.homs.kernels-and-projections.10`, unclear (round-1 objection 2 not fully resolved).** The false statement still gave the answer to Exercise 10 ("the step fails because $A$ does not contain the kernel"), and its pointer said Exercise 10 asks what rescues the converse, while Exercise 10 states the hypothesis and asks only for a verdict. *Fixed:* the paragraph now ends at "which is $T A_3 = S_3$, not $T$", and the pointer reads "Exercise 10 asks whether one extra hypothesis on $A$ rescues the converse".
4. **Front matter, reason for [[grp.permutations.sign]], nit.** It said the witnesses of two false statements use the sign; only one does. *Fixed:* "the witness of one false statement".
5. **Front matter, three reasons incomplete, nit.** [[grp.cosets.abelian-all-normal]] is also used in Exercise 3(b) and three false statements; [[grp.zoo.v4]] also supplies the witness of [[grp.homs.false-preimage-of-image]]; [[grp.foundations.subgroups-of-cyclic]] is also used in Exercise 15(c). *Fixed:* all three reasons extended; the reason for [[grp.cosets.abelian-all-normal]] also names the opening pair and Exercise 8(b), which use it too, and that for [[grp.zoo.v4]] names Exercise 14, which contrasts with it.
6. **Check record, nit.** The round-1 paragraph said every unit was marked `attacked` after examination, while its item 6 said part 3 and its proofs had not been attacked. *Fixed:* the round-1 paragraph and item 6 now say that part 3 and its proofs were added after round 1 and attacked in round 2; item 2 now says it was only partly resolved.
7. **`x.grp.homs.kernels-and-projections.04`, nit.** The solution called $g K g^{-1} = K$ the definition of normality, while the lesson defines normality by $aN = Na$. *Fixed:* the solution now multiplies on the right by $g$ to reach $gK = Kg$, the definition.

**Script.** `checks/kernels_and_projections.py` (plain Python, no libraries) asserts:

- the concrete claims of the opening pair (the projection $\mathbb{Z} \to \mathbb{Z}/6\mathbb{Z}$ on a window of ten periods: homomorphism, kernel, the preimage $2\mathbb{Z}$; the projection of $D_4$ by $\lbrace e, r^2 \rbrace$: the four cosets, the kernel, the preimage $\langle r \rangle$), with the products $rs$, $r^2 s$, $r^3 s$ computed right to left as in the text;
- the two examples (reduction modulo $12$; the sign on $S_3$);
- the witness of each of the seven false statements;
- the answers to Exercises 1 (reduction modulo $18$, as rewritten in round 1), 2 (from round 2 also the largest subgroup in each row of the table) and 3;
- the witnesses in Exercises 6, 7 and 10, the examples in parts (a) and (b) of Exercise 8 and in part (d) of Exercise 9, parts (a) and (d) of Exercise 13, and part (b) of Exercise 15 with the witnesses named there.

It also asserts instances only: every part of [[grp.homs.kernel-normal]], [[grp.homs.preimage-of-subgroup]], [[grp.homs.image-of-normal-subgroup]], [[grp.homs.image-preimage-formulas]] and the set rules of [[grp.homs.image-preimage-set-rules]], over all subgroups (and, for groups of order at most $8$, over all subsets) for seven explicit homomorphisms (the sign on $S_3$ and on $S_4$, $D_4$ and $Q_8$ onto their quotients by the centre, $V_4$ onto $C_2$, the inclusion of a subgroup of order $2$ in $S_3$, and $\mathbb{Z}/12\mathbb{Z} \to \mathbb{Z}/4\mathbb{Z}$); parts (a) and (c) of Exercise 9, the statement of Exercise 10, parts (b) and (c) of Exercise 13 for $N = \lbrace e, r^2 \rbrace$ in $D_4$, and the remarks in Exercise 15, on the same maps; and the identity of Exercise 14 for all $a, b, n \le 40$, with the equality of subsets of $\mathbb{Z}/n\mathbb{Z}$ for $n \le 24$. For each exercise of which only part is asserted, the script's output line says which part.

**Marks.** A unit is marked `script` only where the script asserts every concrete claim in it. A general proof, a characterisation of the maps for which something holds, and the answer to a find-flaw or order-lines exercise are not things a script asserts; instances of a general claim may be asserted, and are listed above as instances. So `script` is kept on the opening pair, the two examples, the seven false statements (each claims that a statement fails, and the witness settles it), and Exercises 1, 2 and 3, whose answers are concrete lists. In round 2 the mark `script` was removed from Exercises 6 (the characterisation by injectivity and surjectivity), 7 (the wrong step is a find-flaw answer), 8 (part (c) is a general argument), 9 and 10 (their answers are proofs), 13 (parts (b) and (c) are proofs) and 15 (parts (a) and (c) are proofs): round 1 had marked them `script` for their concrete parts alone. The definition, the theorems, the proofs and Exercises 4 to 15 are marked `attacked` alone.
