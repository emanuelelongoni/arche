---
id: lesson.tech.define-on-generators-and-check-relations
title: Define a homomorphism on generators and check the relations
technique: tech.define-on-generators-and-check-relations
state: draft
near:
  - tech.extend-from-a-free-basis
  - tech.pin-down-a-map-by-generator-images
  - tech.factor-through-the-quotient
  - tech.detect-in-a-concrete-model
  - tech.build-a-semidirect-product
checks:
  scripts: [checks/define-on-generators-and-check-relations.py]
  attack: {date: 2026-12-04, objections: 0, open: 0}
---

# Define a homomorphism on generators and check the relations

Notation used throughout. $D_n$, for $n \ge 3$, is the group of the $2n$ symmetries of a regular $n$-gon; $r$ is the rotation through one $n$-th of a turn and $s$ is a reflection, so that $s r s = r^{-1}$. Permutations compose right to left. $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ with $i^2 = j^2 = k^2 = -1$, $ij = k$, $jk = i$, $ki = j$ and $ji = -k$, $kj = -i$, $ik = -j$. For an integer $t$ coprime to $m$, $\mu_t$ is the automorphism $x \mapsto tx$ of the additive group $\mathbb{Z}/m$ ([[grp.homs.aut-of-cyclic]]).

To say that a group $G$ *has the presentation* $\langle X \mid R \rangle$ is to say two things: the elements named by $X$ generate $G$, and a word in these generators and their inverses has value $e$ in $G$ exactly when it is a consequence of the words in $R$ ([[grp.free.presentation]], [[grp.free.consequence-of-relations]]). The words in $R$ are the *relators*. A relation written as an equation $u = v$ stands for the relator $u v^{-1}$. This lesson takes the following presentations as known; each is proved where it is cited.

- $C_n = \langle a \mid a^n \rangle$ and $C_m \times C_n = \langle a, b \mid a^m,\ b^n,\ a b a^{-1} b^{-1} \rangle$ ([[grp.free.cyclic-and-abelian-presentations]]).
- $D_n = \langle r, s \mid r^n,\ s^2,\ s r s r \rangle$ and also $D_n = \langle u, v \mid u^2,\ v^2,\ (uv)^n \rangle$ ([[grp.free.dihedral-presentation]]). The group $S_3$ is $D_3$, with $r = (1\,2\,3)$ and $s = (1\,2)$.
- $Q_8 = \langle a, b \mid a^4,\ a^2 = b^2,\ b a b^{-1} = a^{-1} \rangle$, with $a = i$ and $b = j$ ([[grp.free.quaternion-presentation]]).
- $S_3 = \langle a, b \mid a^2,\ b^3,\ (ab)^2 \rangle$ with $a = (1\,2)$, $b = (1\,2\,3)$, and $A_4 = \langle a, b \mid a^2,\ b^3,\ (ab)^3 \rangle$ with $a = (1\,2)(3\,4)$, $b = (1\,2\,3)$ ([[grp.free.polyhedral-presentations]]).
- $S_n$ is presented by generators $s_1, \dots, s_{n-1}$, where $s_i$ is the transposition $(i\ \ i{+}1)$, with the relators $s_i^2$, $(s_i s_{i+1})^3$, and $(s_i s_j)^2$ whenever $j \ge i + 2$ ([[grp.free.symmetric-group-presentation]]).

## Three problems first

Try each problem before opening its solution.

**Problem 1** (from [[grp.zoo.dn]]). The group $D_6$ of symmetries of a regular hexagon has $12$ elements and $S_3$ has $6$. Is there a homomorphism from $D_6$ onto $S_3$? If there is one, what is its kernel?

<details>
<summary>Solution</summary>

There is one, and its kernel is $\lbrace e, r^3 \rbrace$.

$D_6$ has the presentation $\langle r, s \mid r^6,\ s^2,\ s r s r \rangle$. Choose $\rho = (1\,2\,3)$ and $\sigma = (1\,2)$ in $S_3$ as the images of $r$ and $s$, and put them into the three relators.

- $\rho^6 = (\rho^3)^2 = e$.
- $\sigma^2 = e$.
- $\sigma\rho = (1\,2)(1\,2\,3)$ sends $1 \mapsto 2 \mapsto 1$, $2 \mapsto 3 \mapsto 3$ and $3 \mapsto 1 \mapsto 2$, so $\sigma\rho = (2\,3)$ and $\sigma\rho\sigma\rho = (2\,3)^2 = e$.

All three relators have value $e$, so by [[grp.free.von-dyck]] there is exactly one homomorphism $\varphi \colon D_6 \to S_3$ with $\varphi(r) = \rho$ and $\varphi(s) = \sigma$. Its image is a subgroup of $S_3$ containing $(1\,2\,3)$ and $(1\,2)$, which generate $S_3$, so $\varphi$ is onto. By [[grp.homs.first-isomorphism]] the kernel has $12/6 = 2$ elements. It contains $r^3$, because $\varphi(r^3) = \rho^3 = e$, and $r^3 \ne e$ because $r$ has order $6$. So the kernel is $\lbrace e, r^3 \rbrace$.

The same homomorphism can be seen in the hexagon: each symmetry permutes the three diagonals that join opposite corners, and the half turn $r^3$ carries each of these diagonals to itself.

</details>

**Problem 2** (from [[grp.products.semidirect-product]]). Is there a group of order $21$ that is not abelian?

<details>
<summary>Solution</summary>

Yes.

A semidirect product $\mathbb{Z}/7 \rtimes C_3$ has $21$ elements, and it is non-abelian as soon as $C_3$ acts on $\mathbb{Z}/7$ by a homomorphism $f \colon C_3 \to \operatorname{Aut}(\mathbb{Z}/7)$ that is not trivial ([[grp.products.semidirect-product]], [[grp.products.semidirect-abelian-iff]]). So the whole problem is to produce such an $f$.

Write $C_3 = \langle b \mid b^3 \rangle$. Choose $\mu_2$, the map $x \mapsto 2x$, as the image of $b$. There is one relator to check: $\mu_2^3$ is the map $x \mapsto 2^3 x = 8x = x$ on $\mathbb{Z}/7$, the identity. So by [[grp.free.von-dyck]] there is a homomorphism $f \colon C_3 \to \operatorname{Aut}(\mathbb{Z}/7)$ with $f(b) = \mu_2$, and it is not trivial because $\mu_2(1) = 2 \ne 1$.

In the resulting group, with the product $(x, h)(y, k) = (x + f(h)(y),\ hk)$, we have $(0, b)(1, e) = (2, b)$ and $(1, e)(0, b) = (1, b)$, so the group is not abelian.

The choice mattered. Sending $b$ to $\mu_3$ fails the check: $\mu_3^3$ is $x \mapsto 27x = 6x$, which is not the identity, so no homomorphism $C_3 \to \operatorname{Aut}(\mathbb{Z}/7)$ sends $b$ to $\mu_3$.

</details>

**Problem 3** (from [[grp.classification.order-8]]). A group $G$ of order $8$ contains an element $a$ of order $4$ and an element $b$ outside $\langle a \rangle$ with $b^2 = a^2$ and $b a b^{-1} = a^{-1}$. Show that $G$ is isomorphic to $Q_8$.

<details>
<summary>Solution</summary>

$Q_8$ has the presentation $\langle x, y \mid x^4,\ x^2 y^{-2},\ y x y^{-1} x \rangle$, in which $x$ names $i$ and $y$ names $j$. Choose $a$ and $b$ in $G$ as the images of $x$ and $y$ and evaluate the relators there:

$$a^4 = e, \qquad a^2 b^{-2} = e \ \text{ because } b^2 = a^2, \qquad b a b^{-1} a = a^{-1} a = e.$$

By [[grp.free.von-dyck]] there is a homomorphism $\varphi \colon Q_8 \to G$ with $\varphi(i) = a$ and $\varphi(j) = b$. Its image is a subgroup of $G$ that contains the four elements of $\langle a \rangle$ and also $b$, which is not one of them. So the image has more than $4$ elements, and its order divides $8$ ([[grp.cosets.lagrange]]); the image is $G$. A map from a set of $8$ elements onto a set of $8$ elements is a bijection, so $\varphi$ is an isomorphism.

No multiplication table of $G$ was written down, and none was needed.

</details>

**What did the three solutions share?**

<details>
<summary>Answer</summary>

In each, a homomorphism was wanted *out of* a group for which a presentation was known ($D_6$, $C_3$, $Q_8$). In each, the homomorphism was specified by naming the images of the generators and nothing else, and the only work was to substitute those images into each relator and see that the value was the identity: three relators, one relator, three relators. The definition of a homomorphism asks for $\varphi(gh) = \varphi(g)\varphi(h)$ for every pair of elements, which is $144$ equations for $D_6$; none of them was checked directly.

In each solution, what the check delivered was a homomorphism and no more. That the map was onto (Problems 1 and 3), not trivial (Problem 2) or injective (Problem 3) took a separate argument: the images generate the target, the image of $b$ is not the identity, the two groups have the same order.

</details>

## The move

Let $G$ have the presentation $\langle X \mid R \rangle$, let $H$ be any group, and choose an element $h_x$ of $H$ for each generator $x$ in $X$. Substitute $h_x$ for $x$ in every relator.

- If every relator has value $e$ in $H$, there is exactly one homomorphism $\varphi \colon G \to H$ with $\varphi(x) = h_x$ for all $x$ in $X$.
- If some relator has a value other than $e$, there is no such homomorphism.

This is [[grp.free.von-dyck]]. The second statement is the short one: a homomorphism sends a word in the generators to the same word in their images, and a relator has value $e$ in $G$. The first is two older moves done in a row. The free group on $X$ maps to $H$ by $x \mapsto h_x$ with nothing to check ([[tech.extend-from-a-free-basis]]). The kernel of that map is a normal subgroup containing $R$, so it contains the smallest normal subgroup containing $R$, and the map passes to the quotient of the free group by that subgroup, which is $G$ ([[tech.factor-through-the-quotient]]).

**What you need.** A presentation of the source: a list of relations from which every relation of $G$ follows, and not merely some relations that hold in $G$. Elements of the target to serve as images. One computation in the target for each relator.

**What it gives.** Existence and uniqueness of the homomorphism. Its image is the subgroup generated by the chosen elements $h_x$, so it is onto exactly when they generate $H$.

**What it does not give.** Injectivity. The check says nothing about the kernel. The three usual ways to get injectivity afterwards are: compare orders, as in Problem 3; show that every non-trivial normal subgroup of $G$ contains an element whose image is visibly not $e$, as in Exercise 9 below; or build a homomorphism in the other direction by the same move and compose, as in the worked instance on two presentations of $D_n$.

## The cue

Reach for the move when a homomorphism is wanted **out of** a group whose presentation is known or cheaply found: a cyclic, dihedral, quaternion or symmetric group, a product or semidirect product of such groups, or a group that is handed over as $\langle X \mid R \rangle$. The request is often phrased in other words:

- "construct an action of $G$ on …" (a homomorphism to a group of permutations),
- "let $H$ act on $N$ by automorphisms" (a homomorphism $H \to \operatorname{Aut}(N)$),
- "show that $G$ has a quotient isomorphic to …" (a homomorphism onto it),
- "show that this unknown group, in which I have found elements satisfying the relations of $D_n$, is $D_n$" (a homomorphism from $D_n$ onto it, then a count),
- "show that these two presentations give the same group" (a homomorphism each way).

What looks like the cue and is not:

- **A generating set with some relations.** Knowing that $S_3$ is generated by an element of order $2$ and an element of order $3$ is not a presentation of $S_3$, and checking only $a^2$ and $b^3$ proves nothing about $S_3$. See the first false statement below.
- **A map into a presented group.** A presentation of the target gives no way to define maps into it. The move works from the presented side only.
- **A wish to show that something is not the identity, or that a presented group is large.** A homomorphism to a concrete group is then a tool, and the idea lies in choosing the concrete group and computing in it; that is [[tech.detect-in-a-concrete-model]].
- **A source that is free.** Then there are no relators and nothing to check: [[tech.extend-from-a-free-basis]].
- **A source given as a quotient $G/N$ by a named subgroup**, with no short list of generators in sight, such as $\mathbb{R}/\mathbb{Z}$ or $GL_n(F)/SL_n(F)$. Define the map on $G$ and check that $N$ lies in the kernel: [[tech.factor-through-the-quotient]].
- **A question about all homomorphisms, answered "none" or "at most so many".** Upper bounds and non-existence need only that a homomorphism is determined by the images of generators and respects orders, which holds for any generating set: [[tech.pin-down-a-map-by-generator-images]]. The present move is what turns a surviving candidate into an actual homomorphism.

## Worked instances

The six instances are in order of increasing disguise. In the first the presentation has one relator and the move is the whole content. In the last the statement served does not mention a presentation at all.

<!-- unit: kind=example id=tech.define-on-generators-and-check-relations.eg-homs-out-of-a-cyclic-group check=script -->
**Homomorphisms out of a cyclic group.** *Serves* [[grp.free.cyclic-and-abelian-presentations]].

Let $C_n = \langle a \mid a^n \rangle$ and let $H$ be a group. There is one relator, so an element $h$ of $H$ is the image of $a$ under a homomorphism exactly when $h^n = e$, and the homomorphism is then unique. So the homomorphisms $C_n \to H$ correspond one to one to the solutions of $h^n = e$ in $H$.

*Counts.* In $S_4$ the elements with $h^4 = e$ are the identity, the $6$ transpositions, the $3$ products of two disjoint transpositions and the $6$ four-cycles, $16$ in all; the $8$ three-cycles are the only elements left out. So there are $16$ homomorphisms $C_4 \to S_4$. In $S_3$ the elements with $h^4 = e$ are the identity and the $3$ transpositions, and every element has $h^6 = e$; so there are $4$ homomorphisms $C_4 \to S_3$ and $6$ homomorphisms $C_6 \to S_3$.

With two generators the same reasoning has one more relator to respect. Since $C_2 \times C_2 = \langle a, b \mid a^2,\ b^2,\ a b a^{-1} b^{-1} \rangle$, a homomorphism $C_2 \times C_2 \to S_3$ is a pair $(h, k)$ in $S_3$ with $h^2 = k^2 = e$ and $hk = kh$. If $h = e$ there are $4$ choices of $k$. If $h$ is one of the $3$ transpositions then $k$ is $e$ or $h$, since two different transpositions of $S_3$ do not commute. So there are $4 + 3 \times 2 = 10$ homomorphisms.

<!-- unit: kind=example id=tech.define-on-generators-and-check-relations.eg-dihedral-onto-a-smaller-dihedral check=none -->
**A dihedral group maps onto a smaller one.** *Serves* [[grp.zoo.dn]].

Let $3 \le m \le n$, and write $r, s$ for the standard generators of $D_n$ and $\rho, \sigma$ for those of $D_m$. *There is a homomorphism $D_n \to D_m$ with $r \mapsto \rho$ and $s \mapsto \sigma$ if and only if $m$ divides $n$; it is then onto, with kernel $\langle r^m \rangle$ of order $n/m$.*

Put $\rho, \sigma$ into the relators $r^n$, $s^2$, $s r s r$ of $D_n$. The second and third become $\sigma^2$ and $\sigma\rho\sigma\rho$, which are $e$ because they are relators of $D_m$. The first becomes $\rho^n$, which is $e$ exactly when the order $m$ of $\rho$ divides $n$ ([[grp.foundations.order-of-element]]). So the homomorphism exists exactly when $m$ divides $n$. When it exists it is onto, because $\rho$ and $\sigma$ generate $D_m$, and its kernel has $2n/2m = n/m$ elements. The element $r^m$ lies in the kernel and has order $n/m$, so the kernel is $\langle r^m \rangle$.

Problem 1 is the case $n = 6$, $m = 3$. For $n = 6$ and $m = 4$ there is no homomorphism $D_6 \to D_4$ sending $r$ to $\rho$, because $\rho^6 = \rho^2 \ne e$.

<!-- unit: kind=example id=tech.define-on-generators-and-check-relations.eg-the-action-behind-a-semidirect-product check=none -->
**The action behind a semidirect product.** *Serves* [[grp.products.semidirect-product]] and [[grp.free.metacyclic-by-generators]].

To form $N \rtimes H$ one needs a homomorphism $H \to \operatorname{Aut}(N)$, and the definition of the semidirect product does not say where to find one. When $H$ is cyclic the move finds them all. Let $m \ge 2$ and $n \ge 1$, let $t$ be an integer coprime to $m$, and write $C_n = \langle b \mid b^n \rangle$. *There is a homomorphism $C_n \to \operatorname{Aut}(\mathbb{Z}/m)$ with $b \mapsto \mu_t$ if and only if $t^n \equiv 1 \pmod m$.*

The one relator $b^n$ becomes $\mu_t^n$, which is the map $x \mapsto t^n x$. It is the identity exactly when it fixes $1$, that is, when $t^n \equiv 1 \pmod m$.

This is where the condition $t^n \equiv 1 \pmod m$ in [[grp.free.metacyclic-by-generators]] comes from: it is the relation check for the acting group. Three cases in which it holds: $(m, n, t) = (7, 3, 2)$, since $2^3 = 8 \equiv 1 \pmod 7$, giving the group of order $21$ of Problem 2; $(5, 4, 2)$, since $2^4 = 16 \equiv 1 \pmod 5$, giving a non-abelian group of order $20$; and $(m, 2, -1)$ for any $m \ge 3$, since $(-1)^2 = 1$, giving $\mathbb{Z}/m \rtimes C_2$ with $C_2$ acting by inversion, which is $D_m$ ([[grp.products.dihedral-as-semidirect]]). One in which it fails: $(7, 3, 3)$, since $3^3 = 27 \equiv 6 \pmod 7$.

<!-- unit: kind=example id=tech.define-on-generators-and-check-relations.eg-automorphisms-of-q8 check=script -->
**The automorphisms of $Q_8$, counted.** *Serves* [[grp.zoo.q8]].

*$Q_8$ has exactly $24$ automorphisms.* The count has two halves, and they use different techniques.

*At most $24$.* An automorphism $\varphi$ is determined by $\varphi(i)$ and $\varphi(j)$, because $i$ and $j$ generate $Q_8$. The element $\varphi(i)$ has order $4$, so it is one of the six elements $\pm i, \pm j, \pm k$. The element $\varphi(j)$ also has order $4$, and it does not lie in $\langle \varphi(i) \rangle$, since otherwise the image of $\varphi$ would lie in that subgroup of order $4$. That leaves four of the six. So there are at most $6 \times 4 = 24$ automorphisms. This half is [[tech.pin-down-a-map-by-generator-images]]; it uses no presentation.

*At least $24$.* Let $u, v$ be elements of order $4$ with $v \ne \pm u$; there are $24$ such pairs. Check the relators of $Q_8 = \langle a, b \mid a^4,\ a^2 = b^2,\ b a b^{-1} = a^{-1} \rangle$ at $a \mapsto u$, $b \mapsto v$.

- $u^4 = e$, because $u$ has order $4$.
- $u^2 = -1 = v^2$, because each of $\pm i, \pm j, \pm k$ has square $-1$.
- $u$ and $v$ are, up to sign, two different ones of $i, j, k$, and any two different ones of $i, j, k$ satisfy $vu = -uv$ (for instance $ji = -k = -ij$). So $v u v^{-1} = -u = u^{-1}$.

So there is a homomorphism $\varphi \colon Q_8 \to Q_8$ with $\varphi(i) = u$ and $\varphi(j) = v$. Its image contains $\langle u \rangle$ and the element $v$ outside it, so the image has more than $4$ elements and is $Q_8$; a map from a finite set onto itself is a bijection. Each of the $24$ pairs gives an automorphism, and different pairs give different automorphisms.

The second half is the move of this lesson, and it could not be skipped: conjugation supplies only $4$ automorphisms of $Q_8$, because conjugation by $g$ and by $-g$ are the same map.

<!-- unit: kind=example id=tech.define-on-generators-and-check-relations.eg-two-presentations-of-dn check=none -->
**Two presentations of one group.** *Serves* [[grp.free.dihedral-presentation]].

Let $n \ge 1$, let $G = \langle r, s \mid r^n,\ s^2,\ s r s r \rangle$ and let $H = \langle u, v \mid u^2,\ v^2,\ (uv)^n \rangle$. *Then $G$ and $H$ are isomorphic.* The proof makes the move twice, once in each direction, and never counts elements.

*From $G$ to $H$.* Send $r \mapsto uv$ and $s \mapsto v$. The relators of $G$ become $(uv)^n = e$; $v^2 = e$; and

$$v \cdot uv \cdot v \cdot uv = v u (v v) u v = v (u u) v = v v = e.$$

So there is a homomorphism $\varphi \colon G \to H$ with $\varphi(r) = uv$, $\varphi(s) = v$.

*From $H$ to $G$.* Send $u \mapsto rs$ and $v \mapsto s$. In $G$, the relator $s r s r = e$ gives $r s r = s^{-1} = s$, so $(rs)^2 = (r s r) s = s^2 = e$. Also $s^2 = e$, and $(rs \cdot s)^n = r^n = e$. So there is a homomorphism $\psi \colon H \to G$ with $\psi(u) = rs$, $\psi(v) = s$.

*The composites.* $\psi\varphi(r) = \psi(u)\psi(v) = rs \cdot s = r$ and $\psi\varphi(s) = s$. So $\psi\varphi$ and the identity of $G$ are two homomorphisms $G \to G$ with the same values on the generators, and by the uniqueness half of the move they are equal. In the same way $\varphi\psi(u) = \varphi(r)\varphi(s) = uv \cdot v = u$ and $\varphi\psi(v) = v$, so $\varphi\psi$ is the identity of $H$. Hence $\varphi$ is an isomorphism with inverse $\psi$.

The disguise here is that the statement is about isomorphism, and the tempting route is to count $2n$ elements on each side. The two checks above do not need the order of either group, and the same argument, with the relators $r^n$ and $(uv)^n$ left out on both sides, shows that $\langle r, s \mid s^2,\ s r s r \rangle$ and $\langle u, v \mid u^2,\ v^2 \rangle$ are isomorphic, where counting is not available ([[grp.free.infinite-dihedral-presentation]]).

<!-- unit: kind=example id=tech.define-on-generators-and-check-relations.eg-sign-from-a-presentation check=none -->
**The sign of a permutation, from a presentation.** *Serves* [[grp.permutations.sign]].

*For $n \ge 2$ there is a homomorphism $\varepsilon \colon S_n \to \lbrace 1, -1 \rbrace$ with $\varepsilon(\tau) = -1$ for every transposition $\tau$.* Consequently a permutation cannot be both a product of an even number and a product of an odd number of transpositions: if it is a product of $k$ transpositions then $\varepsilon$ of it is $(-1)^k$.

Use the presentation of $S_n$ on the adjacent transpositions $s_1, \dots, s_{n-1}$, and send every $s_i$ to $-1$. Each relator is a word with an even number of letters: $s_i^2$ has $2$, $(s_i s_{i+1})^3$ has $6$ and $(s_i s_j)^2$ has $4$. So each relator becomes $(-1)^{\text{even}} = 1$, and there is a homomorphism $\varepsilon$ with $\varepsilon(s_i) = -1$ for all $i$. An arbitrary transposition $\tau$ is conjugate in $S_n$ to $s_1 = (1\,2)$, say $\tau = g s_1 g^{-1}$ ([[grp.permutations.conjugacy-is-cycle-type]]), and the target is abelian, so $\varepsilon(\tau) = \varepsilon(g)\varepsilon(s_1)\varepsilon(g)^{-1} = \varepsilon(s_1) = -1$.

The statement being proved does not mention generators or relations; the usual wording is that "the sign is well defined". The difficulty has not vanished: it sits in the proof that the listed relations present $S_n$ ([[grp.free.symmetric-group-presentation]]), which bounds the order of the presented group by $n!$ and does not use the sign. This proof costs more than the direct ones, and it shows what kind of statement "well defined" is here: the existence of a homomorphism with prescribed values on generators.

## Where it fails

<!-- unit: kind=false-statement id=tech.define-on-generators-and-check-relations.false-some-relations-are-enough check=script -->
**False: "the images satisfy the relations I know, so the map extends."**

*The claim.* Let $G$ be generated by $a$ and $b$, and let $x, y$ be elements of a group $H$ such that every relation between $a$ and $b$ on a given list also holds between $x$ and $y$; for instance, the order of $x$ divides the order of $a$ and the order of $y$ divides the order of $b$. Then there is a homomorphism $G \to H$ with $a \mapsto x$ and $b \mapsto y$.

*Why it is tempting.* It is the move, with "a list of relations that hold" in place of "a presentation". The orders of the generators are the relations that come to mind first, and for a cyclic group they are a presentation.

*A witness.* $G = S_3$ with $a = (1\,2)$ and $b = (1\,2\,3)$; $H = \mathbb{Z}/3$ under addition, $x = 0$, $y = 1$. The relations $a^2 = e$ and $b^3 = e$ hold at the images: $2 \cdot 0 = 0$ and $3 \cdot 1 = 0$. But there is no homomorphism $S_3 \to \mathbb{Z}/3$ with $a \mapsto 0$, $b \mapsto 1$. In $S_3$ the element $ab = (2\,3)$ has $(ab)^2 = e$, while its image would be $0 + 1 = 1$, and $2 \cdot 1 = 2 \ne 0$. In fact the only homomorphism $S_3 \to \mathbb{Z}/3$ is the trivial one.

A witness with a smaller source: $G = C_2 \times C_2$ with $a = (1, 0)$, $b = (0, 1)$, and $x = (1\,2)$, $y = (1\,3)$ in $S_3$. Both images have order $2$, but $ab = ba$ in $G$ while $(1\,2)(1\,3) \ne (1\,3)(1\,2)$.

*The step that breaks.* [[grp.free.von-dyck]] produces a homomorphism out of the group *presented by the relators that were checked*. The relators $a^2, b^3$ present a group of which $S_3$ is a quotient, and it is a proper quotient: that group also maps onto $A_4$, by $a \mapsto (1\,2)(3\,4)$, $b \mapsto (1\,2\,3)$, where the product of the two images has order $3$ and not $2$. A homomorphism out of the larger group passes to $S_3$ only if it also respects the missing relator $(ab)^2$. The move needs every relation of $G$ to be a consequence of the ones checked.

<!-- unit: kind=false-statement id=tech.define-on-generators-and-check-relations.false-relations-hold-so-the-map-is-injective check=script -->
**False: "the images satisfy the relations and have the right orders, so the map is injective."**

*The claim.* Let $G = \langle X \mid R \rangle$, and let the elements $h_x$ of $H$ satisfy $R$, each $h_x$ having the same order as $x$. Then the homomorphism $G \to H$ with $x \mapsto h_x$ is injective, so the subgroup generated by the $h_x$ is a copy of $G$.

*Why it is tempting.* The relations look like a description of $G$, so elements that satisfy them and have the right orders look like a copy of $G$. And in the best-known uses of the move (Problem 3; the classification of the groups of order $8$ or $2p$) the map does turn out to be an isomorphism.

*A witness.* $G = C_2 \times C_2 = \langle a, b \mid a^2,\ b^2,\ a b a^{-1} b^{-1} \rangle$ and $H = C_2 = \lbrace e, c \rbrace$, with $a \mapsto c$ and $b \mapsto c$. All three relators have value $e$, and $a$, $b$ and $c$ all have order $2$. The homomorphism sends $ab$ to $c^2 = e$, so its kernel is $\lbrace e, ab \rbrace$. This is the smallest witness there can be: a non-injective homomorphism has a source of order at least $2$, a source of order $2$ or $3$ has one generator whose order is the whole group, and so the source needs order at least $4$.

*The step that breaks.* The move gives a homomorphism, and the images may satisfy relations beyond those in $R$: here $h_a = h_b$. Every such extra relation is an element of the kernel. Injectivity has to be argued separately, as listed under "What it does not give" above; in Problem 3 it came from the count $|Q_8| = |G|$, and without the hypothesis that $G$ has order $8$ the conclusion there fails (take $G$ trivial).

<!-- unit: kind=false-statement id=tech.define-on-generators-and-check-relations.false-relations-up-to-the-centre check=script -->
**False: "each relator comes out as a central element, a mere sign, so the map extends."**

*The claim.* Let $G = \langle X \mid R \rangle$ and let the elements $h_x$ of $H$ be such that every relator has, at the $h_x$, a value in the centre of $H$ (for matrices: a scalar matrix such as $-I$). Then there is a homomorphism $G \to H$ with $x \mapsto h_x$.

*Why it is tempting.* When rotations are written as quaternions, or elements of a projective group as matrices, each element is known only up to a sign or a scalar, and it is natural to treat a relation that holds "up to sign" as holding.

*A witness.* The smallest: $G = C_2 = \langle a \mid a^2 \rangle$ and $H = C_4 = \langle g \rangle$ with $a \mapsto g$. The relator has value $g^2$, which is central because $H$ is abelian, but $g^2 \ne e$; there is no homomorphism $C_2 \to C_4$ sending $a$ to $g$.

The witness that occurs in practice: $G = C_2 \times C_2 = \langle a, b \mid a^2,\ b^2,\ (ab)^2 \rangle$ and $H = Q_8$, with $a \mapsto i$ and $b \mapsto j$. The three relators have values $i^2 = -1$, $j^2 = -1$ and $(ij)^2 = k^2 = -1$: each is the central element $-1$, and none is $1$. There is no such homomorphism. In fact every homomorphism $C_2 \times C_2 \to Q_8$ has its image inside $\lbrace 1, -1 \rbrace$, because $1$ and $-1$ are the only elements of $Q_8$ whose square is $1$; there are $4$ of them.

*The step that breaks.* The move needs each relator to have value exactly $e$. If the values lie in a central subgroup $Z$ of $H$, what has been checked is that the relators have value $e$ in $H/Z$, and the move gives a homomorphism $G \to H/Z$. In the second witness that homomorphism is an isomorphism from $C_2 \times C_2$ onto $Q_8/\lbrace 1, -1 \rbrace$. A homomorphism to a quotient need not come from a homomorphism to the group.

## Near techniques

**[[tech.extend-from-a-free-basis]].** Take one assignment, $a \mapsto (1\,2)$ and $b \mapsto (1\,2\,3)$ in $S_3$, and three sources. Out of the free group on $a, b$ it extends to a homomorphism, and there is nothing to check. Out of $\langle a, b \mid a^2,\ b^3,\ (ab)^2 \rangle$ it extends after three checks (it is the identity of $S_3$). Out of $C_2 \times C_3 = \langle a, b \mid a^2,\ b^3,\ a b a^{-1} b^{-1} \rangle$ it does not extend, because the two images do not commute. The free basis is the case of no relators; the present move is the same extension followed by one check for each relator. When the target is arbitrary and nothing is known about the images, as in "every group generated by two elements is a quotient of the free group of rank $2$", only the free source will do.

**[[tech.pin-down-a-map-by-generator-images]].** Both are at work in counting the homomorphisms $Q_8 \to C_4$. Pinning down says: a homomorphism is determined by the images of $i$ and $j$, each of which has order dividing $4$, so there are at most $4 \times 4 = 16$. It needs only a generating set. The present move decides which of the $16$ candidates are homomorphisms, and for that it needs the presentation: in an abelian target the relator $b a b^{-1} = a^{-1}$ becomes $x = x^{-1}$, and $a^2 = b^2$ then gives $y^2 = x^2 = e$, so both images lie in the subgroup of order $2$ and there are exactly $4$ homomorphisms. Pinning down proves "at most" and "none"; it cannot prove "there is one". Checking relations proves "there is one"; alone, it does not say that the list of candidates is complete.

**[[tech.factor-through-the-quotient]].** Both solve: for which $h$ in a group $H$ is there a homomorphism $\mathbb{Z}/n \to H$ sending the class of $1$ to $h$? Through the quotient: define $k \mapsto h^k$ on $\mathbb{Z}$ and ask whether $n\mathbb{Z}$ lies in the kernel, which holds exactly when $h^n = e$. Through the presentation $\langle a \mid a^n \rangle$: check the one relator, $h^n = e$. It is the same computation, because a presentation is a quotient of a free group. They part company when the source is a quotient of a group that is not free and has no presentation to hand: to map $\mathbb{R}/\mathbb{Z}$ somewhere, define the map on $\mathbb{R}$ and check that $\mathbb{Z}$ goes to the identity; there are no generators and relators to speak of.

**[[tech.detect-in-a-concrete-model]].** Problem: show that $st$ has infinite order in $\langle s, t \mid s^2,\ t^2 \rangle$. Send $s$ to the map $x \mapsto -x$ and $t$ to the map $x \mapsto 1 - x$ of $\mathbb{Z}$. Each is its own inverse, so both relators hold and a homomorphism to the group of permutations of $\mathbb{Z}$ exists: that step is the present move. The detection is the next step: $st$ goes to $x \mapsto -(1 - x) = x - 1$, a translation, whose powers are all different from the identity, so $st$ has infinite order. The present move alone proves nothing about the presented group; the idea is the choice of a model in which the image can be computed. Conversely, in Problem 1 no detection was wanted: the homomorphism was itself the answer.

**[[tech.build-a-semidirect-product]].** In Problem 2 both are used: building a semidirect product $\mathbb{Z}/7 \rtimes C_3$ needs a non-trivial homomorphism $C_3 \to \operatorname{Aut}(\mathbb{Z}/7)$, and the present move produces it. They separate in both directions. The holomorph $N \rtimes \operatorname{Aut}(N)$ is built with the identity map of $\operatorname{Aut}(N)$ as the action, and no relation is checked ([[grp.products.holomorph]]). And $Q_8$ cannot be built as a semidirect product of two smaller groups, because any two non-trivial subgroups of $Q_8$ both contain $-1$ and so do not meet trivially; yet homomorphisms out of $Q_8$ are defined by the present move all the same, as in Problem 3.

## Choose the technique

Fifteen exercises. Some are solved by the move of this lesson and some are not; deciding which is part of each exercise.

<!-- unit: kind=exercise id=x.tech.define-on-generators-and-check-relations.01 form=compute marking=rule level=1 check=script -->
**Exercise 1.** How many homomorphisms are there from $D_5$ to the group $\lbrace 1, -1 \rbrace$ under multiplication? How many from $D_6$?

<details>
<summary>Solution</summary>

*How the choice could be made.* The source is a dihedral group, whose presentation is known, and the target has two elements. A homomorphism is determined by the images of $r$ and $s$, so there are at most four candidates; the presentation says which of the four are homomorphisms.

**Answer.** $2$ from $D_5$ and $4$ from $D_6$.

Let $r \mapsto x$ and $s \mapsto y$ with $x, y \in \lbrace 1, -1 \rbrace$; since $r$ and $s$ generate $D_n$, a homomorphism is determined by the pair $(x, y)$, and there are four pairs. By [[grp.free.von-dyck]] the pair gives a homomorphism exactly when the relators $r^n$, $s^2$, $s r s r$ of $D_n$ have value $1$ at $(x, y)$. The second is $y^2 = 1$ and the third is $y x y x = (xy)^2 = 1$; both hold for every pair. The first is $x^n = 1$.

For $n = 5$: $x^5 = x$, so $x = 1$, and $y$ is free. Two homomorphisms.

For $n = 6$: $x^6 = 1$ for both values of $x$. All four pairs give homomorphisms.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]] for the list of four candidates, and [[tech.define-on-generators-and-check-relations]] to decide which of them are homomorphisms.

**Where else.** [[grp.free.homs-out-of-a-presentation]] states the general principle; [[grp.zoo.dn]] needs these homomorphisms, because their kernels are the subgroups of index $2$.

</details>

<!-- unit: kind=exercise id=x.tech.define-on-generators-and-check-relations.02 form=prove marking=judged level=1 check=none -->
**Exercise 2.** Let $F$ be the free group on two letters $a$ and $b$. Show that for every $n \ge 2$ the group $F$ has a normal subgroup of index $n!$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A normal subgroup of index $n!$ is the kernel of a homomorphism onto a group of order $n!$, so a homomorphism out of $F$ is wanted. The source is free: there are no relators, so any choice of images works and nothing needs checking. The only thing to arrange is that the images generate a group of order $n!$.

The symmetric group $S_n$ is generated by the transposition $\tau = (1\,2)$ and the $n$-cycle $\gamma = (1\,2\,\dots\,n)$ ([[grp.permutations.generators-of-sn]]). By the universal property of the free group ([[grp.free.free-group]]) there is a homomorphism $\varphi \colon F \to S_n$ with $\varphi(a) = \tau$ and $\varphi(b) = \gamma$. Its image is a subgroup containing $\tau$ and $\gamma$, so it is $S_n$. Let $K$ be the kernel of $\varphi$. It is a normal subgroup, and $F/K$ is isomorphic to $S_n$ by [[grp.homs.first-isomorphism]], so $[F : K] = n!$.

**Techniques.** [[tech.extend-from-a-free-basis]].

**Where else.** [[grp.free.every-group-a-quotient]] is the same argument with an arbitrary group in place of $S_n$; [[grp.free.schreier-index-formula]] finds the rank of the subgroup $K$.

</details>

<!-- unit: kind=exercise id=x.tech.define-on-generators-and-check-relations.03 form=compute marking=rule level=2 check=script -->
**Exercise 3.** Write $C_4 = \langle b \rangle$. For which $t$ in $\lbrace 1, 2, \dots, 12 \rbrace$ is there a homomorphism $C_4 \to \operatorname{Aut}(\mathbb{Z}/13)$ that sends $b$ to $\mu_t$, the map $x \mapsto tx$? For how many of these $t$ is the resulting semidirect product $\mathbb{Z}/13 \rtimes C_4$ non-abelian?

<details>
<summary>Solution</summary>

*How the choice could be made.* A homomorphism out of a cyclic group is asked for, with the image of the generator prescribed. The presentation $\langle b \mid b^4 \rangle$ has one relator, so there is one condition on $t$.

**Answer.** $t \in \lbrace 1, 5, 8, 12 \rbrace$; the semidirect product is non-abelian for three of them, $t = 5, 8, 12$.

By [[grp.free.von-dyck]] the homomorphism exists exactly when $\mu_t^4$ is the identity. Now $\mu_t^4$ is $x \mapsto t^4 x$, which is the identity exactly when it fixes $1$, that is, when $t^4 \equiv 1 \pmod{13}$. Compute fourth powers modulo $13$, using $(-t)^4 = t^4$ to halve the work:

$$1^4 = 1, \quad 2^4 = 16 \equiv 3, \quad 3^4 = 81 \equiv 3, \quad 4^4 = 256 \equiv 9, \quad 5^4 = 625 \equiv 1, \quad 6^4 = 1296 \equiv 9 \pmod{13}.$$

So $t^4 \equiv 1$ for $t = 1, 5$ and for $13 - 1 = 12$, $13 - 5 = 8$, and for no other $t$.

The semidirect product is abelian exactly when the action is trivial ([[grp.products.semidirect-abelian-iff]]; both $\mathbb{Z}/13$ and $C_4$ are abelian), that is, when $\mu_t$ is the identity, that is, when $t = 1$. So three of the four are non-abelian.

**Techniques.** [[tech.define-on-generators-and-check-relations]].

**Where else.** [[grp.free.metacyclic-by-generators]] is the general statement; [[grp.sylow.order-pq]] uses the same check with a prime in place of $4$; [[grp.products.semidirect-isomorphism-criterion]] decides which of the three non-abelian groups found here are isomorphic to one another.

</details>

<!-- unit: kind=exercise id=x.tech.define-on-generators-and-check-relations.04 form=true-false marking=rule level=2 check=script -->
**Exercise 4.** True or false? There is a homomorphism from $S_4$ onto the cyclic group $C_4$.

<details>
<summary>Solution</summary>

*How the choice could be made.* It is tempting to look for images of generators, say by sending a $4$-cycle to a generator of $C_4$. But the answer may be "no", and a relation check can confirm one proposed map; it does not survey all of them. What stands out is that the target is abelian, and that $S_4$ is generated by elements that are all conjugate to one another. That is enough, and no presentation is needed.

**Answer.** False.

Let $\varphi \colon S_4 \to C_4$ be a homomorphism. Any two transpositions are conjugate in $S_4$ ([[grp.permutations.conjugacy-is-cycle-type]]), and for $\tau$ a transposition and $g \in S_4$ we have $\varphi(g \tau g^{-1}) = \varphi(g)\varphi(\tau)\varphi(g)^{-1} = \varphi(\tau)$, because $C_4$ is abelian. So all transpositions have the same image $c$, and $c^2 = \varphi(\tau^2) = e$. The transpositions generate $S_4$ ([[grp.permutations.generators-of-sn]]), so every element of the image is a power of $c$, and the image is $\lbrace e, c \rbrace$. It has at most two elements, so $\varphi$ is not onto.

There are exactly two homomorphisms $S_4 \to C_4$: the trivial one, and the one sending the odd permutations to the element of order $2$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]]: the homomorphism is determined by the images of a generating set, and the order of each image divides $2$.

**Where else.** [[grp.solvable.derived-subgroup]] turns this into a general statement about homomorphisms to abelian groups; [[grp.permutations.alternating-group]] uses the same argument to show that $A_n$ is the only subgroup of index $2$ in $S_n$.

</details>

<!-- unit: kind=exercise id=x.tech.define-on-generators-and-check-relations.05 form=find-flaw marking=rule level=2 check=script -->
**Exercise 5.** The following argument claims to show that there is a homomorphism from $A_4$ onto $\lbrace 1, -1 \rbrace$. Exactly one step is wrong. Which one, and why?

1. $A_4$ is generated by $a = (1\,2)(3\,4)$ and $b = (1\,2\,3)$.
2. These generators satisfy $a^2 = e$ and $b^3 = e$.
3. Put $x = -1$ and $y = 1$ in $\lbrace 1, -1 \rbrace$. Then $x^2 = 1$ and $y^3 = 1$.
4. Since $x$ and $y$ satisfy the relations satisfied by $a$ and $b$, there is a homomorphism $\varphi \colon A_4 \to \lbrace 1, -1 \rbrace$ with $\varphi(a) = x$ and $\varphi(b) = y$.
5. The image of $\varphi$ contains $-1$, so $\varphi$ is onto.

<details>
<summary>Solution</summary>

*How the choice could be made.* The argument defines a map on generators and checks relations, so the question to put to it is the one the move always raises: is the list of relations that were checked a presentation of the source?

**Answer.** Step 4.

Steps 1, 2 and 3 are true, and step 5 would follow from step 4. Step 4 is wrong because $a^2 = e$ and $b^3 = e$ are not all the relations of $A_4$. The product $ab = (1\,2)(3\,4)(1\,2\,3)$ sends $1 \mapsto 2 \mapsto 1$, $2 \mapsto 3 \mapsto 4$, $4 \mapsto 4 \mapsto 3$ and $3 \mapsto 1 \mapsto 2$, so $ab = (2\,4\,3)$, and $(ab)^3 = e$ holds in $A_4$. At the chosen images, $(xy)^3 = (-1)^3 = -1 \ne 1$. A homomorphism would send $(ab)^3 = e$ to $(xy)^3$, so there is no homomorphism with $\varphi(a) = -1$ and $\varphi(b) = 1$.

The claim cannot be rescued by other images. With the presentation $A_4 = \langle a, b \mid a^2,\ b^3,\ (ab)^3 \rangle$, a pair $(x, y)$ in $\lbrace 1, -1 \rbrace$ gives a homomorphism exactly when $x^2 = 1$, $y^3 = 1$ and $(xy)^3 = 1$. The second forces $y = 1$, and then the third reads $x^3 = x = 1$. So the only homomorphism $A_4 \to \lbrace 1, -1 \rbrace$ is the trivial one.

**Techniques.** [[tech.define-on-generators-and-check-relations]]: the repair checks all three relators of a presentation, where the flawed step checked two relations that merely hold.

**Where else.** [[tech.define-on-generators-and-check-relations.false-some-relations-are-enough]] is the same error in $S_3$; [[grp.permutations.a4-no-subgroup-of-order-6]] is what the corrected computation proves, since a subgroup of order $6$ would have index $2$ and so be the kernel of a homomorphism onto $\lbrace 1, -1 \rbrace$.

</details>

<!-- unit: kind=exercise id=x.tech.define-on-generators-and-check-relations.06 form=prove marking=judged level=2 check=none -->
**Exercise 6.** Let $S^1$ be the group of complex numbers of absolute value $1$ under multiplication. Show that the quotient $\mathbb{R}/\mathbb{Z}$ of the additive group of real numbers by the subgroup of integers is isomorphic to $S^1$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A map out of a quotient group is wanted. The quotient is by a subgroup that is named outright, $\mathbb{Z}$ inside $\mathbb{R}$, and there is no short list of generators and relators for $\mathbb{R}$ to work from. So the map is defined on $\mathbb{R}$, where a formula is available, and the subgroup $\mathbb{Z}$ is compared with its kernel.

Define $f \colon \mathbb{R} \to S^1$ by $f(x) = \cos 2\pi x + i \sin 2\pi x$. The addition formulas for cosine and sine give $f(x + y) = f(x) f(y)$, so $f$ is a homomorphism from $(\mathbb{R}, +)$ to $S^1$. It is onto: a complex number of absolute value $1$ is $\cos\theta + i\sin\theta$ for some real $\theta$, and it equals $f(\theta/2\pi)$. Its kernel is the set of $x$ with $\cos 2\pi x = 1$ and $\sin 2\pi x = 0$, which is the set of $x$ for which $2\pi x$ is a whole multiple of $2\pi$, that is, $\mathbb{Z}$. By [[grp.homs.first-isomorphism]], $x + \mathbb{Z} \mapsto f(x)$ is an isomorphism $\mathbb{R}/\mathbb{Z} \to S^1$.

**Techniques.** [[tech.identify-a-quotient-by-a-surjection]], which rests on [[tech.factor-through-the-quotient]]: the map on cosets exists because $\mathbb{Z}$ lies in the kernel of $f$.

**Where else.** [[grp.zoo.circle]]; [[grp.linear.projective-groups]], where the determinant plays the part of $f$; [[grp.homs.first-isomorphism]].

</details>

<!-- unit: kind=exercise id=x.tech.define-on-generators-and-check-relations.07 form=fill-step marking=rule level=2 check=none -->
**Exercise 7.** The following is a proof, with one step missing, that every non-abelian group $G$ of order $6$ is isomorphic to $S_3$. Supply the missing step.

1. By [[grp.actions.cauchy]], $G$ has an element $a$ of order $3$ and an element $b$ of order $2$. The subgroup $\langle a, b \rangle$ has order divisible by $2$ and by $3$, so it is $G$.
2. The subgroup $\langle a \rangle$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]). Hence $b a b^{-1}$ is an element of order $3$ in $\langle a \rangle$: it is $a$ or $a^{-1}$.
3. If $b a b^{-1} = a$ then the generators $a$ and $b$ commute and $G$ is abelian, contrary to hypothesis. So $b a b^{-1} = a^{-1}$.
4. (Missing.)
5. The image of $\varphi$ contains $a$ and $b$, which generate $G$, so $\varphi$ is onto.
6. $S_3$ and $G$ both have $6$ elements, so the surjection $\varphi$ is a bijection, and $\varphi$ is an isomorphism.

<details>
<summary>Solution</summary>

*How the choice could be made.* Steps 5 and 6 speak of a homomorphism $\varphi$ into $G$ whose image contains $a$ and $b$, and step 6 shows that its source is $S_3$. So step 4 must produce a homomorphism $S_3 \to G$ hitting $a$ and $b$. Steps 1 to 3 have collected three relations among $a$ and $b$, and $S_3$ has a presentation with three relators of the same shape.

**The missing step.** $S_3$ has the presentation $\langle r, s \mid r^3,\ s^2,\ s r s r \rangle$, with $r = (1\,2\,3)$ and $s = (1\,2)$. In $G$, put $a$ for $r$ and $b$ for $s$: $a^3 = e$ and $b^2 = e$ by step 1, and

$$b a b a = (b a b^{-1})\, b^2\, a = a^{-1} \cdot e \cdot a = e$$

by step 3. All three relators have value $e$, so by [[grp.free.von-dyck]] there is a homomorphism $\varphi \colon S_3 \to G$ with $\varphi(r) = a$ and $\varphi(s) = b$.

**Techniques.** [[tech.define-on-generators-and-check-relations]].

**Where else.** [[grp.classification.order-2p]] is this proof with a prime $p$ in place of $3$; [[grp.classification.order-8]] uses it for $D_4$ and $Q_8$; [[grp.free.presentation-recognition]] packages steps 4 to 6 as one statement.

</details>

<!-- unit: kind=exercise id=x.tech.define-on-generators-and-check-relations.08 form=compute marking=rule level=2 check=script -->
**Exercise 8.** Find the order of the automorphism group of $S_3$.

<details>
<summary>Solution</summary>

*How the choice could be made.* An upper bound comes from the images of two generators. For the lower bound one could take each candidate in turn and check the relators of a presentation of $S_3$. That would work, but here existence is free: conjugation by each element of the group is an automorphism, and there are already as many of those as the upper bound allows.

**Answer.** $6$.

*At most $6$.* $S_3$ is generated by $a = (1\,2)$ and $b = (1\,2\,3)$, so an automorphism $\varphi$ is determined by $\varphi(a)$ and $\varphi(b)$. An automorphism preserves orders, so $\varphi(a)$ is one of the $3$ elements of order $2$ and $\varphi(b)$ is one of the $2$ elements of order $3$. There are at most $3 \times 2 = 6$ automorphisms.

*At least $6$.* For $c \in S_3$ the map $g \mapsto c g c^{-1}$ is an automorphism, and two elements $c, d$ give the same map exactly when $d^{-1} c$ lies in the centre ([[grp.homs.inner-automorphisms]]). The centre of $S_3$ is trivial: a central element commutes with $(1\,2\,3)$, and the elements commuting with $(1\,2\,3)$ are its three powers (the conjugacy class of $(1\,2\,3)$ has $2$ elements, so its centraliser has $6/2 = 3$); of these only $e$ commutes with $(1\,2)$. So the six elements of $S_3$ give six different automorphisms.

Hence $\operatorname{Aut}(S_3)$ has order $6$, and every automorphism of $S_3$ is a conjugation.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]].

**Where else.** [[grp.homs.inner-automorphisms]]; [[grp.permutations.aut-of-sn]] carries the same two-sided count to $S_n$; contrast [[tech.define-on-generators-and-check-relations.eg-automorphisms-of-q8]], where conjugation gives only $4$ of the $24$ automorphisms and the relators must be checked.

</details>

<!-- unit: kind=exercise id=x.tech.define-on-generators-and-check-relations.09 form=example-hunt marking=rule level=2 check=script -->
**Exercise 9.** Let $SL_2(\mathbb{F}_3)$ be the group of $2 \times 2$ matrices of determinant $1$ over the field with three elements. Find matrices $A$ and $B$ in $SL_2(\mathbb{F}_3)$ for which there is an injective homomorphism $Q_8 \to SL_2(\mathbb{F}_3)$ with $i \mapsto A$ and $j \mapsto B$, or show that there are none.

<details>
<summary>Solution</summary>

*How the choice could be made.* A homomorphism out of $Q_8$ into a concrete group is wanted, and $Q_8$ has a presentation with three relators: choose two matrices and check three equations. The relators also say what to look for: $A^2 = B^2$ of order $2$ suggests $A^2 = B^2 = -I$, and then $B A B^{-1} = A^{-1} = -A$ says that $A$ and $B$ anticommute. Injectivity is a separate matter and will need a fact about $Q_8$.

**Answer.** One choice (there are others) is

$$A = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}, \qquad B = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}.$$

Both have determinant $1$ in $\mathbb{F}_3$: $\det A = 0 - (-1) = 1$ and $\det B = -1 - 1 = -2 = 1$.

*The relators of $Q_8 = \langle a, b \mid a^4,\ a^2 = b^2,\ b a b^{-1} = a^{-1} \rangle$ at $a \mapsto A$, $b \mapsto B$.*

$$A^2 = \begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix} = -I, \qquad B^2 = \begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix} = -I \quad (2 = -1 \text{ in } \mathbb{F}_3).$$

So $A^4 = (-I)^2 = I$ and $A^2 = B^2$. Since $A \cdot (-A) = -A^2 = I$, we have $A^{-1} = -A$, and

$$BA = \begin{pmatrix} 1 & -1 \\ -1 & -1 \end{pmatrix}, \qquad A^{-1} B = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix} = \begin{pmatrix} 1 & -1 \\ -1 & -1 \end{pmatrix}.$$

So $BA = A^{-1} B$, that is, $B A B^{-1} = A^{-1}$. All three relations hold, and by [[grp.free.von-dyck]] there is a homomorphism $\varphi \colon Q_8 \to SL_2(\mathbb{F}_3)$ with $\varphi(i) = A$ and $\varphi(j) = B$.

*Injectivity.* Every element of $Q_8$ other than $\pm 1$ has square $-1$. So every subgroup of $Q_8$ other than $\lbrace 1 \rbrace$ contains $-1$: it contains some $g \ne 1$, and either $g = -1$ or $g^2 = -1$. The kernel of $\varphi$ is a subgroup, and it does not contain $-1$, because $\varphi(-1) = \varphi(i)^2 = A^2 = -I \ne I$. So the kernel is $\lbrace 1 \rbrace$ and $\varphi$ is injective.

**Techniques.** [[tech.define-on-generators-and-check-relations]].

**Where else.** [[grp.zoo.sl2-f3]], where the image of this homomorphism is the subgroup of order $8$ of the group $SL_2(\mathbb{F}_3)$ of order $24$; [[grp.free.quaternion-presentation]], which uses complex matrices in the same way; [[grp.zoo.q8]].

</details>

<!-- unit: kind=exercise id=x.tech.define-on-generators-and-check-relations.10 form=prove marking=judged level=3 check=none -->
**Exercise 10.** Let $G = \langle x, y \mid x y x^{-1} = y^2 \rangle$. Show that $y$ has infinite order in $G$ and that $G$ is not abelian.

<details>
<summary>Solution</summary>

*How the choice could be made.* Both claims are lower bounds on a group known only through a presentation: certain elements are to be shown *different* ($y^n$ from $e$, $xy$ from $yx$). Relations can only ever show that two words are equal. To show two elements different, send $G$ to a group in which the images can be computed and are seen to differ. Constructing the homomorphism is routine once the target is chosen; the idea is the target. The relation says that conjugating $y$ by $x$ doubles it, and a translation of the line is doubled when it is conjugated by the map "multiply by $2$".

In the group of bijections of the set $\mathbb{Q}$, let $X$ be the map $q \mapsto 2q$ and $Y$ the map $q \mapsto q + 1$. Then $X^{-1}$ is $q \mapsto q/2$, and

$$X Y X^{-1}(q) = X\!\left(\tfrac{q}{2} + 1\right) = q + 2 = Y^2(q).$$

So the one relator of $G$ has value the identity at $x \mapsto X$, $y \mapsto Y$, and by [[grp.free.von-dyck]] there is a homomorphism $\varphi$ from $G$ to the group of bijections of $\mathbb{Q}$ with $\varphi(x) = X$ and $\varphi(y) = Y$.

*$y$ has infinite order.* For $n \ge 1$, $\varphi(y^n) = Y^n$ is the map $q \mapsto q + n$, which is not the identity. A homomorphism sends $e$ to the identity, so $y^n \ne e$.

*$G$ is not abelian.* $\varphi(xy) = XY$ is $q \mapsto 2(q + 1) = 2q + 2$, and $\varphi(yx) = YX$ is $q \mapsto 2q + 1$. These differ, so $xy \ne yx$.

**Techniques.** [[tech.detect-in-a-concrete-model]], with [[tech.define-on-generators-and-check-relations]] used to construct the map into the model.

**Where else.** [[grp.zoo.infinite-dihedral]] is shown to be infinite by a model of the same kind; [[grp.products.affine-group]] is the family the model comes from; [[grp.free.ping-pong]] detects freeness in a model.

</details>

<!-- unit: kind=exercise id=x.tech.define-on-generators-and-check-relations.11 form=order-lines marking=rule level=2 check=script,disputed -->
**Exercise 11.** $Q_8$ has the presentation $\langle a, b \mid a^4 = e,\ a^2 = b^2,\ b a b^{-1} = a^{-1} \rangle$, with $a = i$ and $b = j$. The lines below, put in the right order and with the lines that do not belong removed, prove:

*there is an automorphism $\varphi$ of $Q_8$ with $\varphi(a) = b$ and $\varphi(b) = ab$, and $\varphi$ has order $3$ in $\operatorname{Aut}(Q_8)$.*

The proof checks the relations in the order in which the presentation lists them. Give the order of the lines, and say which lines do not belong.

> **Disputed.** One sentence in the solution is false; the answer is not affected. See the Check record and `lessons/audit/cas/techniques-b-findings.md`.

- **A.** The image of $\varphi$ contains $b$ and $ab$, hence also $a = (ab) b^{-1}$, so $\varphi$ is onto. A map from a finite set onto itself is a bijection, so $\varphi$ is an automorphism.
- **B.** The elements $b$ and $ab$ have order $4$, as $a$ and $b$ do, and so there is a homomorphism $\varphi \colon Q_8 \to Q_8$ with $\varphi(a) = b$ and $\varphi(b) = ab$.
- **C.** Put $c = ab$. The relation $b a b^{-1} = a^{-1}$ gives $ba = a^{-1} b$, and so $aba = a a^{-1} b = b$.
- **D.** So $\varphi^3$ and the identity are homomorphisms that agree on the generators $a$ and $b$, and hence $\varphi^3$ is the identity. Since $\varphi(a) = b \ne a$ and $\varphi^2(a) = ab \ne a$, neither $\varphi$ nor $\varphi^2$ is the identity, and $\varphi$ has order $3$.
- **E.** For the third relation: $c b c^{-1} = ab \cdot b \cdot b^{-1} a^{-1} = a b a^{-1} = (aba) a^{-2} = b a^{-2} = b b^{-2} = b^{-1}$.
- **F.** The three defining relations hold with $b$ in place of $a$ and $c$ in place of $b$, so there is a homomorphism $\varphi \colon Q_8 \to Q_8$ with $\varphi(a) = b$ and $\varphi(b) = c = ab$.
- **G.** For the first and second relations: $b^4 = (b^2)^2 = (a^2)^2 = a^4 = e$, and $c^2 = (aba) b = b \cdot b = b^2$.
- **H.** The homomorphism $\varphi$ is injective, because $\varphi(a) \ne \varphi(b)$.
- **I.** To find the order of the automorphism $\varphi$, compute: $\varphi^2(a) = \varphi(b) = ab$ and $\varphi^3(a) = \varphi(a)\varphi(b) = b \cdot ab = a^{-1} b \cdot b = a^{-1} a^2 = a$; then $\varphi^2(b) = \varphi(a)\varphi(b) = a$ and $\varphi^3(b) = \varphi(a) = b$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The statement asks for a homomorphism out of $Q_8$ with given images of the generators, and a presentation is supplied. So the skeleton is fixed: evaluate each relator at the images, conclude that the homomorphism exists, and only then argue that it is bijective and find its order. A line that produces the homomorphism from anything other than the relators cannot be part of the proof.

**Answer.** C, G, E, F, A, I, D. Lines B and H do not belong.

*Why this order.* C names $c$ and proves $aba = b$, which G and E both use. G treats the first two relations and E the third, in the order of the presentation. F draws the conclusion from the three checks, by [[grp.free.von-dyck]]. A shows that $\varphi$ is an automorphism, which I takes as known; I computes $\varphi^3$ on the generators, using $ba = a^{-1} b$ from C and $b^2 = a^2$; and D concludes, by the uniqueness of a homomorphism with given values on generators.

*Why B does not belong.* That the images have the same orders as the generators does not give a homomorphism. For instance $b$ and $b^{-1}$ both have order $4$, but no homomorphism $Q_8 \to Q_8$ sends $a \mapsto b$ and $b \mapsto b^{-1}$: the relation $b a b^{-1} = a^{-1}$ would become $b^{-1} b\, b = b^{-1}$, that is, $b^2 = e$, which is false.

*Why H does not belong.* A homomorphism can send two generators to different elements and still have a kernel; the first false statement of this lesson's second kind, [[tech.define-on-generators-and-check-relations.false-relations-hold-so-the-map-is-injective]], has such a kernel whenever its two generators are sent to different places in a larger target as well. Injectivity comes from line A.

**Techniques.** [[tech.define-on-generators-and-check-relations]].

**Where else.** [[tech.define-on-generators-and-check-relations.eg-automorphisms-of-q8]] produces all $24$ automorphisms in the same way; [[grp.zoo.q8]]; [[grp.free.tietze-moves-preserve-the-group]] uses the uniqueness argument of line D.

</details>

<!-- unit: kind=exercise id=x.tech.define-on-generators-and-check-relations.12 form=true-false marking=rule level=3 check=script -->
**Exercise 12.** True or false? Give a proof for each.

(a) There is a homomorphism from $S_4$ onto $S_3$ that sends $(1\,2)$ to $(1\,2)$, $(2\,3)$ to $(2\,3)$ and $(3\,4)$ to $(1\,2)$.

(b) There is a homomorphism from $S_5$ onto $S_3$.

<details>
<summary>Solution</summary>

*How the choice could be made.* In (a) the images of three particular elements are prescribed, and those three elements are the generators in the standard presentation of $S_4$: the question is whether the prescription respects the relators. In (b) nothing is prescribed and the answer may be "no", in which case no amount of checking chosen images will prove it; a fact that limits every homomorphism out of $S_5$ is needed, and the list of normal subgroups of $S_5$ is such a fact.

**Answer.** (a) True. (b) False.

(a) $S_4$ is presented by $s_1 = (1\,2)$, $s_2 = (2\,3)$, $s_3 = (3\,4)$ with relators $s_1^2$, $s_2^2$, $s_3^2$, $(s_1 s_2)^3$, $(s_2 s_3)^3$, $(s_1 s_3)^2$ ([[grp.free.symmetric-group-presentation]]). Put $t_1 = (1\,2)$, $t_2 = (2\,3)$, $t_3 = (1\,2)$ in $S_3$.

- $t_1^2 = t_2^2 = t_3^2 = e$.
- $t_1 t_2 = (1\,2)(2\,3)$ sends $1 \mapsto 1 \mapsto 2$, $2 \mapsto 3 \mapsto 3$, $3 \mapsto 2 \mapsto 1$, so it is $(1\,2\,3)$, of order $3$.
- $t_2 t_3 = (2\,3)(1\,2)$ sends $1 \mapsto 2 \mapsto 3$, $3 \mapsto 3 \mapsto 2$, $2 \mapsto 1 \mapsto 1$, so it is $(1\,3\,2)$, of order $3$.
- $t_1 t_3 = (1\,2)(1\,2) = e$, so $(t_1 t_3)^2 = e$.

All six relators have value $e$, so by [[grp.free.von-dyck]] there is a homomorphism $\varphi \colon S_4 \to S_3$ with $\varphi(s_i) = t_i$. Its image contains $(1\,2)$ and $(2\,3)$, which generate $S_3$, so it is onto.

Its kernel has $24/6 = 4$ elements and is the subgroup $\lbrace e,\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3) \rbrace$: it contains $s_1 s_3 = (1\,2)(3\,4)$ because $\varphi(s_1 s_3) = t_1 t_3 = e$, it is normal, and the conjugates of $(1\,2)(3\,4)$ in $S_4$ are the three products of two disjoint transpositions.

The same homomorphism arises without a presentation, from the action of $S_4$ on the three ways of dividing $\lbrace 1, 2, 3, 4 \rbrace$ into two pairs.

(b) Suppose $\varphi \colon S_5 \to S_3$ is onto. Its kernel is a normal subgroup of $S_5$ of index $6$, so of order $20$. The normal subgroups of $S_5$ are $\lbrace e \rbrace$, $A_5$ and $S_5$ ([[grp.permutations.normal-subgroups-of-sn]]), of orders $1$, $60$ and $120$. None has order $20$, so there is no such $\varphi$.

**Techniques.** In (a), [[tech.define-on-generators-and-check-relations]]. In (b), [[tech.list-the-possible-kernels]].

**Where else.** [[grp.products.sn-as-semidirect]] and [[grp.zoo.s4]] use the homomorphism of (a); [[grp.homs.simple-group]] is the extreme case of the argument in (b).

</details>

<!-- unit: kind=exercise id=x.tech.define-on-generators-and-check-relations.13 form=true-false marking=rule level=3 check=script -->
**Exercise 13.** True or false? Give a proof for each.

(a) There is an injective homomorphism from $Q_8$ into $S_8$.

(b) There is an injective homomorphism from $Q_8$ into $S_7$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A homomorphism out of $Q_8$ into a symmetric group is in question, and it would be possible to hunt for two permutations that satisfy the relators of $Q_8$. For (a) no hunt is needed, since every group acts on itself. For (b) the answer turns out to be "no", and checking relators can only ever confirm a proposed pair. What is needed is a reason that applies to every action of $Q_8$ on seven points at once: the sizes of the orbits.

**Answer.** (a) True. (b) False.

(a) Let $Q_8$ act on its own eight elements by left multiplication. This gives a homomorphism $Q_8 \to S_8$, and it is injective because $g \cdot 1 = g$, so only $g = 1$ fixes every point ([[grp.permutations.cayley]]).

(b) Let $\varphi \colon Q_8 \to S_7$ be a homomorphism; through it $Q_8$ acts on $\lbrace 1, \dots, 7 \rbrace$. The size of each orbit divides $8$ ([[grp.actions.orbit-stabiliser]]) and is at most $7$, so it is $1$, $2$ or $4$, and the stabiliser of each point has order $8$, $4$ or $2$. In particular no stabiliser is trivial. Every subgroup of $Q_8$ other than $\lbrace 1 \rbrace$ contains $-1$: it contains some $g \ne 1$, and either $g = -1$ or $g^2 = -1$. So $-1$ lies in the stabiliser of every point, which says that $\varphi(-1)$ is the identity permutation. Hence $\varphi$ is not injective.

**Techniques.** None from the registry. The solution reads the homomorphism as an action, bounds each orbit by [[grp.actions.orbit-stabiliser]], and uses that all non-trivial subgroups of $Q_8$ share an element.

**Where else.** [[grp.permutations.cayley]]; [[grp.pgroups.unique-subgroup-of-order-p]], whose groups admit the same argument; [[grp.actions.coset-action]], which describes every transitive action and so every orbit used here.

</details>

<!-- unit: kind=exercise id=x.tech.define-on-generators-and-check-relations.14 form=prove marking=judged level=3 check=none -->
**Exercise 14.** Let $G$ be a finite group generated by two different elements $s$ and $t$ of order $2$, and let $n$ be the order of $st$. Show that $n \ge 2$ and that $G$ has exactly $2n$ elements. Show further that $G$ is isomorphic to $D_n$ if $n \ge 3$, and to $C_2 \times C_2$ if $n = 2$.

<details>
<summary>Solution</summary>

*How the choice could be made.* $G$ is unknown, but three relations among its generators are in hand: $s^2 = e$, $t^2 = e$ and $(st)^n = e$. These are exactly the relators of the presentation $\langle u, v \mid u^2,\ v^2,\ (uv)^n \rangle$ of $D_n$. So a homomorphism from $D_n$ onto $G$ is available for the price of noticing this. That bounds $G$ from above by $2n$; a bound from below must come from inside $G$.

*$n \ge 2$.* If $st = e$ then $s = t^{-1} = t$, which is excluded.

*$G$ has at least $2n$ elements.* Let $C = \langle st \rangle$, a subgroup with $n$ elements. We show $s \notin C$. Suppose $s \in C$. Then $s$ commutes with $st$, so $s \cdot st = st \cdot s$, that is, $t = sts$, and multiplying on the left by $s$ gives $st = ts$. Then $(st)^2 = s^2 t^2 = e$, so $n = 2$ and $C = \lbrace e, st \rbrace$. But $s \ne e$, and $s = st$ would give $t = e$. So $s \notin C$, the cosets $C$ and $sC$ are different, and $G$ has at least $2n$ elements.

*The case $n \ge 3$.* $D_n$ has the presentation $\langle u, v \mid u^2,\ v^2,\ (uv)^n \rangle$ ([[grp.free.dihedral-presentation]]). At $u \mapsto s$, $v \mapsto t$ the relators have values $s^2 = e$, $t^2 = e$ and $(st)^n = e$. By [[grp.free.von-dyck]] there is a homomorphism $\varphi \colon D_n \to G$ with $\varphi(u) = s$ and $\varphi(v) = t$, and it is onto because $s$ and $t$ generate $G$. So $|G| \le |D_n| = 2n$. With the lower bound, $|G| = 2n$, and the surjection $\varphi$ between two sets of $2n$ elements is a bijection. So $G$ is isomorphic to $D_n$.

*The case $n = 2$.* Here $(st)^2 = e$ gives $st = (st)^{-1} = t^{-1} s^{-1} = ts$. So $G$ is generated by two commuting elements of order $2$, every element of $G$ is $s^i t^j$ with $i, j \in \lbrace 0, 1 \rbrace$, and $|G| \le 4$. With the lower bound, $|G| = 4 = 2n$. The pairs $(x, y) = (s, t)$ satisfy the relators $x^2$, $y^2$, $x y x^{-1} y^{-1}$ of $C_2 \times C_2$, so there is a homomorphism $C_2 \times C_2 \to G$ onto $G$, and it is a bijection because both groups have $4$ elements.

**Techniques.** [[tech.define-on-generators-and-check-relations]] for the homomorphism from the named group onto $G$, and [[tech.compare-sizes-to-force-equality]] to make it a bijection.

**Where else.** [[grp.classification.order-2p]]; [[grp.zoo.infinite-dihedral]], which takes the place of $D_n$ when $st$ has infinite order; [[grp.free.presentation-recognition]].

</details>

<!-- unit: kind=exercise id=x.tech.define-on-generators-and-check-relations.15 form=explore marking=judged level=3 check=none -->
**Exercise 15.** Let $n \ge 3$ and let $r, s$ be the standard generators of $D_n$. For integers $i$ and $j$ consider the assignment

$$r \mapsto r^i, \qquad s \mapsto r^j s.$$

(a) For $n = 4$ and $0 \le i, j \le 3$, find out which of the sixteen assignments extend to a homomorphism $D_4 \to D_4$, and which of those are automorphisms.

(b) State and prove what happens for general $n$.

(c) Does every automorphism of $D_n$ arise in this way? Find the order of $\operatorname{Aut}(D_n)$.

(d) Work out how two of these maps compose, and recognise the group $\operatorname{Aut}(D_n)$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Parts (a) and (b) ask whether prescribed images of the generators of $D_n$ extend to a homomorphism: that is a relation check and nothing else. Part (c) asks the opposite kind of question, whether a list of homomorphisms is complete, and a relation check cannot answer it; it needs the constraint that an automorphism preserves orders. Part (d) is a computation with the maps once they are known.

Two consequences of $s r s = r^{-1}$ are used throughout: $s r^k s = r^{-k}$ and hence $s r^k = r^{-k} s$ for every integer $k$; and every element $r^k s$ has square $r^k s r^k s = r^k r^{-k} = e$.

**(a) and (b).** *For every $n \ge 3$ and all $i, j$ the assignment extends to a homomorphism $f_{i,j} \colon D_n \to D_n$. It is an automorphism exactly when $\gcd(i, n) = 1$.*

Evaluate the relators $r^n$, $s^2$, $s r s r$ at $r \mapsto r^i$, $s \mapsto r^j s$:

$$(r^i)^n = (r^n)^i = e, \qquad (r^j s)^2 = e, \qquad (r^j s\, r^i)^2 = (r^{j-i} s)^2 = e,$$

where the third uses $s r^i = r^{-i} s$. All three hold whatever $i$ and $j$ are, so by [[grp.free.von-dyck]] the homomorphism $f_{i,j}$ exists. It depends only on $i$ and $j$ modulo $n$, so there are $n^2$ of these maps.

The image of $f_{i,j}$ is generated by $r^i$ and $r^j s$. The set $\langle r^i \rangle \cup \langle r^i \rangle r^j s$ contains both and is closed under products, since $(r^{ik} r^j s)(r^{il} r^j s) = r^{i(k-l)}$. So the image has $2n/\gcd(i, n)$ elements, and $f_{i,j}$ is onto exactly when $\gcd(i, n) = 1$; a map from a finite set onto itself is a bijection.

For $n = 4$: all sixteen assignments extend, and the eight with $i \in \lbrace 1, 3 \rbrace$ are automorphisms.

**(c)** *Yes, and $\operatorname{Aut}(D_n)$ has $n\varphi(n)$ elements, where $\varphi(n)$ is the number of integers from $1$ to $n$ coprime to $n$.*

Let $\alpha$ be an automorphism of $D_n$. The element $\alpha(r)$ has order $n \ge 3$. The elements outside $\langle r \rangle$ are the $r^k s$, of order $2$, so $\alpha(r)$ lies in $\langle r \rangle$ and has order $n$: $\alpha(r) = r^i$ with $\gcd(i, n) = 1$. The element $\alpha(s)$ does not lie in $\langle r \rangle$, since otherwise the image of $\alpha$ would lie in $\langle r \rangle$; so $\alpha(s) = r^j s$ for some $j$. Then $\alpha$ and $f_{i,j}$ agree on the generators, so $\alpha = f_{i,j}$. The automorphisms are therefore the $f_{i,j}$ with $\gcd(i, n) = 1$ and $0 \le j < n$, and different pairs $(i, j)$ modulo $n$ give different maps. There are $n\varphi(n)$ of them: $6$ for $n = 3$, in agreement with Exercise 8, and $8$ for $n = 4$.

**(d)** From $f_{i,j}(r^x) = r^{ix}$ and $f_{i,j}(r^x s) = r^{ix} r^j s = r^{ix + j} s$, the map $f_{i,j}$ acts on the reflections $r^x s$, labelled by $x \in \mathbb{Z}/n$, as $x \mapsto ix + j$. For the composite,

$$f_{i,j} f_{k,l}(r) = f_{i,j}(r^k) = r^{ik}, \qquad f_{i,j} f_{k,l}(s) = f_{i,j}(r^l s) = r^{il + j} s,$$

so $f_{i,j} f_{k,l} = f_{ik,\ il + j}$. This is how the maps $x \mapsto ix + j$ and $x \mapsto kx + l$ of $\mathbb{Z}/n$ compose: $i(kx + l) + j = ikx + (il + j)$. So $f_{i,j} \mapsto (x \mapsto ix + j)$ is an isomorphism from $\operatorname{Aut}(D_n)$ onto the group of maps $x \mapsto ix + j$ of $\mathbb{Z}/n$ with $i$ coprime to $n$, which is the holomorph of $C_n$ ([[grp.products.holomorph-of-cyclic]]).

*What else a reader might find.* Conjugation by $r^k$ is $f_{1,2k}$ and conjugation by $r^k s$ is $f_{-1,2k}$, so the inner automorphisms are the $f_{\pm 1, j}$ with $j$ even modulo $n$; $D_n$ has automorphisms that are not inner for every even $n$ and for every odd $n \ge 5$. The $f_{i,j}$ are not all the endomorphisms of $D_n$: there are others that send $r$ to a reflection or $s$ to a rotation, and each is found by the same relation check. Counting by listing pairs of images and testing the relators gives $10$, $36$, $26$ and $64$ endomorphisms of $D_3$, $D_4$, $D_5$ and $D_6$, against $n^2 = 9$, $16$, $25$ and $36$ of the form $f_{i,j}$.

**Techniques.** [[tech.define-on-generators-and-check-relations]] in (a) and (b); [[tech.pin-down-a-map-by-generator-images]] in (c).

**Where else.** [[grp.products.holomorph-of-cyclic]]; [[grp.homs.aut-of-cyclic]], which is the same two-sided count for a cyclic group; [[grp.zoo.d4]].

</details>

## Where it lives

The move is [[tech.define-on-generators-and-check-relations]] in the registry. Places where it is used, or where the plan of the library calls for it:

- **Its theorem.** [[grp.free.von-dyck]] states and proves it; [[grp.free.presentation]] sets up what it needs; [[grp.free.homs-out-of-a-presentation]] restates it as "homomorphisms out of $\langle X \mid R \rangle$ are the solutions of $R$ in the target".
- **Recognising a group from a presentation.** [[grp.free.presentation-recognition]], [[grp.free.cyclic-and-abelian-presentations]], [[grp.free.dihedral-presentation]], [[grp.free.quaternion-presentation]], [[grp.free.symmetric-group-presentation]], [[grp.free.polyhedral-presentations]], [[grp.free.metacyclic-by-generators]] and [[grp.free.metacyclic-presentation]]: in each, a homomorphism from the presented group onto a named group is produced by the move, and an upper bound on the presented group finishes the proof.
- **Comparing presentations.** [[grp.free.tietze-moves-preserve-the-group]] and [[grp.free.trefoil-two-presentations]] use the move in both directions, as in the worked instance on $D_n$; [[grp.free.free-product-presentation]] and [[grp.free.product-presentations]] use it to give presentations of free, direct and semidirect products.
- **Actions for semidirect products.** [[grp.products.semidirect-product]], [[grp.products.metacyclic-construction]], [[grp.products.nonabelian-group-of-order-pq]] and [[grp.sylow.order-pq]] need a homomorphism from a cyclic group to an automorphism group, found as in Problem 2. [[grp.products.semidirect-universal-property]] and [[grp.products.homs-out-of-product]] are the move for a group given as a product: a pair of homomorphisms on the factors extends when the relations that link the factors hold.
- **Classification.** [[grp.classification.order-8]], [[grp.classification.order-2p]] and [[grp.classification.order-up-to-7]] find relations in an unknown group and then map a named group onto it, as in Problem 3 and Exercises 7 and 14.
- **The standard groups.** [[grp.zoo.dn]] and [[grp.zoo.q8]] use it for quotients, endomorphisms and automorphisms; [[grp.zoo.infinite-dihedral]] uses it to map the group to the symmetries of $\mathbb{Z}$.
- **In this lesson.** Problems 1 to 3; the six worked instances; Exercises 1, 3, 5, 7, 9, 11, 12(a), 14 and 15, and as the first step of Exercise 10.

## Check record

**State.** This lesson has been written and scripted. It has not yet been attacked: no second agent has re-derived its arguments, and the front matter records no objections for that reason. No unit is marked `attacked`. Nothing here has been read by a mathematician.

**Script.** `checks/define-on-generators-and-check-relations.py` runs in a few seconds and prints one line for each unit it checks. It builds each finite group concretely (permutations, matrices over $\mathbb{F}_3$, pairs) and decides whether a choice of images extends to a homomorphism by constructing the map element by element and testing consistency; it does not assume von Dyck's theorem, so it tests the conclusions drawn from that theorem and not only the relation checks. Presentations are checked by coset enumeration in `sympy`.

**Units marked `script`.** Every concrete claim in the unit is asserted: [[tech.define-on-generators-and-check-relations.eg-homs-out-of-a-cyclic-group]], [[tech.define-on-generators-and-check-relations.eg-automorphisms-of-q8]], the three false statements, and Exercises 1, 3, 4, 5, 8, 9, 11, 12 and 13. For Exercise 13(b) the script searches all of $S_7$ for a pair of permutations satisfying the relators of $Q_8$ with the first of order $4$, and finds none. For Problem 3 it confirms that, among the five groups of order $8$, only $Q_8$ contains a pair $a, b$ as described. The three opening problems and the comparisons under "Near techniques" are not units; their concrete claims are asserted as well.

**Units marked `none` for which the script checks instances only.** Each of these makes a claim for all $n$, or for a family of parameters, that a script cannot assert in full. [[tech.define-on-generators-and-check-relations.eg-dihedral-onto-a-smaller-dihedral]]: six pairs $(n, m)$ with $m$ dividing $n$ and four without. [[tech.define-on-generators-and-check-relations.eg-the-action-behind-a-semidirect-product]]: all $m \le 30$, $n \le 8$ and $t$ coprime to $m$. [[tech.define-on-generators-and-check-relations.eg-two-presentations-of-dn]]: $n = 3, \dots, 8$, each word identity tested in the presented group. [[tech.define-on-generators-and-check-relations.eg-sign-from-a-presentation]]: $n = 3, 4, 5$. Exercise 2: that $(1\,2)$ and an $n$-cycle generate $S_n$, for $n \le 7$. Exercise 7: the two groups of order $6$. Exercise 10: the relation in the model, and $Y^n \ne \mathrm{id}$ for $n < 200$. Exercise 14: pairs of involutions in $S_6$. Exercise 15: $n = 3, \dots, 8$, including the composition rule, the inner automorphisms and the four counts of endomorphisms.

**Not checked by the script.** Exercise 6, which is an argument about real and complex numbers. The presentations listed at the head of the lesson are taken from the units cited there, which are planned and not yet written; the script confirms the orders of the presented groups in the cases it uses ($D_n$ for $n \le 8$, $Q_8$, $S_3$, $A_4$, $C_2 \times C_2$, and $S_n$ for $n \le 5$).

**Disputed: Exercise 11.** A check with GAP on 9 December 2026 (`lessons/audit/cas/techniques-b-findings.md`) found one false sentence in the solution, under "Why H does not belong". It says the witness of [[tech.define-on-generators-and-check-relations.false-relations-hold-so-the-map-is-injective]] has a kernel "whenever its two generators are sent to different places in a larger target as well". That is false: a homomorphism from $V_4$ that sends $a$ and $b$ to two different elements of order $2$ is injective (none of the $24$ such maps into $S_4$ has a kernel). The witness has a kernel only because $a$ and $b$ go to the same element. The answer to the exercise is not affected, since line H is still wrong: the quotient map $Q_8 \to Q_8/\lbrace \pm 1 \rbrace$ sends $i$ and $j$ to different elements and has a kernel of order $2$. Also, the cited unit is the lesson's second false statement, not "the first false statement of this lesson's second kind".
