---
id: lesson.tech.apply-dedekind-modular-law
title: Dedekind's law on a factorisation
technique: tech.apply-dedekind-modular-law
state: draft
near:
  - tech.multiply-by-a-normal-subgroup
  - tech.slide-across-the-diamond
  - tech.frattini-argument
checks:
  scripts: [checks/apply-dedekind-modular-law.py]
  attack: {date: 2026-12-05, objections: 20, open: 0, note: "two rounds: 13 objections in the first, 7 in the second; all answered"}
---

# Dedekind's law on a factorisation

Notation used throughout. For subsets $S$ and $T$ of a group $G$, $ST$ is the set of products $st$ with $s \in S$ and $t \in T$ ([[grp.cosets.product-set]]). A *factorisation* $G = HK$ of $G$ by two subgroups $H$ and $K$ means that every element of $G$ is a product $hk$ with $h \in H$ and $k \in K$; neither subgroup need be normal, and the factorisation need not be exact ($H \cap K$ may be larger than $\lbrace e \rbrace$). If $G = HK$ then also $G = KH$: every $g$ has $g^{-1} = hk$ for some $h \in H$, $k \in K$, so $g = k^{-1}h^{-1}$. For a group acting on a set, $G_x$ is the stabiliser of the point $x$ and $G \cdot x$ its orbit. $D_n$ is the dihedral group of order $2n$, with $r$ a rotation of order $n$ and $s$ a reflection, so that $s r s = r^{-1}$. Permutations compose right to left. For a finite group $G$, $\Phi(G)$ is the intersection of the maximal subgroups of $G$, and $\Phi(\lbrace e \rbrace) = \lbrace e \rbrace$ ([[grp.nilpotent.frattini-subgroup-definition]]). $V_4 = C_2 \times C_2 = \lbrace e, a, b, ab \rbrace$, with $a$, $b$ commuting elements of order $2$.

## Three problems first

Try each problem before opening its solution.

**Problem 1** (from [[grp.products.internal-direct-product]]). Let $G$ be the internal direct product of its normal subgroups $H$ and $K$: $G = HK$ and $H \cap K = \lbrace e \rbrace$. (a) Show that every subgroup $L$ of $G$ that contains $H$ is the internal direct product of $H$ and a subgroup of $K$. (b) Must every subgroup $L$ of $G$ be the internal direct product of a subgroup of $H$ and a subgroup of $K$?

<details>
<summary>Solution</summary>

(a) *$L = H(K \cap L)$.* Let $l \in L$. Since $G = HK$, write $l = hk$ with $h \in H$ and $k \in K$. Then $k = h^{-1} l$, and both $h^{-1}$ and $l$ lie in $L$, because $H \subseteq L$; so $k \in K \cap L$. Hence $L \subseteq H(K \cap L)$. The other inclusion holds because $H$ and $K \cap L$ both lie in the subgroup $L$.

*The product is direct.* $H$ is normal in $G$, so in $L$. $K \cap L$ is normal in $L$: for $l \in L$, $l (K \cap L) l^{-1} \subseteq lKl^{-1} \cap L = K \cap L$, because $K$ is normal in $G$. And $H \cap (K \cap L) \subseteq H \cap K = \lbrace e \rbrace$. So $L$ is the internal direct product of $H$ and $K \cap L$ ([[grp.products.internal-direct-product]]).

The two halves fit together. For every subgroup $X$ of $K$ the set $HX$ is a subgroup, since $H$ is normal ([[grp.cosets.subgroup-times-normal]]), and $K \cap HX = X$: if $hx \in K$ with $h \in H$ and $x \in X$, then $h = (hx)x^{-1} \in H \cap K = \lbrace e \rbrace$. So $L \mapsto K \cap L$ and $X \mapsto HX$ are inverse bijections between the subgroups of $G$ that contain $H$ and the subgroups of $K$.

(b) No. In $V_4 = \langle a \rangle \times \langle b \rangle$ take $L = \langle ab \rangle$. Then $\langle a \rangle \cap L = \lbrace e \rbrace = \langle b \rangle \cap L$, and the product of these is $\lbrace e \rbrace \ne L$. The element $ab = a \cdot b$ of $L$ has neither factor in $L$, and that is the step of (a) that has no counterpart: there, $h$ lay in $L$ because $H$ did.

</details>

**Problem 2** (from [[grp.permutations.primitive-iff-stabiliser-maximal]]). A group $G$ acts transitively on a set $X$, and $K$ is a subgroup of $G$ that is itself transitive on $X$. Let $x \in X$ and let $L$ be a subgroup with $G_x \le L \le G$. Show that $K \cap L$ acts transitively on the orbit $L \cdot x$.

<details>
<summary>Solution</summary>

*A factorisation of $G$.* Let $g \in G$. Because $K$ is transitive, $g \cdot x = k \cdot x$ for some $k \in K$, and then $k^{-1} g$ fixes $x$. So $g = k \cdot k^{-1} g \in K G_x$, and $G = K G_x$.

*Pass it to $L$.* $L$ contains the factor $G_x$. Let $l \in L$ and write $l = kh$ with $k \in K$ and $h \in G_x$. Then $k = l h^{-1}$ lies in $L$, because $h \in G_x \subseteq L$. So $L = (K \cap L) G_x$.

*Transitivity.* A point of $L \cdot x$ is $l \cdot x$ with $l \in L$; writing $l = kh$ as above, $l \cdot x = k \cdot (h \cdot x) = k \cdot x$ with $k \in K \cap L$. So $L \cdot x \subseteq (K \cap L) \cdot x$, and the reverse inclusion holds because $K \cap L \subseteq L$.

By [[grp.permutations.primitive-iff-stabiliser-maximal]] the orbits $L \cdot x$ with $G_x \le L$ are the blocks of $G$ that contain $x$, and $L$ is the setwise stabiliser of its block. So the result says: *a transitive subgroup $K$ meets the stabiliser of any block in a subgroup that is transitive on that block.*

For example, let $D_6$ act on the vertices $1, \dots, 6$ of a regular hexagon, with $r = (1\,2\,3\,4\,5\,6)$ and $s = (2\,6)(3\,5)$, which fixes $1$. The subgroup $K = \langle r^2, rs \rangle$, where $rs = (1\,2)(3\,6)(4\,5)$, has order $6$, and no element of it other than $e$ fixes a vertex, so it acts regularly. Take $L = \langle r^2, s \rangle$, the stabiliser of the block $\lbrace 1, 3, 5 \rbrace$; it contains $G_1 = \lbrace e, s \rbrace$. Then $K \cap L = \langle r^2 \rangle$, which is transitive on $\lbrace 1, 3, 5 \rbrace = L \cdot 1$.

</details>

**Problem 3** (from [[grp.nilpotent.frattini-of-normal-subgroup]]). Let $G$ be a finite group, $H$ a subgroup of $G$ and $N$ a normal subgroup of $G$ with $N \le \Phi(H)$. Show that $N \le \Phi(G)$.

<details>
<summary>Solution</summary>

*A fact about $\Phi(H)$.* If $Y$ is a subgroup of the finite group $H$ with $H = \Phi(H) Y$, then $Y = H$ ([[grp.nilpotent.frattini-supplement]]; its proof is Exercise 10 below).

*A factorisation of $G$.* Suppose $N \not\le \Phi(G)$. Then some maximal subgroup $M$ of $G$ does not contain $N$. The set $NM$ is a subgroup, because $N$ is normal ([[grp.cosets.subgroup-times-normal]]), and it contains $M$ strictly; by maximality $G = NM$.

*Pass it to $H$.* $H$ contains the factor $N$, since $N \le \Phi(H) \le H$. Let $y \in H$ and write $y = nm$ with $n \in N$ and $m \in M$. Then $m = n^{-1} y \in H$. So $H = N(M \cap H)$.

*Conclude.* $H = N(M \cap H) \subseteq \Phi(H)(M \cap H) \subseteq H$, so $H = \Phi(H)(M \cap H)$, and by the first paragraph $M \cap H = H$. Then $N \le H \le M$, against the choice of $M$. So $N \le \Phi(G)$.

In particular $\Phi(R) \le \Phi(G)$ for every normal subgroup $R$ of $G$: $\Phi(R)$ is characteristic in $R$, since an automorphism of $R$ permutes its maximal subgroups, so it is normal in $G$ ([[grp.homs.characteristic-in-normal]]), and the result applies with the subgroup $R$ in the role of $H$ and $\Phi(R)$ in the role of the normal subgroup $N$. The hypothesis that $N$ is normal in $G$ cannot be dropped. In the group of maps $x \mapsto \alpha x + \beta$ of $\mathbb{F}_5$, of order $20$, the subgroup $H = \lbrace x \mapsto \alpha x \rbrace$ is cyclic of order $4$, so $\Phi(H)$ is its subgroup of order $2$, while $\Phi$ of the whole group is $\lbrace e \rbrace$ ([[grp.nilpotent.false-frattini-monotone]]). The step that fails is the factorisation step: the fact about $\Phi(H)$ does not use normality, but with $N = \Phi(H)$ not normal, $NM$ need not be a subgroup. Here $N = \lbrace x \mapsto x, \ x \mapsto -x \rbrace$, and the maximal subgroups that do not contain $N$ are the stabilisers of the points $1, 2, 3, 4$, each of order $4$; for each such $M$, $N \cap M = \lbrace e \rbrace$, since $x \mapsto -x$ fixes only $0$, so $\lvert NM \rvert = 8$, which does not divide $20$.

</details>

**What did the three solutions share?**

<details>
<summary>Answer</summary>

In each, the whole group had a factorisation by two subgroups: $G = HK$ was given; $G = K G_x$ came from the transitivity of $K$; $G = NM$ came from a maximal subgroup and a normal subgroup outside it. In each, the question was about a subgroup that contains one of the two factors: $L \supseteq H$, $L \supseteq G_x$, $H \supseteq N$. And in each, one line did the work: write an element of the subgroup as a product of the two factors and move the factor that already lies in the subgroup to the other side, so that the second factor lies in the subgroup as well. The factorisation of the group became a factorisation of the subgroup, and its new factor ($K \cap L$, or $M \cap H$) carried the information wanted: a direct factor, a transitive subgroup on a block, a subgroup that the non-generators then forced to be everything.

</details>

## The move

Let $G = HK$ with $H$ and $K$ subgroups, and let $L$ be a subgroup of $G$ that contains $H$. Then

$$L = H(K \cap L) .$$

For $l = hk \in L$ gives $k = h^{-1} l \in L$; and $H(K \cap L) \subseteq L$. This is Dedekind's modular law $HK \cap L = H(K \cap L)$ for $H \le L$ ([[grp.cosets.dedekind-law]]) in the case $HK \cap L = L$ ([[grp.cosets.dedekind-intermediate]]).

**What you need.** A factorisation $G = HK$; or, more generally, only that the subgroup $L$ lies inside the product set $HK$. And a subgroup $L$ that contains one of the factors. Since $G = HK$ forces $G = KH$, either factor will do: if $L \supseteq K$ then $L = (H \cap L)K$. Nothing needs to be normal, the factorisation need not be exact, and $G$ need not be finite.

**What it gives.**

- A factorisation of $L$ with the same first factor. It is exact when $H \cap K = \lbrace e \rbrace$, since $H \cap (K \cap L) \subseteq H \cap K$.
- Counts. If $G$ is finite, $\lvert L \rvert = \lvert H \rvert \lvert K \cap L \rvert / \lvert H \cap K \rvert$, since $H \cap (K \cap L) = H \cap K$ when $H \subseteq L$; dividing the product formula $\lvert G \rvert = \lvert H \rvert \lvert K \rvert / \lvert H \cap K \rvert$ ([[grp.cosets.product-formula]]) by this gives $[G : L] = [K : K \cap L]$.
- An embedding of an interval of the subgroup lattice. On the subgroups $L$ with $H \le L \le G$, the map $L \mapsto K \cap L$ is injective, and $L \subseteq L'$ exactly when $K \cap L \subseteq K \cap L'$: if $K \cap L \subseteq K \cap L'$ then $L = H(K \cap L) \subseteq H(K \cap L') = L'$. So the subgroups above $H$ are copied, with their inclusions, into the subgroups of $K$.

**What it does not give.**

- Normality. $K \cap L$ is normal in $L$ when $K$ is normal in $G$, and not in general.
- Surjectivity of the embedding. Not every subgroup $X$ of $K$ is $K \cap L$ for some $L \supseteq H$: the product $HX$ must be a subgroup, which needs more than $G = HK$.
- Anything about a subgroup that contains neither factor, or about the subgroup generated by two subgroups when their product set is not the whole group. See "Where it fails".

## The cue

Reach for the move when **a factorisation of the group is known, or can be made, and the question concerns a subgroup lying above one of the factors**. The factorisation is often not in the statement. Its usual sources:

- a direct or semidirect product, or a complement: $G = NH$;
- a transitive subgroup $K$: $G = K G_x$, the Frattini argument in its general form ([[tech.frattini-argument]]); in particular $G = N N_G(P)$ for a Sylow subgroup $P$ of a normal subgroup $N$;
- a maximal subgroup $M$ and a normal subgroup $N \not\le M$: $G = NM$ ([[tech.supplement-a-maximal-subgroup]]);
- orders: $\lvert H \rvert \lvert K \rvert = \lvert G \rvert \lvert H \cap K \rvert$ ([[grp.cosets.factorisation-criterion]]), for instance two subgroups of coprime index ([[grp.cosets.coprime-indices]]), or a Hall $\pi$-subgroup and a Hall $\pi'$-subgroup.

The question then asks to decompose a subgroup between a factor and $G$, to count or bound such subgroups or their indices, to show that the part of the other factor inside it inherits some property of that factor, or to compare two such subgroups.

What looks like the cue and is not:

- **A subgroup that contains neither factor.** The factorisation does not pass to it (the first false statement below).
- **A join in place of a product.** If $H$ and $K$ only generate $G$, the product set $HK$ may be smaller than $G$, and a subgroup above $H$ need not lie inside it (the second false statement).
- **Two products with a common factor.** The move peels off a factor that lies in the subgroup; it does not distribute an intersection over a product (the third false statement).
- **A factorisation still to be proved.** The move passes a factorisation from a group to a subgroup; it does not make one. Making one is the work of a transitive action, a maximal subgroup, or a count.
- **A question that is not about which elements a subgroup has.** The move is an equality of sets. Whatever it gives has to be followed by another argument when more than a set is asked for.

## Worked instances

The five instances are in order of increasing disguise. In the first the factorisation is in plain view. In the last two, the group that is factorised is not the group of the statement, and the statement is about an intersection or about the shape of the subgroup lattice.

<!-- unit: kind=example id=tech.apply-dedekind-modular-law.eg-overgroups-of-a-four-cycle check=attacked,script -->
**The subgroups of $S_4$ that contain a $4$-cycle.** *Serves* [[grp.cosets.dedekind-intermediate]].

Let $C = \langle (1\,2\,3\,4) \rangle$ and let $K$ be the stabiliser of $4$ in $S_4$, a copy of $S_3$. The powers of $(1\,2\,3\,4)$ other than $e$ move $4$, so $C \cap K = \lbrace e \rbrace$, and $\lvert CK \rvert = 4 \cdot 6 = 24$ ([[grp.cosets.product-formula]]); so $S_4 = CK$. For every subgroup $L \supseteq C$ the move gives

$$L = C(K \cap L), \qquad \lvert L \rvert = 4 \lvert K \cap L \rvert, \qquad [S_4 : L] = [K : K \cap L],$$

where $K \cap L$ is the set of elements of $L$ that fix $4$. Since $\lvert K \cap L \rvert \in \lbrace 1, 2, 3, 6 \rbrace$, $\lvert L \rvert \in \lbrace 4, 8, 12, 24 \rbrace$. The only subgroup of $S_4$ of order $12$ is $A_4$ ([[grp.zoo.s4-subgroups]]), which contains no $4$-cycle, a $4$-cycle being odd. A subgroup of order $8$ containing $C$ has $C$ as a subgroup of index $2$, so normal, and so it lies in $N_{S_4}(C)$; the three cyclic subgroups of order $4$ of $S_4$ are conjugate, so $N_{S_4}(C)$ has index $3$ and order $8$, and it is $D = \langle (1\,2\,3\,4), (1\,3) \rangle$. So the subgroups above $C$ are $C$, $D$ and $S_4$, and the move sends them to

$$K \cap C = \lbrace e \rbrace, \qquad K \cap D = \lbrace e, (1\,3) \rbrace, \qquad K \cap S_4 = K .$$

Three of the six subgroups of $K$ are reached; $\langle (1\,2) \rangle$, $\langle (2\,3) \rangle$ and $\langle (1\,2\,3) \rangle$ are not. The count $\lvert L \rvert = 4 \lvert L_4 \rvert$ also follows from the orbit–stabiliser theorem, since $C$, and so $L$, is transitive on $\lbrace 1, 2, 3, 4 \rbrace$ ([[grp.actions.orbit-stabiliser]]); the move says more, that $L$ is the set $C \cdot L_4$ and so is determined by $L_4$.

<!-- unit: kind=example id=tech.apply-dedekind-modular-law.eg-normaliser-of-a-sylow-of-a-normal-subgroup check=attacked,script -->
**The normaliser of a Sylow subgroup of a normal subgroup.** *Serves* [[grp.sylow.frattini-argument]].

Let $N$ be a normal subgroup of a finite group $G$, $P$ a Sylow $p$-subgroup of $N$, and $M = N_G(P)$; then $N \cap M = N_N(P)$. *If $N_N(P)$ is a maximal subgroup of $N$, then $M$ is a maximal subgroup of $G$.*

The Frattini argument gives $G = NM$ ([[grp.sylow.frattini-argument]]). Let $L$ be a subgroup with $M \le L \le G$. It contains the factor $M$, so the move gives $L = M(N \cap L)$. Now $N \cap L$ is a subgroup of $N$ containing $N \cap M = N_N(P)$, which is maximal in $N$; so $N \cap L$ is $N_N(P)$ or $N$. In the first case $L = M \cdot N_N(P) = M$. In the second, $L \supseteq MN = G$. And $M \ne G$: otherwise $P$ would be normal in $G$, so $N_N(P) = N$, which is not a maximal subgroup of $N$. So $M$ is maximal.

For example, take $G = S_4$, $N = A_4$ and $P = \langle (1\,2\,3) \rangle$. The four subgroups of order $3$ of $A_4$ are conjugate in $A_4$, so $N_{A_4}(P)$ has index $4$ and is $P$ itself; $P$ is maximal in $A_4$, since a larger subgroup would have order $6$ or $12$ and $A_4$ has none of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]). So $N_{S_4}(P)$, the stabiliser of $4$, is maximal in $S_4$. Likewise, with $G = S_5$, $N = A_5$ and $P = \langle (1\,2\,3\,4\,5) \rangle$: $A_5$ has six subgroups of order $5$, all conjugate, so $N_{A_5}(P)$ has order $10$; it is maximal in $A_5$, since $A_5$ has no subgroup of order $20$ or $30$ ([[grp.zoo.a5-missing-subgroup-orders]]); so $N_{S_5}(P)$, of order $20$, is maximal in $S_5$.

The disguise: the factorisation is not in the statement; the Frattini argument makes it. A second route exists here: $N \cap L$ is normal in $L$ and $P$ is a Sylow subgroup of it, so the Frattini argument run inside $L$ gives $L = (N \cap L) N_L(P) = (N \cap L) M$ directly. The move saves re-running the argument in each $L$. Where the argument that produced the factorisation cannot be re-run inside $L$, as in Problem 2, the move is the only route of the two.

<!-- unit: kind=example id=tech.apply-dedekind-modular-law.eg-coprime-subgroup-lies-in-a-complement check=attacked,script -->
**Subgroups of coprime order lie in a complement.** *Serves* [[grp.solvable.schur-zassenhaus-conjugacy]], as a corollary of it.

Let $N$ be a normal subgroup of a finite group $G$, let $H$ be a complement of $N$ ($G = NH$, $N \cap H = \lbrace e \rbrace$, [[grp.products.complement]]), and suppose that $N$ or $G/N$ is solvable. Recall the conjugacy part of the Schur–Zassenhaus theorem ([[grp.solvable.schur-zassenhaus-conjugacy]]): if a normal subgroup of a finite group has order coprime to its index, and it or its quotient is solvable, then any two of its complements are conjugate. *Then every subgroup $X$ of $G$ whose order is coprime to $\lvert N \rvert$ lies in a conjugate of $H$.*

$X \cap N = \lbrace e \rbrace$, since its order divides $\lvert X \rvert$ and $\lvert N \rvert$. So $NX$ is a subgroup of order $\lvert N \rvert \lvert X \rvert$ ([[grp.cosets.subgroup-times-normal]]), in which $N$ is normal of index $\lvert X \rvert$, coprime to $\lvert N \rvert$, and $X$ is a complement of $N$. To compare $X$ with $H$, $H$ has to be brought into $NX$, and that is the move: $G = NH$ and $NX$ contains the factor $N$, so $NX = N(H \cap NX)$, with $N \cap (H \cap NX) \subseteq N \cap H = \lbrace e \rbrace$. So $H \cap NX$ is a second complement of $N$ in $NX$. The conjugacy theorem applies in $NX$: $N$ is solvable, or $NX/N$ is isomorphic to a subgroup of $G/N$ ([[grp.homs.correspondence]]) and so solvable ([[grp.solvable.closure-properties]]). So $X = y(H \cap NX)y^{-1} \subseteq yHy^{-1}$ for some $y \in NX$.

The order of $N$ need not be coprime to its index in $G$: the coprimality used is that of $\lvert N \rvert$ and $[NX : N] = \lvert X \rvert$, inside $NX$. In $S_4$, with $N = V_4$ and $H$ the stabiliser of $4$, the index $6$ is not coprime to $4$, and still every subgroup of order $3$ lies in a conjugate of $H$, a point stabiliser. When $\lvert N \rvert$ is coprime to $[G : N]$, the existence part of the Schur–Zassenhaus theorem ([[grp.solvable.schur-zassenhaus]]) supplies $H$, so that then the assumption that a complement exists can be dropped.

For example, let $G$ be the group of maps $x \mapsto \alpha x + \beta$ of $\mathbb{F}_7$, of order $42$, with $N$ the translations $x \mapsto x + \beta$ and $H = \lbrace x \mapsto \alpha x \rbrace$, the stabiliser of $0$. Let $X$ be generated by $t \colon x \mapsto -x + 1$, of order $2$. Then $NX = \lbrace x \mapsto \pm x + \beta \rbrace$ has order $14$, and $H \cap NX = \lbrace x \mapsto x, \ x \mapsto -x \rbrace$. The map $t$ fixes $4$, since $-4 + 1 = -3 = 4$ in $\mathbb{F}_7$, so $X$ lies in the stabiliser of $4$, which is $yHy^{-1}$ for the translation $y \colon x \mapsto x + 4$.

The disguise: the subgroup in which the move is made, $NX$, is built for the purpose, and the move is the one step that relates the given complement $H$ to it.

<!-- unit: kind=example id=tech.apply-dedekind-modular-law.eg-butterfly-wing check=attacked,script -->
**One wing of the butterfly.** *Serves* [[grp.homs.butterfly]].

Let $A$ and $B$ be subgroups of $G$, with $A^\ast$ normal in $A$ and $B^\ast$ normal in $B$. The butterfly lemma compares $A^\ast(A \cap B) / A^\ast(A \cap B^\ast)$ with $B^\ast(A \cap B)/B^\ast(A^\ast \cap B)$. Its proof applies the second isomorphism theorem to the subgroup $A \cap B$ and the subgroup $W = A^\ast(A \cap B^\ast)$, which is normal in $A^\ast(A \cap B)$ ([[grp.homs.butterfly-normality]]); their product is $A^\ast(A \cap B)$, since $A \cap B^\ast \subseteq A \cap B$. So the first quotient is isomorphic to $(A \cap B)/\big((A \cap B) \cap W\big)$, and everything turns on one intersection.

*$(A \cap B) \cap W = (A^\ast \cap B)(A \cap B^\ast)$.* The group $W$ is the product of its subgroups $A^\ast$ and $A \cap B^\ast$; it is a subgroup because $A^\ast$ is normal in $A$ and $A \cap B^\ast \le A$ ([[grp.cosets.subgroup-times-normal]]). Its subgroup $W \cap (A \cap B)$ contains the second factor $A \cap B^\ast$, since $B^\ast \le B$. The move inside $W$, with the second factor, gives

$$W \cap (A \cap B) = \big(A^\ast \cap W \cap A \cap B\big)(A \cap B^\ast) = (A^\ast \cap B)(A \cap B^\ast),$$

because $A^\ast \subseteq W$ and $A^\ast \subseteq A$. The same computation with the letters exchanged gives the other wing, with $B^\ast(B \cap A^\ast)$ in place of $W$, and its intersection with $A \cap B$ comes out as $(A \cap B^\ast)(A^\ast \cap B)$, the same two factors in the other order. It is the same set. The set $D = (A^\ast \cap B)(A \cap B^\ast)$ equals the intersection $(A \cap B) \cap W$ of two subgroups, so it is a subgroup, and a subgroup is equal to the set of the inverses of its elements; and for subgroups $X$ and $Y$ the inverses of the elements of $XY$ form the set $YX$, since $(xy)^{-1} = y^{-1}x^{-1}$. So $D = D^{-1} = (A \cap B^\ast)(A^\ast \cap B)$, and both quotients are isomorphic to $(A \cap B)/D$.

For example, in $\mathbb{Z}$, written additively, take $A = 2\mathbb{Z}$, $A^\ast = 8\mathbb{Z}$, $B = 3\mathbb{Z}$, $B^\ast = 12\mathbb{Z}$. Then $A \cap B = 6\mathbb{Z}$, $A \cap B^\ast = 12\mathbb{Z}$, $A^\ast \cap B = 24\mathbb{Z}$, so $D = 12\mathbb{Z}$; and $W = 8\mathbb{Z} + 12\mathbb{Z} = 4\mathbb{Z}$, whose intersection with $6\mathbb{Z}$ is $12\mathbb{Z} = D$. The three quotients $2\mathbb{Z}/4\mathbb{Z}$, $6\mathbb{Z}/12\mathbb{Z}$ and $6\mathbb{Z}/12\mathbb{Z}$ all have order $2$. Note that $D \ne A^\ast \cap B^\ast = 24\mathbb{Z}$ ([[grp.homs.false-butterfly-denominator]]). In $S_4$, with $A = S_4$, $A^\ast = A_4$, $B = \langle (1\,2\,3\,4), (1\,3) \rangle$ and $B^\ast = V_4$ (the double transpositions with $e$), the same computation gives $D = V_4$.

The disguise: the group that is factorised is $W$, not $G$; the subgroup is an intersection $W \cap (A \cap B)$; and the factor it contains is the second factor of $W$, not the normal one.

<!-- unit: kind=example id=tech.apply-dedekind-modular-law.eg-diamond-of-intervals check=attacked,script -->
**The diamond of intervals.** *Serves* [[grp.order.diamond-isomorphism]].

Let $H$ be a subgroup and $N$ a normal subgroup of $G$. *The maps $X \mapsto XN$ and $Y \mapsto Y \cap H$ are mutually inverse, inclusion-preserving bijections between the subgroups $X$ with $H \cap N \le X \le H$ and the subgroups $Y$ with $N \le Y \le HN$.*

Both maps preserve inclusion and land where they should: $XN$ is a subgroup because $N$ is normal ([[grp.cosets.subgroup-times-normal]]), and $N \le XN \le HN$; and $H \cap N \le Y \cap H \le H$. The move is made twice, in two different groups.

- *$XN \cap H = X$.* The group $XN$ factorises as $X \cdot N$, and its subgroup $XN \cap H$ contains the factor $X$. So $XN \cap H = X\big(N \cap XN \cap H\big) = X(N \cap H) = X$, the last step because $N \cap H \subseteq X$.
- *$(Y \cap H)N = Y$.* The group $HN$ factorises as $H \cdot N$, and $Y$ is a subgroup of it containing the factor $N$. So $Y = (H \cap Y)N$, by the move with the second factor.

So the two intervals of the subgroup lattice are isomorphic as ordered sets: the lattice-theoretic form of the second isomorphism theorem, which this proof does not use. In $S_4$, with $N = V_4$ and $H$ the stabiliser of $4$: $H \cap N = \lbrace e \rbrace$ and $HN = S_4$, and the six subgroups of $H \cong S_3$ match the six subgroups of $S_4$ that contain $V_4$ (namely $V_4$, the three subgroups of order $8$, $A_4$ and $S_4$). With $N = A_4$ and $H = \langle (1\,2\,3\,4), (1\,3) \rangle$: $H \cap N = V_4$ and $HN = S_4$, and $\lbrace V_4, H \rbrace$ matches $\lbrace A_4, S_4 \rbrace$.

The disguise: a statement about the shape of the subgroup lattice, in which neither factorisation used need be a factorisation of $G$.

## Where it fails

<!-- unit: kind=false-statement id=tech.apply-dedekind-modular-law.false-factorisation-passes-to-every-subgroup check=attacked,script -->
**False: "a factorisation passes to every subgroup."**

*The claim.* If $G = HK$, then every subgroup $L$ of $G$ satisfies $L = (H \cap L)(K \cap L)$.

*Why it is tempting.* It holds whenever $L$ contains $H$ or $K$, which is the move, and whenever $L$ lies inside $H$ or inside $K$. It looks like "intersecting with $L$ respects products".

*A witness.* $V_4 = \langle a \rangle \langle b \rangle$ and $L = \langle ab \rangle$: $(\langle a \rangle \cap L)(\langle b \rangle \cap L) = \lbrace e \rbrace \ne L$. Every subgroup in sight is normal, so normality does not rescue the claim. This is the smallest witness. The groups of order at most $3$ and $C_4$ are cyclic of prime power order, so their subgroups form a chain, and a product $HK$ lies in the larger of $H$ and $K$; so $G = HK$ forces $H = G$ or $K = G$, and then the claim holds, since for instance $H = G$ gives $(H \cap L)(K \cap L) = L(K \cap L) = L$. The only other group of order at most $4$ is $V_4$.

*The step that breaks.* In the move, $l = hk$ gives $k = h^{-1} l \in L$ because $h \in L$. Here $ab = a \cdot b$ with neither $a$ nor $b$ in $L$. In the language of lattices, the claim is a distributive law $L \cap HK = (L \cap H)(L \cap K)$, which the subgroup lattice of $V_4$ does not satisfy ([[grp.order.distributive-lattice]]); the move is the modular law, the special case $H \le L$.

<!-- unit: kind=false-statement id=tech.apply-dedekind-modular-law.false-join-in-place-of-product check=attacked,script -->
**False: "subgroups that generate the group will do."**

*The claim.* If $H$ and $K$ generate $G$, then every subgroup $L$ containing $H$ satisfies $L = \langle H, K \cap L \rangle$.

*Why it is tempting.* In the lattice of subgroups the join $\langle H, K \rangle$ plays the part of the product, and the claim is the move with joins for products; it is true whenever $HK = KH$, for then $HK = \langle H, K \rangle$ ([[grp.cosets.modular-identity-for-permuting-subgroups]]).

*A witness.* In $D_4$ let $H = \langle s \rangle$, $K = \langle sr \rangle$ and $L = \lbrace e, r^2, s, sr^2 \rbrace$. Then $s \cdot sr = r$, and $r$ and $s$ generate $D_4$, so $\langle H, K \rangle = D_4$. But $sr \notin L$, so $K \cap L = \lbrace e \rbrace$ and $\langle H, K \cap L \rangle = H \ne L$. The five subgroups $\lbrace e \rbrace, H, L, K, D_4$ form a pentagon ([[grp.order.false-subgroup-lattice-modular]], [[grp.cosets.false-modular-law-for-joins]]). No group of order less than $8$ is a witness, since a failure needs a chain $\lbrace e \rbrace < H < L < G$ of three proper inclusions ([[x.grp.cosets.dedekind-law.12]]).

*The step that breaks.* The move needs $L \subseteq HK$. Here $HK = \lbrace e, s, sr, r \rbrace$ has four elements and is not a subgroup, and $r^2$ and $sr^2$ lie in $L$ but not in $HK$. The move applied correctly says $HK \cap L = H(K \cap L) = H$, which is true and says nothing about the rest of $L$.

<!-- unit: kind=false-statement id=tech.apply-dedekind-modular-law.false-intersection-of-two-products check=attacked,script -->
**False: "the intersection of two products is the product of the intersection."**

*The claim.* If $N$ is a normal subgroup of $G$ and $H$, $K$ are subgroups, then $HN \cap KN = (H \cap K)N$.

*Why it is tempting.* Read in $G/N$, it says that the image of $H \cap K$ is the intersection of the images of $H$ and $K$. And its first step is a correct use of the move: $HN \cap KN$ is a subgroup of the group $HN = H \cdot N$ and contains the factor $N$, so $HN \cap KN = (H \cap KN)N$.

*A witness.* In $V_4$ take $H = \langle a \rangle$, $K = \langle b \rangle$ and $N = \langle ab \rangle$. Then $HN = KN = V_4$, so the left side is $V_4$, while $(H \cap K)N = N$ has two elements. It is the smallest witness. In $C_1$, $C_2$, $C_3$ and $C_4$ the subgroups form a chain, so the product of two subgroups is the larger and the intersection is the smaller, and in a chain taking the larger and the smaller distribute over each other: $HN \cap KN = \min\big(\max(H, N), \max(K, N)\big) = \max\big(\min(H, K), N\big) = (H \cap K)N$. So the claim holds there for every triple (the check script also verifies each), and $V_4$ is the only other group of order at most $4$.

*The step that breaks.* The second step, $H \cap KN = H \cap K$. Here $KN = V_4$, so $H \cap KN = H$, while $H \cap K = \lbrace e \rbrace$. The move removes the factor $N$, which lies in the subgroup; it gives no rule for $H \cap KN$, in which neither $K$ nor $N$ is inside $H$. The same confusion lies behind the false shortcut $D = A^\ast \cap B^\ast$ in the butterfly lemma ([[grp.homs.false-butterfly-denominator]]).

## Near techniques

**[[tech.multiply-by-a-normal-subgroup]].** The two moves are halves of one correspondence. In Problem 1, multiplying makes $HX$ a subgroup for every subgroup $X$ of $K$, because $H$ is normal; the move shows that every subgroup above $H$ arises in this way, as $H(K \cap L)$. Neither half alone gives the bijection. The worked instance on the diamond pairs them in the same way. They part company when no factor is normal. In the instance on $S_4 = CK$, with $C = \langle (1\,2\,3\,4) \rangle$ and $K$ the stabiliser of $4$, neither subgroup is normal in $S_4$ and neither normalises the other, so multiplying has no guarantee to offer: of the six subgroups $X$ of $K$, only three give a subgroup $CX$ (for instance $C \langle (1\,2) \rangle$ has $8$ elements and is not $D$, the only subgroup of order $8$ containing $C$, since $(1\,2) \notin D$; so it is not a subgroup). The move describes every subgroup above $C$ all the same. In the other direction, multiplying builds subgroups, which the move never does: its input is a subgroup that exists, and its output is a description of it.

**[[tech.slide-across-the-diamond]].** Both bear on the diamond formed by a subgroup $H$ and a normal subgroup $N$, and they answer different questions: the slide names a quotient, up to isomorphism; the move locates subgroups, as sets. The worked instance on the diamond uses the move alone. Where the slide is not available, the move may still be. The slide needs a subgroup and a normal subgroup, or a subgroup that normalises the other. For the factorisation $S_4 = CK$ of the first worked instance, neither $C$ nor $K$ is normal in $S_4$ and neither normalises the other, so for this pair there is no quotient to slide into, while the move describes all the subgroups above $C$.

**[[tech.frattini-argument]].** Both solve: *let $N$ be a normal subgroup of a finite group $G$, $P$ a Sylow $p$-subgroup of $N$, and $L$ a subgroup containing $N$; show that $L = N \, N_L(P)$.* The Frattini argument applied inside $L$, where $N$ is normal, gives it at once. Or the Frattini argument in $G$ gives $G = N \, N_G(P)$, and the move, since $L$ contains the factor $N$, gives $L = N\big(N_G(P) \cap L\big) = N \, N_L(P)$. Here the routes are equally short; the first re-runs an argument, the second carries its result down. They separate in Problem 2: there the Frattini argument run inside $L$ would need $K \cap L$ to be transitive on $L \cdot x$, which is the conclusion sought; of the two routes, only the second is available there. And they separate the other way whenever a factorisation has to be made: the move only passes on a factorisation that exists, and the Frattini argument is one of the ways of making one.

## Choose the technique

Fourteen exercises. Some are solved by the move of this lesson and some are not; deciding which is part of each exercise.

<!-- unit: kind=exercise id=x.tech.apply-dedekind-modular-law.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** A group $G$ of order $72$ has subgroups $H$ and $K$ of orders $8$ and $18$ with $G = HK$, and a subgroup $L$ of order $24$ that contains $H$. Find $\lvert H \cap K \rvert$ and $\lvert K \cap L \rvert$, and give an example of such a group with such subgroups.

<details>
<summary>Solution</summary>

*How the choice could be made.* A factorisation of $G$ is given and $L$ lies above one factor: the cue exactly. The move turns $L$ into a product whose size can be computed.

**Answer.** $\lvert H \cap K \rvert = 2$ and $\lvert K \cap L \rvert = 6$.

By the product formula ([[grp.cosets.product-formula]]), $72 = \lvert HK \rvert = 8 \cdot 18 / \lvert H \cap K \rvert$, so $\lvert H \cap K \rvert = 2$. Since $H \le L$, the move gives $L = H(K \cap L)$, and $H \cap (K \cap L) = H \cap K$. So $24 = 8 \cdot \lvert K \cap L \rvert / 2$, and $\lvert K \cap L \rvert = 6$.

*An example.* $G = C_3 \times S_4$. Let $D = \langle (1\,2\,3\,4), (1\,3) \rangle$, of order $8$, and $T$ the stabiliser of $4$ in $S_4$. Take $H = \lbrace e \rbrace \times D$, $K = C_3 \times T$ and $L = C_3 \times D$. The only elements of $D$ fixing $4$ are $e$ and $(1\,3)$, so $H \cap K = \lbrace e \rbrace \times \lbrace e, (1\,3) \rbrace$, of order $2$, and $\lvert HK \rvert = 8 \cdot 18/2 = 72$. Then $K \cap L = C_3 \times \lbrace e, (1\,3) \rbrace$, of order $6$.

**Techniques.** [[tech.apply-dedekind-modular-law]].

**Where else.** [[tech.apply-dedekind-modular-law.eg-overgroups-of-a-four-cycle]]; [[grp.cosets.index-splits-across-a-subgroup]], a formula for $[L : H]$ that holds without any factorisation; [[grp.cosets.dedekind-intermediate]].

</details>

<!-- unit: kind=exercise id=x.tech.apply-dedekind-modular-law.02 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 2.** Let $N$ be a normal subgroup of $G$ with a complement $H$: $G = NH$ and $N \cap H = \lbrace e \rbrace$. True or false?

(a) If $N \le L \le G$, then $N$ has a complement in $L$.

(b) If $H \le L \le G$, then $N \cap L$ has a complement in $L$.

(c) If $M$ is a normal subgroup of $G$ with $M \le N$, then $M$ has a complement in $G$.

<details>
<summary>Solution</summary>

*How the choice could be made.* In (a) and (b) the subgroup $L$ lies above a factor of the factorisation $G = NH$: the cue. In (c) the subgroup $M$ lies *below* a factor and contains neither, so the factorisation has nothing to pass to it; that points away from the move and towards a search for a witness.

**Answer.** (a) True. (b) True. (c) False.

(a) $L$ contains the factor $N$, so the move gives $L = N(H \cap L)$, and $N \cap (H \cap L) \subseteq N \cap H = \lbrace e \rbrace$. So $H \cap L$ is a complement of $N$ in $L$.

(b) $L$ contains the factor $H$, and $G = NH$, so the move gives $L = (N \cap L)H$. Here $N \cap L$ is normal in $L$, because $N$ is normal in $G$, and $(N \cap L) \cap H \subseteq N \cap H = \lbrace e \rbrace$. So $H$ is a complement of $N \cap L$ in $L$.

(c) In $G = C_4 \times C_2$ take $N = C_4 \times \lbrace 0 \rbrace$, with complement $H = \lbrace 0 \rbrace \times C_2$, and $M = \langle (2, 0) \rangle$, normal since $G$ is abelian. A complement of $M$ would have order $4$ and not contain $(2, 0)$. But the subgroups of order $4$ are $\langle (1, 0) \rangle$, $\langle (1, 1) \rangle$ and $\lbrace (0,0), (2,0), (0,1), (2,1) \rbrace$, and $(2, 0)$ lies in each, since $(1,1) + (1,1) = (2,0)$. The check script confirms that no group of order less than $8$ is a witness with $N \ne G$. With $N = G$ allowed, $C_4$ is a witness: $H = \lbrace e \rbrace$ complements $G$, while the subgroup of order $2$ has no complement, being the only subgroup of its order.

**Techniques.** [[tech.apply-dedekind-modular-law]] in (a) and (b); [[tech.search-the-small-groups-first]] in (c).

**Where else.** [[grp.products.complements-in-intermediate-and-quotient]]; [[x.grp.cosets.dedekind-law.09]]; [[grp.extensions.false-complement-passes-down]], which records (c).

</details>

<!-- unit: kind=exercise id=x.tech.apply-dedekind-modular-law.03 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 3.** A group $G$ of order $105$ has a normal subgroup $N$ of order $5$ and a subgroup $H$ of order $21$, so that $G = NH$. Show that $G$ has a normal subgroup of order $7$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A factorisation of $G$ is in view, and a subgroup of order $35$ above $N$ will appear, so the move is tempting: it would say that such a subgroup is $N$ times its intersection with $H$. But what is asked is normality, which the move never gives. What is needed is a bound on the number of Sylow $7$-subgroups, and that comes from a large subgroup normalising one of them.

By Cauchy's theorem ([[grp.actions.cauchy]]) $H$ has a subgroup $P$ of order $7$. Since $N$ is normal and $N \cap P = \lbrace e \rbrace$, $NP$ is a subgroup of order $35$ ([[grp.cosets.subgroup-times-normal]]). A group of order $35$ is cyclic, because $5 < 7$ and $5$ does not divide $7 - 1$ ([[grp.sylow.order-pq]]); so $NP$ is abelian and $NP \le N_G(P)$. By the tower law, $[G : N_G(P)]$ divides $[G : NP] = 3$. The number $n_7$ of Sylow $7$-subgroups is $[G : N_G(P)]$, so $n_7 \in \lbrace 1, 3 \rbrace$; and $n_7$ divides $15$ and is $1$ modulo $7$ ([[grp.sylow.counting]]), so $n_7 \in \lbrace 1, 15 \rbrace$. Hence $n_7 = 1$, and $P$ is normal ([[grp.sylow.normal-iff-unique]]).

**Techniques.** [[tech.multiply-by-a-normal-subgroup]] to build $NP$, then [[tech.narrow-the-sylow-count]].

**Where else.** [[grp.sylow.order-pqr]]; [[tech.pass-through-a-characteristic-subgroup]], which gives another route once $NP$ is known to be normal; [[grp.sylow.order-30]].

</details>

<!-- unit: kind=exercise id=x.tech.apply-dedekind-modular-law.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** A group $G$ of order $24$ acts transitively on a set $X$ of $8$ points. A subgroup $K$ of order $8$ also acts transitively on $X$. Let $x \in X$, and let $L$ be a subgroup of order $12$ that contains the stabiliser $G_x$. How many points has the orbit $L \cdot x$, and what is $\lvert K \cap L \rvert$? Then find such $G$, $X$, $K$ and $L$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A transitive subgroup factorises the group, $G = K G_x$, and $L$ lies above the factor $G_x$. The size of the orbit needs only orbit–stabiliser; the size of $K \cap L$ needs the move.

**Answer.** $\lvert L \cdot x \rvert = 4$ and $\lvert K \cap L \rvert = 4$.

By orbit–stabiliser ([[grp.actions.orbit-stabiliser]]), $\lvert G_x \rvert = 24/8 = 3$ and $\lvert K_x \rvert = 8/8 = 1$, so $K \cap G_x = K_x = \lbrace e \rbrace$. Since $G_x \le L$, the stabiliser of $x$ in $L$ is $L \cap G_x = G_x$, so $\lvert L \cdot x \rvert = 12/3 = 4$. Since $K$ is transitive, $G = K G_x$ (as in Problem 2), and $L$ contains the factor $G_x$, so $L = (K \cap L)G_x$ and $12 = \lvert K \cap L \rvert \cdot 3 / \lvert K \cap G_x \rvert$, giving $\lvert K \cap L \rvert = 4$.

*An example.* Let $S_4$ act by left multiplication on the $8$ left cosets of $C = \langle (1\,2\,3) \rangle$, and take $x = C$; then $G_x = C$. Let $K = \langle (1\,2\,3\,4), (1\,3) \rangle$, of order $8$. Its intersection with every conjugate of $C$ is $\lbrace e \rbrace$, since $3$ does not divide $8$, so no element of $K$ other than $e$ fixes a coset, and $K$ has $8$ points in each orbit: it is transitive. Take $L = A_4$, which contains $C$. Then $K \cap A_4 = V_4$, of order $4$, and $L \cdot x$ is the set of the $4$ cosets of $C$ contained in $A_4$.

**Techniques.** [[tech.frattini-argument]], in its general form, for $G = K G_x$; then [[tech.apply-dedekind-modular-law]].

**Where else.** Problem 2 of this lesson; [[tech.apply-dedekind-modular-law.eg-overgroups-of-a-four-cycle]]; [[grp.actions.coset-action]].

</details>

<!-- unit: kind=exercise id=x.tech.apply-dedekind-modular-law.05 form=example-hunt marking=rule level=1 check=attacked,script -->
**Exercise 5.** A group $G$ of order $30$ has a normal subgroup $N$ of order $5$ and a subgroup $H$ of order $6$. Find a subgroup of $G$ of order $15$ that contains $N$, or show that there is none.

<details>
<summary>Solution</summary>

*How the choice could be made.* One subgroup is asked for, not all of them, and to give one it is enough to build it. $N \cap H = \lbrace e \rbrace$ and $5 \cdot 6 = 30$, so $G = NH$, and the subgroup wanted lies above the factor $N$, which looks like the cue; the move would say what every such subgroup must be, $N(H \cap L)$, which is the way to a list of all of them, but it produces none.

**Answer.** $NQ$, where $Q$ is the subgroup of order $3$ of $H$.

$H$ has order $6$, so it has an element of order $3$ ([[grp.actions.cauchy]]); let $Q$ be the subgroup it generates. Since $N$ is normal, $NQ$ is a subgroup ([[grp.cosets.subgroup-times-normal]]), and $N \cap Q = \lbrace e \rbrace$ because the orders $5$ and $3$ are coprime; so $\lvert NQ \rvert = 15$, and $NQ$ contains $N$.

The move does have something to add afterwards: every subgroup $L$ of order $15$ containing $N$ is $N(H \cap L)$ with $\lvert H \cap L \rvert = 3$. A group of order $6$ has only one subgroup of order $3$ (the number of them divides $2$ and is $1$ modulo $3$), so $NQ$ is the only subgroup of order $15$ containing $N$.

**Techniques.** [[tech.multiply-by-a-normal-subgroup]].

**Where else.** [[grp.sylow.order-30]]; [[grp.classification.order-30]]; [[grp.sylow.order-pqr]].

</details>

<!-- unit: kind=exercise id=x.tech.apply-dedekind-modular-law.06 form=fill-step marking=rule level=1 check=attacked,script -->
**Exercise 6.** Let $\pi$ be a set of primes and $\pi'$ the set of the other primes. A *Hall $\pi$-subgroup* of a finite group is a subgroup whose order has all its prime factors in $\pi$ and whose index has all its prime factors in $\pi'$ ([[grp.solvable.hall-subgroup]]). Let $G$ be a finite group with a Hall $\pi$-subgroup $H$ and a Hall $\pi'$-subgroup $K$. The following proves that for every subgroup $L$ with $H \le L \le G$, the subgroup $K \cap L$ is a Hall $\pi'$-subgroup of $L$. Supply the missing step 2.

1. $\lvert H \rvert$ is the largest divisor of $\lvert G \rvert$ with all prime factors in $\pi$, and $\lvert K \rvert$ the largest with all prime factors in $\pi'$; so $\lvert H \rvert \lvert K \rvert = \lvert G \rvert$. The two orders are coprime, so $H \cap K = \lbrace e \rbrace$, and $\lvert HK \rvert = \lvert H \rvert \lvert K \rvert = \lvert G \rvert$; so $G = HK$.
2. (Missing.)
3. Since $H \cap (K \cap L) = \lbrace e \rbrace$, the product formula gives $\lvert L \rvert = \lvert H \rvert \lvert K \cap L \rvert$.
4. So $K \cap L$ is a subgroup of $L$ whose order, dividing $\lvert K \rvert$, has all its prime factors in $\pi'$, and whose index $\lvert L \rvert / \lvert K \cap L \rvert = \lvert H \rvert$ has all its prime factors in $\pi$: a Hall $\pi'$-subgroup of $L$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Step 3 computes the order of $L$ from $H$ and $K \cap L$, so step 2 must express $L$ through them; step 1 provides a factorisation of $G$, and $L$ lies above its factor $H$.

**The missing step.** Let $l \in L$. By step 1, $l = hk$ with $h \in H$ and $k \in K$. Then $k = h^{-1} l$ lies in $L$, because $h \in H \subseteq L$; so $k \in K \cap L$. Hence $L = H(K \cap L)$.

A count can replace this step: $\lvert K \cap L \rvert = \lvert K \rvert \lvert L \rvert / \lvert KL \rvert \ge \lvert K \rvert \lvert L \rvert / \lvert G \rvert = \lvert L \rvert / \lvert H \rvert$, while $\lvert K \cap L \rvert$ divides $\lvert L \rvert$ and has all prime factors in $\pi'$. Since $\lvert H \rvert$ divides $\lvert L \rvert$ and is the largest divisor of $\lvert G \rvert$ with all prime factors in $\pi$, the number $\lvert L \rvert / \lvert H \rvert$ is the largest divisor of $\lvert L \rvert$ with all prime factors in $\pi'$; so $\lvert K \cap L \rvert$ divides it, and the two inequalities give equality. The move gives the equality as sets, with no counting. For example, in $S_4$ with $\pi = \lbrace 3 \rbrace$, $H = \langle (1\,2\,3) \rangle$ and $K = \langle (1\,2\,3\,4), (1\,3) \rangle$, the subgroups above $H$ have orders $3, 6, 12, 24$ and meet $K$ in subgroups of orders $1, 2, 4, 8$.

**Techniques.** [[tech.apply-dedekind-modular-law]]; the count is [[tech.squeeze-by-coprime-divisibility]].

**Where else.** [[grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients]], the companion statement for normal subgroups; [[grp.solvable.hall-subgroups-from-p-complements]]; [[grp.cosets.coprime-indices]].

</details>

<!-- unit: kind=exercise id=x.tech.apply-dedekind-modular-law.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** In the dihedral group $D_6$ of order $12$, with $r$ a rotation of order $6$ and $s$ a reflection, find all the subgroups that contain $s$.

<details>
<summary>Solution</summary>

*How the choice could be made.* $\langle r \rangle$ and $\langle s \rangle$ meet in $\lbrace e \rbrace$ and $6 \cdot 2 = 12$, so $D_6 = \langle s \rangle \langle r \rangle$; and the subgroups asked for lie above the factor $\langle s \rangle$. The move reduces them to subgroups of the cyclic group $\langle r \rangle$.

**Answer.** Four: $\langle s \rangle$; $\lbrace e, r^3, s, r^3 s \rbrace$; $\lbrace e, r^2, r^4, s, r^2 s, r^4 s \rbrace$; and $D_6$.

If $L \ni s$, the move gives $L = \langle s \rangle (\langle r \rangle \cap L)$, so $L$ is determined by $X = \langle r \rangle \cap L$, a subgroup of the cyclic group $\langle r \rangle$: one of $\lbrace e \rbrace$, $\langle r^3 \rangle$, $\langle r^2 \rangle$, $\langle r \rangle$ ([[grp.foundations.subgroups-of-cyclic]]). Conversely each of these gives a subgroup: $X$ is normalised by $r$ and by $s$, since $s r^k s^{-1} = r^{-k} \in X$, so $X$ is normal in $D_6$ and $\langle s \rangle X$ is a subgroup ([[grp.cosets.subgroup-times-normal]]) containing $s$. The four products are the four subgroups listed, of orders $2$, $4$, $6$ and $12$.

**Techniques.** [[tech.apply-dedekind-modular-law]], to show that there are no others; [[tech.multiply-by-a-normal-subgroup]], to show that these are subgroups.

**Where else.** [[grp.zoo.dn]]; Problem 1 of this lesson, the same correspondence for a direct product; [[tech.apply-dedekind-modular-law.eg-overgroups-of-a-four-cycle]], where not every subgroup of the second factor is reached.

</details>

<!-- unit: kind=exercise id=x.tech.apply-dedekind-modular-law.08 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 8.** The following argument claims: *if $G = HK$ with $H \cap K = \lbrace e \rbrace$, and $L$ is a subgroup containing $H$, then $K \cap L$ is normal in $L$.* Exactly one step is wrong. Which one, and why?

1. Every $l \in L$ is $hk$ with $h \in H$ and $k \in K$, and then $k = h^{-1} l \in L$. So $L = H(K \cap L)$.
2. Let $l = hk \in L$ as in step 1, and $x \in K \cap L$. Then $l x l^{-1} = h (k x k^{-1}) h^{-1}$.
3. $k x k^{-1} \in K \cap L$, since $k$ and $x$ both lie in the subgroup $K \cap L$.
4. Conjugation by an element of $H$ maps $K$ onto $K$, because $G = HK$ with $H \cap K = \lbrace e \rbrace$.
5. So $h(kxk^{-1})h^{-1}$ lies in $K$; it lies in $L$ as a product of elements of $L$. Hence $lxl^{-1} \in K \cap L$, and $K \cap L$ is normal in $L$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Step 1 is the move, made correctly. The move gives sets, not normality, so the step to suspect is the one where normality enters.

**Answer.** Step 4. A factorisation, even an exact one, does not make either factor normalise the other.

The conclusion is false as well. In $S_4 = CK$ with $C = \langle (1\,2\,3\,4) \rangle$, $K$ the stabiliser of $4$, and $L = \langle (1\,2\,3\,4), (1\,3) \rangle$, step 1 gives $K \cap L = \lbrace e, (1\,3) \rbrace$, and conjugating $(1\,3)$ by $(1\,2\,3\,4)$ gives $(2\,4)$, which does not fix $4$. A smaller witness, with $L = G$: $S_3 = A_3 \langle (1\,2) \rangle$, $H = A_3$, $K = \langle (1\,2) \rangle$, $L = S_3$, where $K \cap L = K$ is not normal. Steps 1, 2, 3 and 5 are correct; step 5 is a valid inference from step 4. With "$K$ is normal in $G$" in place of step 4 the argument is right.

**Techniques.** None from the registry. The solution locates the one step that claims normality and refutes it with a witness.

**Where else.** [[tech.apply-dedekind-modular-law.eg-overgroups-of-a-four-cycle]]; [[grp.cosets.false-factorisation-needs-normal-factor]]; [[grp.products.internal-semidirect-product]], where $K$ is normal and the conclusion holds.

</details>

<!-- unit: kind=exercise id=x.tech.apply-dedekind-modular-law.09 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 9.** Let $N$ be a normal subgroup of $G$ with a complement $H$, and let $L$ be a subgroup with $N \le L \le G$. Show that $L/N$ is isomorphic to $H \cap L$.

<details>
<summary>Solution</summary>

*How the choice could be made.* $G = NH$ and $L$ lies above the factor $N$: the move describes $L$. But an isomorphism is asked for, and the move gives only sets; the second isomorphism theorem then supplies the map.

By the move, $L = N(H \cap L)$, which is also $(H \cap L)N$, as $N$ is normal. The subgroup $H \cap L$ and the normal subgroup $N$ of $L$ satisfy, by the second isomorphism theorem ([[grp.homs.second-isomorphism]]),

$$L/N = (H \cap L)N/N \cong (H \cap L)/(H \cap L \cap N) = H \cap L,$$

since $H \cap N = \lbrace e \rbrace$. For example, in $S_4 = V_4 T$, with $T$ the stabiliser of $4$, and $L = \langle (1\,2\,3\,4), (1\,3) \rangle$: $L/V_4$ has order $2$, and $T \cap L = \lbrace e, (1\,3) \rbrace$.

**Techniques.** [[tech.apply-dedekind-modular-law]], then [[tech.slide-across-the-diamond]].

**Where else.** [[grp.homs.complement-copies-quotient]], the case $L = G$; [[tech.apply-dedekind-modular-law.eg-diamond-of-intervals]]; [[grp.homs.correspondence]].

</details>

<!-- unit: kind=exercise id=x.tech.apply-dedekind-modular-law.10 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 10.** Let $G$ be a finite group and $H$ a subgroup with $G = H \, \Phi(G)$. Show that no proper subgroup of $G$ contains $H$, and hence that $H = G$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A factorisation of $G$ and the subgroups above one factor: the shape of the cue. The move would give $L = H(\Phi(G) \cap L)$ for each such $L$, and for a maximal subgroup $L$ it would finish the proof, since then $\Phi(G) \cap L = \Phi(G)$ and $L = H \, \Phi(G) = G$. But it is not needed: once a maximal subgroup $M$ contains both $H$ and $\Phi(G)$, it contains their product, which is $G$. What decides the question is a property of $\Phi(G)$, that it lies in every maximal subgroup, and that calls for a maximal subgroup.

Suppose $H \le L$ with $L$ a proper subgroup. Since $G$ is finite, $L$ lies in a maximal subgroup $M$ of $G$ (among the finitely many proper subgroups containing $L$, take one not contained in any other). Then $H \le M$, and $\Phi(G) \le M$ by the definition of $\Phi(G)$. So $G = H \, \Phi(G) \subseteq M$, which is false. Hence no proper subgroup contains $H$; in particular $H$ itself is not proper. For instance $\Phi(Q_8) = \lbrace \pm 1 \rbrace$, $\Phi(D_4) = \langle r^2 \rangle$, and the Frattini subgroup of $C_8$ has order $4$.

**Techniques.** [[tech.choose-an-extremal-object]]; the statement is the fact behind [[tech.discard-non-generators]].

**Where else.** [[grp.nilpotent.frattini-supplement]]; Problem 3 of this lesson, which uses this fact for $H$; [[grp.nilpotent.frattini-nilpotent]].

</details>

<!-- unit: kind=exercise id=x.tech.apply-dedekind-modular-law.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** A group $G$ acts transitively on a set $X$, and $K$ is a subgroup of $G$ that is also transitive on $X$. Let $x \in X$ and let $L$ be a subgroup with $G_x \le L \le G$. For $g \in G$ and a subset $Y$ of $X$ write $g \cdot Y = \lbrace g \cdot y : y \in Y \rbrace$. Show that the sets $k \cdot (L \cdot x)$, for $k \in K$, cover $X$, and that any two of them are equal or disjoint.

<details>
<summary>Solution</summary>

*How the choice could be made.* The setting is that of Problem 2, so the move is available: it gives $L \cdot x = (K \cap L) \cdot x$, and the translates of this set by elements of $K$ are then images of left cosets of $K \cap L$, which are equal or disjoint. A direct argument with stabilisers also works, and it uses $K$ only to cover $X$. The two routes are about equally long; both are given, and either is a full solution.

*They cover $X$.* Each $y \in X$ is $k \cdot x$ for some $k \in K$, since $K$ is transitive, and $k \cdot x \in k \cdot (L \cdot x)$.

*Equal or disjoint.* First, for $g \in G$: if $g \cdot (L \cdot x)$ meets $L \cdot x$, then $(gl) \cdot x = l' \cdot x$ for some $l, l' \in L$, so $l'^{-1} g l \in G_x \subseteq L$, so $g \in L$ and $g \cdot (L \cdot x) = (gL) \cdot x = L \cdot x$. Now if $k \cdot (L \cdot x)$ meets $k' \cdot (L \cdot x)$ with $k, k' \in K$, then $(k'^{-1}k) \cdot (L \cdot x)$ meets $L \cdot x$, so by the first step with $g = k'^{-1} k$ it equals $L \cdot x$; applying $k'$ gives $k \cdot (L \cdot x) = k' \cdot (L \cdot x)$.

*A second route to equal or disjoint.* Since $G = K G_x$ and $L$ contains the factor $G_x$, the move gives $L = (K \cap L) G_x$, so $L \cdot x = (K \cap L) \cdot x$ (Problem 2), and $k \cdot (L \cdot x) = (k(K \cap L)) \cdot x$ for $k \in K$. Write $J = K \cap L$. The stabiliser $K_x = K \cap G_x$ lies in $J$, because $G_x \le L$. Suppose $(kj) \cdot x = (k'j') \cdot x$ with $k, k' \in K$ and $j, j' \in J$. Then $j'^{-1} k'^{-1} k j \in K_x \subseteq J$, so $k'^{-1} k \in J$ and $kJ = k'J$, which gives $k \cdot (L \cdot x) = k' \cdot (L \cdot x)$. So if two of the sets meet, they are equal. This route needs $K_x \le K \cap L$; the first does not use $K$ for this part at all.

**Techniques.** In the second route, [[tech.apply-dedekind-modular-law]]. The first route uses none from the registry: it turns an equality of points into membership of the stabiliser, $l'^{-1} g l \in G_x$, as one turns an equality of cosets into membership of a subgroup.

**Where else.** [[grp.permutations.primitive-iff-stabiliser-maximal]]; [[grp.permutations.block]]; [[tech.turn-coset-equality-into-membership]], the same step for cosets.

</details>

<!-- unit: kind=exercise id=x.tech.apply-dedekind-modular-law.12 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 12.** Let $G = HK$ with $H$ and $K$ subgroups. Call a subgroup $X$ of $K$ *reached* if $X = K \cap L$ for some subgroup $L$ with $H \le L \le G$.

(a) In $S_4$, with $K$ the stabiliser of $4$, which subgroups of $K$ are reached when $H = \langle (1\,2\,3\,4) \rangle$, and which when $H = V_4$?

(b) When $H \cap K = \lbrace e \rbrace$, find a condition on $H$ and $X$ alone that decides whether $X$ is reached, and prove it.

(c) What changes when $H \cap K \ne \lbrace e \rbrace$?

<details>
<summary>Solution</summary>

*How the choice could be made.* The definition of "reached" is about subgroups above a factor of a factorisation, so the move describes every such $L$ in terms of $K \cap L$; what is left is to see which $X$ give a subgroup.

(a) With $H = \langle (1\,2\,3\,4) \rangle$: $\lbrace e \rbrace$, $\langle (1\,3) \rangle$ and $K$, as found in [[tech.apply-dedekind-modular-law.eg-overgroups-of-a-four-cycle]]; not $\langle (1\,2) \rangle$, $\langle (2\,3) \rangle$ or $\langle (1\,2\,3) \rangle$. With $H = V_4$: all six. Here $V_4 \cap K = \lbrace e \rbrace$ (the elements of $V_4$ other than $e$ move $4$), $V_4$ is normal, so $V_4X$ is a subgroup for every $X \le K$, and $K \cap V_4 X = X$ by (b) below.

(b) *Conjecture and proof: $X$ is reached if and only if $HX$ is a subgroup, that is, if and only if $HX = XH$* ([[grp.cosets.product-is-subgroup]]). If $X = K \cap L$ with $L \supseteq H$, the move gives $L = H(K \cap L) = HX$, so $HX$ is a subgroup. Conversely, if $HX$ is a subgroup, put $L = HX$, which contains $H$. Then $K \cap HX = X$: an element $hx$ of $HX$ with $h \in H$, $x \in X$ that lies in $K$ has $h = (hx)x^{-1} \in H \cap K = \lbrace e \rbrace$, so it is $x \in X$; and $X \subseteq K \cap HX$. So $X$ is reached. In (a) the test confirms the list: $C\langle (1\,3) \rangle = D$ is a subgroup, while $C\langle (1\,2) \rangle$ has $8$ elements and is not $D$, the only subgroup of order $8$ containing $C$; and $C\langle (1\,2\,3) \rangle$ has $12$ elements and contains a $4$-cycle, so it is not $A_4$, the only subgroup of order $12$.

(c) *Then $X$ is reached if and only if $HX$ is a subgroup and $H \cap K \le X$.* If $X = K \cap L$ with $L \supseteq H$, then $X \supseteq K \cap H$, and $HX = L$ as before. Conversely, with $L = HX$ a subgroup, the same computation gives $K \cap HX = (H \cap K)X$: an element $hx \in K$ has $h \in H \cap K$. This is $X$ when $H \cap K \le X$.

*What else a reader might find.* The reached subgroups, ordered by inclusion, form a copy of the interval of subgroups between $H$ and $G$, so the shape of that interval can be read inside $K$. When $H$ is normal every subgroup containing $H \cap K$ is reached, which is Problem 1 and the diamond. And by the move with the factors exchanged, the subgroups above $K$ give the same picture inside $H$.

**Techniques.** [[tech.apply-dedekind-modular-law]]; [[tech.tabulate-and-guess]] in (a) and (b).

**Where else.** [[grp.cosets.permutable-subgroups]]; [[tech.apply-dedekind-modular-law.eg-diamond-of-intervals]]; [[grp.order.diamond-isomorphism]].

</details>

<!-- unit: kind=exercise id=x.tech.apply-dedekind-modular-law.13 form=prove marking=judged level=4 check=attacked,script -->
**Exercise 13.** Let $G$ be a finite group and $A$ an abelian normal subgroup of $G$ with $A \cap \Phi(G) = \lbrace e \rbrace$. Show that $A$ has a complement in $G$. Show also that the hypothesis $A \cap \Phi(G) = \lbrace e \rbrace$ cannot be left out.

<details>
<summary>Solution</summary>

*How the choice could be made.* The hypothesis $A \cap \Phi(G) = \lbrace e \rbrace$ says that every non-trivial subgroup of $A$ is missed by some maximal subgroup; for a normal one, that maximal subgroup supplements it. A supplement of a non-trivial normal subgroup by a maximal subgroup, and a subgroup lying above that normal subgroup, would be the cue. They appear as follows. A complement is a smallest subgroup $H$ with $AH = G$, provided it meets $A$ only in $e$; so take $H$ as small as possible and show $A \cap H = \lbrace e \rbrace$. If not, $A \cap H$ is a non-trivial normal subgroup outside $\Phi(G)$, so some maximal subgroup $M$ supplements it, $G = (A \cap H)M$; and $H$ lies above the factor $A \cap H$: the cue.

Among the subgroups $H$ with $AH = G$ (there is at least one, $G$ itself) choose one of least order.

*$A \cap H$ is normal in $G$.* It is normalised by $H$, since $A$ is normal in $G$. It is normalised by $A$, since $A$ is abelian: $a y a^{-1} = y$ for $a \in A$ and $y \in A \cap H$. So it is normalised by every $g = ah$ in $AH = G$.

*$A \cap H = \lbrace e \rbrace$.* Suppose not. Since $A \cap H \subseteq A$ and $A \cap \Phi(G) = \lbrace e \rbrace$, $A \cap H \not\le \Phi(G)$, so some maximal subgroup $M$ of $G$ does not contain $A \cap H$. The set $(A \cap H)M$ is a subgroup, as $A \cap H$ is normal, and it contains $M$ strictly; so $G = (A \cap H)M$. Now $H$ contains the factor $A \cap H$, so the move gives $H = (A \cap H)(M \cap H)$. Hence

$$G = AH = A(A \cap H)(M \cap H) = A(M \cap H).$$

And $M \cap H \ne H$, for otherwise $A \cap H \le H \le M$. So $M \cap H$ is a smaller subgroup with $A(M \cap H) = G$, against the choice of $H$. Therefore $A \cap H = \lbrace e \rbrace$ and $H$ is a complement of $A$.

*The hypothesis is needed.* In $C_4$ the subgroup $A$ of order $2$ is $\Phi(C_4)$, the only maximal subgroup, and it has no complement: a complement would have order $2$ and meet $A$ only in $e$, but $A$ is the only subgroup of order $2$. A positive example: in $S_4$, $\Phi(S_4) = \lbrace e \rbrace$ and $V_4$ has the complement $S_3$.

**Techniques.** [[tech.choose-an-extremal-object]], [[tech.supplement-a-maximal-subgroup]], then [[tech.apply-dedekind-modular-law]].

**Where else.** [[grp.nilpotent.abelian-normal-complemented]], which is this statement; Problem 3 of this lesson, with the same three moves; [[grp.solvable.maximal-subgroup-complements-minimal-normal]].

</details>

<!-- unit: kind=exercise id=x.tech.apply-dedekind-modular-law.14 form=order-lines marking=rule level=3 check=attacked,script -->
**Exercise 14.** Let $N$ be a normal subgroup of a finite group $G$, let $P$ be a Sylow $p$-subgroup of $N$, and let $L$ be a subgroup of $G$ that contains $N_G(P)$. The lines below, put in an order that gives a proof and with every line that is false or not used removed, prove that $N_G(L) = L$. Give an order of the lines by their numbers, and say which lines are removed.

- **(1)** $N \cap L \le L$, and $N_X(P) \le N_G(P) \le L$; so $X \le L$, and $X = L$.
- **(2)** By the Frattini argument in $G$, $G = N \, N_G(P)$; since $L$ contains $N_G(P)$, every element of $L$ is $mn$ with $m \in N_G(P)$ and $n \in N \cap L$.
- **(3)** Put $X = N_G(L)$. Then $L \le X$, so it is enough to show $X \le L$.
- **(4)** $P$ lies in $N \cap L$, because $P \le N$ and $P \le N_G(P) \le L$; and $P$ is a Sylow $p$-subgroup of $N \cap L$, since it is one of $N$.
- **(5)** Since $L$ is normal in $X$ and $P \le L$, $P$ is normal in $X$.
- **(6)** By the Frattini argument applied in $X$ to its normal subgroup $N \cap L$, $X = (N \cap L) \, N_X(P)$.
- **(7)** $N \cap L$ is normal in $X$: for $x \in X$, $x(N \cap L)x^{-1} = xNx^{-1} \cap xLx^{-1} = N \cap L$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The data are the cue of this lesson: a factorisation $G = N \, N_G(P)$ and a subgroup $L$ above one factor; line 2 makes the move, correctly. But the question is about $X = N_G(L)$, a group that contains $L$, and a factorisation of $L$ says nothing about elements outside $L$. The move does factorise $X$ too: $X$ contains $N_G(P)$, so $X = (N \cap X) N_G(P)$. But its first factor $N \cap X$ is not known to lie in $L$, and showing that it does needs the conjugacy of Sylow subgroups inside $N \cap L$, which is the content of the Frattini argument. Line 6 gives a factorisation of $X$ whose first factor, $N \cap L$, does lie in $L$; that is the one the proof needs.

**Answer.** Any of 3, 7, 4, 6, 1; 3, 4, 7, 6, 1; 4, 3, 7, 6, 1. Lines 2 and 5 are removed: line 5 is false, and line 2 is true but not used.

*Why these orders.* Line 3 names $X$, so it comes before lines 7, 6 and 1, which mention $X$. Line 6 needs $N \cap L$ normal in $X$ (line 7) and $P$ a Sylow subgroup of $N \cap L$ (line 4). Line 1 reads off the factors of line 6. Line 4 does not mention $X$, so it may stand anywhere before line 6, even before line 3; these three orders are the only ones that respect these needs.

*Why line 2 is removed.* It is true, being the move, but no other line uses it: it describes $L$, and the proof needs $X$. A proof that keeps it, such as 2, 3, 7, 4, 6, 1, is still a proof, with a line that is not used; the statement asks for such lines to be removed.

*Why line 5 is removed.* Its inference is invalid: $P$ need not be normal in $L$, and normality is not transitive. Its conclusion can be false: with $N = G = S_4$ and $p = 3$, $P = \langle (1\,2\,3) \rangle$ and $L = S_4$ contains $N_G(P)$, $X = S_4$, and $P$ is not normal in $S_4$.

**Techniques.** [[tech.frattini-argument]].

**Where else.** [[grp.sylow.normaliser-self-normalising]], the case $N = G$; [[tech.apply-dedekind-modular-law.eg-normaliser-of-a-sylow-of-a-normal-subgroup]], where the move does serve, because the question there is about subgroups lying above $N_G(P)$; [[grp.solvable.hall-frattini-argument]].

</details>

## Where it lives

The move is [[tech.apply-dedekind-modular-law]] in the registry. Places where it is used, or where the plan of the library calls for it:

- **Its theorem.** [[grp.cosets.dedekind-law]] and [[grp.cosets.dedekind-intermediate]]; the cancellation theorem [[grp.cosets.dedekind-cancellation]]; [[grp.cosets.modular-identity-for-permuting-subgroups]] and [[grp.cosets.normal-lattice-modular]], where the move becomes the modular law for permuting or normal subgroups; [[x.grp.cosets.dedekind-law.09]] and [[x.grp.cosets.dedekind-law.11]].
- **Lattices.** [[grp.order.modular-lattice]], [[grp.order.diamond-isomorphism]] (the fifth worked instance) and [[grp.order.pentagon-criterion]]; its failure for joins is [[grp.order.false-subgroup-lattice-modular]].
- **Products and complements.** [[grp.products.complement]], [[grp.products.complements-in-intermediate-and-quotient]], [[grp.products.internal-direct-product]] (Problem 1).
- **Isomorphism theorems and series.** [[grp.homs.butterfly]] (the fourth worked instance), and through it [[grp.series.butterfly-grid]] and [[grp.series.schreier-refinement]].
- **Coprime actions and Hall subgroups.** A corollary of [[grp.solvable.schur-zassenhaus-conjugacy]] (the third worked instance), which with the existence part [[grp.solvable.schur-zassenhaus]] needs no complement to be given when the orders are coprime; Hall subgroups above a Hall subgroup, as in Exercise 6.
- **After a Frattini argument.** [[grp.sylow.frattini-argument]] followed by the move (the second worked instance); [[grp.permutations.primitive-iff-stabiliser-maximal]], with a transitive subgroup (Problem 2).
- **Frattini subgroups.** [[grp.nilpotent.frattini-of-normal-subgroup]] (Problem 3) and [[grp.nilpotent.abelian-normal-complemented]] (Exercise 13), each after [[tech.supplement-a-maximal-subgroup]].
- **In this lesson.** Problems 1 to 3; the five worked instances; Exercises 1, 2(a) and (b), 4, 6, 7, 9, 12 and 13. In Exercise 11 it is one of two routes of about the same length, and the solution gives both. It is tempting and is not what is needed in Exercises 2(c), 3, 5, 8, 10 and 14; in Exercise 14 it does factorise $N_G(L)$, but not with a first factor known to lie in $L$.

## Check record

**State.** Written and scripted on 5 December 2026, then attacked twice the same day. The first attacker, given only the text, examined every unit, re-derived the solutions and raised thirteen objections: one error, one gap, seven unclear points (one of them about Problem 3, which is not a unit) and four nits. The writer re-derived each, with Python where it helped. Twelve were accepted and fixed, and one (objection 8) was accepted in part and answered by rewording; none is left open, and no unit is disputed. Every unit is marked `attacked`. No exercise was replaced. A second, independent attack on the changed units raised seven more objections, all answered (below); over both rounds none is open. Nothing here has been read by a mathematician.

**Objections and answers.**

1. [[x.tech.apply-dedekind-modular-law.14]], error: the answer key was incomplete. Line 4 does not mention $X$, so 4, 3, 7, 6, 1 is also a valid order, and a rule-marked answer that is right would have been marked wrong. *Accepted and fixed.* The answer now accepts the three orders 3, 7, 4, 6, 1; 3, 4, 7, 6, 1; 4, 3, 7, 6, 1, and says why line 4 may stand first. The script lists every order of lines 1, 3, 4, 6, 7 that respects the dependencies and asserts that these three are all of them.
2. [[x.tech.apply-dedekind-modular-law.10]], gap: the reason for turning away from the move, that it "leaves $\Phi(G) \cap L$ unknown", was wrong: for a maximal $L$ containing $H$, $\Phi(G) \cap L = \Phi(G)$, and the move then gives $L = H \, \Phi(G) = G$ at once. *Accepted and fixed.* The choice paragraph now says that the move would finish the proof for a maximal $L$, and that it is not needed, since a maximal subgroup containing $H$ and $\Phi(G)$ contains their product. The tags are unchanged, as the written solution does not make the move. The script asserts, in the seven groups checked, that $\Phi(G)$ lies in every maximal subgroup.
3. [[x.tech.apply-dedekind-modular-law.10]], unclear (given away): the paragraph "A fact about $\Phi(H)$" in Problem 3's solution was Exercise 10's statement and proof. *Accepted and fixed.* Problem 3 now states the fact and cites [[grp.nilpotent.frattini-supplement]], saying that its proof is Exercise 10, without giving the proof.
4. Problem 3 (not a unit), unclear: "the step that fails is the first" was wrong, since the fact about $\Phi(H)$ holds without normality; the step that fails is the factorisation $G = NM$. *Accepted and fixed.* The solution now names the factorisation step, and adds that in the group of order $20$ the maximal subgroups not containing $N = \Phi(H)$ are the stabilisers of $1, 2, 3, 4$, each with $\lvert NM \rvert = 8$, which does not divide $20$. The script asserts each of these.
5. [[tech.apply-dedekind-modular-law.eg-butterfly-wing]], unclear: (a) "has to be read in the right order" contradicted "either factor will do"; (b) the heading claimed $(A^\ast \cap B)(A \cap B^\ast)$ while the display derived $(A \cap B^\ast)(A^\ast \cap B)$, with no reason for the swap; and "the two orders agreeing" read as orders of groups. *Accepted and fixed.* The instance now keeps $W = A^\ast(A \cap B^\ast)$ in that order and makes the move with the second factor, which gives $(A^\ast \cap B)(A \cap B^\ast)$ directly, in the order of the heading; the phrase about orders is gone, and the closing disguise now says that the factor contained is the second, not the normal one. The script asserts the identity in that order on every pair of pairs in $S_4$ and $D_4$, and that $W$ is a subgroup containing $A \cap B^\ast$ in the $S_4$ example.
6. [[tech.apply-dedekind-modular-law.eg-coprime-subgroup-lies-in-a-complement]], nit: the hypothesis that $\lvert N \rvert$ is coprime to $[G : N]$ was never used. *Accepted and fixed.* Re-derived: the conjugacy theorem is applied in $NX$, where $[NX : N] = \lvert X \rvert$ is coprime to $\lvert N \rvert$, and the solvability of $N$ or of $NX/N$ follows from that of $N$ or $G/N$; the complement $H$ is assumed, not deduced. The hypothesis was dropped. A paragraph now says so, gives $S_4$ with $N = V_4$ (index $6$, not coprime to $4$) as an instance, and says that when the global coprimality does hold the existence part of [[grp.solvable.schur-zassenhaus]] supplies $H$. The script asserts the statement in $S_4$ with $N = V_4$ and in $S_3 \times C_3$ with $N$ the factor $C_3$, both of non-coprime index.
7. [[x.tech.apply-dedekind-modular-law.05]], unclear: the reason given for not using the move applied as well to Exercise 7; the real difference is that Exercise 5 asks for one subgroup and Exercise 7 for all of them. *Accepted and fixed.* The choice paragraph now opens with "one subgroup is asked for, not all of them", and says that the move describes every such subgroup, which is the way to a complete list, but produces none.
8. The cue and Near techniques, unclear (partial giveaways): three phrases mapped onto single exercises. *Accepted in part and answered by rewording.* A cue section has to describe what the exercises then test, so some match is inherent; what was removed is the exact match. The false cue about normality or isomorphism type is now "a question that is not about which elements a subgroup has", without naming the second isomorphism theorem; the list "(transitive, a Hall subgroup, a complement)" became "inherits some property of that factor"; and the Near techniques sentence now says that the move takes a subgroup that exists and describes it, in words not used in Exercise 5.
9. [[x.tech.apply-dedekind-modular-law.13]], nit: the choice paragraph gave the plan of the proof but not what points towards the move. *Accepted and fixed.* It now opens with the supplement of a non-trivial normal subgroup by a maximal subgroup, and a subgroup above that normal subgroup, as the cue, and says how the minimal choice of $H$ produces them. ("Meets $A$ trivially" became "meets $A$ only in $e$" here and in the last paragraph, as the style rules ask.)
10. [[x.tech.apply-dedekind-modular-law.02]], nit: Where else listed four ids, where one to three are allowed. *Accepted and fixed:* [[grp.products.false-complement-passes-to-smaller-normal]], a blueprint id, was dropped, keeping the written unit [[grp.extensions.false-complement-passes-down]], which records (c).
11. [[tech.apply-dedekind-modular-law.false-intersection-of-two-products]], nit: the minimality of the witness was left to the script. *Accepted and fixed:* the unit now says that in $C_1, \dots, C_4$ the subgroups form a chain, where the product of two subgroups is the larger and the intersection the smaller, and these two operations distribute over each other, so the claim holds. The script also asserts that the subgroups form a chain.
12. [[tech.apply-dedekind-modular-law.eg-diamond-of-intervals]], nit: "neither factorisation used is a factorisation of $G$" is false for $HN = S_4$ in both examples. *Accepted and fixed:* "need not be a factorisation of $G$".
13. [[x.tech.apply-dedekind-modular-law.11]], nit: $k(L \cdot x)$ should match the action notation. *Accepted and fixed.* The statement now defines $g \cdot Y$ for a subset $Y$, and the solution writes $k \cdot (L \cdot x)$, $g \cdot (L \cdot x)$ and $(k'^{-1}k) \cdot (L \cdot x)$ throughout.

**Units whose text changed in answer to the first attack.** [[tech.apply-dedekind-modular-law.eg-coprime-subgroup-lies-in-a-complement]], [[tech.apply-dedekind-modular-law.eg-butterfly-wing]], [[tech.apply-dedekind-modular-law.eg-diamond-of-intervals]], [[tech.apply-dedekind-modular-law.false-intersection-of-two-products]], Exercises 2, 5, 10, 11, 13 and 14; also Problem 3, the cue and the Near techniques section, which are not units. No unit is new.


**Second attack (2026-12-05).** A second attacker, independent of the first and given only the text, examined the units changed in answer to the first attack and raised seven objections: one error, one gap, three unclear points (one of them about the Near techniques section, which is not a unit) and two nits (one of them about Problem 3, which is not a unit). The writer re-derived each, with Python where it helped. All seven were accepted and fixed; none is left open, and no unit is disputed.

1. [[x.tech.apply-dedekind-modular-law.11]], error: the choice paragraph said that the move's output, $L \cdot x = (K \cap L) \cdot x$, "says nothing about two different translates", and "Where it lives" listed Exercise 11 among the exercises where the move is not what is needed. Both overclaimed: $K_x = K \cap G_x \le K \cap L$, so the translates $k \cdot (L \cdot x)$ are the images of the left cosets of $K \cap L$, which are equal or disjoint; the move gives a route of about the same length. *Accepted and fixed.* Re-derived: if $(kj) \cdot x = (k'j') \cdot x$ with $j, j' \in K \cap L$, then $j'^{-1}k'^{-1}kj \in K_x \subseteq K \cap L$, so $k(K \cap L) = k'(K \cap L)$. The choice paragraph now says that both routes work, the stabiliser route not using $K$ for disjointness and the move route needing $K_x \le K \cap L$; the solution now gives the second route in full; the Techniques line tags the move for the second route. In "Where it lives" Exercise 11 is now listed as one where the move is one of two routes, which leaves seven exercises solved by the move, Exercise 2 split, Exercise 11 either way, and five where the move is not what is needed. The script now checks the second route's claims in $D_6$, $D_4$ and $S_4$ for every transitive $K$.
2. [[tech.apply-dedekind-modular-law.eg-butterfly-wing]], gap: the other wing gives $(A \cap B^\ast)(A^\ast \cap B)$, the reverse of $D$, and the text did not say why it is the same set. *Accepted and fixed.* The instance now says that $D = (A \cap B) \cap W$ is a subgroup, so equal to its set of inverses, and that $(XY)^{-1} = YX$ for subgroups $X$ and $Y$; so $D$ equals the product in either order. The script asserts the other wing and the equality of the two orders on every pair of pairs in $S_4$ and $D_4$.
3. [[x.tech.apply-dedekind-modular-law.14]], unclear (rule marking): "put in the right order" suggested one answer while the key accepts three, and the statement did not say that a true line must be removed when it is not used, so the order 2, 3, 7, 4, 6, 1 (a valid proof with a redundant line) could have been marked wrong. *Accepted and fixed.* The statement now reads "put in an order that gives a proof and with every line that is false or not used removed", and asks for "an order"; the answer says that line 5 is false and line 2 is true but not used, and that a proof keeping line 2 is still a proof, which the statement asks to be pruned. The attacker's enumeration under the new wording matches the key, and the script's enumeration is unchanged.
4. [[x.tech.apply-dedekind-modular-law.14]], unclear (choice paragraph): it said that a factorisation of $N_G(L)$ must be made fresh by the Frattini argument, but $N_G(L)$ contains $N_G(P)$, so the move itself gives $N_G(L) = (N \cap N_G(L)) N_G(P)$; what that lacks is that $N \cap N_G(L)$ lies in $L$, which needs Sylow conjugacy inside $N \cap L$. *Accepted and fixed.* The paragraph now says exactly this, and that line 6's factorisation has first factor $N \cap L$, which does lie in $L$. "Where it lives" says the same in a clause. The script asserts the move's factorisation of $N_G(L)$ in every instance it checks.
5. Near techniques (the paragraph on [[tech.slide-across-the-diamond]]), unclear (partial giveaway): the pairing "$X \mapsto XN$ is a bijection, and the slide identifies $XN/N$ with $X/(X \cap N)$", together with the diamond instance, was nearly the whole solution of Exercise 9. *Accepted and fixed.* The paragraph now keeps the contrast general (the slide names a quotient up to isomorphism; the move locates subgroups as sets), says that the worked instance on the diamond uses the move alone, and no longer pairs the two. Its claim that both techniques were at work in that instance is gone, since the instance does not use the slide.
6. Problem 3 (not a unit), nit: "the result applies with $H = N$" used the letter $N$ in two roles. *Accepted and fixed.* The remark now names the normal subgroup $R$ and says that the result applies with $R$ in the role of $H$ and $\Phi(R)$ in the role of $N$.
7. [[tech.apply-dedekind-modular-law.eg-coprime-subgroup-lies-in-a-complement]], nit: it said it served [[grp.solvable.schur-zassenhaus]], but it proves a corollary of the conjugacy part, not a step in a proof of the existence theorem. *Accepted and fixed.* The instance now serves [[grp.solvable.schur-zassenhaus-conjugacy]] only, "as a corollary of it" (the id is in the plan of the solvable cluster); the existence part is still cited where it is used, in the remark that it supplies $H$ when the orders are coprime. "Where it lives" was reworded to match.

**Units whose text changed in answer to the second attack.** [[tech.apply-dedekind-modular-law.eg-butterfly-wing]], [[tech.apply-dedekind-modular-law.eg-coprime-subgroup-lies-in-a-complement]], Exercises 11 and 14; also Problem 3, the Near techniques section and "Where it lives", which are not units. No unit is new, and none was re-tagged in its `check` attribute.

**Script.** `checks/apply-dedekind-modular-law.py` runs in under ten seconds and prints one line for each unit it checks, and one line for each of the three opening problems and the Near techniques section, which are not units. It builds each finite group concretely (permutations, affine maps of $\mathbb{F}_5$ and $\mathbb{F}_7$, direct products), lists all subgroups by closing up joins of cyclic subgroups, and computes products of sets, intersections, normalisers and Frattini subgroups by listing elements. It never uses Dedekind's law, so it does not assume the move it checks.

**Units marked `script`, and what is asserted.**

- [[tech.apply-dedekind-modular-law.eg-overgroups-of-a-four-cycle]]: $S_4 = CK$ with $C \cap K = \lbrace e \rbrace$; the three subgroups above $C$, their intersections with $K$ and the index formula; which three subgroups of $K$ are not reached; $N_{S_4}(C) = D$ of order $8$; three cyclic subgroups of order $4$; $A_4$ the only subgroup of order $12$.
- [[tech.apply-dedekind-modular-law.eg-normaliser-of-a-sylow-of-a-normal-subgroup]]: both examples ($N_{A_4}(P) = P$ maximal in $A_4$ and the stabiliser of $4$ maximal in $S_4$; orders $10$ and $20$, and maximality of both, for $A_5$ and $S_5$), and, as instances of the general statement, $L = M(N \cap L)$ for every subgroup $L$ above $M = N_G(P)$, every normal $N$ and every prime, in $S_4$, $D_6$ and the group of order $20$.
- [[tech.apply-dedekind-modular-law.eg-coprime-subgroup-lies-in-a-complement]]: every claim of the example in the group of order $42$, the seven complements of $N$ in $NX$ being conjugate there; as an instance of the general statement, that every subgroup of order prime to $7$ lies in a point stabiliser; and the statement, with $NX$ factorised as claimed, in $S_4$ with $N = V_4$ and in $S_3 \times C_3$, where $\lvert N \rvert$ is not coprime to its index.
- [[tech.apply-dedekind-modular-law.eg-butterfly-wing]]: the computation in $\mathbb{Z}$ and in $S_4$, with $W = A_4$ a subgroup containing $A \cap B^\ast$; and the identity $(A \cap B) \cap A^\ast(A \cap B^\ast) = (A^\ast \cap B)(A \cap B^\ast)$ on every pair of pairs $A^\ast \trianglelefteq A$, $B^\ast \trianglelefteq B$ of subgroups of $S_4$ and of $D_4$, together with the other wing, $(A \cap B) \cap B^\ast(B \cap A^\ast) = (A \cap B^\ast)(A^\ast \cap B)$, the equality of the two products in either order, and that $D$ is a subgroup closed under inverses.
- [[tech.apply-dedekind-modular-law.eg-diamond-of-intervals]]: both examples in $S_4$, and the two compositions on every $H$ and normal $N$ in $S_4$, $D_4$ and $D_6$.
- The three false statements: each witness; for the first and third, that no group of order at most $4$ other than $V_4$ is a witness, and for the third that the subgroups of $C_1, \dots, C_4$ form a chain; for the second, that no group of order less than $8$ is a witness; and that the first step of the third claim is right in $V_4$, $S_4$ and $D_4$.
- Exercises 1 to 10 and 12 to 14: every number, list and witness. For Exercise 2, also that no group of order less than $8$ is a witness to (c) with $N \ne G$, and (a) and (b) in $S_4$ for two complemented normal subgroups. For Exercise 3, the arithmetic and the two groups of order $105$ ($C_{105}$ and $C_5 \times (C_7 \rtimes C_3)$). For Exercise 5, the four groups of order $30$. For Exercises 9, 10, 12, 13 and 14, whose main claims are about all groups, the script checks instances: Exercise 9 for every $L$ above $V_4$ and above $A_4$ in $S_4$; Exercise 10 in $S_4$, $D_4$, $Q_8$, $D_6$, the group of order $20$, $C_4 \times C_2$ and $C_8$, with $\Phi(G)$ inside every maximal subgroup; Exercise 12's criteria (b) and (c) on every factorisation of $S_4$ and $D_6$; Exercise 13 for every abelian normal subgroup meeting $\Phi(G)$ only in $e$ in nine groups of order at most $42$; Exercise 14 for every normal subgroup, prime and subgroup above the normaliser in $S_4$, $D_6$ and the group of order $42$, with $N_G(L) = (N \cap N_G(L)) N_G(P)$ in each, and that exactly three orders of the lines respect their dependencies.

**Unit not marked `script`.** Exercise 11, which makes no concrete claim; it is marked `attacked` only. The script checks the block property for every subgroup above a point stabiliser in $D_6$, $D_4$ and $S_4$, and, for the second route, that for every transitive subgroup $K$ there $K_x \le K \cap L$, $L \cdot x = (K \cap L) \cdot x$, each translate $k \cdot (L \cdot x)$ is the image of the coset $k(K \cap L)$, and the translates cover the set.

**Also checked, not units.** Problem 1 (the diagonal of $V_4$; every subgroup of $S_3 \times C_3$ above $S_3 \times \lbrace e \rbrace$); Problem 2 (the hexagon, and $K \cap L$ transitive on $L \cdot x$ for every transitive $K$ and every $L$ above a point stabiliser in $D_6$, $D_4$, $S_4$, $S_5$); Problem 3 (the group of order $20$ and its cyclic subgroup of order $4$, the four maximal subgroups not containing $N$ and $\lvert NM \rvert = 8$ for each, and the lemma in seven groups); the Near techniques claims about $C$ and $K$ in $S_4$ and the Frattini comparison in $S_4$.

**Not checked by the script.** The arguments themselves; the completeness of the lists of small groups taken from the classification ([[grp.classification.order-up-to-7]]).
