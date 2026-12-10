---
id: lesson.tech.lift-from-a-quotient
title: Lift from a quotient
technique: tech.lift-from-a-quotient
state: draft
near:
  - tech.work-in-a-quotient
  - tech.induct-on-the-order
  - tech.assemble-from-normal-subgroup-and-quotient
  - tech.follow-a-sylow-into-subgroup-or-quotient
  - tech.induct-through-the-centre
  - tech.take-a-maximal-normal-subgroup
checks:
  scripts: [checks/lift-from-a-quotient.py]
  attack: {date: 2026-12-10, objections: 4, open: 0, note: "first mathematical attack with SageMath"}
---

# Lift from a quotient

Notation used throughout. $N \trianglelefteq G$ means that $N$ is a normal subgroup of $G$, and $\pi \colon G \to G/N$, $g \mapsto gN$, is the projection ([[grp.homs.canonical-projection]]). For a subgroup $\overline{X}$ of $G/N$, its *preimage* $\pi^{-1}(\overline{X})$ is the set of $g \in G$ with $gN \in \overline{X}$: the union of the cosets that are elements of $\overline{X}$. $D_n$ is the dihedral group of order $2n$, with $r$ a rotation of order $n$ and $s$ a reflection, so that $s r s^{-1} = r^{-1}$. $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ is the quaternion group, $V_4 = C_2 \times C_2$, and $\Phi(G)$, for a finite group $G$, is the intersection of the maximal subgroups of $G$, with $\Phi(\lbrace e \rbrace) = \lbrace e \rbrace$ ([[grp.nilpotent.frattini-subgroup-definition]]). A *maximal subgroup* of $G$ is a subgroup $M \ne G$ such that no subgroup lies strictly between $M$ and $G$. Permutations compose right to left.

## Three problems first

Try each problem before opening its solution.

**Problem 1** (from [[grp.homs.maximal-normal-subgroup]]). A group is *simple* when it is not trivial and its only normal subgroups are $\lbrace e \rbrace$ and itself ([[grp.homs.simple-group]]). Let $N \trianglelefteq G$ with $N \ne G$. Show that $G/N$ is simple if and only if no normal subgroup $M$ of $G$ satisfies $N < M < G$. Then find every normal subgroup $N$ of $S_4$ for which $S_4/N$ is simple.

<details>
<summary>Solution</summary>

*The equivalence.* By part 5 of the correspondence theorem ([[grp.homs.correspondence]]), $M \mapsto M/N$ is a bijection from the normal subgroups of $G$ that contain $N$ to the normal subgroups of $G/N$, and by part 2 it keeps inclusion and strict inclusion in both directions. It sends $N$ to the trivial subgroup $N/N$ and $G$ to $G/N$. The group $G/N$ is not trivial, because $N \ne G$. So $G/N$ has a normal subgroup other than $N/N$ and $G/N$ exactly when $G$ has a normal subgroup $M$ with $N < M < G$; that is, $G/N$ is simple exactly when $G$ has none.

*In $S_4$.* The normal subgroups of $S_4$ are $\lbrace e \rbrace$, $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, $A_4$ and $S_4$ ([[grp.zoo.s4-subgroups]]). The case $N = S_4$ is excluded. For $N = \lbrace e \rbrace$ and $N = V_4$ the normal subgroup $A_4$ lies strictly between $N$ and $S_4$, so $S_4$ and $S_4/V_4$ are not simple. For $N = A_4$ nothing lies strictly between: a subgroup $M$ with $A_4 < M < S_4$ would have order strictly between $12$ and $24$, divisible by $12$ and dividing $24$ (Lagrange's theorem, [[grp.cosets.lagrange]]), and there is no such number. So $N = A_4$ is the only answer, and $S_4/A_4$ is cyclic of order $2$.

</details>

**Problem 2** (from [[grp.zoo.q-mod-z-torsion]]). In the additive group $\mathbb{Q}$ of rational numbers, find every subgroup $H$ with $\mathbb{Z} \le H$ and $[H : \mathbb{Z}] = 6$. Then let $H$ and $H'$ be subgroups of $\mathbb{Q}$ containing $\mathbb{Z}$, with finite indices $[H : \mathbb{Z}] = m$ and $[H' : \mathbb{Z}] = n$; show that $H \le H'$ if and only if $m$ divides $n$.

<details>
<summary>Solution</summary>

$\mathbb{Q}$ is abelian, so $\mathbb{Z}$ is normal and $\mathbb{Q}/\mathbb{Z}$ is a group. For a subgroup $H$ containing $\mathbb{Z}$, the image $H/\mathbb{Z}$ is a subgroup of $\mathbb{Q}/\mathbb{Z}$ with $\lvert H/\mathbb{Z} \rvert = [H : \mathbb{Z}]$, its elements being the cosets of $\mathbb{Z}$ in $H$.

*Index $6$.* $H/\mathbb{Z}$ is a subgroup of $\mathbb{Q}/\mathbb{Z}$ of order $6$. By part 2 of [[grp.zoo.q-mod-z-torsion]], $\mathbb{Q}/\mathbb{Z}$ has only one subgroup of order $6$: the set of cosets $x + \mathbb{Z}$ with $6x \in \mathbb{Z}$, which is $\lbrace k/6 + \mathbb{Z} : 0 \le k < 6 \rbrace$. Its preimage is the union of the six cosets $k/6 + \mathbb{Z}$, which is $\tfrac{1}{6}\mathbb{Z}$. By part 1 of the correspondence theorem ([[grp.homs.correspondence]]) a subgroup containing $\mathbb{Z}$ is the preimage of its image, so $H = \tfrac{1}{6}\mathbb{Z}$, and this is the only answer. In the same way $[H : \mathbb{Z}] = m$ forces $H = \tfrac{1}{m}\mathbb{Z}$.

*Inclusion.* By part 2 of the correspondence theorem, $H \le H'$ if and only if $H/\mathbb{Z} \le H'/\mathbb{Z}$. If $H/\mathbb{Z} \le H'/\mathbb{Z}$, then $m$ divides $n$ by Lagrange's theorem. If $m$ divides $n$, every coset $x + \mathbb{Z}$ with $mx \in \mathbb{Z}$ also has $nx = (n/m)(mx) \in \mathbb{Z}$, so the subgroup of order $m$ lies in the subgroup of order $n$. For instance $\tfrac14\mathbb{Z} \le \tfrac{1}{12}\mathbb{Z}$, while $\tfrac14 \notin \tfrac16\mathbb{Z}$, since $6 \cdot \tfrac14 = \tfrac32$ is not an integer. So the subgroups of $\mathbb{Q}$ of finite index over $\mathbb{Z}$, ordered by inclusion, are the positive integers ordered by divisibility.

</details>

**Problem 3** (from [[grp.pgroups.normal-subgroups-around-a-normal-subgroup]]). Let $G$ be a group of order $p^n$, with $p$ prime, and $N \trianglelefteq G$ of order $p^k$. Show that for every $j$ with $k \le j \le n$ there is a normal subgroup $N_j$ of $G$ of order $p^j$ containing $N$, and that the $N_j$ can be chosen so that $N = N_k < N_{k+1} < \cdots < N_n = G$.

<details>
<summary>Solution</summary>

The quotient $G/N$ has order $p^{n-k}$. By [[grp.pgroups.central-chain]] it has normal subgroups $\overline{X}_0 < \overline{X}_1 < \cdots < \overline{X}_{n-k}$ with $\lvert \overline{X}_i \rvert = p^i$. Let $N_{k+i}$ be the preimage of $\overline{X}_i$. By the correspondence theorem ([[grp.homs.correspondence]]): $N_{k+i}$ is a subgroup containing $N$ with $N_{k+i}/N = \overline{X}_i$, so $\lvert N_{k+i} \rvert = p^i \cdot p^k$ (part 4); it is normal in $G$ because $\overline{X}_i$ is normal in $G/N$ (part 5); and the strict inclusions between the $\overline{X}_i$ become strict inclusions between the $N_{k+i}$ (part 2). Also $N_k$ is the preimage of the trivial subgroup, which is $N$, and $N_n$ is the preimage of $G/N$, which is $G$.

For the first claim alone, without the chain, one normal subgroup of $G/N$ of each order $p^{j-k}$ is enough, and [[grp.pgroups.subgroups-of-every-order]] supplies it.

</details>

**What did the three solutions share?**

<details>
<summary>Answer</summary>

Each wanted subgroups of $G$ that contain a known normal subgroup $N$: the normal subgroups above $N$, the subgroups of $\mathbb{Q}$ above $\mathbb{Z}$, the normal subgroups of $G$ above $N$. In each, the question was moved to $G/N$, where it was already answered: by the definition of a simple group, by the description of the finite subgroups of $\mathbb{Q}/\mathbb{Z}$, by the theorem on $p$-groups. And in each, the answer was brought back by taking the full preimage, with the correspondence theorem saying what survives the trip: inclusion and strict inclusion, normality, and the index, so that orders are multiplied by $\lvert N \rvert$.

</details>

## The move

Let $N \trianglelefteq G$. To find a subgroup of $G$ with a property, find a subgroup $\overline{X}$ of $G/N$ with the matching property, and take its preimage $X = \pi^{-1}(\overline{X})$. The correspondence theorem ([[grp.homs.correspondence]], or [[grp.homs.correspondence-for-surjections]] for any surjective homomorphism in place of $\pi$) guarantees:

- $X$ is a subgroup of $G$ containing $N$, with $X/N = \overline{X}$, and every subgroup of $G$ containing $N$ arises in this way from exactly one $\overline{X}$.
- Inclusion and strict inclusion are kept in both directions; so are intersections and joins, and with them maximality among the subgroups that contain $N$ ([[grp.order.correspondence-lattice-isomorphism]]).
- Indices are kept: $[G : X] = [G/N : \overline{X}]$, and $[Y : X] = [Y/N : X/N]$ for $N \le X \le Y$. If $N$ is finite, $\lvert X \rvert = \lvert \overline{X} \rvert \cdot \lvert N \rvert$.
- Normality is kept, relative to any subgroup above $N$: $X \trianglelefteq Y$ if and only if $X/N \trianglelefteq Y/N$, and then $Y/X \cong (Y/N)/(X/N)$ ([[grp.homs.third-isomorphism]]).

**What you need.** A normal subgroup $N$; a quotient $G/N$ in which the problem is easier or already solved; and a target that may be taken to contain $N$.

**What it does not give.** Anything about a subgroup that does not contain $N$: by Lagrange's theorem every preimage has order divisible by $\lvert N \rvert$. Anything about single elements: the move lifts subgroups, not elements. And the isomorphism type of $X$: $X$ has $N$ as a normal subgroup with quotient $\overline{X}$, and is in general not a copy of $\overline{X}$. Each of these is a false statement below.

The same correspondence can be read from the top: when the subgroups of $G$ above $N$ are known, those of $G/N$ are read off. That is how the subgroups of $C_n = \mathbb{Z}/n\mathbb{Z}$ are found from those of $\mathbb{Z}$ ([[grp.order.subgroups-of-cyclic-as-divisors]]). This lesson is about the other direction, where the quotient is the easier group.

## The cue

Reach for the move when **a subgroup of $G$ of a given order, index or kind is wanted, and a normal subgroup $N$ is at hand whose quotient makes the problem easier or has already solved it**. The properties that the move carries back are the ones in the list above: order times $\lvert N \rvert$, index, inclusion, maximality, normality, being a term of a series.

The normal subgroup is often not in the statement. Look for one that every subgroup sought must contain, or one whose quotient is understood:

- a subgroup of the centre, in particular a central subgroup of prime order, whose quotient is smaller and still of the kind the statement is about;
- a normal Sylow subgroup, a minimal normal subgroup, a kernel, a normal subgroup with an abelian quotient, or a subgroup that the target is forced to contain by its index.

What looks like the cue and is not:

- **A subgroup whose order is not a multiple of $\lvert N \rvert$.** It cannot contain $N$, so the quotient says nothing about it, and another idea is needed.
- **An element of a given order.** The quotient tells you about the coset of an element, and a coset can avoid the order wanted (the first false statement).
- **A subgroup of a given isomorphism type, or a complement, or a direct decomposition.** The preimage is not a copy of what it came from (the second false statement).
- **A subgroup $H$ that is not normal.** There is no group $G/H$ to work in (the third false statement).
- **A property of $G$ itself**, such as being abelian, solvable or a $p$-group. There is no subgroup to find; the quotient enters through other techniques (see "Near techniques").

## Worked instances

The five instances are in order of increasing disguise. In the first the normal subgroup and the quotient are given. In the second a whole series is lifted. In the last three the normal subgroup has to be chosen, and the move settles one case of an argument whose other cases need different ideas.

<!-- unit: kind=example id=tech.lift-from-a-quotient.eg-subgroups-above-the-centre-of-d6 check=attacked,script -->
**The subgroups of $D_6$ that contain the centre.** *Serves* [[grp.order.correspondence-lattice-isomorphism]].

In $D_6$, of order $12$, the centre is $Z = \lbrace e, r^3 \rbrace$ ([[grp.zoo.dn]]). In $D_6/Z$, of order $6$, the coset $rZ$ has order $3$ (since $r^3 \in Z$ and $r, r^2 \notin Z$), $sZ$ has order $2$, and $(sZ)(rZ)(sZ)^{-1} = r^{-1}Z \ne rZ$; so $D_6/Z$ is not abelian, and it is a copy of $S_3$ ([[grp.zoo.s3]]). $S_3$ has six subgroups: the trivial one, three of order $2$, one of order $3$, and itself; the normal ones are the trivial one, the one of order $3$ and $S_3$. Their preimages are

$$Z, \quad \lbrace e, r^3, s, r^3 s \rbrace, \quad \lbrace e, r^3, rs, r^4 s \rbrace, \quad \lbrace e, r^3, r^2 s, r^5 s \rbrace, \quad \langle r \rangle, \quad D_6,$$

of orders $2, 4, 4, 4, 6, 12$ and indices $6, 3, 3, 3, 2, 1$, the indices of the subgroups of $S_3$ they come from. Exactly three are normal: $Z$, $\langle r \rangle$ and $D_6$. The three of order $4$ are conjugate in $D_6$, since their images are conjugate in $D_6/Z$ and $g X g^{-1}$ is the preimage of $(gZ)(X/Z)(gZ)^{-1}$. The interval of subgroups from $Z$ to $D_6$ has the shape of the subgroup lattice of $S_3$: a bottom, a top, and four subgroups between them, no two of which are comparable.

The move found only the subgroups above $Z$: $D_6$ has $16$ subgroups in all. But it found all the subgroups of order $4$. A subgroup of order $4$ is a Sylow $2$-subgroup of $D_6$, and a normal $2$-subgroup lies in every Sylow $2$-subgroup ([[grp.sylow.containment]]), so each contains $Z$.

<!-- unit: kind=example id=tech.lift-from-a-quotient.eg-composition-series-through-a-normal-subgroup check=attacked,script -->
**A composition series through a normal subgroup.** *Serves* [[grp.series.composition-series-through-a-normal-subgroup]].

Let $G$ be finite and $N \trianglelefteq G$. *Then $G$ has a composition series with $N$ as one of its terms.* A composition series is a chain $G = G_0 > G_1 > \cdots > G_r = \lbrace e \rbrace$ in which each $G_{i+1}$ is normal in $G_i$ and each factor $G_i / G_{i+1}$ is simple ([[grp.series.composition-series]]).

Take a composition series $G/N = \overline{X}_0 > \overline{X}_1 > \cdots > \overline{X}_s = \lbrace N \rbrace$ of the finite group $G/N$ ([[grp.series.composition-series-exists]]), and let $X_i$ be the preimage of $\overline{X}_i$. Then $G = X_0 > X_1 > \cdots > X_s = N$. The move applies at each step: $X_{i+1} \trianglelefteq X_i$ because $\overline{X}_{i+1} \trianglelefteq \overline{X}_i$, relative normality being kept, and $X_i / X_{i+1} \cong \overline{X}_i / \overline{X}_{i+1}$ by the relative form of the third isomorphism theorem ([[grp.homs.third-isomorphism]], part 4), which is simple. Below $N$, append a composition series of $N$. The joined chain is a composition series of $G$ through $N$.

For example, in $S_4$ with $N = V_4$: $S_4/V_4$ is a copy of $S_3$, with composition series $S_3 > A_3 > \lbrace e \rbrace$; the preimages are $S_4 > A_4 > V_4$; appending $V_4 > \lbrace e, (1\,2)(3\,4) \rbrace > \lbrace e \rbrace$ gives a composition series with factors of orders $2, 3, 2, 2$.

The disguise: what is lifted is a chain, together with the normality of each term in the one before, which is normality relative to a subgroup, not to $G$.

<!-- unit: kind=example id=tech.lift-from-a-quotient.eg-sylow-from-a-central-element check=attacked,script -->
**One case of the existence of Sylow subgroups.** *Serves* [[grp.sylow.existence]], in the case of [[grp.sylow.existence.proof-class-equation-induction]] where $p$ divides the order of the centre.

Let $G$ be finite of order $p^a m$ with $p$ prime, $a \ge 1$ and $p \nmid m$, and suppose, as the induction there provides, that every group of smaller order has a subgroup of the largest power of $p$ dividing its order. Suppose $p$ divides $\lvert Z(G) \rvert$. The normal subgroup is not given; it is chosen. By Cauchy's theorem for abelian groups ([[grp.abelian.cauchy-abelian]]) the centre has an element $z$ of order $p$, and $Z = \langle z \rangle$ is normal, since its elements commute with everything. The quotient $G/Z$ has order $p^{a-1} m$, smaller than $\lvert G \rvert$, so it has a subgroup $\overline{P}$ of order $p^{a-1}$. Its preimage $P$ has order $p^{a-1} \cdot p = p^a$.

For example, $G = C_3 \times S_3$ and $p = 3$: $z$ generates the factor $C_3$, $G/\langle z \rangle$ is a copy of $S_3$, $\overline{P}$ is its subgroup of order $3$, and $P = C_3 \times A_3$, of order $9$. The other case of the proof, when $p$ does not divide $\lvert Z(G) \rvert$, uses no quotient: it finds a proper centraliser of index prime to $p$ and applies the induction to it. $S_3$ with $p = 3$ is in that case, since $Z(S_3)$ is trivial.

The disguise: the normal subgroup is made, from a central element, so that the quotient is smaller and the question there is the same question.

<!-- unit: kind=example id=tech.lift-from-a-quotient.eg-maximal-subgroups-of-a-p-group check=attacked,script -->
**Maximal subgroups of a $p$-group.** *Serves* [[grp.pgroups.maximal-subgroups]].

*Every maximal subgroup $M$ of a finite $p$-group $G$ is normal, of index $p$.* Induct on $\lvert G \rvert$. For the trivial group there is no maximal subgroup. If $\lvert G \rvert = p$, then $M = \lbrace e \rbrace$, which is normal of index $p$. Let $\lvert G \rvert > p$. The centre of $G$ is not trivial ([[grp.pgroups.centre-nontrivial]]); choose $z \in Z(G)$ of order $p$ and put $Z = \langle z \rangle$, a normal subgroup.

- *If $z \notin M$.* Since $z$ is central, $MZ$ is a subgroup, and it contains $M$ strictly; so $MZ = G$. The subgroup $M$ is normalised by its own elements and by $z$, which commutes with everything, so by every element $mz^i$ of $MZ = G$. And $[G : M] = \lvert MZ \rvert / \lvert M \rvert = \lvert Z \rvert / \lvert M \cap Z \rvert = p$ ([[grp.cosets.product-formula]]).
- *If $z \in M$.* This is where the move comes in. A subgroup strictly between $M/Z$ and $G/Z$ would be the image of a subgroup strictly between $M$ and $G$, so $M/Z$ is maximal in the smaller $p$-group $G/Z$; by induction it is normal of index $p$ there, and both properties come back: $M \trianglelefteq G$ and $[G : M] = p$.

In $D_4$ every maximal subgroup has order $4$ and contains $Z(D_4) = \lbrace e, r^2 \rbrace$; the three are the preimages of the three subgroups of order $2$ of $D_4/Z(D_4)$, a copy of $V_4$.

The disguise: what is lifted is maximality, a property defined by the absence of subgroups, and the move is only one branch of a case split. The choice of a central $Z$ of order $p$ is the near technique [[tech.induct-through-the-centre]]; the other branch is settled by centrality, not by the move.

<!-- unit: kind=example id=tech.lift-from-a-quotient.eg-maximal-subgroups-of-a-solvable-group check=attacked,script -->
**Maximal subgroups of a solvable group.** *Serves* [[grp.solvable.maximal-subgroup-prime-power-index]].

*If $G$ is finite and solvable and $M$ is a maximal subgroup, then $[G : M]$ is a power of a prime.* Induct on $\lvert G \rvert$. Since $M \ne G$, $G$ is not trivial, so it has a minimal normal subgroup $N$, and $N$ is an elementary abelian $p$-group for some prime $p$ ([[grp.solvable.minimal-normal-elementary-abelian]]).

- *If $N \le M$.* Then $M/N$ is maximal in $G/N$, by the same argument as in the previous instance, and $G/N$ is solvable and smaller ([[grp.solvable.closure-properties]]). By induction $[G/N : M/N]$ is a prime power, and $[G : M] = [G/N : M/N]$.
- *If $N \not\le M$.* Then $MN$ is a subgroup strictly containing $M$, so $MN = G$. The intersection $M \cap N$ is normalised by $M$, because $N$ is normal, and by $N$, because $N$ is abelian; so it is normal in $MN = G$. It is a normal subgroup of $G$ inside $N$ and different from $N$ (as $N \not\le M$), so by minimality $M \cap N = \lbrace e \rbrace$. Hence $[G : M] = \lvert MN \rvert / \lvert M \rvert = \lvert N \rvert / \lvert M \cap N \rvert = \lvert N \rvert$, a power of $p$.

In $S_4$, with $N = V_4$: the maximal subgroups $A_4$ and the three subgroups of order $8$ contain $V_4$, and their indices $2$ and $3$ are those of the maximal subgroups of $S_4/V_4 \cong S_3$, which has one maximal subgroup of index $2$ and three of index $3$; the four point stabilisers, copies of $S_3$, meet $V_4$ only in $e$, and their index is $4 = \lvert V_4 \rvert$ ([[grp.solvable.eg-maximal-subgroups-of-s4]]).

The disguise: the normal subgroup is chosen for what it gives in the other case (minimality, abelian), and the move handles only the case it was not chosen for.

## Where it fails

<!-- unit: kind=false-statement id=tech.lift-from-a-quotient.false-lift-an-element-of-the-same-order check=attacked,script -->
**False: "an element of order $k$ in $G/N$ lifts to an element of order $k$."**

*The claim.* If $N \trianglelefteq G$ and the coset $gN$ has order $k$ in $G/N$, then the coset $gN$ contains an element of order $k$.

*Why it is tempting.* Subgroups lift: the subgroup $\langle gN \rangle$ of order $k$ is the image of a subgroup of $G$. It is natural to expect a generator of order $k$ above the generator $gN$.

*A witness.* $G = C_4 = \langle a \rangle$ and $N = \langle a^2 \rangle$. The coset $aN = \lbrace a, a^3 \rbrace$ has order $2$ in $G/N$, and both its elements have order $4$. No group of order at most $4$ can give a witness with $N$ trivial or $N = G$: each coset then contains an element of the coset's order (the element itself, or $e$). The remaining cases have $\lvert G \rvert = 4$ and $\lvert N \rvert = 2$. The alternative to $C_4$ is $V_4$, in which every coset of order $2$ in a quotient consists of elements of order at most $2$, one of them of order exactly $2$. So $C_4$ is the smallest witness. In $Q_8$ with $N = \lbrace \pm 1 \rbrace$, each of the three cosets of order $2$, $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$ and $\lbrace \pm k \rbrace$, contains only elements of order $4$.

*The step that breaks.* The move lifts $\langle gN \rangle$ to its preimage, a subgroup of order $k \lvert N \rvert$ that contains $N$; here the preimage of $\lbrace N, aN \rbrace$ is $C_4$ itself. Nothing in the move produces an element, and a subgroup of order $k$ inside the preimage, if there is one, need not meet the coset $gN$ in an element of order $k$. The order of $gN$ divides the order of $g$ ([[grp.cosets.order-in-quotient]]); it need not equal it.

<!-- unit: kind=false-statement id=tech.lift-from-a-quotient.false-a-subgroup-of-the-quotient-has-a-copy-upstairs check=attacked,script -->
**False: "a subgroup of the quotient has a copy upstairs."**

*The claim.* If $N \trianglelefteq G$ and $G/N$ has a subgroup isomorphic to a group $K$, then $G$ has a subgroup isomorphic to $K$. In particular, if $G/N$ is the internal direct product of two non-trivial subgroups, then $G$ is the internal direct product of two non-trivial subgroups; and if a subgroup $M/N$ has a complement in $G/N$, then $M$ has a complement in $G$.

*Why it is tempting.* The preimage of a subgroup of $G/N$ is a subgroup of $G$, and in many examples ($D_4$ over its centre, $S_4$ over $V_4$) the copies are there.

*A witness.* $Q_8$ with $N = \lbrace \pm 1 \rbrace$. The quotient $Q_8/N$ has order $4$ and every element of it squares to the identity, since $i^2 = j^2 = k^2 = -1 \in N$; so it is a copy of $V_4$, the internal direct product of $\langle iN \rangle$ and $\langle jN \rangle$. But $Q_8$ has only one element of order $2$, namely $-1$, while $V_4$ has three; so $Q_8$ has no subgroup isomorphic to $V_4$. Every non-trivial subgroup of $Q_8$ contains $-1$ (it contains an element of order $2$ or $4$, and the square of an element of order $4$ is $-1$), so no two non-trivial subgroups meet only in $e$, and $Q_8$ is not the internal direct product of two non-trivial subgroups. And $\langle iN \rangle = \langle i \rangle / N$ has the complement $\langle jN \rangle$ in $Q_8/N$, while $\langle i \rangle$ has no complement in $Q_8$: a complement would have order $2$, so it would be $\lbrace \pm 1 \rbrace$, which lies in $\langle i \rangle$. No group of order at most $8$ other than $Q_8$ is a witness to the first claim (the check script tests every normal subgroup and every subgroup of each quotient).

*The step that breaks.* The move returns the preimage, which contains $N$. The preimage of the copy of $V_4$ is $Q_8$ itself, a group with a normal subgroup $N$ and quotient $V_4$, not a copy of $V_4$; the preimages of two factors of a direct decomposition meet in $N$, not in $\lbrace e \rbrace$. To get a copy of the subgroup one needs a complement to $N$ inside the preimage, and whether one exists is a different question ([[grp.products.complement]]).

<!-- unit: kind=false-statement id=tech.lift-from-a-quotient.false-lift-over-a-subgroup-that-is-not-normal check=attacked,script -->
**False: "lift over any subgroup."**

*The claim.* If $H \le G$ and $[G : H] = 4$, then some subgroup of index $2$ in $G$ contains $H$.

*Why it is tempting.* When $H$ is normal it is the move: $G/H$ has order $4$, so it has a subgroup of order $2$ (by Cauchy's theorem, [[grp.actions.cauchy]]), and its preimage has index $2$ and contains $H$.

*A witness.* $G = A_4$ and $H = \langle (1\,2\,3) \rangle$, of index $4$. A subgroup of index $2$ containing $H$ would have order $6$, and $A_4$ has no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]). This is the smallest witness. The order of $G$ is $4 \lvert H \rvert$. If $\lvert G \rvert = 4$, then $H = \lbrace e \rbrace$ is normal. If $\lvert G \rvert = 8$, then $H \ne G$ lies in a maximal subgroup, which has index $2$ by [[grp.pgroups.maximal-subgroups]]. If $\lvert G \rvert = 12$, then $\lvert H \rvert = 3$; among the five groups of order $12$ ([[grp.classification.order-12]]) a subgroup of order $3$ is normal except in $A_4$. The check script confirms the cases of order $8$ and $12$ subgroup by subgroup.

*The step that breaks.* $H$ is not normal ($(1\,2)(3\,4)$ conjugates $(1\,2\,3)$ to $(1\,4\,2)$, which is not in $H$), so the cosets of $H$ do not form a group and there is no quotient to solve the problem in. Passing to the largest normal subgroup inside $H$, its core ([[grp.cosets.core]]), does not help here: the core of $H$ is trivial, and the quotient by it is $A_4$ again. The subgroups containing a non-normal $H$ are described instead by the action of $G$ on the cosets of $H$, through its blocks ([[grp.permutations.primitive-iff-stabiliser-maximal]]).

## Near techniques

**[[tech.work-in-a-quotient]].** Both pass to $G/N$; the near technique reads an equation in $G/N$ as an equation in $G$ that holds up to an element of $N$, while the move reads a subgroup of $G/N$ as a subgroup of $G$. *Problem: if $N \trianglelefteq G$ and $G/N$ is abelian, show that every subgroup $H$ containing $N$ is normal.* By the move: $H/N$ is normal in the abelian group $G/N$, so $H$ is normal in $G$ (part 5 of the correspondence theorem). By the near technique: for $g \in G$ and $h \in H$, the element $g h g^{-1} h^{-1}$ maps to the identity of the abelian group $G/N$, so it lies in $N \subseteq H$, and $g h g^{-1} \in H h = H$. Both take a line. They part when the question is about single elements: the move only ever returns subgroups that contain $N$. And they part the other way when a subgroup of a prescribed order is wanted: reading equations up to $N$ does not by itself produce one.

**[[tech.induct-on-the-order]].** The two often run together: the induction supplies the solution in the smaller group $G/N$, and the move carries it back, as in the third worked instance and in the proof of the converse of Lagrange's theorem for abelian groups ([[grp.abelian.converse-of-lagrange.proof-quotient-and-pull-back]]). They separate in both directions. In the other case of the third worked instance the induction goes into a subgroup, a centraliser, and no quotient is formed. And the move needs no induction when the quotient's answer is known in advance, as in Problems 1 and 2 and the first worked instance.

**[[tech.assemble-from-normal-subgroup-and-quotient]].** *Problem: if $N \trianglelefteq G$ and both $N$ and $G/N$ are solvable, show $G$ is solvable.* The assembly proves a property of $G$ from properties of the two pieces. Inside it, the move can build the upper half of a series: a series of $G/N$ with abelian factors lifts to a chain from $G$ down to $N$, with each term normal in the one before and the same factors, as in the second worked instance; a series of $N$ completes it ([[grp.solvable.closure-properties]]). So here both are at work, the assembly as the frame. The move alone cannot finish: it sees only the subgroups above $N$, and nothing it returns describes $N$ or what lies inside it. The near technique, for its part, is a way of proving that $G$ has a property, not of producing a subgroup of a prescribed order.

**[[tech.follow-a-sylow-into-subgroup-or-quotient]].** *Problem: let $N \trianglelefteq G$ with $G$ finite, and let $\overline{Q}$ be a Sylow $p$-subgroup of $G/N$; find a Sylow $p$-subgroup $P$ of $G$ with $PN/N = \overline{Q}$.* The near technique quotes [[grp.sylow.sylow-of-quotient]], part (b). The move gives a route that does not use it. Let $H$ be the preimage of $\overline{Q}$. Its index $[G : H] = [G/N : \overline{Q}]$ is prime to $p$, so a Sylow $p$-subgroup $P$ of $H$ ([[grp.sylow.existence]]) has the full $p$-part of $\lvert G \rvert$ as its order and is a Sylow $p$-subgroup of $G$. Its image $PN/N$ is a $p$-subgroup of $\overline{Q}$. Write $\lvert N \rvert_p$ for the largest power of $p$ dividing $\lvert N \rvert$. Then $\lvert P \rvert = \lvert \overline{Q} \rvert \lvert N \rvert_p$, since $\lvert H \rvert = \lvert \overline{Q} \rvert \lvert N \rvert$, and $\lvert P \cap N \rvert \le \lvert N \rvert_p$, so $\lvert PN/N \rvert = \lvert P \rvert / \lvert P \cap N \rvert \ge \lvert \overline{Q} \rvert$; hence $PN/N = \overline{Q}$. In $S_4$ with $N = V_4$ and $p = 3$, the preimage of the subgroup of order $3$ of $S_4/V_4$ is $A_4$, of order $12$, and each of its four subgroups of order $3$ serves as $P$. The move locates the subgroup in which to look, and Sylow's theorem finds $P$ there; the near technique packages the two steps as one result.

**[[tech.induct-through-the-centre]].** The near technique is the move specialised to $p$-groups, where the centre supplies a normal subgroup of order $p$, with the induction on the order added. In the fourth worked instance both are at work. The move does not need a centre. $S_4$ has trivial centre, and still the subgroups of $S_4$ of orders $4$, $8$, $12$ and $24$ are found above the normal subgroup $V_4$, from the subgroups of $S_4/V_4 \cong S_3$ of orders $1$, $2$, $3$ and $6$. In the other direction, the near technique does more than lift: in the branch $z \notin M$ of the fourth worked instance, centrality of $z$, not the quotient, makes $M$ normal.

**[[tech.take-a-maximal-normal-subgroup]].** Problem 1 is the bridge between them: by the move, $M$ is a maximal normal subgroup exactly when $G/M$ is simple. *Problem: show that every finite group $G \ne \lbrace e \rbrace$ has a composition series.* The near technique chooses a maximal normal subgroup $M$, notes that $G/M$ is simple, and continues downward inside $M$, by induction on the order. The move goes the other way, upward from a quotient: given a composition series of $G/N$ it produces the part of a series of $G$ above $N$, as in the second worked instance, but it cannot start the descent, since it needs the series of the quotient to be known first.

## Choose the technique

Fifteen exercises. Some are solved by the move of this lesson and some are not; deciding which is part of each exercise.

<!-- unit: kind=exercise id=x.tech.lift-from-a-quotient.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** A group $G$ has a normal subgroup $N$ of order $5$ with $G/N$ isomorphic to $D_4$. How many subgroups of $G$ contain $N$? Give their orders, with how many of each order, and say how many of them are normal in $G$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The subgroups asked for contain a normal subgroup whose quotient is a group whose subgroups are known: the cue exactly.

**Answer.** Ten: one of order $5$, five of order $10$, three of order $20$, one of order $40$. Six are normal.

By the correspondence theorem ([[grp.homs.correspondence]]) the subgroups of $G$ containing $N$ match the subgroups of $D_4$, with orders multiplied by $5$ and normality kept. $D_4$ has ten subgroups ([[grp.zoo.d4]]): $\lbrace e \rbrace$; five of order $2$, namely $\langle r^2 \rangle$, $\langle s \rangle$, $\langle rs \rangle$, $\langle r^2 s \rangle$, $\langle r^3 s \rangle$; three of order $4$, namely $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$, $\lbrace e, r^2, rs, r^3 s \rbrace$; and $D_4$. The normal ones are $\lbrace e \rbrace$, the centre $\langle r^2 \rangle$, the three of index $2$ ([[grp.cosets.index-two-normal]]) and $D_4$: six. The other four of order $2$ are not normal; for instance $r s r^{-1} = r^2 s \notin \langle s \rangle$. So $G$ has ten subgroups above $N$, of orders $5$ (one), $10$ (five), $20$ (three) and $40$ (one), and six of them are normal. An example is $G = C_5 \times D_4$ with $N = C_5 \times \lbrace e \rbrace$.

**Techniques.** [[tech.lift-from-a-quotient]].

**Where else.** [[tech.lift-from-a-quotient.eg-subgroups-above-the-centre-of-d6]]; [[grp.order.eg-correspondence-in-d4]]; [[grp.homs.correspondence]].

</details>

<!-- unit: kind=exercise id=x.tech.lift-from-a-quotient.02 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 2.** A group $G$ of order $24$ has a normal subgroup $N$ of order $4$ with $G/N$ isomorphic to $S_3$. True or false: $G$ has a subgroup of order $6$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A normal subgroup and a known quotient invite the move, and $S_3$ has a subgroup of order $6$. But $6$ is not a multiple of $4$, so a subgroup of order $6$ cannot contain $N$, and the subgroups the move produces have orders $4$, $8$, $12$ and $24$. The question has to be settled by another idea: a subgroup of order $6$ contains a Sylow $3$-subgroup, so count those.

**Answer.** True. The hypothesis on $N$ is not needed: every group of order $24$ has a subgroup of order $6$.

Let $P$ be a Sylow $3$-subgroup of $G$, of order $3$ ([[grp.sylow.existence]]). The number $n_3$ of Sylow $3$-subgroups divides $8$ and is congruent to $1$ modulo $3$ ([[grp.sylow.counting]]), so $n_3 \in \lbrace 1, 4 \rbrace$.

- If $n_3 = 4$, then $4 = n_3 = [G : N_G(P)]$, so the normaliser $N_G(P)$ has order $6$.
- If $n_3 = 1$, then $P$ is normal ([[grp.sylow.normal-iff-unique]]). By Cauchy's theorem ([[grp.actions.cauchy]]) $G$ has an element $t$ of order $2$. Since $P$ is normal, $P\langle t \rangle$ is a subgroup ([[grp.cosets.subgroup-times-normal]]), of order $3 \cdot 2 = 6$, because $P \cap \langle t \rangle = \lbrace e \rbrace$.

In $S_4$, which satisfies the hypothesis with $N = V_4$, $n_3 = 4$ and the normaliser of $\langle (1\,2\,3) \rangle$ is the stabiliser of the point $4$, a copy of $S_3$.

**Techniques.** [[tech.narrow-the-sylow-count]]; [[tech.multiply-by-a-normal-subgroup]] in the second case.

**Where else.** [[grp.sylow.order-12]]; [[grp.permutations.a4-no-subgroup-of-order-6]], where a group of order $12$ has no subgroup of order $6$; [[grp.sylow.counting]].

</details>

<!-- unit: kind=exercise id=x.tech.lift-from-a-quotient.03 form=fill-step marking=rule level=1 check=attacked,script -->
**Exercise 3.** The following proves: *if $G$ is a finite abelian group, $H \le K \le G$, and $d$ is a positive divisor of $[K : H]$, then there is a subgroup $L$ with $H \le L \le K$ and $[L : H] = d$.* Supply the missing step 3.

1. Since $G$ is abelian, $H$ is normal in $K$.
2. The quotient $K/H$ is an abelian group of order $[K : H]$, and $d$ divides this order.
3. (Missing.)
4. So $L$ is a subgroup with $H \le L \le K$, and $[L : H] = \lvert L/H \rvert = d$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Step 4 needs a subgroup $L$ between $H$ and $K$ with $L/H$ of order $d$; step 2 provides a quotient group in which a subgroup of order $d$ is wanted. A subgroup of the quotient, brought back to $K$, is the missing step.

**The missing step.** By the converse of Lagrange's theorem for finite abelian groups ([[grp.abelian.converse-of-lagrange]]), $K/H$ has a subgroup $\overline{L}$ of order $d$. Let $L$ be its preimage under the projection $K \to K/H$, the union of the cosets of $H$ that are elements of $\overline{L}$. By the correspondence theorem, applied to $K$ and its normal subgroup $H$ ([[grp.homs.correspondence]]), $L$ is a subgroup of $K$ that contains $H$, and $L/H = \overline{L}$.

For example, in $G = C_4 \times C_6$, with $H = \langle (2, 0) \rangle$ of order $2$ and $K = G$ of order $24$, the divisor $d = 4$ gives $L$ of order $8$, such as $\langle (1, 0), (0, 3) \rangle$.

**Techniques.** [[tech.lift-from-a-quotient]].

**Where else.** [[grp.abelian.intermediate-subgroups]], which is this statement; [[grp.abelian.converse-of-lagrange.proof-quotient-and-pull-back]]; [[x.grp.abelian.converse-of-lagrange.08]].

</details>

<!-- unit: kind=exercise id=x.tech.lift-from-a-quotient.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Let $G$ be a finite group, $N \trianglelefteq G$ with $\lvert N \rvert = 4$, and $g \in G$ such that the coset $gN$ has order $3$ in $G/N$.

(a) Which orders can $g$ have? Give an example of each.

(b) Must the coset $gN$ contain an element of order $3$?

<details>
<summary>Solution</summary>

*How the choice could be made.* The question is about elements and their orders, and about which elements a single coset holds. The move would lift the subgroup $\langle gN \rangle$ to a subgroup of order $12$ containing $N$, and that says nothing about the elements of the coset $gN$. What is needed is arithmetic with the exponents of $g$.

**Answer.** (a) $3$, $6$ or $12$. (b) Yes: $g^4$ is such an element.

(a) The order of $gN$ is the least $k \ge 1$ with $g^k \in N$ ([[grp.cosets.order-in-quotient]]), and it divides the order of $g$; so $3$ divides $\lvert g \rvert$. Also $g^3 \in N$, and every element of $N$ has order dividing $4$, so $g^{12} = (g^3)^4 = e$ and $\lvert g \rvert$ divides $12$. The multiples of $3$ that divide $12$ are $3$, $6$ and $12$. All occur in $G = C_{12} = \lbrace 0, 1, \dots, 11 \rbrace$ under addition, with $N = \lbrace 0, 3, 6, 9 \rbrace$: the elements $4$, $10$ and $1$ have orders $3$, $6$ and $12$, and none lies in $N$, so each of their cosets has order $3$ in $G/N$, a group of order $3$.

(b) Let $h = g^4 = g \cdot g^3$. Since $g^3 \in N$, $h$ lies in the coset $gN$. Then $h^3 = (g^3)^4 = e$, again because $g^3 \in N$. And $h \ne e$, since $hN = gN \ne N$. So $h$ has order $3$. The exponent $4$ was chosen to be $1$ more than a multiple of $3$, so that $g^4 \in gN$, and a multiple of $\lvert N \rvert$, so that $(g^4)^3 = (g^3)^4$ is $e$; such an exponent exists because $3$ and $4$ are coprime. In the example, $g = 1$ gives $h = 4$.

**Techniques.** [[tech.bezout-on-exponents]].

**Where else.** [[grp.cosets.coprime-order-lifting]], the general statement; [[tech.lift-from-a-quotient.false-lift-an-element-of-the-same-order]], where the orders are not coprime and the answer to (b) is no; [[grp.cosets.false-order-lifting-without-coprime]].

</details>

<!-- unit: kind=exercise id=x.tech.lift-from-a-quotient.05 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 5.** Let $G$ be a group of order $56$ whose Sylow $7$-subgroup is normal. Show that $G$ has a subgroup of every order dividing $56$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Subgroups of given orders are wanted, and the normal Sylow $7$-subgroup $N$ has a quotient of order $8$, a $2$-group, whose subgroups of every order are known. The move gives the orders divisible by $7$. The orders not divisible by $7$ cannot be reached from $N$; for them a Sylow $2$-subgroup serves.

The divisors of $56 = 2^3 \cdot 7$ are $1, 2, 4, 8, 7, 14, 28, 56$.

*Orders divisible by $7$.* Let $N$ be the Sylow $7$-subgroup, of order $7$. The quotient $G/N$ has order $8$, so by [[grp.pgroups.subgroups-of-every-order]] it has subgroups $\overline{X}_1, \overline{X}_2, \overline{X}_4, \overline{X}_8$ of orders $1, 2, 4, 8$. Their preimages are subgroups of $G$ containing $N$ of orders $7, 14, 28, 56$ ([[grp.homs.correspondence]]).

*Orders dividing $8$.* $G$ has a Sylow $2$-subgroup $P$ of order $8$ ([[grp.sylow.existence]]), and $P$, a group of order $2^3$, has subgroups of orders $1, 2, 4, 8$, again by [[grp.pgroups.subgroups-of-every-order]].

So every divisor of $56$ is the order of a subgroup. The hypothesis cannot be dropped. Let $G$ be the group of maps $v \mapsto av + b$ of the field $\mathbb{F}_8$ with $a$ a power of a fixed generator of order $7$ of the multiplicative group, a group of order $56$ with eight Sylow $7$-subgroups. A subgroup of order $28$ would have index $2$, so it would contain every element of odd order ([[grp.cosets.index-two-contains-squares]]), and $G$ has $48$ elements of order $7$. Nor is there a subgroup of order $14$: its subgroup $P$ of order $7$ would have index $2$ in it, so be normal in it, while $P$ is its own normaliser in $G$, because the number of Sylow $7$-subgroups, $8$, equals $[G : N_G(P)]$ ([[grp.sylow.counting]]), so that $\lvert N_G(P) \rvert = 7$.

**Techniques.** [[tech.lift-from-a-quotient]].

**Where else.** [[grp.abelian.clt-groups]]; [[tech.lift-from-a-quotient.eg-sylow-from-a-central-element]]; [[grp.homs.eg-induct-through-a-normal-subgroup-of-prime-order]].

</details>

<!-- unit: kind=exercise id=x.tech.lift-from-a-quotient.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** Let $G$ be a finite group, $p$ a prime and $N \trianglelefteq G$. True or false: if $G/N$ has a normal Sylow $p$-subgroup, then $G$ has a normal Sylow $p$-subgroup.

<details>
<summary>Solution</summary>

*How the choice could be made.* The move turns the normal Sylow subgroup $\overline{P}$ of $G/N$ into a normal subgroup of $G$, its preimage. But that preimage has order $\lvert \overline{P} \rvert \lvert N \rvert$ and contains $N$, so it is a $p$-group only when $N$ is. Nothing in the hypothesis makes $N$ a $p$-group; so the move produces a normal subgroup, not a normal Sylow subgroup, and the claim is a candidate for a small witness.

**Answer.** False.

*A witness.* $G = S_3$, $N = A_3$, $p = 2$. The quotient has order $2$, so it is its own Sylow $2$-subgroup, which is normal. But $S_3$ has three Sylow $2$-subgroups, $\langle (1\,2) \rangle$, $\langle (1\,3) \rangle$ and $\langle (2\,3) \rangle$, so none is normal ([[grp.sylow.normal-iff-unique]]). It is the smallest witness: every group of order less than $6$ is abelian, and in an abelian group every subgroup is normal. In the witness, the preimage that the move gives is $S_3$ itself.

*What is true.* Each Sylow $p$-subgroup of $G$ maps onto a Sylow $p$-subgroup of $G/N$, and each of these is reached ([[grp.sylow.sylow-of-quotient]]), but several Sylow subgroups of $G$ may map onto the same one, as all three do here. If $N$ is itself a $p$-group, the claim is true, by the move: the preimage of $\overline{P}$ is then a normal $p$-subgroup of order $\lvert \overline{P} \rvert \lvert N \rvert$, which is the largest power of $p$ dividing $\lvert G \rvert$.

**Techniques.** [[tech.search-the-small-groups-first]]; [[tech.follow-a-sylow-into-subgroup-or-quotient]] for what is true.

**Where else.** [[grp.sylow.sylow-of-quotient]]; [[grp.zoo.s3]]; [[tech.lift-from-a-quotient.false-a-subgroup-of-the-quotient-has-a-copy-upstairs]].

</details>

<!-- unit: kind=exercise id=x.tech.lift-from-a-quotient.07 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 7.** Let $G$ be a group in which every maximal subgroup is normal. Show that every maximal subgroup of $G$ has prime index.

<details>
<summary>Solution</summary>

*How the choice could be made.* An index is wanted, and a normal subgroup is to hand: the maximal subgroup $M$ itself. Maximality is a statement about the subgroups above $M$, and those are the subgroups of $G/M$.

Let $M$ be a maximal subgroup; it is normal by hypothesis. By the correspondence theorem ([[grp.homs.correspondence]]), the subgroups of $G/M$ are the $L/M$ with $M \le L \le G$, and since $M$ is maximal these are only $M/M$ and $G/M$. As $M \ne G$, the group $G/M$ is not trivial, and it has no subgroups other than the trivial one and itself. Take $x \in G/M$ with $x$ not the identity; then $\langle x \rangle$ is not trivial, so $\langle x \rangle = G/M$, and $G/M$ is cyclic. It is not infinite, since $\langle x^2 \rangle$ would then be a third subgroup. So $G/M$ is cyclic of some finite order $q > 1$; if $q$ had a divisor $d$ with $1 < d < q$, then $\langle x^{q/d} \rangle$ would be a subgroup of order $d$, a third subgroup. So $q$ is prime ([[grp.homs.simple-abelian]]), and $[G : M] = \lvert G/M \rvert = q$.

The converse fails: in $S_3$ the maximal subgroup $\langle (1\,2) \rangle$ has prime index $3$ and is not normal. In $D_4$ all three maximal subgroups are normal, each of index $2$. The statement needs no finiteness.

**Techniques.** [[tech.lift-from-a-quotient]].

**Where else.** [[grp.nilpotent.maximal-subgroups-normal]], where this is applied to nilpotent groups; [[grp.cosets.prime-index-maximal]], a converse direction; [[tech.lift-from-a-quotient.eg-maximal-subgroups-of-a-p-group]].

</details>

<!-- unit: kind=exercise id=x.tech.lift-from-a-quotient.08 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 8.** Let $N$ be a normal subgroup of $G$ with $N \le Z(G)$, and suppose $G/N$ is cyclic. Show that $G$ is abelian.

<details>
<summary>Solution</summary>

*How the choice could be made.* A normal subgroup with a cyclic quotient looks like an invitation to the move. But the conclusion is about elements commuting, not about a subgroup, and the hypothesis that does the work, that $N$ is central, cannot be seen above $N$. Compare $C_6$ and $S_3$, each with its subgroup $N$ of order $3$: in both, the subgroups above $N$ are $N$ and the whole group, and the quotient is cyclic of order $2$; one group is abelian and the other is not, and only in $C_6$ is $N$ central. What helps is to read the cyclic quotient as an equation up to $N$: every element is a power of one element, times an element of $N$.

Let $G/N = \langle gN \rangle$. Every $x \in G$ has $xN = g^i N$ for some integer $i$, so $x = g^i n$ with $n \in N$. Let $x = g^i n$ and $y = g^j m$ with $n, m \in N$. Since $n$ and $m$ are central,

$$xy = g^i n g^j m = g^i g^j n m = g^{i+j} nm, \qquad yx = g^j m g^i n = g^{j+i} mn ,$$

and $nm = mn$ because $n$ is central. So $xy = yx$.

**Techniques.** [[tech.work-in-a-quotient]].

**Where else.** [[grp.cosets.cyclic-over-central]], which is this statement; [[grp.cosets.quotient-by-centre-cyclic]], the case $N = Z(G)$; [[grp.pgroups.order-p-squared]].

</details>

<!-- unit: kind=exercise id=x.tech.lift-from-a-quotient.09 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 9.** Let $G$ be a group with a normal subgroup $K$ of index $6$. True or false?

(a) $G$ has a normal subgroup of index $2$.

(b) $G$ has a subgroup of index $3$.

(c) $G$ has a normal subgroup of index $3$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Each part asks for a subgroup of a given index, and the normal subgroup $K$ has a quotient of order $6$. Index and normality survive the move, so each part becomes a question about a group of order $6$; the move answers it whenever that group has the subgroup wanted, and for (c) it points to a witness when it does not.

**Answer.** (a) True. (b) True. (c) False.

(a) $G/K$ has order $6$, so by Cauchy's theorem ([[grp.actions.cauchy]]) it has an element of order $3$; the subgroup it generates has index $2$ in $G/K$, so it is normal ([[grp.cosets.index-two-normal]]). Its preimage is a normal subgroup of $G$ of index $2$ ([[grp.homs.correspondence]], parts 4 and 5).

(b) By Cauchy's theorem $G/K$ has an element of order $2$; the subgroup it generates has index $3$, and so does its preimage.

(c) $G = S_3$ with $K = \lbrace e \rbrace$. A normal subgroup of index $3$ would have order $2$, and none of the three subgroups of order $2$ is normal: for instance $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3)$. Here the move gives no normal subgroup of index $3$ because $G/K \cong S_3$ has no normal subgroup of order $2$, and with $K$ trivial every subgroup contains $K$. Another witness is $S_4$ with $K = V_4$: the normal subgroups of $S_4$ are $\lbrace e \rbrace$, $V_4$, $A_4$ and $S_4$, of indices $24, 6, 2, 1$.

**Techniques.** [[tech.lift-from-a-quotient]] in all three parts; in (c) it is followed by a witness.

**Where else.** [[grp.sylow.order-pq]], on the two groups of order $6$; [[tech.lift-from-a-quotient.eg-maximal-subgroups-of-a-solvable-group]]; [[grp.homs.correspondence]].

</details>

<!-- unit: kind=exercise id=x.tech.lift-from-a-quotient.10 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 10.** The following argument claims: *if $A$ is a finite abelian group and $p$ a prime dividing $\lvert A \rvert$, then $A$ has an element of order $p$.* The claim is true; exactly one step of the argument is wrong. Which one, and why?

1. We use strong induction on $\lvert A \rvert$. Since $p$ divides $\lvert A \rvert$, $A$ is not trivial; let $a \in A$ with $a \ne e$.
2. If $p$ divides the order of $a$, then $a^{\lvert a \rvert / p}$ has order $p$, and we are done.
3. Otherwise $p$ does not divide $\lvert a \rvert$. Let $N = \langle a \rangle$; it is normal, since $A$ is abelian, and $A/N$ is an abelian group of order $\lvert A \rvert / \lvert a \rvert$, which is smaller than $\lvert A \rvert$ and divisible by $p$.
4. By the induction hypothesis, $A/N$ has an element $bN$ of order $p$.
5. The order of $b$ equals the order of $bN$, so $b$ has order $p$.
6. So $A$ has an element of order $p$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The argument passes to a quotient and brings something back from it; what it brings back is an element, and the move lifts subgroups, not elements. The step where an element of $A/N$ is turned into an element of $A$ of the same order is the step to suspect.

**Answer.** Step 5. The order of $bN$ divides the order of $b$ ([[grp.cosets.order-in-quotient]]); it need not equal it.

For instance, take $A = C_{12} = \lbrace 0, \dots, 11 \rbrace$ under addition, $p = 2$ and $a = 4$, of order $3$, so $N = \lbrace 0, 4, 8 \rbrace$ and $A/N$ has order $4$. The coset $2 + N = \lbrace 2, 6, 10 \rbrace$ has order $2$ in $A/N$, and its representative $b = 2$ has order $6$. Steps 1 to 4 and 6 are correct. The repair is to replace step 5 by: $p$ divides the order of $bN$, which divides the order of $b$, so $p$ divides $\lvert b \rvert$, and step 2 applied to $b$ gives an element $b^{\lvert b \rvert / p}$ of order $p$. Here $b^{\lvert b \rvert/p}$ is $3 \cdot 2 = 6$, of order $2$.

**Techniques.** [[tech.induct-on-the-order]] is the frame of the argument; the repair takes a power, as in step 2.

**Where else.** [[grp.abelian.cauchy-abelian]], which is this statement; [[tech.lift-from-a-quotient.false-lift-an-element-of-the-same-order]]; [[grp.cosets.order-in-quotient]].

</details>

<!-- unit: kind=exercise id=x.tech.lift-from-a-quotient.11 form=order-lines marking=rule level=3 check=attacked,script -->
**Exercise 11.** Let $G$ be a finite group and $N$ a normal subgroup with $N \ne G$. The lines below, put in an order that gives a proof and with every line that is false or not used removed, prove that $\Phi(G)N$ is a subgroup of $G$ containing $N$ and that $\Phi(G)N/N \le \Phi(G/N)$. Give an order of the lines by their numbers, and say which lines are removed.

- **(1)** $\Phi(G) N \le M$, since $\Phi(G)$ and $N$ both lie in the subgroup $M$; taking images in $G/N$, $\Phi(G)N/N \le M/N = \overline{M}$.
- **(2)** Conversely, every maximal subgroup of $G/N$ is $M/N$ for a maximal subgroup $M$ of $G$, so $\Phi(G/N) \le \Phi(G)N/N$.
- **(3)** Let $\overline{M}$ be a maximal subgroup of $G/N$; there is one, since $G/N$ is finite and not trivial. Let $M$ be its preimage in $G$.
- **(4)** $\Phi(G)N$ is a subgroup of $G$ containing $N$, because $N$ is normal.
- **(5)** Since $\overline{M}$ was any maximal subgroup of $G/N$, the subgroup $\Phi(G)N/N$ lies in their intersection, which is $\Phi(G/N)$.
- **(6)** $\Phi(G) \le M$, since $M$ is one of the maximal subgroups whose intersection is $\Phi(G)$.
- **(7)** Every maximal subgroup of $G$ contains $N$, so $N \le \Phi(G)$.
- **(8)** $M$ contains $N$, and $M$ is a maximal subgroup of $G$: a subgroup $L$ with $M < L < G$ would contain $N$, and $L/N$ would lie strictly between $\overline{M}$ and $G/N$.

<details>
<summary>Solution</summary>

*How the choice could be made.* $\Phi$ is defined through maximal subgroups, and the maximal subgroups of $G/N$ are the images of the maximal subgroups of $G$ that contain $N$: the move carries maximality across. Line 8 makes the move; line 2 claims more than the move gives, since a maximal subgroup of $G$ need not contain $N$.

**Answer.** Any of 4, 3, 8, 6, 1, 5; 3, 4, 8, 6, 1, 5; 3, 8, 4, 6, 1, 5; 3, 8, 6, 4, 1, 5. Lines 2 and 7 are removed, both being false.

*Why these orders.* Line 3 introduces $\overline{M}$ and $M$, so it comes before lines 8, 6, 1 and 5. Line 8 shows $M$ is maximal, which line 6 needs; line 1 needs $N \le M$ (line 8), $\Phi(G) \le M$ (line 6) and that $\Phi(G)N$ is a subgroup containing $N$ (line 4); line 5 reads off line 1. Line 4 mentions neither $\overline{M}$ nor $M$, so it can stand anywhere before line 1, and these four places give the four orders.

*Why lines 2 and 7 are false.* Let $G$ be the group of maps $x \mapsto \alpha x + \beta$ of $\mathbb{F}_5$, of order $20$, and $N$ its normal subgroup of translations $x \mapsto x + \beta$, of order $5$. The stabilisers of the five points of $\mathbb{F}_5$ have order $4$ and are maximal subgroups of $G$ that do not contain $N$, against line 7. The intersection of all the maximal subgroups is trivial, so $\Phi(G) = \lbrace e \rbrace$, while $G/N$ is cyclic of order $4$, so $\Phi(G/N)$ has order $2$; against the conclusion of line 2 ([[grp.nilpotent.false-frattini-of-quotient-equality]]). The premise of line 2 is true, by the argument of line 8; the inference is not. $\Phi(G/N)$ is the image of the intersection of the maximal subgroups of $G$ that contain $N$, and that intersection can be larger than $\Phi(G)N$, because the maximal subgroups that do not contain $N$ are left out of it.

**Techniques.** [[tech.lift-from-a-quotient]].

**Where else.** [[grp.nilpotent.frattini-of-quotient]], which is this statement; [[tech.lift-from-a-quotient.eg-maximal-subgroups-of-a-p-group]]; [[grp.pgroups.maximal-subgroups-containing-a-subgroup]].

</details>

<!-- unit: kind=exercise id=x.tech.lift-from-a-quotient.12 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 12.** Let $N \trianglelefteq G$ with $G$ finite. True or false?

(a) If $N$ and $G/N$ are $p$-groups for the same prime $p$, then $G$ is a $p$-group.

(b) If $N$ and $G/N$ are abelian, then $G$ is abelian.

(c) If $N$ and $G/N$ are cyclic, then $G$ is cyclic.

<details>
<summary>Solution</summary>

*How the choice could be made.* Each part asks whether a property of $G$ follows from the same property of $N$ and of $G/N$. Nothing is to be found: there is no subgroup of a given order or index to lift. Such a property passes to $G$ when it can be measured by orders, and otherwise a small group is the first place to look for a witness.

**Answer.** (a) True. (b) False. (c) False.

(a) By Lagrange's theorem $\lvert G \rvert = \lvert N \rvert \cdot \lvert G/N \rvert$ ([[grp.cosets.lifting-from-quotient]]), a product of two powers of $p$, so $G$ is a $p$-group ([[grp.pgroups.p-group-iff-prime-power-order]]).

(b) $G = S_3$, $N = A_3$: $N$ is cyclic of order $3$, $G/N$ has order $2$, both are abelian, and $S_3$ is not.

(c) $G = V_4 = C_2 \times C_2$ and $N = C_2 \times \lbrace 0 \rbrace$: $N$ and $G/N$ have order $2$ and are cyclic, while $V_4$ has no element of order $4$. The witness $S_3$ of (b) serves here too.

**Techniques.** [[tech.assemble-from-normal-subgroup-and-quotient]] in (a); [[tech.search-the-small-groups-first]] in (b) and (c).

**Where else.** [[grp.solvable.closure-properties]], where solvability is assembled in the same way; [[grp.cosets.false-abelian-by-abelian]]; [[grp.cosets.lifting-from-quotient]].

</details>

<!-- unit: kind=exercise id=x.tech.lift-from-a-quotient.13 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 13.** Let $G$ be a finite solvable group with $G \ne \lbrace e \rbrace$. Show that $G$ has a normal subgroup of prime index.

<details>
<summary>Solution</summary>

*How the choice could be made.* A normal subgroup of a given kind of index is wanted, and index and normality both survive the move. No normal subgroup is named, so one has to be found whose quotient is understood. In a solvable group the derived subgroup $G'$ is proper, and $G/G'$ is abelian: there, subgroups of every index exist and all are normal.

$G'$ is the subgroup generated by the commutators $aba^{-1}b^{-1}$ ([[grp.solvable.derived-subgroup]]). If $G' = G$, then every term of the derived series is $G$, and since $G \ne \lbrace e \rbrace$ the series never reaches $\lbrace e \rbrace$, so $G$ is not solvable ([[grp.solvable.derived-series]]). Hence $G' < G$. The quotient $G/G'$ is abelian ([[grp.solvable.abelian-quotient-criterion]]) and not trivial. Let $p$ be a prime dividing $\lvert G/G' \rvert$. By the converse of Lagrange's theorem for abelian groups ([[grp.abelian.converse-of-lagrange]]), $G/G'$ has a subgroup $\overline{X}$ of order $\lvert G/G' \rvert / p$, that is of index $p$, and it is normal because $G/G'$ is abelian. Its preimage $X$ is a normal subgroup of $G$ with $[G : X] = [G/G' : \overline{X}] = p$ ([[grp.homs.correspondence]]).

For example, $S_4' = A_4$, of index $2$; and $A_4' = V_4$, with $A_4/V_4$ of order $3$, so $X = V_4$, of index $3$. For a non-solvable group the conclusion can fail: $A_5$ is simple and not of prime order, so it has no normal subgroup of prime index.

**Techniques.** [[tech.abelianise]], then [[tech.lift-from-a-quotient]].

**Where else.** [[grp.solvable.maximal-normal-prime-index]], which contains this statement; [[grp.solvable.solvable-simple-is-prime-order]]; [[tech.lift-from-a-quotient.eg-maximal-subgroups-of-a-solvable-group]].

</details>

<!-- unit: kind=exercise id=x.tech.lift-from-a-quotient.14 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 14.** The group $\mathrm{SL}_2(\mathbb{F}_3)$ of $2 \times 2$ matrices of determinant $1$ over $\mathbb{F}_3$ has order $24$. It has one element of order $1$, one of order $2$ (namely $-I$), six of order $4$, eight of order $3$ and eight of order $6$, and its elements of orders $1$, $2$ and $4$ form a normal subgroup $Q$ isomorphic to $Q_8$. Find a subgroup of order $12$, or show that there is none.

<details>
<summary>Solution</summary>

*How the choice could be made.* A subgroup of a given order is wanted and a normal subgroup $Q$ is given, which invites the move. But $12$ is not a multiple of $8$, so a subgroup of order $12$ cannot contain $Q$; above $Q$ the move finds only the orders $8$ and $24$. A subgroup of order $12$ would have index $2$, and that gives a lot of information about which elements it contains: count them.

**Answer.** There is none.

Suppose $H$ is a subgroup of order $12$. It has index $2$, so it is normal ([[grp.cosets.index-two-normal]]) and $G/H$ has order $2$; each element $y$ of order $3$ maps to an element of $G/H$ whose order divides both $3$ and $2$, so $y \in H$. So $H$ contains all eight elements of order $3$. Next, $\lvert HQ \rvert = \lvert H \rvert \lvert Q \rvert / \lvert H \cap Q \rvert \le 24$ ([[grp.cosets.product-formula]]), so $\lvert H \cap Q \rvert \ge 4$; and $\lvert H \cap Q \rvert$ divides $8$ and $12$, so it is $4$. The eight elements of order $3$ and the four elements of $H \cap Q$ are twelve different elements, so they are all of $H$; in particular $H$ has no element of order $6$.

$H \cap Q$ has order $4$ and lies in $Q$, which has only one element of order $2$, so $H \cap Q = \langle x \rangle$ with $x$ of order $4$. Let $y \in H$ have order $3$. The subgroup $H \cap Q$ is normal in $H$, because $Q$ is normal in $G$, so $y x y^{-1}$ is an element of order $4$ of $\langle x \rangle$: it is $x$ or $x^{-1}$. If $yxy^{-1} = x^{-1}$, then conjugating three times gives $y^3 x y^{-3} = x^{-1}$; but $y^3 = e$, so $x = x^{-1}$, which is false for an element of order $4$. So $x$ and $y$ commute. Then $(xy)^2 = x^2 y^2$ is the product of the commuting elements $x^2 = -I$, of order $2$, and $y^2$, of order $3$, so it has order $6$ ([[grp.foundations.commuting-coprime-orders]]); and it lies in $H$. This contradicts the count above. So $\mathrm{SL}_2(\mathbb{F}_3)$ has no subgroup of order $12$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** [[grp.zoo.sl2-f3]]; [[grp.permutations.a4-no-subgroup-of-order-6]], another group with no subgroup of index $2$ for a counting reason; [[grp.cosets.index-two-contains-squares]].

</details>

<!-- unit: kind=exercise id=x.tech.lift-from-a-quotient.15 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 15.** Let $G$ be a finite group, $N \trianglelefteq G$, and $d$ a divisor of $[G : N]$. Let $a_d$ be the number of subgroups of $G$ of order $d \lvert N \rvert$, and $b_d$ the number of subgroups of $G/N$ of order $d$.

(a) Compute $a_d$ and $b_d$ for every $d$ when $G = S_4$, $N = V_4$, and when $G = D_4$, $N = Z(D_4)$.

(b) State and prove an inequality between $a_d$ and $b_d$, and say exactly when it is an equality.

(c) Find a condition on $N$ alone that forces $a_d = b_d$ for every $d$, and prove it.

<details>
<summary>Solution</summary>

*How the choice could be made.* $b_d$ counts subgroups of the quotient, and their preimages are subgroups of $G$ of order $d \lvert N \rvert$: the move gives a map from the things counted by $b_d$ to the things counted by $a_d$. What remains is to see what it misses.

(a) For $S_4$ and $V_4$, with $S_4/V_4 \cong S_3$ ([[grp.zoo.s4-subgroups]]):

- $d = 1$: $a_1 = 7$ (the subgroups of order $4$ of $S_4$: $V_4$, three cyclic ones generated by $4$-cycles, and three more copies of $V_4$ such as $\lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$), $b_1 = 1$;
- $d = 2$: $a_2 = 3$ (the three subgroups of order $8$), $b_2 = 3$;
- $d = 3$: $a_3 = 1$ ($A_4$), $b_3 = 1$;
- $d = 6$: $a_6 = b_6 = 1$.

For $D_4$ and $Z = \lbrace e, r^2 \rbrace$, with $D_4/Z \cong V_4$: $a_1 = 5$ (the five subgroups of order $2$), $b_1 = 1$; $a_2 = 3$, $b_2 = 3$; $a_4 = b_4 = 1$.

(b) *Conjecture and proof: $a_d \ge b_d$, with equality exactly when every subgroup of $G$ of order $d \lvert N \rvert$ contains $N$.* By the correspondence theorem ([[grp.homs.correspondence]]), taking preimages is an injective map from the subgroups of $G/N$ to the subgroups of $G$, and it sends a subgroup of order $d$ to one of order $d \lvert N \rvert$. Its image is the set of subgroups of order $d \lvert N \rvert$ that contain $N$. So $b_d$ counts those, and $a_d - b_d$ is the number of subgroups of order $d \lvert N \rvert$ that do not contain $N$. In (a), the difference is $6$ for $S_4$ with $d = 1$ (six subgroups of order $4$ other than $V_4$) and $4$ for $D_4$ with $d = 1$ (the four subgroups of order $2$ generated by reflections), and $0$ otherwise.

(c) *Conjecture and proof: if $\lvert N \rvert$ and $[G : N]$ are coprime, then $a_d = b_d$ for every $d$.* Let $H$ have order $d \lvert N \rvert$. Since $N$ is normal, $HN$ is a subgroup ([[grp.cosets.subgroup-times-normal]]) of order $\lvert H \rvert \lvert N \rvert / \lvert H \cap N \rvert = d \lvert N \rvert t$, where $t = \lvert N \rvert / \lvert H \cap N \rvert$. By Lagrange's theorem this divides $\lvert G \rvert = \lvert N \rvert [G : N]$, so $dt$ divides $[G : N]$, and in particular $t$ divides $[G : N]$. But $t$ divides $\lvert N \rvert$, which is coprime to $[G : N]$. So $t = 1$, that is $H \cap N = N$, and $N \le H$. By (b), $a_d = b_d$. A normal subgroup whose order is coprime to its index is a normal Hall subgroup ([[grp.solvable.hall-subgroup]]). For instance $A_3$ in $S_3$, $V_4$ in $A_4$, and the translations in the group of order $20$ of maps $x \mapsto \alpha x + \beta$ of $\mathbb{F}_5$ satisfy it, and the check script confirms the equalities there.

*What else a reader might find.* The condition in (c) is not necessary for a single $d$: in both examples of (a) the equality holds for every $d > 1$, though $\lvert N \rvert$ and the index are not coprime in either example. In $D_4$ it holds for $d > 1$ because every subgroup of order $4$ or $8$ contains the centre, since $Z \le \Phi(D_4)$. And the case $d = 1$ alone asks whether $N$ is the only subgroup of its order, which holds for a normal Hall subgroup ([[grp.solvable.normal-hall-subgroup-unique]]).

**Techniques.** [[tech.lift-from-a-quotient]]; [[tech.tabulate-and-guess]] in (a) and (b).

**Where else.** [[grp.solvable.normal-hall-subgroup-unique]]; [[tech.lift-from-a-quotient.eg-subgroups-above-the-centre-of-d6]], where all subgroups of order $4$ contain the centre; [[grp.sylow.containment]].

</details>

## Where it lives

The move is [[tech.lift-from-a-quotient]] in the registry. Places where it is used, or where the plan of the library calls for it:

- **Its theorem.** [[grp.homs.correspondence]] and [[grp.homs.correspondence-for-surjections]], with the third isomorphism theorem [[grp.homs.third-isomorphism]]; in lattice language [[grp.order.correspondence-lattice-isomorphism]] and [[grp.order.order-isomorphism]], with the example [[grp.order.eg-correspondence-in-d4]] and the first worked instance; the maximal subgroups of $\mathbb{Z} \times \mathbb{Z}$ in [[grp.order.eg-maximal-subgroups-of-z-squared]].
- **Simple quotients and series.** [[grp.homs.maximal-normal-subgroup]] and [[grp.homs.simple-group]] (Problem 1); [[grp.series.maximal-normal-subgroup]]; [[grp.series.composition-series-through-a-normal-subgroup]] (the second worked instance).
- **Subgroups of given orders.** [[grp.pgroups.subgroups-of-every-order]], in both its proofs [[grp.pgroups.subgroups-of-every-order.proof-quotient-by-central-element]] and [[grp.pgroups.subgroups-of-every-order.proof-through-the-whole-centre]]; [[grp.pgroups.abelian-subgroups-of-every-order]]; [[grp.pgroups.normal-subgroups-around-a-normal-subgroup]] and [[grp.pgroups.central-chain]] (Problem 3); [[grp.abelian.converse-of-lagrange]], through [[grp.abelian.converse-of-lagrange.proof-quotient-and-pull-back]], and [[grp.abelian.intermediate-subgroups]] (Exercise 3); [[grp.abelian.clt-groups]] (Exercise 5); [[grp.homs.eg-induct-through-a-normal-subgroup-of-prime-order]].
- **Sylow subgroups.** [[grp.sylow.existence]], in [[grp.sylow.existence.proof-class-equation-induction]] (the third worked instance).
- **Maximal subgroups and Frattini subgroups.** [[grp.pgroups.maximal-subgroups]] (the fourth worked instance); [[grp.solvable.maximal-subgroup-prime-power-index]] (the fifth); [[grp.nilpotent.maximal-subgroups-normal]] (Exercise 7); [[grp.nilpotent.frattini-of-quotient]] (Exercise 11); [[grp.solvable.maximal-normal-prime-index]] (Exercise 13).
- **The rationals.** [[grp.zoo.q-mod-z-torsion]] (Problem 2).
- **In this lesson.** Problems 1 to 3; the five worked instances; Exercises 1, 3, 5, 7, 9, 11, 13 and 15. It is tempting and is not what is needed in Exercises 2, 4, 6, 8, 10, 12 and 14; in Exercise 6 it does give a normal subgroup, but not a Sylow subgroup, and it settles the variant in which $N$ is a $p$-group.

## Check record

**Attack, 10 December 2026.** The mathematical review re-derived the correspondence arguments, checked the counterexamples and their small-order bounds, and reviewed the exercise solutions. [SageMath checks](../audit/cas/sage/lift-from-a-quotient.py) independently enumerate small groups, subgroup orders, maximal subgroups, and quotient and preimage examples.

**Script.** `checks/lift-from-a-quotient.py` runs in about a second and prints one line for each unit it checks, and one line for each of the three opening problems and for the Near techniques section, which are not units. It builds each finite group concretely (permutations, dihedral and dicyclic groups from their multiplication rules, affine maps of $\mathbb{F}_5$ and $\mathbb{F}_7$, $2 \times 2$ matrices over $\mathbb{F}_3$, direct and semidirect products), lists all subgroups by closing up joins of cyclic subgroups, and builds quotients from cosets and preimages as unions of cosets. It never uses the correspondence theorem: subgroups above $N$ and subgroups of $G/N$ are listed separately and compared. It also checks that the five groups of order $8$ and the five of order $12$ it builds are pairwise non-isomorphic, by a brute-force search for isomorphisms.

**Units marked `script`, and what is asserted.**

- [[tech.lift-from-a-quotient.eg-subgroups-above-the-centre-of-d6]]: $\lvert Z(D_6) \rvert = 2$; $D_6/Z \cong S_3$; the six subgroups above $Z$ as listed, with their orders, indices and normality matching those of their images; the three of order $4$ conjugate; $16$ subgroups in all; every subgroup of order $4$ contains $Z$.
- [[tech.lift-from-a-quotient.eg-composition-series-through-a-normal-subgroup]]: the chain $S_4 > A_4 > V_4 > C_2 > \lbrace e \rbrace$ with each term normal in the one before and factors of orders $2, 3, 2, 2$; and, as instances of the general step, that every pair $\overline{K} \trianglelefteq \overline{H}$ in $G/N$ lifts to $K \trianglelefteq H$ with isomorphic factors, for every normal $N$ in $S_4$, $D_4$, $A_4$, $D_6$ and the dicyclic group of order $12$.
- [[tech.lift-from-a-quotient.eg-sylow-from-a-central-element]]: the example in $C_3 \times S_3$; the lifting step for every central element of prime order and every subgroup of the right order of the quotient, in seven groups; $Z(S_3)$ trivial.
- [[tech.lift-from-a-quotient.eg-maximal-subgroups-of-a-p-group]]: every maximal subgroup normal of index $p$, and the maximal subgroups above each normal $N$ equal to the preimages of the maximal subgroups of $G/N$, in thirteen groups of order $8$, $9$, $16$ and $27$; the $D_4$ example.
- [[tech.lift-from-a-quotient.eg-maximal-subgroups-of-a-solvable-group]]: the eight maximal subgroups of $S_4$ and the case split at $V_4$; prime power indices, and $[G : M] = \lvert N \rvert$ for every minimal normal $N$ not in $M$, in eight solvable groups.
- The three false statements: each witness; for the first, that $C_4$ is the only witness of order at most $4$, and the cosets in $Q_8$; for the second, all three forms in $Q_8$ and that no other group of order at most $8$ is a witness to the first form; for the third, that no group of order $4$, $8$ or $12$ other than $A_4$ is a witness, and that the core of $\langle (1\,2\,3) \rangle$ in $A_4$ is trivial.
- Exercise 1: the ten subgroups above $N$ in $C_5 \times D_4$, their orders and the six normal ones. Exercise 2: a subgroup of order $6$, and $n_3 \in \lbrace 1, 4 \rbrace$ with a normaliser of order $6$ when $n_3 = 4$, in each of the $25$ groups of order $24$ that the script builds (the $22$ products $C_3 \rtimes H$ with $H$ of order $8$ acting through $\pm 1$, some of them isomorphic, and $S_4$, $\mathrm{SL}_2(\mathbb{F}_3)$ and $C_2 \times A_4$); the normaliser in $S_4$. Exercise 3: the intermediate subgroups in four abelian groups, and the example. Exercise 4: the orders $3$, $6$, $12$ and the element $g^4$ for every normal subgroup of order $4$ in eleven groups, and the examples in $C_{12}$. Exercise 5: all $22$ semidirect products $C_7 \rtimes H$, $H$ of order $8$ acting through $\pm 1$, have a unique subgroup of order $7$ and subgroups of all eight orders; the group $\mathbb{F}_8 \rtimes C_7$ has eight Sylow $7$-subgroups, $48$ elements of order $7$ and no subgroup of order $14$ or $28$. Exercise 6: the witness $S_3$, and the variant with $N$ a $p$-group in eight groups. Exercise 7: prime index of every normal maximal subgroup in $23$ groups; $S_3$ and $D_4$. Exercise 8: the comparison of $C_6$ and $S_3$, and the statement in nine groups. Exercise 9: (a) and (b) for every normal subgroup of index $6$ in eight groups, (c) in $S_3$ and $S_4$. Exercise 10: the coset $2 + N$ in $C_{12}$. Exercise 11: the inclusion in thirteen groups, with equality when $N \le \Phi(G)$; the group of order $20$; and that exactly four orders of lines 1, 3, 4, 5, 6, 8 respect the dependencies stated in the solution. Exercise 12: the witnesses. Exercise 13: $G'$ proper and a normal subgroup of prime index above it in eleven solvable groups; $A_5$ perfect and simple. Exercise 14: the element orders of $\mathrm{SL}_2(\mathbb{F}_3)$, $Q$ normal and isomorphic to $Q_8$, no subgroup of order $12$, and that elements of orders $3$ and $4$ never commute. Exercise 15: the tables in (a); $a_d \ge b_d$ for every normal subgroup in eleven groups, with equality when $N$ is a normal Hall subgroup.

**Not checked by the script.** The arguments themselves, and the general statements of which the script checks instances; the completeness of the lists of small groups taken from the classification ([[grp.classification.order-up-to-7]], [[grp.classification.order-8]], [[grp.classification.order-12]]); Problem 2 beyond denominators up to $60$.
