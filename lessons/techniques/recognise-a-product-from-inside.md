---
id: lesson.tech.recognise-a-product-from-inside
title: Recognise a product from inside
technique: tech.recognise-a-product-from-inside
state: draft
near:
  - tech.trap-a-commutator-in-two-normal-subgroups
  - tech.multiply-by-a-normal-subgroup
  - tech.split-with-a-section
  - tech.classify-actions-up-to-equivalence
  - tech.map-into-a-product-by-components
  - tech.argue-one-prime-at-a-time
checks:
  scripts: [checks/recognise-a-product-from-inside.py]
  attack: {date: 2026-12-04, objections: 0, open: 0}
---

# Recognise a product from inside

Throughout, groups are written multiplicatively with identity $e$, permutations are composed from right to left, and $D_n$ is the dihedral group of order $2n$. For subgroups $N$ and $H$ of a group $G$, the set $NH$ consists of the products $nh$ with $n \in N$ and $h \in H$.

## Three problems first

Try each problem before opening its solution.

**Problem 1.** Show that every group of order $35$ is cyclic.

<details>
<summary>Solution</summary>

Let $G$ be a group of order $35 = 5 \cdot 7$, and write $n_5$ and $n_7$ for the numbers of its Sylow $5$-subgroups and Sylow $7$-subgroups. By [[grp.sylow.counting]], $n_5$ divides $7$ and $n_5 \equiv 1 \pmod 5$. The divisors of $7$ are $1$ and $7$, and $7 \equiv 2 \pmod 5$, so $n_5 = 1$. In the same way $n_7$ divides $5$ and $n_7 \equiv 1 \pmod 7$, and $5 \not\equiv 1 \pmod 7$, so $n_7 = 1$. A Sylow subgroup that is the only one for its prime is normal ([[grp.sylow.normal-iff-unique]]). So $G$ has a normal subgroup $P$ of order $5$ and a normal subgroup $Q$ of order $7$.

*They meet only in $e$.* The intersection $P \cap Q$ is a subgroup of $P$ and of $Q$, so its order divides $5$ and $7$ ([[grp.cosets.lagrange]]), and is $1$.

*Their product is $G$.* By [[grp.cosets.product-formula]], $|PQ| = |P||Q| / |P \cap Q| = 35$, so $PQ = G$.

*Elements of $P$ commute with elements of $Q$.* Let $x \in P$ and $y \in Q$, and put $c = x y x^{-1} y^{-1}$. Read as $x\,(y x^{-1} y^{-1})$, it is a product of two elements of $P$, because $P$ is normal. Read as $(x y x^{-1})\,y^{-1}$, it is a product of two elements of $Q$, because $Q$ is normal. So $c \in P \cap Q$, which gives $c = e$ and $xy = yx$.

*So $G$ is isomorphic to $P \times Q$.* Define $\mu \colon P \times Q \to G$ by $\mu(x, y) = xy$. It is a homomorphism: $\mu(x x', y y') = x x' y y' = x y x' y'$, since $x'$ and $y$ commute. It is onto because $PQ = G$. It is injective because $xy = e$ gives $x = y^{-1} \in P \cap Q$, so $x = e$ and $y = e$. (This is [[grp.products.internal-direct-product]].)

*So $G$ is cyclic.* Groups of prime order are cyclic, so $P = \langle x \rangle$ and $Q = \langle y \rangle$. The elements $x$ and $y$ commute and have the coprime orders $5$ and $7$, so $xy$ has order $35$ ([[grp.foundations.commuting-coprime-orders]]) and $G = \langle xy \rangle$.

</details>

**Problem 2.** In the symmetric group $S_4$ let $V = \lbrace e,\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3) \rbrace$, which is a normal subgroup ([[grp.permutations.klein-four-in-s4]]). Show that the quotient $S_4 / V$ is isomorphic to $S_3$.

<details>
<summary>Solution</summary>

Let $H$ be the set of permutations in $S_4$ that fix the point $4$. It is a subgroup, and its elements are the permutations of the points $1, 2, 3$, so $H$ is isomorphic to $S_3$ and has $6$ elements.

*$V$ and $H$ meet only in $e$.* Each of the three elements of $V$ other than $e$ moves every point, so none of them fixes $4$.

*Their product is $S_4$.* By [[grp.cosets.product-formula]], $|VH| = |V||H| / |V \cap H| = 4 \cdot 6 = 24 = |S_4|$, so $VH = S_4$. The factors can be found directly. Given $g \in S_4$, exactly one element $v$ of $V$ sends $4$ to $g(4)$: the elements $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$ send $4$ to $4, 3, 2, 1$ in turn. Then $h = v^{-1} g$ fixes $4$, and $g = vh$.

*The quotient.* Let $\pi \colon S_4 \to S_4/V$ be the quotient map, and restrict it to $H$. The restriction is a homomorphism with kernel $H \cap V = \lbrace e \rbrace$, so it is injective. It is onto: every $g$ is $vh$ with $v \in V$ and $h \in H$, and $\pi(vh) = \pi(v)\pi(h) = \pi(h)$. So $\pi$ restricts to an isomorphism from $H$ onto $S_4/V$, and $S_4/V$ is isomorphic to $H$, which is isomorphic to $S_3$. (This is [[grp.permutations.s4-modulo-v4]].)

Here $H$ is not normal in $S_4$: conjugating $(1\,2)$, which fixes $4$, by $(1\,4)$ gives $(2\,4)$, which does not. So this time the elements of the two subgroups do not all commute, and $S_4$ is not the direct product of $V$ and $H$.

</details>

**Problem 3.** Let $n$ be odd. Show that the group $\operatorname{GL}_n(\mathbb{R})$ of invertible real $n \times n$ matrices is isomorphic to $\operatorname{SL}_n(\mathbb{R}) \times \mathbb{R}^{\times}$, where $\operatorname{SL}_n(\mathbb{R})$ is the group of matrices of determinant $1$ and $\mathbb{R}^{\times}$ is the group of non-zero real numbers under multiplication.

<details>
<summary>Solution</summary>

Write $G = \operatorname{GL}_n(\mathbb{R})$ and $S = \operatorname{SL}_n(\mathbb{R})$, and let $Z$ be the set of matrices $\lambda I$ with $\lambda \ne 0$, where $I$ is the identity matrix. The map $\lambda \mapsto \lambda I$ is an isomorphism from $\mathbb{R}^{\times}$ onto $Z$.

*Both are normal.* $S$ is the kernel of the determinant, a homomorphism from $G$ to $\mathbb{R}^{\times}$, so $S$ is normal ([[grp.homs.kernel-normal]]). Each $\lambda I$ commutes with every matrix, so $A (\lambda I) A^{-1} = \lambda I$ for all $A \in G$, and $Z$ is normal.

*They meet only in $I$.* If $\lambda I \in S$ then $\lambda^n = \det(\lambda I) = 1$. Since $n$ is odd, the function $\lambda \mapsto \lambda^n$ is strictly increasing on the real line, so it takes the value $1$ only at $\lambda = 1$.

*Their product is $G$.* Let $A \in G$ and put $d = \det A \ne 0$. Since $n$ is odd, $d$ has a real $n$-th root $\lambda$, and $\lambda \ne 0$. Then $\det(\lambda^{-1} A) = \lambda^{-n} d = 1$, so $A = (\lambda^{-1} A)(\lambda I)$ lies in $SZ$.

*The isomorphism.* $S$ and $Z$ are normal subgroups of $G$ that meet only in the identity and have product $G$. The argument of the last three paragraphs of Problem 1 applies word for word (elements of $Z$ commute with all matrices, so the commutator step is not even needed), and $(B, \lambda I) \mapsto \lambda B$ is an isomorphism $S \times Z \to G$.

For even $n$ both checks fail: $-I$ lies in $S \cap Z$, and a matrix of negative determinant is not in $SZ$, because $\det(\lambda B) = \lambda^n > 0$ for $B \in S$.

</details>

**What did the three solutions share?** One problem counts, one computes with permutations, one solves an equation in real numbers. Say what the common plan was before reading on.

<details>
<summary>Answer</summary>

None of the three builds a map from $G$ to some outside group. Each names two subgroups inside $G$, one of them normal, and checks two things: the subgroups meet only in the identity, and their product is all of $G$. From those two checks everything follows: each element of $G$ factorises in exactly one way, the second subgroup is a copy of the quotient by the first (Problem 2), and when the second subgroup is normal as well, $G$ is isomorphic to the direct product of the two (Problems 1 and 3).

What differs is how the two checks are made. In Problem 1 the orders are coprime, and Lagrange's theorem and a count do the work. In Problem 2 the orders $4$ and $6$ are not coprime, so the intersection is found by looking at fixed points, and then a count gives the product. In Problem 3 the groups are infinite, nothing can be counted, and both checks come from solving $\lambda^n = d$.

</details>

## The move

Let $N$ be a normal subgroup of $G$ and $H$ a subgroup of $G$ such that

$$N \cap H = \lbrace e \rbrace \qquad\text{and}\qquad NH = G.$$

One then says that $G$ is the *internal semidirect product* of $N$ by $H$, written $G = N \rtimes H$, and that $H$ is a *complement* of $N$ ([[grp.products.complement]]). Four things follow.

1. **Every element factorises in one way.** Each $g \in G$ is $nh$ for exactly one pair $n \in N$, $h \in H$. A factorisation exists because $NH = G$. If $nh = n'h'$ then $n'^{-1} n = h' h^{-1}$ lies in $N \cap H$, so $n = n'$ and $h = h'$.
2. **The multiplication of $G$ is known.** For $n, n' \in N$ and $h, h' \in H$,
   $$(nh)(n'h') = n\,(h n' h^{-1})\,h h', \qquad\text{with } h n' h^{-1} \in N \text{ because } N \text{ is normal.}$$
   So the product in $G$ is determined by the groups $N$ and $H$ and by the automorphisms $\varphi_h \colon n \mapsto h n h^{-1}$ of $N$, one for each $h \in H$. In the language of [[grp.products.semidirect-product]], $G$ is isomorphic to the semidirect product of $N$ by $H$ for the homomorphism $h \mapsto \varphi_h$ from $H$ to $\operatorname{Aut}(N)$. This is [[grp.products.internal-semidirect-product]].
3. **$H$ is a copy of the quotient.** The map $h \mapsto hN$ is an isomorphism from $H$ onto $G/N$: its kernel is $H \cap N$, and it is onto because $nhN = hN$ for $n \in N$, as $nh = h (h^{-1} n h)$ and $h^{-1} n h \in N$ ([[grp.products.semidirect-unique-factorisation]]).
4. **The product is direct exactly when $H$ is normal as well.** If $H$ is normal, then for $n \in N$ and $h \in H$ the element $n h n^{-1} h^{-1}$ lies in $N$ (read it as $n \cdot h n^{-1} h^{-1}$) and in $H$ (read it as $n h n^{-1} \cdot h^{-1}$), so it is $e$; every $\varphi_h$ is then the identity, the formula in 2 becomes $(nh)(n'h') = (nn')(hh')$, and $(n, h) \mapsto nh$ is an isomorphism $N \times H \to G$ ([[grp.products.internal-direct-product]]). Conversely, if every $\varphi_h$ is the identity then every element of $H$ commutes with every element of $N$, so $(nh)\,h'\,(nh)^{-1} = h h' h^{-1} \in H$ for all $n \in N$ and $h, h' \in H$, and $H$ is normal.

**What you need.** Three things: that $N$ is normal, that $N \cap H = \lbrace e \rbrace$, and that $NH = G$. In a finite group the product formula $|NH| = |N||H| / |N \cap H|$ ([[grp.cosets.product-formula]]) ties the last two to the orders: any two of the statements $N \cap H = \lbrace e \rbrace$, $NH = G$ and $|N||H| = |G|$ give the third ([[grp.products.semidirect-finite-criterion]]). If $|N|$ and $|H|$ are coprime, then $N \cap H = \lbrace e \rbrace$ comes from Lagrange's theorem alone ([[grp.cosets.coprime-orders-meet-trivially]]).

**What it gives.** A description of $G$ in terms of two smaller groups and one homomorphism $H \to \operatorname{Aut}(N)$, which is trivial exactly when the product is direct. It does not say which homomorphism occurs, and it does not say whether two different homomorphisms give isomorphic groups.

**More than two factors.** For normal subgroups $H_1, \dots, H_k$, apply the move to two subgroups at a time: first to $H_1$ and $H_2$ inside $H_1 H_2$, then to $H_1 H_2$ and $H_3$ inside $H_1 H_2 H_3$, and so on. At step $j$ the condition is that $H_j$ meets the product $H_1 \cdots H_{j-1}$ only in $e$, which asks more than that $H_j$ meets each earlier $H_i$ only in $e$ ([[grp.products.internal-product-of-many]]).

## The cue

Reach for the move when a problem shows one of these.

- **Two subgroups whose orders are coprime and multiply to $|G|$, at least one of them normal.** This is how the move is met after the Sylow theorems: a unique Sylow subgroup is normal, and a Sylow subgroup for another prime meets it only in $e$.
- **A normal subgroup that is a kernel, and a subgroup on which the homomorphism is injective and has the same image.** The kernel of the determinant and the matrices $\operatorname{diag}(a, 1, \dots, 1)$; the kernel of the sign and a subgroup generated by one transposition; the translations of the plane and the isometries that fix the origin.
- **A sentence of the form "every element can be written in exactly one way as a product of one of these and one of those".** A rotation or a rotation followed by one fixed reflection; a translation after a map fixing the origin; a positive number times a sign. Unique factorisation is the first consequence of the move, so it is also the first sign that the move applies.
- **A subgroup of index $2$ and an element of order $2$ outside it.** The subgroup is normal ([[grp.cosets.index-two-normal]]), and the element generates a complement.

What looks like the cue and is not.

- **Orders that multiply to $|G|$ but are not coprime.** Then $N \cap H = \lbrace e \rbrace$ has to be checked on elements, and it can fail for every choice of $H$. In $Q_8$ the subgroup $\langle i \rangle$ has order $4$ and index $2$, and there are subgroups of order $2$, but the only one is $\lbrace 1, -1 \rbrace$, which lies inside $\langle i \rangle$ (Exercise 1).
- **A normal subgroup and a quotient that you recognise, with no subgroup in hand.** Knowing $N$ and $G/N$ does not produce a subgroup of $G$ isomorphic to $G/N$. Sometimes one can be built ([[tech.split-with-a-section]]), and sometimes none exists: $C_4$ has a normal subgroup of order $2$ with quotient of order $2$, and is not a product of two groups of order $2$.
- **Two subgroups that meet only in $e$ and whose product is $G$, neither of them normal.** In $S_4$ let $H$ be the stabiliser of the point $4$ and $K = \langle (1\,2\,3\,4) \rangle$. Then $H \cap K = \lbrace e \rbrace$ and $|H||K| = 24$, so every permutation is $hk$ in exactly one way. But neither subgroup is normal, and the multiplication rule of item 2 above is not available. Indeed $S_4$ is not a semidirect product of a group of order $6$ and a cyclic group of order $4$ in either order, because its normal subgroups have orders $1, 4, 12, 24$ and the one of order $4$ is $V$, which is not cyclic ([[grp.permutations.normal-subgroups-of-s4]]).
- **Several normal subgroups that meet in pairs only in $e$.** For three or more factors pairwise conditions are not enough ([[tech.recognise-a-product-from-inside.false-pairwise-trivial]]).

## Worked instances

The six instances run from a group where both subgroups are handed over, to groups where they must be found by counting, then defined by an equation, and last a group with no orders to count.

<!-- unit: kind=example id=tech.recognise-a-product-from-inside.eg-dihedral check=script -->
**Instance 1: the dihedral groups.** This serves [[grp.products.dihedral-as-semidirect]].

Let $n \ge 3$ and let $D_n$ be the group of symmetries of a regular $n$-gon: $n$ rotations and $n$ reflections. Let $r$ be the rotation through one $n$-th of a turn and $s$ any reflection. Put $N = \langle r \rangle$, the $n$ rotations, and $H = \lbrace e, s \rbrace$.

- $N$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]).
- $N \cap H = \lbrace e \rbrace$, because the reflection $s$ is not a rotation.
- $|NH| = n \cdot 2 / 1 = 2n$ by [[grp.cosets.product-formula]], so $NH = D_n$.

So $D_n = N \rtimes H$: every symmetry is $r^i$ or $r^i s$ for exactly one $i$ with $0 \le i < n$, and the multiplication is fixed by what conjugation by $s$ does to $r$. Conjugating a rotation by a reflection reverses its sense, so $s r s^{-1} = r^{-1}$, and the rule of the move reads $(r^i s)(r^j s) = r^{i-j}$.

The complement $H$ is not normal, since $r s r^{-1} = r^2 s \ne s$ for $n \ge 3$. That alone shows only that this pair of subgroups does not give a direct product; that $D_n$ is not isomorphic to $C_n \times C_2$ at all follows because $D_n$ is not abelian ($s r = r^{-1} s \ne r s$).

<!-- unit: kind=example id=tech.recognise-a-product-from-inside.eg-order-pq check=script -->
**Instance 2: groups of order $pq$.** This serves [[grp.sylow.order-pq]].

Let $p < q$ be primes and $G$ a group of order $pq$. The number $n_q$ of Sylow $q$-subgroups divides $p$ and is congruent to $1$ modulo $q$ ([[grp.sylow.counting]]). The divisors of $p$ are $1$ and $p$, and $1 < p < q$ rules out $p \equiv 1 \pmod q$, so $n_q = 1$ and the Sylow $q$-subgroup $Q$ is normal. Let $P$ be a Sylow $p$-subgroup.

- $Q$ is normal.
- $Q \cap P = \lbrace e \rbrace$, because its order divides the coprime numbers $q$ and $p$.
- $|QP| = qp$, so $QP = G$.

So $G = Q \rtimes P$, with $Q$ cyclic of order $q$ and $P$ cyclic of order $p$. The move has turned "a group of order $pq$" into "a homomorphism from $C_p$ to $\operatorname{Aut}(C_q)$". The group $\operatorname{Aut}(C_q)$ has order $q - 1$ ([[grp.homs.aut-of-cyclic]]), and the image of the homomorphism is a subgroup of it whose order divides $p$.

- If $p$ does not divide $q - 1$, the image is trivial, so $P$ acts trivially on $Q$, the product is direct, and $G \cong C_q \times C_p$, which is cyclic. This covers $15 = 3 \cdot 5$, since $3$ does not divide $4$.
- If $p$ divides $q - 1$, the move stops here: it says $G$ is some semidirect product of $C_q$ by $C_p$ and no more. For $21 = 3 \cdot 7$, where $3$ divides $6$, a non-abelian example is the group of the $21$ maps $x \mapsto ax + b$ of $\mathbb{Z}/7$ with $a \in \lbrace 1, 2, 4 \rbrace$: its $7$ translations form $Q$, the $3$ maps $x \mapsto ax$ form a complement $P$, and $P$ is one of $7$ subgroups of order $3$. Sorting out which homomorphisms give which groups is the business of [[tech.classify-actions-up-to-equivalence]].

<!-- unit: kind=example id=tech.recognise-a-product-from-inside.eg-order-12 check=script -->
**Instance 3: groups of order $12$.** This serves [[grp.classification.order-12]].

Let $G$ have order $12 = 4 \cdot 3$, let $T$ be a Sylow $3$-subgroup (of order $3$) and $F$ a Sylow $2$-subgroup (of order $4$). Their orders are coprime, so $T \cap F = \lbrace e \rbrace$ and $|TF| = 12$: two of the three things the move needs are free. What is not known in advance is which of the two is normal.

By [[grp.sylow.counting]], $n_3$ divides $4$ and $n_3 \equiv 1 \pmod 3$, so $n_3$ is $1$ or $4$. Suppose $n_3 = 4$. Two different subgroups of order $3$ meet only in $e$, so the four of them contain $4 \cdot 2 = 8$ elements of order $3$. That leaves $12 - 8 = 4$ elements. A Sylow $2$-subgroup has $4$ elements, none of order $3$, so it consists of exactly those four, and there is only one Sylow $2$-subgroup. Hence:

- either $n_3 = 1$, and $G = T \rtimes F$;
- or $n_3 = 4$, and then $F$ is normal and $G = F \rtimes T$.

Either way $G$ is a semidirect product of a group of order $3$ and a group of order $4$, in one order or the other, and the classification reduces to homomorphisms from a group of order $4$ to $\operatorname{Aut}(C_3)$ and from $C_3$ to the automorphism group of a group of order $4$. Among the five groups of order $12$: in $C_{12}$ and $C_6 \times C_2$ both Sylow subgroups are normal; in $D_6$ and in the non-trivial semidirect product $C_3 \rtimes C_4$, $n_3 = 1$ and there are three Sylow $2$-subgroups; in $A_4$, $n_3 = 4$ and the normal Sylow $2$-subgroup is $V$.

The disguise here is that the roles of $N$ and $H$ are not given. The count decides them.

<!-- unit: kind=example id=tech.recognise-a-product-from-inside.eg-primary-decomposition check=script -->
**Instance 4: splitting a finite abelian group over coprime factors of its order.** This serves [[grp.abelian.primary-decomposition]].

Let $G$ be a finite abelian group of order $mn$ with $\gcd(m, n) = 1$. No subgroups are in sight, so define them by equations:

$$A = \lbrace x \in G \mid x^m = e \rbrace, \qquad B = \lbrace x \in G \mid x^n = e \rbrace.$$

Because $G$ is abelian, $(xy^{-1})^m = x^m (y^m)^{-1}$, so $A$ is a subgroup, and so is $B$. Every subgroup of an abelian group is normal. Choose integers $u, v$ with $um + vn = 1$.

- $A \cap B = \lbrace e \rbrace$: if $x^m = e$ and $x^n = e$ then $x = (x^m)^u (x^n)^v = e$.
- $AB = G$: for any $x \in G$, $x = x^{vn} \cdot x^{um}$. The first factor lies in $A$, because $(x^{vn})^m = (x^{mn})^v = e$ by Lagrange's theorem, and the second lies in $B$ for the same reason.

So $G = A \times B$ internally. Here the product condition is not a count; it is the identity $um + vn = 1$ applied to exponents.

The orders come out afterwards. If a prime $\ell$ divides $|A|$, then $A$ has an element of order $\ell$ ([[grp.actions.cauchy]]), and $\ell$ divides $m$ because that element satisfies $x^m = e$. So every prime factor of $|A|$ divides $m$, and likewise every prime factor of $|B|$ divides $n$. Since $|A||B| = mn$ and $\gcd(m, n) = 1$, this forces $|A| = m$ and $|B| = n$. Repeating the splitting with the prime powers that divide $|G|$ gives the primary decomposition.

For example, in $\mathbb{Z}/12$ written additively, with $m = 4$ and $n = 3$: $A = \lbrace 0, 3, 6, 9 \rbrace$, $B = \lbrace 0, 4, 8 \rbrace$, and $1 = 1 \cdot 4 + (-1) \cdot 3$ gives $x = (-3x) + 4x$; for $x = 7$ this is $7 = 3 + 4$.

<!-- unit: kind=example id=tech.recognise-a-product-from-inside.eg-nilpotent-sylows check=none -->
**Instance 5: a finite group whose Sylow subgroups are all normal.** This serves [[grp.nilpotent.finite-characterisation]], through [[grp.nilpotent.direct-product-of-sylows]].

Let $|G| = p_1^{a_1} \cdots p_k^{a_k}$ with distinct primes $p_i$, and suppose that for each $i$ the Sylow $p_i$-subgroup $P_i$ is normal. Then $G$ is isomorphic to $P_1 \times \dots \times P_k$.

There are $k$ subgroups, not two, so apply the move repeatedly. Put $N_j = P_1 P_2 \cdots P_j$. A product of normal subgroups is a normal subgroup ([[grp.cosets.normal-intersection-and-product]]), so each $N_j$ is normal in $G$. Claim: $|N_j| = p_1^{a_1} \cdots p_j^{a_j}$ and $N_j \cong P_1 \times \dots \times P_j$. For $j = 1$ there is nothing to prove. For the step from $j - 1$ to $j$, look at the two subgroups $N_{j-1}$ and $P_j$ of $N_j = N_{j-1} P_j$:

- both are normal;
- $N_{j-1} \cap P_j = \lbrace e \rbrace$, because its order divides $|N_{j-1}| = p_1^{a_1} \cdots p_{j-1}^{a_{j-1}}$ and $|P_j| = p_j^{a_j}$, which are coprime;
- their product is $N_j$, by the definition of $N_j$.

So $N_j = N_{j-1} \times P_j$ internally, which gives $|N_j| = |N_{j-1}||P_j|$ and $N_j \cong P_1 \times \dots \times P_j$. At $j = k$ the subgroup $N_k$ has order $|G|$, so $N_k = G$.

The disguise is in the middle condition. It is tempting to check that $P_j$ meets each $P_i$ only in $e$; what the move needs is that $P_j$ meets the whole product of the earlier ones only in $e$, and it is the order of that product, known by induction, that gives it.

<!-- unit: kind=example id=tech.recognise-a-product-from-inside.eg-euclidean-plane check=script -->
**Instance 6: the isometries of the plane.** This serves [[grp.zoo.euclidean-plane]] and [[grp.products.euclidean-group]].

Let $E$ be the group of isometries of the plane $\mathbb{R}^2$, that is, of maps $f \colon \mathbb{R}^2 \to \mathbb{R}^2$ that preserve distance. Let $T$ be the subgroup of translations $\tau_v \colon x \mapsto x + v$, and $O$ the subgroup of isometries that fix the origin. One fact is taken as known: an isometry that fixes the origin is a linear map. (It is then given by an orthogonal matrix, and it is invertible.) Nothing here is finite, so no orders can be compared; each of the three conditions is checked on elements.

- $T \cap O = \lbrace e \rbrace$: the translation $\tau_v$ sends the origin to $v$, so it fixes the origin only if $v = 0$.
- $TO = E$: given $f \in E$, put $v = f(0)$. Then $\rho = \tau_{-v} f$ is an isometry fixing the origin, and $f = \tau_v \rho$. In particular every isometry is a bijection.
- $T$ is normal: let $f = \tau_v \rho$ with $\rho \in O$. Since $\rho$ is linear, $\rho \tau_w \rho^{-1}$ sends $x$ to $\rho(\rho^{-1}(x) + w) = x + \rho(w)$, so $\rho \tau_w \rho^{-1} = \tau_{\rho(w)}$. Translations commute with one another, so $f \tau_w f^{-1} = \tau_v \tau_{\rho(w)} \tau_{-v} = \tau_{\rho(w)}$, which lies in $T$.

So $E = T \rtimes O$. Every isometry is a linear isometry followed by a translation, in exactly one way; the quotient $E / T$ is isomorphic to $O$; and the multiplication rule of the move reads

$$(\tau_v \rho)(\tau_w \sigma) = \tau_{v + \rho(w)}\, \rho \sigma .$$

The product is not direct: $O$ is not normal. For the quarter turn $\rho \colon (x, y) \mapsto (-y, x)$ and $v = (1, 0)$, the conjugate $\tau_v \rho \tau_{-v}$ sends the origin to $v - \rho(v) = (1, -1)$, so it is not in $O$.

## Where it fails

<!-- unit: kind=false-statement id=tech.recognise-a-product-from-inside.false-one-normal-gives-direct check=script -->
**False: "if $N$ is a normal subgroup of $G$ and $H$ is a subgroup with $N \cap H = \lbrace e \rbrace$ and $NH = G$, then $G$ is isomorphic to $N \times H$."**

*Why it is tempting.* The map $(n, h) \mapsto nh$ from $N \times H$ to $G$ is a bijection, by unique factorisation, and for finite groups the orders agree. In the best-known uses of the move (groups of order $15$ or $35$, finite abelian groups) both subgroups are normal and the conclusion is true, so the second normality is easy to stop noticing.

*Witness.* $G = S_3$, $N = \langle (1\,2\,3) \rangle$, $H = \langle (1\,2) \rangle$. Here $N$ has index $2$ and is normal, $N \cap H = \lbrace e \rbrace$ because the orders $3$ and $2$ are coprime, and $|NH| = 6$. But $S_3$ is not abelian, since $(1\,2)(1\,2\,3) = (2\,3)$ and $(1\,2\,3)(1\,2) = (1\,3)$, whereas $N \times H \cong C_3 \times C_2$ is abelian. No group of smaller order is a witness: every group of order at most $5$ is abelian ([[grp.classification.order-up-to-7]]), and in an abelian group $H$ is normal, so the statement holds.

*The step that breaks.* The bijection $(n, h) \mapsto nh$ is a homomorphism only if $h n' = n' h$ for all $n' \in N$ and $h \in H$. In Problem 1 that came from trapping $n h n^{-1} h^{-1}$ in $N \cap H$, and membership in $H$ used the normality of $H$. Here $H$ is not normal, and for $h = (1\,2)$ and $n = (1\,2\,3)$ the element $h n h^{-1} n^{-1}$ equals $(1\,2\,3)$: it lies in $N$, as it must, and not in $H$. What survives is the semidirect product, with $h n h^{-1} = n^{-1}$.

<!-- unit: kind=false-statement id=tech.recognise-a-product-from-inside.false-orders-multiply check=script -->
**False: "if $N$ is a normal subgroup of a finite group $G$ and $H$ is a subgroup with $|N||H| = |G|$, then $N \cap H = \lbrace e \rbrace$ and $NH = G$, so $G = N \rtimes H$."**

*Why it is tempting.* In problems that come from the Sylow theorems, the orders of $N$ and $H$ multiply to $|G|$ and nothing else is checked, because there the orders are coprime. The product formula also seems to say that the right orders are all that matters.

*Witness.* $G = C_4 = \langle a \rangle$ and $N = H = \langle a^2 \rangle$, the only subgroup of order $2$. Then $|N||H| = 4 = |G|$, but $N \cap H = N$ and $NH = N$. No other choice of $H$ helps, since $C_4$ has no other subgroup of order $2$. And $C_4$ is not a semidirect product of two groups of order $2$ in any way: the only automorphism of $C_2$ is the identity, so such a product is $C_2 \times C_2$, which has no element of order $4$. No smaller group is a witness: if $N$ or $H$ is trivial the other is $G$ and the statement holds, so both have order at least $2$ and $|G| \ge 4$.

*The step that breaks.* The product formula reads $|NH| = |N||H| / |N \cap H|$. Reading off $|NH| = |G|$ from $|N||H| = |G|$ needs $N \cap H = \lbrace e \rbrace$ first, and Lagrange's theorem gives that only when $|N|$ and $|H|$ are coprime. Here they are both $2$.

<!-- unit: kind=false-statement id=tech.recognise-a-product-from-inside.false-pairwise-trivial check=script -->
**False: "if $H_1, H_2, H_3$ are normal subgroups of $G$ that together generate $G$, and any two of them meet only in $e$, then $G$ is isomorphic to $H_1 \times H_2 \times H_3$."**

*Why it is tempting.* It is the two-factor statement with one more factor, and by [[grp.products.normal-trivial-intersection-commute]] the elements of different $H_i$ do commute with one another.

*Witness.* $G = V_4 = \lbrace e, a, b, c \rbrace$, with $H_1 = \lbrace e, a \rbrace$, $H_2 = \lbrace e, b \rbrace$, $H_3 = \lbrace e, c \rbrace$. All three are normal because $V_4$ is abelian, any two meet only in $e$, and together they contain every element. But $H_1 \times H_2 \times H_3$ has $8$ elements and $V_4$ has $4$. No smaller group is a witness: if one of the $H_i$ is trivial the statement reduces to the true two-factor statement, and a group of order less than $4$ has at most one subgroup other than $\lbrace e \rbrace$.

*The step that breaks.* Applying the move twice, the second application is to the subgroups $H_1 H_2$ and $H_3$, and it needs $H_1 H_2 \cap H_3 = \lbrace e \rbrace$. In $V_4$ the product $H_1 H_2$ is the whole group, since $ab = c$, so it contains $H_3$. The map $(x, y, z) \mapsto xyz$ is a homomorphism onto $V_4$, but it is not injective: it sends $(a, b, c)$ to $abc = e$. (This is the witness of [[grp.products.false-pairwise-trivial-suffices]].)

