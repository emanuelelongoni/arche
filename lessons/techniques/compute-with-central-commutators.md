---
id: lesson.tech.compute-with-central-commutators
title: Compute with central commutators
technique: tech.compute-with-central-commutators
state: draft
near:
  - tech.expand-a-commutator-of-products
  - tech.expand-one-plus-nilpotent-binomially
checks:
  scripts: [checks/compute-with-central-commutators.py]
  attack: {date: 2026-12-05, objections: 16, open: 0}
---

# Compute with central commutators

Notation used throughout. For elements $x, y$ of a group $G$, the commutator is $[x, y] = x y x^{-1} y^{-1}$, as in [[grp.solvable.commutator]] and [[tech.abelianise]]. The lessons of the nilpotent cluster write $x^{-1} y^{-1} x y$ instead; when commutators are central the two conventions give the same element (see the move below). $G'$ is the derived subgroup and $Z(G)$ the centre. A group has *class at most $2$* when $G' \le Z(G)$, that is, when every commutator commutes with every element. $Z_2(G)$ is the set of $x \in G$ with $[x, g] \in Z(G)$ for every $g \in G$; it is the second term of the upper central series ([[grp.nilpotent.upper-central-series]]), the preimage of $Z(G/Z(G))$. $\exp(G)$ is the exponent of a finite group. $C_n$ is cyclic of order $n$, and $D_4 = \langle r, s \rangle$ is the dihedral group of order $8$, with $r$ a rotation of order $4$, $s$ a reflection and $s r s^{-1} = r^{-1}$. $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$.

**Heisenberg groups.** For a commutative ring $R$ (here $\mathbb{Z}$, $\mathbb{Z}/n$ or $\mathbb{F}_p$), $U_3(R)$ is the group of upper unitriangular $3 \times 3$ matrices over $R$. Write $(a, b, z)$ for the matrix

$$\begin{pmatrix} 1 & a & z \\ 0 & 1 & b \\ 0 & 0 & 1 \end{pmatrix} .$$

Multiplying matrices gives $(a, b, z)(a', b', z') = (a + a',\ b + b',\ z + z' + a b')$, the identity is $(0, 0, 0)$, and $(a, b, z)^{-1} = (-a, -b, -z + ab)$. Over $\mathbb{F}_p$ this is the Heisenberg group of order $p^3$ ([[grp.zoo.heisenberg-p]]). $E_{ij}$ is the matrix with $1$ in place $(i, j)$ and $0$ elsewhere.

## Three problems first

Try each problem before opening its solution.

**Problem 1** (from [[grp.pgroups.order-p-cubed]]). Let $p$ be an odd prime and $G$ a group of order $p^3$. Show that the elements $x$ of $G$ with $x^p = e$ form a subgroup, and deduce that $G$ has $p - 1$, $p^2 - 1$ or $p^3 - 1$ elements of order $p$. What happens for $p = 2$?

<details>
<summary>Solution</summary>

If $G$ is abelian, $x \mapsto x^p$ is a homomorphism, and the set in question is its kernel.

Let $G$ be non-abelian. Its centre is not trivial ([[grp.pgroups.centre-nontrivial]]) and $G/Z(G)$ is not cyclic, since otherwise $G$ would be abelian ([[grp.cosets.quotient-by-centre-cyclic]]); so $\lvert Z(G) \rvert = p$ and $G/Z(G)$ has order $p^2$. A group of order $p^2$ is abelian ([[grp.pgroups.order-p-squared]]), so $G' \le Z(G)$ ([[grp.solvable.abelian-quotient-criterion]]): every commutator is central, and has order dividing $p$, because it lies in $Z(G)$.

Now compute a $p$-th power of a product. When $[y, x]$ commutes with $x$ and $y$,

$$(xy)^p = x^p\, y^p\, [y, x]^{p(p-1)/2}$$

([[grp.solvable.power-of-product-with-central-commutator]]). Since $p$ is odd, $(p-1)/2$ is an integer, so $[y, x]^{p(p-1)/2} = \big([y, x]^p\big)^{(p-1)/2} = e$. Hence $(xy)^p = x^p y^p$ for all $x, y$: the map $x \mapsto x^p$ is a homomorphism from $G$ to $G$, and the elements with $x^p = e$ form its kernel, a subgroup $K$.

In every case $K$ is a subgroup of a group of order $p^3$, so $\lvert K \rvert$ is $1$, $p$, $p^2$ or $p^3$ ([[grp.cosets.lagrange]]), and $K \ne \lbrace e \rbrace$ because $G$ has an element of order $p$ ([[grp.actions.cauchy]]). The elements of order $p$ are those of $K$ other than $e$: there are $p - 1$, $p^2 - 1$ or $p^3 - 1$ of them.

For $p = 2$ the exponent $p(p-1)/2$ is $1$, and the factor $[y, x]$ survives. In $D_4$ the elements with $x^2 = e$ are $e$, $r^2$ and the four reflections: six elements, and $6$ does not divide $8$, so they do not form a subgroup. In $Q_8$ they are $\pm 1$, which do form a subgroup, although squaring is not a homomorphism there either: $(ij)^2 = k^2 = -1$ while $i^2 j^2 = 1$.

</details>

**Problem 2** (from [[grp.zoo.heisenberg-p]]). Let $p$ be a prime and let $X = I + E_{12}$ and $Y = I + E_{23}$ in $U_3(\mathbb{F}_p)$. For which integers $k$ is $(XY)^k = X^k Y^k$?

<details>
<summary>Solution</summary>

For $p$ odd: exactly when $k \equiv 0$ or $1 \pmod p$. For $p = 2$: exactly when $k \equiv 0$ or $1 \pmod 4$.

In the triple notation $X = (1, 0, 0)$ and $Y = (0, 1, 0)$. Multiplying out with the product rule,

$$[(a, b, z), (a', b', z')] = (0,\ 0,\ a b' - a' b),$$

and every $(0, 0, w)$ commutes with every element, because $a b'$ and $a' b$ vanish when $a = b = 0$ or $a' = b' = 0$. So every commutator is central. In particular $[Y, X] = (0, 0, -1)$, and

$$(XY)^k = X^k\, Y^k\, [Y, X]^{k(k-1)/2} = X^k Y^k \cdot \big(0,\ 0,\ -k(k-1)/2\big)$$

for every integer $k$ ([[grp.solvable.power-of-product-with-central-commutator]]). So $(XY)^k = X^k Y^k$ exactly when $k(k-1)/2 \equiv 0 \pmod p$.

If $p$ is odd, $2$ is invertible modulo $p$, so the condition is $p \mid k(k-1)$, that is $k \equiv 0$ or $1 \pmod p$, since $p$ is prime. If $p = 2$, the condition is that $k(k-1)/2$ is even, that is $4 \mid k(k-1)$; as one of $k$ and $k - 1$ is odd, this says $k \equiv 0$ or $1 \pmod 4$.

The matrices could have been multiplied out directly; the move gives the answer for every $k$, negative ones included, without writing a matrix.

</details>

**Problem 3** (from [[grp.nilpotent.nilpotent-group]]). Let $G$ be a group in which every commutator commutes with every element. Show that if $x$ has finite order $m$, $y$ has finite order $n$ and $\gcd(m, n) = 1$, then $xy = yx$. Does this hold in every group?

<details>
<summary>Solution</summary>

Let $c = [x, y]$. It commutes with $x$ and with $y$, so $[x^k, y] = c^k = [x, y^k]$ for every integer $k$ ([[grp.solvable.central-commutator-powers]]). With $k = m$, $c^m = [e, y] = e$; with $k = n$, $c^n = [x, e] = e$. So the order of $c$ divides $m$ and $n$, hence divides $\gcd(m, n) = 1$, and $c = e$, which says $xy = yx$ ([[grp.solvable.commutator-trivial-iff-commute]]).

It does not hold in every group: in $S_3$, $(1\,2)$ has order $2$ and $(1\,2\,3)$ has order $3$, and they do not commute. For finite groups the conclusion characterises nilpotent groups ([[grp.nilpotent.coprime-orders-commute]]), and the proof of that needs more than one commutator.

</details>

**What did the three solutions share?**

<details>
<summary>Answer</summary>

In each solution the group had all its commutators central (or at least the commutator of the two elements in hand commuted with both), and the solution used one of two consequences: a commutator is multiplicative in each variable, so $[x^m, y^n] = [x, y]^{mn}$; and a power of a product can be collected, $(xy)^n = x^n y^n [y, x]^{n(n-1)/2}$. Both turn questions about products in a non-abelian group into arithmetic of exponents: whether $p$ divides $p(p-1)/2$, whether $p$ divides $k(k-1)/2$, whether a number divides both $m$ and $n$.

The three cues looked different: a group of order $p^3$, a group of matrices, and a hypothesis stated in words. What they had in common was that the group was only slightly non-abelian: its non-commutativity was a central element.

The answer for $p = 2$ in Problems 1 and 2 shows the one place where the arithmetic bites: $n(n-1)/2$ is divisible by $n$ when $n$ is odd and is not when $n$ is even and non-zero.

</details>

## The move

**What you do.** Suppose that every commutator of $G$ is central, that is, $G' \le Z(G)$. Then, for all $x, y, w \in G$ and all integers $m, n$:

1. **The commutator is multiplicative in each variable:** $[xy, w] = [x, w][y, w]$ and $[x, yw] = [x, y][x, w]$. Hence $[x^m, y^n] = [x, y]^{mn}$, $[y, x] = [x, y]^{-1}$, and $[x, y]$ depends only on the cosets $xZ(G)$ and $yZ(G)$.
2. **Powers of a product collect:** $(xy)^n = x^n\, y^n\, [y, x]^{n(n-1)/2}$.
3. **Words rearrange:** $xy = [x, y]\, yx$, so the letters of any word can be put in any order at the price of a central factor, which is a product of commutators of the letters.

Rule 1 comes from the product rules $[xy, w] = (x [y, w] x^{-1})[x, w]$ and $[x, yw] = [x, y](y [x, w] y^{-1})$ ([[grp.solvable.commutator-identities]]): the conjugates are trivial because $[y, w]$ and $[x, w]$ are central, and the two central factors commute. A central factor $z$ drops out because $[xz, y] = [x, y][z, y] = [x, y]$. Rule 2 is [[grp.solvable.power-of-product-with-central-commutator]]. In the language of [[grp.nilpotent.class-two-identities]] and [[grp.pgroups.class-two-identities]] these are the identities of a group of class at most $2$.

The two conventions agree here: $x^{-1} y^{-1} x y = [x^{-1}, y^{-1}] = [x, y]^{(-1)(-1)} = [x, y]$ by rule 1. So the formulas of this lesson read the same in the nilpotent cluster.

**What you need.** Less than the whole hypothesis is often enough.

- *For two elements.* If $[x, y]$ commutes with $x$ and with $y$, then $[x^m, y^n] = [x, y]^{mn}$ and rule 2 hold for this pair ([[grp.solvable.central-commutator-powers]], [[grp.solvable.power-of-product-with-central-commutator]]), whatever the rest of the group does.
- *For one element.* If $x \in Z_2(G)$, then $g \mapsto [x, g]$ is a homomorphism from $G$ to $Z(G)$ ([[tech.compute-with-central-commutators.eg-second-centre]]; the proposed technique [[tech.commutator-map-is-a-homomorphism]], not yet in the registry).

**What it gives.** Orders of products and of powers; the subgroup generated by the commutators of generators; and the answer to "is $x \mapsto x^n$ a homomorphism?". By rule 2 it is one whenever $[y, x]^{n(n-1)/2} = e$ for all $x, y$, for instance when $n$ is odd and every commutator has order dividing $n$. The number $n(n-1)/2$ is a multiple of $n$ when $n$ is odd and is not when $n$ is even and non-zero; nearly every surprise for the prime $2$ comes from this.

**What it does not give.** Anything about a group whose commutators are not central: rules 1 and 2 are false in $S_3$ ([[grp.solvable.false-commutator-is-multiplicative]], [[grp.solvable.false-power-of-product-without-centrality]]). It also does not say which elements of $G'$ are commutators: $G'$ is generated by the commutators, and even in class $2$ not every element of it need be one ([[grp.nilpotent.false-derived-elements-are-commutators-in-class-two]]).

## The cue

Reach for the move when the group is only slightly non-abelian.

- A non-abelian group of order $p^3$, a Heisenberg group $U_3(R)$, $D_4$, $Q_8$, an extraspecial group ([[grp.pgroups.extraspecial-group]]).
- A hypothesis that makes $G/Z(G)$ abelian: the centre has index $p^2$ for a prime $p$, or $G/A$ is abelian for a central subgroup $A$ (a central extension with abelian quotient, [[grp.extensions.central-extension]]).
- A question about the order of a product, about whether $x \mapsto x^n$ is a homomorphism, about whether the elements of order dividing $n$ form a subgroup, or about $[x^m, y^n]$.
- An element of the second centre $Z_2(G)$, even in a group that is far from class $2$.

What looks like the cue and is not:

- **A unitriangular group of size $4$ or more.** $U_4(\mathbb{F}_p)$ has class $3$: $[I + E_{12}, I + E_{23}] = I + E_{13}$, which does not commute with $I + E_{34}$. Expand powers of $I + N$ instead ([[tech.expand-one-plus-nilpotent-binomially]]).
- **A group with a cyclic normal subgroup and an element acting on it by inversion**, such as a dihedral group $D_n$ with $n \ge 3$ and $n \ne 4$, or the dicyclic group of order $12$. In $D_n$ the commutator $[s, r] = s r s^{-1} r^{-1} = r^{-2}$ commutes with $s$ only if $r^4 = e$, that is only for $n \le 2$ and $n = 4$. Compute in the normal form, with the rule for moving one generator past the other (the normal forms of [[tech.rewrite-to-a-normal-form]], used to compute rather than to count).
- **A $p$-group for $p = 2$** when the question is whether squaring is a homomorphism. The move still applies, but the factor $[y, x]^{n(n-1)/2}$ does not vanish at $n = 2$, and the honest answer is often "no".
- **An identity required for all pairs $x, y$**, such as $(xy)^2 = x^2 y^2$. Cancel letters first; the identity may force the group to be abelian.

## Worked instances

The five instances are in order of increasing disguise. The first is about a Heisenberg group outright; the last is about a group whose commutators are not all central.

<!-- unit: kind=example id=tech.compute-with-central-commutators.eg-heisenberg-exponent check=attacked -->
**The exponent of the Heisenberg group.** *Serves* [[grp.zoo.heisenberg-p-exponent]] and [[grp.zoo.heisenberg-p]].

*Claim.* Let $p$ be a prime and $G = U_3(\mathbb{F}_p)$, the group of upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_p$. Write $(a, b, z)$ for the matrix with $a$ in place $(1, 2)$, $b$ in place $(2, 3)$ and $z$ in place $(1, 3)$; multiplying matrices gives $(a, b, z)(a', b', z') = (a + a',\ b + b',\ z + z' + ab')$. For every integer $n$,

$$(a, b, z)^n = \big(na,\ nb,\ nz + ab\, n(n-1)/2\big) .$$

So $G$ has exponent $p$ when $p$ is odd, and exponent $4$ when $p = 2$; for $p = 2$ the group is isomorphic to $D_4$.

*The move.* Multiplying out with the product rule, $[(a, b, z), (a', b', z')] = (0, 0, ab' - a'b)$, where $[x, y] = xyx^{-1}y^{-1}$; and $(0, 0, w)$ commutes with every element, since the terms $ab'$ and $a'b$ of the product rule vanish when one factor has $a = b = 0$. So every commutator is central. Split $g = (a, b, z)$ as $g = xy$ with $x = (a, 0, 0)$ and $y = (0, b, z - ab)$; the product rule confirms $xy = (a, b, z - ab + ab)$. Products of triples of the form $(a, 0, 0)$ just add the first entries, and products of triples of the form $(0, b, w)$ add the second and third, so $x^n = (na, 0, 0)$ and $y^n = (0, nb, n(z - ab))$ for all integers $n$. The commutator is $[y, x] = (0, 0, 0 \cdot 0 - a b) = (0, 0, -ab)$. When $[y, x]$ commutes with $x$ and $y$, $(xy)^n = x^n y^n [y, x]^{n(n-1)/2}$ for every integer $n$ ([[grp.solvable.power-of-product-with-central-commutator]]), so

$$g^n = x^n y^n [y, x]^{n(n-1)/2} = \big(na,\ nb,\ n(z - ab) + n^2 ab - ab\, n(n-1)/2\big) = \big(na,\ nb,\ nz + ab\, n(n-1)/2\big),$$

because $n^2 - n - n(n-1)/2 = n(n-1)/2$.

*The exponent.* Put $n = p$. The first two entries vanish modulo $p$, and so does $pz$. If $p$ is odd, $p(p-1)/2$ is a multiple of $p$, so $g^p = e$ for every $g$, and the exponent is $p$ (not $1$, since $G$ is not trivial). If $p = 2$, then $g^2 = (0, 0, ab)$, which is $e$ unless $a = b = 1$; the elements $(1, 1, z)$ have $g^2 = (0, 0, 1) \ne e$ and $g^4 = (0, 0, 2) = e$, so they have order $4$ and the exponent is $4$.

*For $p = 2$.* Here $D_4$ is the dihedral group of order $8$. There are $8$ elements: the identity, five involutions (the six triples with $ab = 0$, less the identity) and two elements of order $4$. $X = (1, 0, 0)$ and $Y = (0, 1, 0)$ have order $2$, their product $XY = (1, 1, 1)$ has order $4$, and they generate $G$ (they give $XY$ and $[X, Y] = (0, 0, 1)$, and every triple is $X^a Y^b [X, Y]^w$ for suitable $a, b, w$). A group generated by two elements of order $2$ whose product has order $4$ is isomorphic to $D_4$ ([[grp.zoo.dn-two-involutions]]).

The arithmetic $p \mid p(p-1)/2$ is the whole difference between $p$ odd and $p = 2$ ([[grp.pgroups.false-heisenberg-exponent-p-for-all-p]]). The same computation done with $(I + N)^n = I + nN + \binom{n}{2} N^2$ is the near technique [[tech.expand-one-plus-nilpotent-binomially]], with $N$ the strictly upper triangular part; see "Near techniques".

<!-- unit: kind=example id=tech.compute-with-central-commutators.eg-commutator-pairing check=attacked -->
**The commutator pairing.** *Serves* [[grp.pgroups.class-two-commutator-pairing]], [[grp.nilpotent.class-two-commutator-pairing]] and [[grp.extensions.commutators-depend-on-cosets]].

*Claim.* Let $G$ have class at most $2$, that is, let every commutator $[x, y] = xyx^{-1}y^{-1}$ commute with every element of $G$, and put $V = G/Z(G)$; $G'$ is the derived subgroup. Then $\beta(xZ(G), yZ(G)) = [x, y]$ is a well-defined map $V \times V \to G'$, multiplicative in each variable, with $\beta(u, u) = e$ and $\beta(v, u) = \beta(u, v)^{-1}$. Consequently:

1. if $G$ is generated by $x_1, \dots, x_d$, then $G'$ is generated by the $[x_i, x_j]$ with $i < j$; in particular $G'$ is cyclic when $G$ is generated by two elements;
2. if $V$ is finite, the exponent of $G'$ divides the exponent of $V$.

*The move.* In every group $[xy, w] = (x [y, w] x^{-1})[x, w]$ and $[x, yw] = [x, y](y [x, w] y^{-1})$ ([[grp.solvable.commutator-identities]]); when commutators are central the conjugations do nothing, so $[xy, w] = [x, w][y, w]$ and $[x, yw] = [x, y][x, w]$, and a central factor drops out because $[z, y] = e$ for $z \in Z(G)$. This says exactly that $\beta$ is well defined and multiplicative in each variable, and $[x, x] = e$, $[y, x] = [x, y]^{-1}$ hold in every group. For (1): every element of $G$ is a product of the $x_i^{\pm 1}$, so by multiplicativity in each variable every commutator $[g, h]$ is a product of terms $[x_i, x_j]^{\pm 1}$; the terms with $i = j$ are $e$, and those with $i > j$ are inverses of terms with $i < j$. So the $[x_i, x_j]$ with $i < j$ generate $G'$. For (2): let $m$ be the exponent of $V$. Then $x^m \in Z(G)$ for every $x$, so $[x, y]^m = [x^m, y] = e$. So every commutator has order dividing $m$; $G'$ is abelian, being central, and generated by commutators, so every element of $G'$ is a product of elements of order dividing $m$ that commute, and has order dividing $m$.

*Instances.* $U_3(\mathbb{F}_p)$ is the group of upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_p$, with $(a, b, z)$ the matrix with $a$, $b$, $z$ in places $(1, 2)$, $(2, 3)$, $(1, 3)$, so that $(a, b, z)(a', b', z') = (a + a', b + b', z + z' + ab')$ and $[(a, b, z), (a', b', z')] = (0, 0, ab' - a'b)$. Its centre is $\lbrace (0, 0, w) \rbrace$ (an element $(a, b, z)$ commutes with $(1, 0, 0)$ and $(0, 1, 0)$ only if $b = 0$ and $a = 0$), $V \cong \mathbb{F}_p^2$, and $\beta((a, b), (a', b')) = ab' - a'b$, the determinant of the matrix with columns $(a, b)$ and $(a', b')$. $D_4 = \langle r, s \rangle$ is the dihedral group of order $8$, with $r$ a rotation of order $4$ and $s$ a reflection, and $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ the quaternion group. In each, $V$ has order $4$ and $\beta$ takes the value $r^2$, respectively $-1$, exactly on pairs of distinct non-trivial cosets. $D_4$ and $Q_8 = \langle i, j \rangle$ are generated by two elements, and $G' = \langle [r, s] \rangle = \lbrace e, r^2 \rbrace$, respectively $\langle [i, j] \rangle = \lbrace \pm 1 \rbrace$.

So a group of class $2$ carries an alternating "form" on $V$ with values in $G'$. For extraspecial groups the form makes $V$ a symplectic space over $\mathbb{F}_p$ ([[grp.pgroups.extraspecial-symplectic-form]]), and for central extensions the same pairing is computed from a section ([[grp.extensions.commutator-pairing]]).

<!-- unit: kind=example id=tech.compute-with-central-commutators.eg-power-map-into-the-centre check=attacked -->
**An odd power map into the centre.** *Serves* [[grp.nilpotent.power-map-in-class-two]], [[grp.pgroups.p-th-power-map-class-two]] and [[grp.pgroups.omega-of-order-p-cubed]].

*Claim.* Let $G$ have class at most $2$ (every commutator $[x, y] = xyx^{-1}y^{-1}$ commutes with every element), let $n$ be odd, and suppose that $x^n \in Z(G)$ for every $x \in G$. Then $x \mapsto x^n$ is a homomorphism from $G$ to $Z(G)$. Its kernel $\lbrace x : x^n = e \rbrace$ is a normal subgroup, and its image is a subgroup of the centre.

*The move.* Since $[y, x]$ commutes with $y$ and $x$, $[y, x]^n = [y^n, x]$ ([[grp.solvable.central-commutator-powers]]), and this is $e$ because $y^n$ is central. As $n$ is odd, $n(n-1)/2$ is a multiple of $n$, so the collection formula $(xy)^n = x^n y^n [y, x]^{n(n-1)/2}$ ([[grp.solvable.power-of-product-with-central-commutator]]) gives $(xy)^n = x^n y^n$.

*Instances.*

- *Non-abelian groups of order $p^3$, $p$ odd.* The centre is not trivial ([[grp.pgroups.centre-nontrivial]]), and $G/Z(G)$ is not cyclic, since otherwise $G$ would be abelian ([[grp.cosets.quotient-by-centre-cyclic]]); so $\lvert Z(G) \rvert = p$ and $G/Z(G)$ is a non-cyclic group of order $p^2$. Such a group is $C_p \times C_p$ ([[grp.pgroups.order-p-squared-classification]]): it is abelian, so $G$ has class $2$ ([[grp.solvable.abelian-quotient-criterion]]), and it has exponent $p$, so $x^p \in Z(G)$ for all $x$. So $x \mapsto x^p$ is a homomorphism from $G$ to $Z(G) \cong C_p$, and the image is trivial or all of $Z(G)$. Hence $\lbrace x : x^p = e \rbrace$ has order $p^3$ or $p^2$: either $G$ has exponent $p$, or $G$ has exactly $p^2 - 1$ elements of order $p$ and $p^3 - p^2$ of order $p^2$. The Heisenberg group $U_3(\mathbb{F}_p)$ of upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_p$ is of the first kind ([[tech.compute-with-central-commutators.eg-heisenberg-exponent]]). The second kind occurs: in the group $M$ of pairs $(u, k)$ with $u \in \mathbb{Z}/p^2$, $k \in \mathbb{Z}/p$ and $(u, k)(u', k') = (u + (1+p)^k u',\ k + k')$, the semidirect product $C_{p^2} \rtimes C_p$ of [[grp.pgroups.non-abelian-order-p-cubed-odd]], the element $(1, 0)$ has order $p^2$, since $(1, 0)^n = (n, 0)$.
- *A group of class $2$ that is not of order $p^3$.* $G = U_3(\mathbb{F}_3) \times C_9$, with $C_9$ written additively and $U_3(\mathbb{F}_3)$ written as triples $(a, b, z)$ with $(a, b, z)(a', b', z') = (a + a', b + b', z + z' + ab')$, as in [[tech.compute-with-central-commutators.eg-heisenberg-exponent]], where its commutators $(0, 0, ab' - a'b)$ are computed. Its commutators lie in $\lbrace (0,0,w) \rbrace \times \lbrace 0 \rbrace$, which is central, and $G/Z(G) \cong C_3 \times C_3$ (the centre is $\lbrace (0,0,w) \rbrace \times C_9$), so the cube map is a homomorphism into $Z(G)$. Since $U_3(\mathbb{F}_3)$ has exponent $3$ ([[tech.compute-with-central-commutators.eg-heisenberg-exponent]]), it sends $(g, t)$ to $(e, 3t)$: its image has order $3$ and its kernel, the elements of order dividing $3$, has order $81$.

This is the case $n = p$ of the rule that $x \mapsto x^n$ is an endomorphism whenever every $[y, x]^{n(n-1)/2}$ is trivial. For $p = 2$ the claim fails ([[tech.compute-with-central-commutators.false-squaring-in-class-two]]), and without the centrality of commutators it fails for odd $n$ too ([[tech.compute-with-central-commutators.false-odd-exponent-without-centrality]]).

<!-- unit: kind=example id=tech.compute-with-central-commutators.eg-squares-in-d4-and-q8 check=attacked -->
**Counting involutions in $D_4$ and $Q_8$ from two squares.** *Serves* [[grp.zoo.q8-versus-d4]], [[grp.pgroups.order-p-cubed-invariants]] and [[grp.extensions.false-pairing-determines-class]].

*Claim.* Let $G$ be a non-abelian group of order $8$, let $Z(G) = \lbrace e, z \rbrace$ and $V = G/Z(G)$. Then $q(xZ(G)) = x^2$ is a well-defined map $V \to Z(G)$ with

$$q(uv) = q(u)\, q(v)\, \beta(v, u) \qquad (u, v \in V),$$

where $\beta(xZ(G), yZ(G)) = [x, y] = xyx^{-1}y^{-1}$ is the commutator pairing of [[tech.compute-with-central-commutators.eg-commutator-pairing]], well defined and multiplicative in each variable because commutators are central. So the squares of all eight elements are known from the squares of two elements whose cosets generate $V$, and $G$ has either five involutions or one.

The question is a count of elements of each order and mentions no commutator. The move enters because a non-abelian group of order $8$ has $\lvert Z(G) \rvert = 2$, $V \cong C_2 \times C_2$ and $G' = Z(G)$ ([[grp.pgroups.non-abelian-order-p-cubed-shape]]), so commutators are central.

*The move.* Every square lies in $Z(G)$, since $V$ has exponent $2$. If $w \in Z(G)$ then $(xw)^2 = x^2 w^2 = x^2$, because $w$ is central and $w^2 = e$; so $q$ is well defined. The collection formula $(xy)^n = x^n y^n [y, x]^{n(n-1)/2}$ for a central commutator ([[grp.solvable.power-of-product-with-central-commutator]]), with $n = 2$, is $(xy)^2 = x^2 y^2 [y, x]$, which is the displayed formula. Let $u, v$ generate $V$. Then $\beta(u, v) = z$: if it were $e$, multiplicativity in each variable together with $\beta(u, u) = \beta(v, v) = e$ would make $\beta$ trivial on all of $V \times V$, and $G$ abelian. Hence also $\beta(v, u) = z^{-1} = z$. So the three non-trivial cosets $u$, $v$, $uv$ have squares $q(u)$, $q(v)$ and $q(u) q(v) z$.

*Counting.* Each non-trivial coset holds two elements, and both have order $2$ if $q = e$ on it and order $4$ if $q = z$. The coset $Z(G)$ holds $e$ and the involution $z$. Run through the four choices of $(q(u), q(v))$: $(e, e)$ gives squares $e, e, z$ on the three non-trivial cosets; $(e, z)$ and $(z, e)$ give $e, z, e$ and $z, e, e$; and $(z, z)$ gives $z, z, z$. So either two non-trivial cosets consist of involutions, giving $1 + 4 = 5$ involutions and $2$ elements of order $4$, or none does, giving $1$ involution and $6$ elements of order $4$.

- $D_4 = \langle r, s \rangle$, with $r$ a rotation of order $4$ and $s$ a reflection: $u = rZ$, $v = sZ$, $q(u) = r^2 = z$, $q(v) = s^2 = e$, so $q(uv) = z \cdot e \cdot z = e$: $rs$ and $r^3 s$ are involutions, as are $s$, $r^2 s$ and $r^2$. Five involutions.
- $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$: $u = iZ$, $v = jZ$, $q(u) = q(v) = -1$, so $q(uv) = (-1)(-1)(-1) = -1$: all six elements outside $\lbrace \pm 1 \rbrace$ have order $4$. One involution.

The pairings of $D_4$ and $Q_8$ are the same, and the squaring maps $q$ tell the groups apart. This is the content of [[grp.extensions.false-pairing-determines-class]]: the commutators of lifts do not determine a central extension, the squares of lifts do more.

<!-- unit: kind=example id=tech.compute-with-central-commutators.eg-second-centre check=attacked -->
**The commutator with an element of the second centre.** *Serves* [[grp.nilpotent.upper-central-series]] and [[grp.nilpotent.grun-lemma]].

*Claim.* Let $G$ be any group and $x \in Z_2(G)$, the second centre: the set of $x$ with $[x, g] = xgx^{-1}g^{-1} \in Z(G)$ for every $g \in G$. Then $\varphi(g) = [x, g]$ is a homomorphism from $G$ to $Z(G)$. Its kernel is the centraliser $C_G(x)$ and contains $G'$, and the conjugacy class of $x$ is the coset $x \cdot \varphi(G)$ of the subgroup $\varphi(G) \le Z(G)$; in particular it has $[G : C_G(x)] = \lvert \varphi(G) \rvert$ elements.

Here the group need not have class $2$; only the commutators $[x, g]$ are known to be central. That is enough to make the commutator with $x$ multiplicative in the second variable.

*The move.* The second product rule gives $[x, gh] = [x, g]\,(g [x, h] g^{-1}) = [x, g][x, h]$, since $[x, h] \in Z(G)$. So $\varphi$ is a homomorphism to the abelian group $Z(G)$, and its kernel contains $G'$ ([[grp.solvable.abelian-quotient-criterion]]). $\varphi(g) = e$ exactly when $g$ commutes with $x$, so the kernel is $C_G(x)$. Finally $g x g^{-1} = [g, x]\, x = \varphi(g)^{-1} x$, and as $g$ runs through $G$, $\varphi(g)^{-1}$ runs through the subgroup $\varphi(G)$; so the class of $x$ is $\varphi(G)\, x = x\, \varphi(G)$, these being equal because $\varphi(G)$ is central.

*Instances.*

- $G = D_8$, the symmetries of a regular octagon, with rotation $\rho$ of order $8$ and a reflection $\sigma$. Here $Z(G) = \lbrace e, \rho^4 \rbrace$, and $x = \rho^2$ lies in $Z_2(G)$: it commutes with the rotations, and for a reflection $\rho^k \sigma$, $[\rho^2, \rho^k \sigma] = \rho^2 (\rho^k \sigma) \rho^{-2} (\rho^k \sigma)^{-1} = \rho^2 \cdot \rho^2 = \rho^4$, because conjugating by a reflection inverts rotations. So $\varphi$ maps onto $\lbrace e, \rho^4 \rbrace$, with kernel the rotations, and the class of $\rho^2$ is $\lbrace \rho^2, \rho^6 \rbrace$. $D_8$ is not of class $2$ (its second centre has only the four elements $\rho^{2k}$), so the move applies to $x$ and not to the whole group.
- $G = S_3 \times D_4$, with $D_4 = \langle r, s \rangle$ the dihedral group of order $8$ ($r$ a rotation of order $4$), whose commutators are not all central: $[((1\,2), e), ((1\,2\,3), e)] = ((1\,2\,3), e)$, while $Z(G) = \lbrace e \rbrace \times \lbrace e, r^2 \rbrace$. Yet $x = (e, r)$ lies in $Z_2(G)$, and $\varphi(\pi, g) = (e, [r, g])$ for $\pi \in S_3$, $g \in D_4$, which maps onto $Z(G)$ with kernel $S_3 \times \langle r \rangle$; the class of $x$ is $\lbrace (e, r), (e, r^3) \rbrace$.

If $G$ is perfect, $G' = G$, then $\varphi$ is trivial and $x$ is central: this is Grün's lemma, $Z_2(G) = Z(G)$ for perfect $G$, as proved in [[grp.nilpotent.grun-lemma.proof-commutator-map-is-a-homomorphism]].

## Where it fails

<!-- unit: kind=false-statement id=tech.compute-with-central-commutators.false-odd-exponent-without-centrality check=attacked,script -->
**False: "if every commutator of $G$ has order dividing an odd number $n$, then $x \mapsto x^n$ is a homomorphism."**

*Why it is tempting.* Here $[x, y] = xyx^{-1}y^{-1}$. With central commutators the statement is true: the collection formula $(xy)^n = x^n y^n [y, x]^{n(n-1)/2}$ holds ([[grp.solvable.power-of-product-with-central-commutator]]), and $n(n-1)/2$ is a multiple of $n$ ([[grp.nilpotent.power-map-in-class-two]]). The hypothesis on orders looks like the part that matters.

*A witness.* $G = S_3$ and $n = 3$. Every commutator of $S_3$ is an even permutation, so lies in $A_3$ and has order $1$ or $3$. Take $x = (1\,2)$ and $y = (1\,3)$. Following points from right to left, $xy = (1\,3\,2)$, so $(xy)^3 = e$; but $x^3 y^3 = xy = (1\,3\,2) \ne e$.

It is the smallest witness: in an abelian group $x \mapsto x^n$ is always a homomorphism, every group of order less than $6$ is abelian, and $S_3$ is the only non-abelian group of order $6$ ([[grp.classification.order-up-to-7]]).

*The step that breaks.* Collecting $(xy)^3 = x\,(yx)\,(yx)\,y$ into $x^3 y^3$ moves each $x$ to the left past $y$'s; each move leaves a copy of $[y, x]$ behind, which must then be carried past the remaining letters to the end. Here $[y, x] = (2\,3)(1\,2) = (1\,3\,2)$ is not central ($Z(S_3)$ is trivial), and conjugating it by $x$ inverts it, so the copies do not arrive at the end unchanged. The formula, which assumes they do, predicts $(xy)^3 = x^3 y^3 [y, x]^3 = x^3 y^3 = (1\,3\,2)$; the truth is $e$. The same group refutes the collection formula itself ([[grp.solvable.false-power-of-product-without-centrality]]); the present statement is its consequence about power maps, and centrality is the hypothesis that cannot be traded for a bound on orders.

<!-- unit: kind=false-statement id=tech.compute-with-central-commutators.false-squaring-in-class-two check=attacked,script -->
**False: "if every commutator of $G$ is central and has order dividing a prime $p$, then $x \mapsto x^p$ is a homomorphism" (for $p = 2$).**

*Why it is tempting.* Here $[x, y] = xyx^{-1}y^{-1}$. For every odd prime the statement is true: with central commutators the collection formula $(xy)^p = x^p y^p [y, x]^{p(p-1)/2}$ holds ([[grp.solvable.power-of-product-with-central-commutator]]), and it gives $(xy)^p = x^p y^p \big([y, x]^p\big)^{(p-1)/2} = x^p y^p$ ([[grp.pgroups.p-th-power-map-class-two]]). Written that way, the proof does not look as if it used that $p$ is odd.

*A witness.* $D_4 = \langle r, s \rangle$, the dihedral group of order $8$ with $r$ a rotation of order $4$ and $s$ a reflection, with $p = 2$. Its commutators are $e$ and $r^2$, which are central and of order at most $2$. But $(rs)^2 = e$, since $rs$ is a reflection, while $r^2 s^2 = r^2 \ne e$. The quaternion group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ is another witness: its commutators are $\pm 1$, central, and $(ij)^2 = k^2 = -1$ while $i^2 j^2 = (-1)(-1) = 1$. These are [[grp.nilpotent.false-power-of-product-in-class-two]] and [[grp.pgroups.false-p-th-power-map-homomorphism]].

They are the smallest witnesses. A witness is not abelian and has $G' \le Z(G)$. The groups of order at most $7$ are abelian except $S_3$ ([[grp.classification.order-up-to-7]]), and $S_3$ has trivial centre and non-trivial derived subgroup $A_3$, so $S_3' \not\le Z(S_3)$. So a witness has order at least $8$, and $D_4$ and $Q_8$ have order $8$.

*The step that breaks.* The collection formula at $n = p$ leaves the factor $[y, x]^{p(p-1)/2}$; for $p = 2$ the exponent is $1$, and the factor is $[y, x]$ itself. What survives for $p = 2$: if every commutator is central and has order dividing $2$, then $x \mapsto x^4$ is a homomorphism, since $4 \cdot 3/2 = 6$ is even. In $D_4 \times C_8$ it is not the trivial map. Centrality is needed here too: in $A_4$ every commutator lies in $V_4$ and has order dividing $2$, but for $x = (1\,2\,3)$ and $y = (1\,2)(3\,4)$ the product $xy$ is a $3$-cycle, so $(xy)^4 = xy$, while $x^4 y^4 = x \ne xy$.

<!-- unit: kind=false-statement id=tech.compute-with-central-commutators.false-odd-p-without-exponent-p check=attacked,script -->
**False: "if $p$ is an odd prime and $G$ is a finite $p$-group of class at most $2$, then $x \mapsto x^p$ is a homomorphism."**

*Why it is tempting.* It holds for every group of order $p^3$ ([[grp.pgroups.omega-of-order-p-cubed]]; [[tech.compute-with-central-commutators.eg-power-map-into-the-centre]]) and for every Heisenberg group over $\mathbb{F}_p$, and the case $p = 2$ looks like the only exception.

*A witness.* $G = U_3(\mathbb{Z}/9)$, the group of upper unitriangular $3 \times 3$ matrices over $\mathbb{Z}/9$, of order $9^3 = 729$, a $3$-group. Write $(a, b, z)$ for the matrix with $a$, $b$, $z$ in places $(1, 2)$, $(2, 3)$, $(1, 3)$; then $(a, b, z)(a', b', z') = (a + a', b + b', z + z' + ab')$. Multiplying out, the commutator $[x, y] = xyx^{-1}y^{-1}$ of $(a, b, z)$ and $(a', b', z')$ is $(0, 0, ab' - a'b)$, and $(0, 0, w)$ commutes with every element (the term $ab'$ of the product vanishes when either factor has $a = b = 0$); so $G$ has class at most $2$, and its centre is $\lbrace (0, 0, w) : w \in \mathbb{Z}/9 \rbrace$. Let $X = (1, 0, 0)$ and $Y = (0, 1, 0)$. Then $[X, Y] = (0, 0, 1)$ has order $9$. By the power formula $(a, b, z)^n = (na, nb, nz + ab\, n(n-1)/2)$ of [[tech.compute-with-central-commutators.eg-heisenberg-exponent]], whose derivation is valid over any commutative ring, $(XY)^3 = (1, 1, 1)^3 = (3, 3, 3 + 3) = (3, 3, 6)$, while $X^3 Y^3 = (3, 0, 0)(0, 3, 0) = (3, 3, 9) = (3, 3, 0)$. So $(XY)^3 \ne X^3 Y^3$.

*It is a witness of least order: every witness has order at least $p^6 \ge 729$.* Let $G$ be a witness for the odd prime $p$. Some $x, y$ have $(xy)^p \ne x^p y^p$, so by the collection formula $(xy)^p = x^p y^p [y, x]^{p(p-1)/2}$ ([[grp.solvable.power-of-product-with-central-commutator]]), $[y, x]^{p(p-1)/2} \ne e$. Let $c = [x, y]$ and let $m$ be its order, a power of $p$. If $m$ divided $p$, then $c^{p(p-1)/2} = e$, and so would its inverse $[y, x]^{p(p-1)/2}$; hence $m \ge p^2$. Now count, using that $[x^i, y] = c^i$ and $[x, y^j] = c^j$ for all integers $i, j$, because $c$ commutes with $x$ and $y$ ([[grp.solvable.central-commutator-powers]]), and that $[x, x^i w] = e$ when $w$ is central, because $x^i w$ commutes with $x$.

- $\lvert Z(G) \rvert \ge m$, since $\langle c \rangle \le G' \le Z(G)$.
- $[\langle x \rangle Z(G) : Z(G)] \ge m$: if $x^i \in Z(G)$ then $c^i = [x^i, y] = e$, so $m \mid i$. Hence $xZ(G)$ has order at least $m$ in $G/Z(G)$.
- $[G : \langle x \rangle Z(G)] \ge m$: here $\langle x \rangle Z(G)$ is a subgroup, $Z(G)$ being central. If $y^j \in \langle x \rangle Z(G)$, say $y^j = x^i w$ with $w$ central, then $c^j = [x, y^j] = [x, x^i w] = e$, so $m \mid j$. Hence $y^0, y^1, \dots, y^{m-1}$ lie in different cosets of $\langle x \rangle Z(G)$: if $y^i$ and $y^k$ with $0 \le i < k < m$ lay in one coset, then $y^{k-i}$ would lie in $\langle x \rangle Z(G)$ with $0 < k - i < m$.

Multiplying the three indices and orders, $\lvert G \rvert \ge m^3 \ge p^6$. For $p = 3$ this is $729$, the order of the witness; for $p \ge 5$ it is larger.

*The step that breaks.* For a group of order $p^3$ the argument works because $[y, x]^p = e$, which holds there because $G'$ has order $p$. The collection formula needs the commutators to have order dividing $p(p-1)/2$, which for $p$ odd means dividing $p$: the correct statement assumes that $G'$ has exponent $p$ ([[grp.pgroups.p-th-power-map-class-two]]). In $U_3(\mathbb{Z}/9)$ the map $x \mapsto x^9$ is the trivial homomorphism, since the group has exponent $9$: by the power formula, $(a, b, z)^9 = (9a, 9b, 9z + 36ab) = (0, 0, 0)$.

## Near techniques

**[[tech.expand-a-commutator-of-products]].** The product rules $[xy, w] = (x[y, w]x^{-1})[x, w]$ and $[x, yw] = [x, y](y[x, w]y^{-1})$ hold in every group; the move is what they become when the conjugations do nothing. Problem: let $G = \langle a, b \rangle$ and suppose that $c = [a, b]$ commutes with $a$ and $b$; find $G'$. Expanding with the product rules writes every commutator of words in $a^{\pm 1}, b^{\pm 1}$ as a product of conjugates of $c^{\pm 1}$, so $G'$ is the normal closure of $c$ (Exercise 9 proves this by a shorter route). Since $c$ commutes with the generators, its centraliser is all of $G$, the conjugates of $c$ are $c$, and $G' = \langle c \rangle$, which is central. Only now does the move apply, and it gives what the product rules do not: $[a^i b^j, a^k b^l] = c^{il - jk}$, the powers $(a^i b^j)^n$, and the orders. In the other direction, the product rules work where the move does not: in $A_4 = \langle (1\,2\,3), (1\,2)(3\,4) \rangle$ the commutator $c$ of the generators is not central, $\langle c \rangle$ has order $2$, and the normal closure of $c$ is $V_4 = A_4'$ ([[grp.zoo.a4-derived-subgroup-and-quotient]]). The near technique finds $G'$ from generators; the move computes inside a group already known to have class $2$.

**[[tech.expand-one-plus-nilpotent-binomially]].** Problem: find the order of $A = I + E_{12} + E_{23}$ in $U_3(\mathbb{F}_p)$. Binomially: $A = I + N$ with $N = E_{12} + E_{23}$, $N^2 = E_{13}$ and $N^3 = 0$; $I$ and $N$ commute, so $A^n = I + nN + \binom{n}{2} N^2$. By the move: $A = XY$ with $X = I + E_{12}$ and $Y = I + E_{23}$, and $(XY)^n = X^n Y^n [Y, X]^{n(n-1)/2}$. Both give order $p$ for $p$ odd and $4$ for $p = 2$, through the same number $\binom{n}{2} = n(n-1)/2$; here they are the same computation in two languages. They part in both directions. For $B = I + E_{12} + E_{23} + E_{34}$ in $U_4(\mathbb{F}_3)$ only the binomial expansion works: $(I + N)^3 = I + N^3 = I + E_{14} \ne I$, so $B$ has order $9$, while the move is unavailable because $U_4(\mathbb{F}_3)$ has class $3$ (Exercise 2). The version of the move for two elements does not rescue it: $B$ can be written as $xy$ with $[x, y]$ commuting with $x$ and $y$ (in $81$ ways), but if $x^3 = y^3 = e$ for such a pair, then $B^3 = x^3 y^3 [y, x]^3 = [y^3, x] = e$, which is false; so in each such factorisation $x$ or $y$ has order $9$, and finding $B^9$ that way needs the order of an element as hard to compute as $B$. In the other direction, a group given only by a hypothesis, such as the group of Problem 3, comes with no matrix to expand, and only the move works. (A finite group given concretely may still be found inside a unitriangular group: $I + E_{13} + E_{34}$ and $I + E_{12} + E_{24} + E_{34}$ generate a copy of $Q_8$ in $U_4(\mathbb{F}_2)$. But the matrices have to be found first.)

## Choose the technique

Fourteen exercises. Some are solved by the move of this lesson and some are not; deciding which is part of each exercise.

<!-- unit: kind=exercise id=x.tech.compute-with-central-commutators.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $U_3(\mathbb{F}_7)$, the group of upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_7$, write $(a, b, z)$ for the matrix with $a$, $b$, $z$ in places $(1, 2)$, $(2, 3)$, $(1, 3)$, so that $(a, b, z)(a', b', z') = (a + a', b + b', z + z' + ab')$. Let $g = (2, 3, 5)$ and $h = (1, 4, 0)$. Compute $[g^3, h^5]$, $g^4$ and $(gh)^7$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A Heisenberg group, and powers and commutators of powers: every commutator is central, so the commutator is multiplicative and powers collect.

**Answer.** $[g^3, h^5] = (0, 0, 5)$, $g^4 = (1, 5, 0)$ and $(gh)^7 = (0, 0, 0)$, the identity.

Multiplying out with the product rule, the commutator $[x, y] = xyx^{-1}y^{-1}$ of $(a, b, z)$ and $(a', b', z')$ is $(0, 0, ab' - a'b)$, which commutes with every element; so $[g, h] = (0, 0, 2 \cdot 4 - 1 \cdot 3) = (0, 0, 5)$. Since $[g, h]$ commutes with $g$ and $h$, $[g^m, h^n] = [g, h]^{mn}$ ([[grp.solvable.central-commutator-powers]]), so $[g^3, h^5] = [g, h]^{15} = (0, 0, 75) = (0, 0, 5)$, as $75 = 10 \cdot 7 + 5$. By the power formula $(a, b, z)^n = (na, nb, nz + ab\, n(n-1)/2)$ of [[tech.compute-with-central-commutators.eg-heisenberg-exponent]], $g^4 = (8, 12, 20 + 6 \cdot 6) = (1, 5, 56) = (1, 5, 0)$. Finally $U_3(\mathbb{F}_7)$ has exponent $7$: by the same formula $x^7 = (7a, 7b, 7z + 21ab) = (0, 0, 0)$ for every $x = (a, b, z)$, as $7$ divides $21$. So $(gh)^7$ is the identity.

**Techniques.** [[tech.compute-with-central-commutators]].

**Where else.** [[tech.compute-with-central-commutators.eg-heisenberg-exponent]]; [[grp.solvable.eg-commutators-in-heisenberg]]; Exercise 12.

</details>

<!-- unit: kind=exercise id=x.tech.compute-with-central-commutators.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** Over $\mathbb{F}_3$, find the orders of

$$A = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix} \qquad\text{and}\qquad B = \begin{pmatrix} 1 & 1 & 0 & 0 \\ 0 & 1 & 1 & 0 \\ 0 & 0 & 1 & 1 \\ 0 & 0 & 0 & 1 \end{pmatrix} .$$

<details>
<summary>Solution</summary>

*How the choice could be made.* Write $E_{ij}$ for the matrix with $1$ in place $(i, j)$ and $0$ elsewhere, and $[x, y] = xyx^{-1}y^{-1}$. $A$ lies in the Heisenberg group $U_3(\mathbb{F}_3)$ of upper unitriangular $3 \times 3$ matrices, where every commutator is central and both the move and a binomial expansion work. $B$ lies in $U_4(\mathbb{F}_3)$, which is not of class $2$: $[I + E_{12}, I + E_{23}] = I + E_{13}$, and $I + E_{13}$ does not commute with $I + E_{34}$, since $(I + E_{13})(I + E_{34}) = I + E_{13} + E_{34} + E_{14}$ while the product in the other order is $I + E_{13} + E_{34}$. So the formula $(xy)^n = x^n y^n [y, x]^{n(n-1)/2}$ is not available in $U_4(\mathbb{F}_3)$ as a whole. Its version for a single pair does not help either: there are $81$ ways to write $B = xy$ with $[x, y]$ commuting with $x$ and $y$, but in each of them $x$ or $y$ has order $9$. Indeed $x^3 = y^3 = e$ would give $B^3 = x^3 y^3 [y, x]^3 = [y^3, x] = e$ ([[grp.solvable.central-commutator-powers]]), which is false, as computed below; and every element of $U_4(\mathbb{F}_3)$ has order dividing $9$, since $(I + M)^9 = I + M^9 = I$ for $M$ strictly upper triangular. So the pairwise version only moves the question to another element of order $9$. The matrix is $I$ plus a nilpotent matrix: expand.

**Answer.** $A$ has order $3$ and $B$ has order $9$.

$B = I + N$ with $N = E_{12} + E_{23} + E_{34}$. Then $N^2 = E_{13} + E_{24}$, $N^3 = E_{14}$ and $N^4 = 0$. Since $I$ and $N$ commute, the binomial theorem applies, and in characteristic $3$ the middle coefficients of $(I + N)^3$ vanish: $B^3 = I + 3N + 3N^2 + N^3 = I + E_{14} \ne I$. Then $B^9 = (I + E_{14})^3 = I + 3E_{14} = I$, since $E_{14}^2 = 0$. So the order of $B$ divides $9$ and is not $1$ or $3$: it is $9$.

For $A = I + M$ with $M = E_{12} + E_{23}$, $M^3 = 0$, so $A^3 = I + M^3 = I$, and $A \ne I$: the order is $3$. (By the move: writing $(a, b, z)$ for the matrix with $a$, $b$, $z$ in places $(1, 2)$, $(2, 3)$, $(1, 3)$, $A = (1, 1, 0)$, and the power formula $(a, b, z)^n = (na, nb, nz + ab\, n(n-1)/2)$ of [[tech.compute-with-central-commutators.eg-heisenberg-exponent]] gives $A^3 = (3, 3, 3) = (0, 0, 0)$.)

**Techniques.** [[tech.expand-one-plus-nilpotent-binomially]].

**Where else.** [[grp.linear.false-unitriangular-has-exponent-p]], of which $B$ is an instance ($n = 4 > p = 3$); [[grp.linear.unitriangular-group]]; the comparison under "Near techniques".

</details>

<!-- unit: kind=exercise id=x.tech.compute-with-central-commutators.03 form=prove marking=judged level=2 check=attacked -->
**Exercise 3.** Let $p$ be a prime and $G$ a group whose centre has index $p^2$. Show that $\lvert G' \rvert = p$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A centre of index $p^2$ makes $G/Z(G)$ abelian, so every commutator is central; then the commutator is multiplicative, and $G/Z(G)$ has two generators to multiply.

$G/Z(G)$ has order $p^2$, so it is abelian ([[grp.pgroups.order-p-squared]]) and $G' \le Z(G)$ ([[grp.solvable.abelian-quotient-criterion]]). It is not cyclic, because a cyclic $G/Z(G)$ makes $G$ abelian ([[grp.cosets.quotient-by-centre-cyclic]]), and then the index would be $1$. So $G/Z(G) \cong C_p \times C_p$ ([[grp.pgroups.order-p-squared-classification]]). Choose $x, y$ whose cosets generate it; every element of $G$ is $x^a y^b w$ with $w \in Z(G)$. Write $[g, h] = ghg^{-1}h^{-1}$ and $c = [x, y]$. Since every commutator is central, the product rules $[gh, u] = (g[h, u]g^{-1})[g, u]$ and $[g, hu] = [g, h](h[g, u]h^{-1})$ ([[grp.solvable.commutator-identities]]) lose their conjugations: the commutator is multiplicative in each variable, a central factor drops out, and $[x^a, y^l] = c^{al}$ ([[grp.solvable.central-commutator-powers]]). So

$$[x^a y^b w,\ x^k y^l w'] = [x^a, x^k]\,[x^a, y^l]\,[y^b, x^k]\,[y^b, y^l] = c^{al}\, c^{-bk} = c^{al - bk} ,$$

the central factors $w, w'$ having dropped out. So every commutator is a power of $c$, and $G' = \langle c \rangle$. Moreover $x^p \in Z(G)$, because $G/Z(G)$ has exponent $p$, so $c^p = [x^p, y] = e$. And $c \ne e$: otherwise every commutator would be $e$ and $G$ would be abelian. So $G'$ has order $p$.

$G$ need not be finite: $D_4 \times \mathbb{Z}$ has centre of index $4$ and derived subgroup of order $2$.

**Techniques.** [[tech.compute-with-central-commutators]].

**Where else.** [[grp.extensions.commutators-depend-on-cosets]]; [[grp.pgroups.non-abelian-order-p-cubed-shape]], the case $\lvert G \rvert = p^3$; [[grp.extensions.derived-exponent-divides-index]], which bounds the exponent of $G'$ for any finite index of the centre, with the transfer in place of the move.

</details>

<!-- unit: kind=exercise id=x.tech.compute-with-central-commutators.04 form=true-false marking=rule level=3 check=attacked -->
**Exercise 4.** True or false? If the centre of a group $G$ has index $6$, then every element of $G'$ other than $e$ has order $3$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A centre of finite index suggests central commutators, but here $G/Z(G)$ has order $6$, cannot be cyclic ([[grp.cosets.quotient-by-centre-cyclic]]) and so is $S_3$ ([[grp.classification.order-up-to-7]]), which is not abelian: $G' \not\le Z(G)$, and the move does not apply. Schur's bound ([[grp.extensions.derived-exponent-divides-index]]) gives only that elements of $G'$ have order dividing $6$. Look instead for an abelian normal subgroup on which conjugation acts, and write commutators through that action.

**Answer.** True.

Let $Z = Z(G)$ and let $N$ be the preimage in $G$ of the subgroup of order $3$ of $G/Z \cong S_3$. Then $N$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]), and $N/Z$ is cyclic, generated by $nZ$ say; so $N$ is generated by $n$ and central elements, and is abelian. Choose $t \in G \setminus N$, so that $G = N \cup tN$, and let $\sigma(m) = t m t^{-1}$ for $m \in N$, an automorphism of $N$. Since $G/N$ has order $2$, $t^2 \in N$, and as $N$ is abelian, $\sigma^2$, which is conjugation by $t^2$, is the identity on $N$.

Let $D = \lbrace \sigma(m)\, m^{-1} : m \in N \rbrace$. Because $N$ is abelian, $m \mapsto \sigma(m) m^{-1}$ is a homomorphism $N \to N$, so $D$ is a subgroup.

- *$D$ has exponent dividing $3$.* For $m \in N$, $m^3 \in Z$ because $N/Z$ has order $3$; so $\sigma(m^3) = m^3$ and $(\sigma(m) m^{-1})^3 = \sigma(m^3)\, m^{-3} = e$.
- *$D$ is normal in $G$.* $N$ is abelian, so it centralises $D$; and $t D t^{-1} = \lbrace \sigma^2(m) \sigma(m)^{-1} \rbrace = \lbrace m\, \sigma(m)^{-1} \rbrace = D^{-1} = D$.
- *$G/D$ is abelian.* $G$ is generated by $t$ and $N$; the images of the elements of $N$ commute with one another, and $t m t^{-1} m^{-1} = \sigma(m) m^{-1} \in D$, so the image of $t$ commutes with them too.

So $G' \le D$ ([[grp.solvable.abelian-quotient-criterion]]), and every element of $G'$ has order $1$ or $3$. $S_3$ itself, $S_3 \times C_k$ and the dicyclic group of order $12$ are examples, each with $G'$ of order $3$.

**Techniques.** None from the registry. The solution writes commutators with $t$ through the action of $t$ on the abelian normal subgroup $N$: in additive notation on $N$, the commutator $[t, m]$ is $(\sigma - 1)m$, and $D$ is the image of $\sigma - 1$, killed by $3$ because $\sigma - 1$ kills $3N \le Z$. This move is proposed in the nilpotent cluster as [[tech.linearise-commutators-on-an-abelian-normal-subgroup]] and is not yet in the registry.

**Where else.** [[grp.extensions.derived-exponent-divides-index]]; Exercise 3, where the index is $p^2$ and the move works; [[grp.nilpotent.dihedral-nilpotent]], where commutators with a cyclic normal subgroup are computed in the same way.

</details>

<!-- unit: kind=exercise id=x.tech.compute-with-central-commutators.05 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 5.** Let $G$ be a group in which every commutator commutes with every element, and let $x, y \in G$ have orders $8$ and $12$. Which orders can $[x, y]$ have? Give an example of each.

<details>
<summary>Solution</summary>

*How the choice could be made.* Central commutators and orders of elements: a commutator can be raised to a power by raising one of its entries.

**Answer.** $1$, $2$ or $4$, and each occurs.

Write $[x, y] = xyx^{-1}y^{-1}$. Since $[x, y]$ commutes with $x$ and $y$, $[x^m, y^n] = [x, y]^{mn}$ for all integers $m, n$ ([[grp.solvable.central-commutator-powers]]); so $[x, y]^8 = [x^8, y] = e$ and $[x, y]^{12} = [x, y^{12}] = e$. So the order of $[x, y]$ divides $\gcd(8, 12) = 4$.

Examples, in $G = U_3(\mathbb{Z}/4) \times C_{24}$ with $C_{24}$ written additively. Here $U_3(\mathbb{Z}/4)$ is the group of upper unitriangular $3 \times 3$ matrices over $\mathbb{Z}/4$; write $(a, b, z)$ for the matrix with $a$, $b$, $z$ in places $(1, 2)$, $(2, 3)$, $(1, 3)$, so that $(a, b, z)(a', b', z') = (a + a', b + b', z + z' + ab')$. Multiplying out, $[(a, b, z), (a', b', z')] = (0, 0, ab' - a'b)$, and $(0, 0, w)$ commutes with every element, since the term $ab'$ of the product vanishes when either factor has $a = b = 0$. So $U_3(\mathbb{Z}/4)$ has central commutators, and so has $G$, as $C_{24}$ is abelian. In $U_3(\mathbb{Z}/4)$, $(1, 0, 0)$ and $(0, 1, 0)$ have order $4$, $(2, 0, 0)$ has order $2$, and the commutator formula gives $[(1,0,0), (0,1,0)] = (0, 0, 1)$, of order $4$, and $[(2,0,0),(0,1,0)] = (0, 0, 2)$, of order $2$. In $C_{24}$, $3$ has order $8$ and $8$ has order $3$, $2$ has order $12$. The order of a pair is the least common multiple of the orders of its entries.

- Order $4$: $x = ((1,0,0), 3)$, of order $\operatorname{lcm}(4, 8) = 8$, and $y = ((0,1,0), 8)$, of order $\operatorname{lcm}(4, 3) = 12$; $[x, y] = ((0,0,1), 0)$.
- Order $2$: $x = ((2,0,0), 3)$, of order $8$, and the same $y$; $[x, y] = ((0,0,2), 0)$.
- Order $1$: $x = (e, 3)$ and $y = (e, 2)$, of orders $8$ and $12$, which commute.

**Techniques.** [[tech.compute-with-central-commutators]].

**Where else.** [[grp.solvable.central-commutator-powers]]; [[grp.nilpotent.coprime-orders-commute]], whose class-$2$ case is the same computation with $\gcd(m, n) = 1$; Exercise 3.

</details>

<!-- unit: kind=exercise id=x.tech.compute-with-central-commutators.06 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 6.** The dicyclic group $\mathrm{Dic}_3$ of order $12$ ([[grp.zoo.dic3]]) is generated by $a$ of order $6$ and $b$ with $b^2 = a^3$ and $b a b^{-1} = a^{-1}$; its elements are $a^k$ and $a^k b$ for $0 \le k \le 5$. Find the number of elements of each order. Then compute $(ab)^3$ and compare it with $a^3 b^3 [b, a]^3$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A product $(ab)^3$ invites the formula for powers of a product. But $[b, a] = b a b^{-1} a^{-1} = a^{-2}$, and $b a^{-2} b^{-1} = a^2 \ne a^{-2}$ (as $a^4 \ne e$), so the commutator is not central and the formula has no warrant. There is a normal form and a rule for moving $b$ past powers of $a$: $b a^k = a^{-k} b$. Use those.

**Answer.** One element of order $1$, one of order $2$ ($a^3$), two of order $3$ ($a^2, a^4$), six of order $4$ (all $a^k b$), two of order $6$ ($a, a^5$). $(ab)^3 = a^4 b$, while $a^3 b^3 [b, a]^3 = b$.

The powers $a^k$ have order $6/\gcd(k, 6)$. For the others, $(a^k b)^2 = a^k (b a^k b^{-1}) b^2 = a^k a^{-k} a^3 = a^3$, of order $2$, so each $a^k b$ has order $4$.

$(ab)^3 = (ab)^2\, ab = a^3 \cdot ab = a^4 b$. On the other side, $[b, a]^3 = a^{-6} = e$ and $b^3 = b^2 b = a^3 b$, so $a^3 b^3 [b, a]^3 = a^6 b = b$. The two differ, as they may: the formula needs a central commutator.

**Techniques.** None from the registry. The solution computes in the normal form $a^k$, $a^k b$ with the rule $b a^k = a^{-k} b$; it does not count the normal forms to bound the order, which is the move recorded as [[tech.rewrite-to-a-normal-form]], since the elements are listed in the statement.

**Where else.** [[grp.zoo.dic3-power-formula]]; [[grp.zoo.dicn-element-orders]]; [[grp.solvable.false-power-of-product-without-centrality]].

</details>

<!-- unit: kind=exercise id=x.tech.compute-with-central-commutators.07 form=prove marking=judged level=1 check=attacked -->
**Exercise 7.** Let $p$ be a prime and $G$ a group of order $p^3$. Show that $x^p \in Z(G)$ for every $x \in G$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A group of order $p^3$ is a cue for the move, and the move works; but the statement is about cosets of the centre, and the quotient $G/Z(G)$ answers it in one line. Here the near idea is the shorter one.

If $G$ is abelian there is nothing to prove. Otherwise $\lvert Z(G) \rvert = p$: the centre is not trivial ([[grp.pgroups.centre-nontrivial]]), not all of $G$, and not of index $p$, since a cyclic quotient $G/Z(G)$ would make $G$ abelian ([[grp.cosets.quotient-by-centre-cyclic]]). So $G/Z(G)$ is a non-cyclic group of order $p^2$, that is $C_p \times C_p$ ([[grp.pgroups.order-p-squared-classification]]), of exponent $p$. So $(xZ(G))^p = Z(G)$, which says $x^p \in Z(G)$.

With the move: $G' = Z(G)$ has order $p$ ([[grp.pgroups.non-abelian-order-p-cubed-shape]]), so $[x^p, y] = [x, y]^p = e$ for every $y$. This needs $G' \le Z(G)$ and $\lvert G' \rvert = p$; the quotient argument needs only the shape of $G/Z(G)$.

**Techniques.** [[tech.work-in-a-quotient]].

**Where else.** [[grp.cosets.quotient-by-centre-cyclic]]; [[tech.compute-with-central-commutators.eg-power-map-into-the-centre]], which starts from this fact; Exercise 10.

</details>

<!-- unit: kind=exercise id=x.tech.compute-with-central-commutators.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** Let $A$ be a subgroup of $Z(G)$ such that $G/A \cong C_n \times C_n$ with $n$ odd. Show that $x \mapsto x^n$ is a homomorphism from $G$ to $A$. Does the same hold when $n = 2$?

<details>
<summary>Solution</summary>

*How the choice could be made.* $G$ is a central extension with abelian quotient, so all commutators lie in $A$ and are central; the question is whether an $n$-th power map is a homomorphism. This is the move's home ground, and the parity of $n$ will matter.

$G/A$ is abelian, so $G' \le A \le Z(G)$ ([[grp.solvable.abelian-quotient-criterion]]). $G/A$ has exponent $n$, so $x^n \in A$ for every $x$. Write $[y, x] = yxy^{-1}x^{-1}$. As $[y, x]$ commutes with $y$ and $x$, $[y, x]^n = [y^n, x]$ ([[grp.solvable.central-commutator-powers]]), and this is $e$, since $y^n$ is central. By the collection formula for a central commutator ([[grp.solvable.power-of-product-with-central-commutator]]),

$$(xy)^n = x^n\, y^n\, [y, x]^{n(n-1)/2} = x^n y^n \big([y, x]^n\big)^{(n-1)/2} = x^n y^n ,$$

where $(n-1)/2$ is an integer because $n$ is odd. So $x \mapsto x^n$ is a homomorphism, with values in $A$.

For $n = 2$ it fails: let $D_4 = \langle r, s \rangle$ be the dihedral group of order $8$, with $r$ a rotation of order $4$ and $s$ a reflection. Then $D_4$ with $A = Z(D_4) = \lbrace e, r^2 \rbrace$ has $D_4/A \cong C_2 \times C_2$ ([[grp.zoo.d4-quotient-by-centre]]), and $(rs)^2 = e \ne r^2 = r^2 s^2$.

**Techniques.** [[tech.compute-with-central-commutators]].

**Where else.** [[tech.compute-with-central-commutators.eg-power-map-into-the-centre]]; [[grp.nilpotent.power-map-in-class-two]]; [[tech.compute-with-central-commutators.false-squaring-in-class-two]].

</details>

<!-- unit: kind=exercise id=x.tech.compute-with-central-commutators.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $G$ be generated by two elements $a$ and $b$. Show that $G'$ is the normal closure of $[a, b]$, the smallest normal subgroup of $G$ containing $[a, b]$. Is $G'$ always equal to $\langle [a, b] \rangle$?

<details>
<summary>Solution</summary>

*How the choice could be made.* Nothing says that commutators are central, so the move is not available, and the question is which subgroup the commutators generate. An abelian quotient decides it: a normal subgroup contains $G'$ exactly when the quotient by it is abelian.

Let $N$ be the normal closure of $c = [a, b]$ ([[grp.cosets.normal-closure]]). $G'$ is a normal subgroup containing $c$, so $N \le G'$. In $G/N$ the images $\bar a, \bar b$ satisfy $[\bar a, \bar b] = \bar c = e$, so they commute; $G/N$ is generated by two commuting elements, hence abelian, and $G' \le N$ ([[grp.solvable.abelian-quotient-criterion]]). So $G' = N$.

$G'$ need not be $\langle c \rangle$. In $S_4 = \langle (1\,2\,3\,4), (1\,2) \rangle$, conjugating $(1\,2)$ by $(1\,2\,3\,4)$ gives $(2\,3)$, so $c = (2\,3)(1\,2) = (1\,3\,2)$, and $\langle c \rangle$ has $3$ elements, while $S_4' = A_4$ has $12$ ([[grp.solvable.eg-derived-subgroup-of-symmetric-groups]]). If $c$ commutes with $a$ and $b$, it is central, its normal closure is $\langle c \rangle$, and then $G' = \langle c \rangle$: the starting point of the move for two-generated groups.

The product rules give a second proof, by expanding each commutator of words in $a^{\pm 1}, b^{\pm 1}$ into conjugates of $c^{\pm 1}$; the quotient avoids the bookkeeping.

**Techniques.** [[tech.work-in-a-quotient]], through the abelian quotient $G/N$.

**Where else.** [[grp.nilpotent.lower-factors-from-generators]]; [[grp.zoo.a4-derived-subgroup-and-quotient]]; the comparison with [[tech.expand-a-commutator-of-products]] under "Near techniques".

</details>

<!-- unit: kind=exercise id=x.tech.compute-with-central-commutators.10 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 10.** The following argument claims that every non-abelian group of order $p^3$, for $p$ an odd prime, has exponent $p$. Exactly one step is wrong. Which, and why?

1. $G' = Z(G)$, and it has order $p$.
2. For all $x, y \in G$, $(xy)^p = x^p y^p [y, x]^{p(p-1)/2} = x^p y^p$, since $[y, x]^p = e$ and $p$ divides $p(p-1)/2$.
3. So $\varphi(x) = x^p$ is a homomorphism, and its kernel $K = \lbrace x : x^p = e \rbrace$ is a subgroup.
4. $G/Z(G) \cong C_p \times C_p$, so $G$ is generated by two elements $x, y$, and each has order $p$, because $xZ(G)$ and $yZ(G)$ have order $p$.
5. So $K$ contains a set of generators of $G$; hence $K = G$, and $G$ has exponent $p$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Steps 1 to 3 are the move, correctly applied: the collection formula $(xy)^p = x^p y^p [y, x]^{p(p-1)/2}$ for central commutators ([[grp.solvable.power-of-product-with-central-commutator]]), with $[y, x] = yxy^{-1}x^{-1}$ of order dividing $p$. The suspicious step is the one that passes from the quotient to the group.

**Answer.** Step 4. That $xZ(G)$ has order $p$ in $G/Z(G)$ says $x^p \in Z(G)$, not $x^p = e$.

The other half of step 4, that $G$ is generated by two elements, is sound here, although it does not follow from $G/Z(G) \cong C_p \times C_p$ alone. Take $x, y$ whose cosets generate $G/Z(G)$, so that $G = \langle x, y \rangle Z(G)$. Then $[x, y] \ne e$, for otherwise $x$, $y$ and $Z(G)$ would all commute with one another and $G$ would be abelian; and $[x, y] \in G' = Z(G)$, which has order $p$ by step 1. So $Z(G) = \langle [x, y] \rangle \le \langle x, y \rangle$, and $G = \langle x, y \rangle$.

A witness is the group $M$ of pairs $(u, k)$, $u \in \mathbb{Z}/p^2$, $k \in \mathbb{Z}/p$, with $(u, k)(u', k') = (u + (1+p)^k u',\ k + k')$, the non-abelian group $C_{p^2} \rtimes C_p$ of [[grp.pgroups.non-abelian-order-p-cubed-odd]]; it is a group because $u \mapsto (1+p)u$ is an automorphism of $\mathbb{Z}/p^2$ of order $p$. It is generated by $(1, 0)$ and $(0, 1)$, and $(1, 0)^n = (n, 0)$, so $(1, 0)$ has order $p^2$. In fact no two elements of order $p$ generate $M$: by steps 1 to 3 they lie in the kernel $K$, which here has order $p^2$ ([[tech.compute-with-central-commutators.eg-power-map-into-the-centre]]). Steps 1, 2, 3 and 5 are correct, and step 5 follows from step 4.

**Techniques.** [[tech.compute-with-central-commutators]], in steps 1 to 3; the error is in reading the quotient.

**Where else.** [[grp.pgroups.omega-of-order-p-cubed]]; [[grp.zoo.false-exponent-p-means-abelian]], where the Heisenberg group of exponent $p$ appears; Exercise 7.

</details>

<!-- unit: kind=exercise id=x.tech.compute-with-central-commutators.11 form=order-lines marking=rule level=1 check=attacked -->
**Exercise 11.** Let $G$ be a group in which every commutator is central, and let $x, y \in G$. Put the lines that prove $[x^m, y] = [x, y]^m$ for every integer $m$ in order. Two lines do not belong.

- (A) For $m < 0$: $e = [x^{-m} x^m, y] = [x^{-m}, y]\,[x^m, y] = [x, y]^{-m}\,[x^m, y]$, so $[x^m, y] = [x, y]^m$.
- (B) For all $a, b, w \in G$, $[ab, w] = (a [b, w] a^{-1})\,[a, w]$.
- (C) Since $[x, y]$ is central, $x$ and $y$ commute.
- (D) Hence $[x^m, y] = [x, y]^m$ for every integer $m$.
- (E) As $[b, w]$ is central, $a [b, w] a^{-1} = [b, w]$; and $[a, w]$ is central too, so $[ab, w] = [a, w]\,[b, w]$.
- (F) Since $x$ commutes with $[x, y]$, $x^m y = y x^m$ for every $m$.
- (G) For $m \ge 0$, by induction: both sides are $e$ when $m = 0$, and if $[x^m, y] = [x, y]^m$ then $[x^{m+1}, y] = [x \cdot x^m, y] = [x, y]\,[x^m, y] = [x, y]^{m+1}$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The statement says that the commutator $[x, y] = xyx^{-1}y^{-1}$ is multiplicative in its first variable, for powers of one element; the proof is the product rule with the conjugation removed, then an induction.

**Answer.** B, E, G, A, D. Lines C and F do not belong.

B is the product rule ([[grp.solvable.commutator-identities]]) and E removes the conjugation using centrality; G is the induction for $m \ge 0$, using E with $a = x$, $b = x^m$; A treats negative $m$ using E with $a = x^{-m}$, $b = x^m$, and the case $-m > 0$ from G, so it must come after G; D concludes. Line C is false: in the dihedral group $D_4 = \langle r, s \rangle$ of order $8$, with $r$ a rotation of order $4$ and $s$ a reflection, the commutator $[r, s] = r^2$ is central, but $r$ and $s$ do not commute. Line F is false for the same pair, with $m = 1$.

**Techniques.** [[tech.compute-with-central-commutators]], together with an induction on $m$.

**Where else.** [[grp.solvable.central-commutator-powers]], which needs only that $[x, y]$ commutes with $x$ and $y$; [[grp.nilpotent.class-two-identities]]; Exercise 12.

</details>

<!-- unit: kind=exercise id=x.tech.compute-with-central-commutators.12 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 12.** In the group $U_3(\mathbb{Z})$ of integer upper unitriangular $3 \times 3$ matrices, let $X = I + E_{12}$ and $Y = I + E_{23}$, where $E_{ij}$ is the matrix with $1$ in place $(i, j)$ and $0$ elsewhere, and let $[g, h] = ghg^{-1}h^{-1}$. The following proof that $X^m Y^n = Y^n X^m$ exactly when $mn = 0$ has a step missing. Supply it.

1. $[X, Y] = I + E_{13} = C$, and $C$ commutes with every element of $U_3(\mathbb{Z})$.
2. (missing)
3. $C^k = I + kE_{13}$, which is $I$ only when $k = 0$.
4. So $X^m Y^n = Y^n X^m$ if and only if $[X^m, Y^n] = I$, if and only if $C^{mn} = I$, if and only if $mn = 0$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Line 1 states that the commutator is central and line 4 uses $C^{mn}$: the missing step turns a commutator of powers into a power of the commutator.

**Answer.** Step 2: *for all integers $m$ and $n$, $[X^m, Y^n] = C^{mn}$*, because the commutator $C$ of $X$ and $Y$ commutes with $X$ and $Y$ ([[grp.solvable.central-commutator-powers]]).

Writing $(a, b, z)$ for the matrix with $a$, $b$, $z$ in places $(1, 2)$, $(2, 3)$, $(1, 3)$, the product is $(a, b, z)(a', b', z') = (a + a', b + b', z + z' + ab')$ and the commutator of $(a, b, z)$ and $(a', b', z')$ is $(0, 0, ab' - a'b)$; so $X = (1, 0, 0)$, $Y = (0, 1, 0)$, $[X, Y] = (0, 0, 1 \cdot 1 - 0 \cdot 0) = (0, 0, 1)$, and $C^k = (0, 0, k)$. One could also multiply out $X^m = I + mE_{12}$ and $Y^n = I + nE_{23}$: $X^m Y^n = I + mE_{12} + nE_{23} + mnE_{13}$ and $Y^n X^m = I + mE_{12} + nE_{23}$.

**Techniques.** [[tech.compute-with-central-commutators]].

**Where else.** [[grp.nilpotent.unitriangular-over-integers]]; [[grp.solvable.eg-commutators-in-heisenberg]]; Exercise 1.

</details>

<!-- unit: kind=exercise id=x.tech.compute-with-central-commutators.13 form=explore marking=judged level=3 check=attacked -->
**Exercise 13.** Let $G$ be a group in which every commutator is central, and suppose $G'$ is finite, of exponent $d$.

(a) For which integers $n$ is $x \mapsto x^n$ an endomorphism of $G$?

(b) Work out the answer for the dihedral group $D_4$ of order $8$, and for $U_3(\mathbb{F}_p)$, $U_3(\mathbb{Z}/9)$ and $U_3(\mathbb{F}_3) \times C_9$, where $U_3(R)$ is the group of upper unitriangular $3 \times 3$ matrices over $R$. In which of them is some power map an endomorphism that is neither trivial nor the identity?

(c) What changes if commutators are not assumed central?

<details>
<summary>Solution</summary>

*How the choice could be made.* The question is about $(xy)^n$ against $x^n y^n$ in a group with central commutators: collect the power and read off the condition.

**(a)** *$x \mapsto x^n$ is an endomorphism exactly when $d$ divides $n(n-1)/2$.* With $[y, x] = yxy^{-1}x^{-1}$ central, the collection formula $(xy)^n = x^n y^n [y, x]^{n(n-1)/2}$ holds ([[grp.solvable.power-of-product-with-central-commutator]]), so $(xy)^n = x^n y^n$ exactly when $[y, x]^{n(n-1)/2} = e$. If $d \mid n(n-1)/2$ this holds for all $x, y$. Conversely, if it holds for all $x, y$, every commutator has order dividing $n(n-1)/2$; $G'$ is abelian (it is central) and generated by commutators, so every element of $G'$ has order dividing $n(n-1)/2$, and $d \mid n(n-1)/2$.

**(b)** Write $(a, b, z)$ for the matrix of $U_3(R)$ with $a$, $b$, $z$ in places $(1, 2)$, $(2, 3)$, $(1, 3)$; then $(a, b, z)(a', b', z') = (a + a', b + b', z + z' + ab')$, the commutator of $(a, b, z)$ and $(a', b', z')$ is $(0, 0, ab' - a'b)$, which is central, and $(a, b, z)^n = (na, nb, nz + ab\, n(n-1)/2)$ ([[tech.compute-with-central-commutators.eg-heisenberg-exponent]], whose derivation holds over any commutative ring). In $U_3(R)$ the commutators $(0, 0, w)$ thus run through all of $\lbrace (0, 0, w) \rbrace$, so $d$ is the additive exponent of $R$.

For $d$ odd the condition is $d \mid n(n-1)$. In particular, if $d$ is a power of an odd prime, it is $n \equiv 0$ or $1 \pmod d$, since $n$ and $n - 1$ are coprime and so the prime divides only one of them.

- $D_4$: $d = 2$, so $n \equiv 0, 1 \pmod 4$. $D_4$ has exponent $4$, so these are the trivial map and the identity.
- $U_3(\mathbb{F}_p)$, $p$ odd: $d = p$, so $n \equiv 0, 1 \pmod p$; the exponent is $p$, so again only the trivial map and the identity. ($U_3(\mathbb{F}_2) \cong D_4$.)
- $U_3(\mathbb{Z}/9)$: $d = 9$, so $n \equiv 0, 1 \pmod 9$. The exponent is $9$ (by the power formula, $(a, b, z)^9 = (9a, 9b, 9z + 36ab) = (0, 0, 0)$), so again nothing new.
- $U_3(\mathbb{F}_3) \times C_9$: $d = 3$, so $n \equiv 0, 1 \pmod 3$, while the exponent is $9$. So $x \mapsto x^3$, $x^4$, $x^6$ and $x^7$ are endomorphisms that are neither trivial nor the identity; $x \mapsto x^3$ has image of order $3$ ([[tech.compute-with-central-commutators.eg-power-map-into-the-centre]]).

A pattern: such a map needs an $n$ with $d \mid n(n-1)/2$ that is not congruent to $0$ or $1$ modulo $\exp(G)$. In the first three groups the exponent of $G$ is as small as $d$ allows, and there is none; in the fourth the exponent is larger. Another example: in a non-abelian group of order $p^3$, $p$ odd, with an element of order $p^2$, the map $x \mapsto x^p$ is one, with image the centre.

**(c)** Then the criterion of (a) is neither sufficient nor necessary, with $d$ the exponent of $G'$. The formula is gone. *Not sufficient:* in $S_3$, $G' = A_3$ and $d = 3$, which divides $3 \cdot 2/2 = 3$; but only $n \equiv 0, 1 \pmod 6$ give endomorphisms of $S_3$, so $x \mapsto x^3$ is not one ([[tech.compute-with-central-commutators.false-odd-exponent-without-centrality]]). *Not necessary:* in $A_4$, $G' = V_4$ and $d = 2$, and $A_4$ has exponent $6$, so $x \mapsto x^6$ is the trivial endomorphism and $x \mapsto x^7$ the identity, although $6 \cdot 5/2 = 15$ and $7 \cdot 6/2 = 21$ are odd. (In $A_4$ the power maps that are endomorphisms are exactly those with $n \equiv 0, 1 \pmod 6$.) In any group, the set of $n$ for which $x \mapsto x^n$ is an endomorphism is closed under multiplication, since the composite of $x \mapsto x^n$ and $x \mapsto x^k$ is $x \mapsto x^{nk}$; and it contains $-1$ exactly when the group is abelian.

*What else a reader might find.* For $n$ with $x \mapsto x^n$ an endomorphism, the kernel $\lbrace x : x^n = e \rbrace$ and the image $\lbrace x^n : x \in G \rbrace$ are subgroups, and for finite $G$ the product of their orders is $\lvert G \rvert$. When $G$ is a finite $p$-group with $p$ odd and $d = p$, and $n = p$, these are the subgroups usually written $\Omega_1(G)$, generated by the elements of order dividing $p$, and $G^p$, generated by the $p$-th powers; here each is exactly the set named, and $\lvert \Omega_1(G) \rvert \cdot \lvert G^p \rvert = \lvert G \rvert$.

**Techniques.** [[tech.compute-with-central-commutators]].

**Where else.** [[grp.nilpotent.power-map-in-class-two]]; [[grp.pgroups.p-th-power-map-class-two]]; [[tech.compute-with-central-commutators.false-odd-p-without-exponent-p]].

</details>

<!-- unit: kind=exercise id=x.tech.compute-with-central-commutators.14 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 14.** Settle each statement.

(a) If $(xy)^2 = x^2 y^2$ for all $x, y \in G$, then $G$ is abelian.

(b) If $(xy)^3 = x^3 y^3$ for all $x, y \in G$, then $G$ is abelian.

<details>
<summary>Solution</summary>

*How the choice could be made.* Both look like questions about powers of products. But the hypothesis holds for all pairs, and the first thing to try with an identity in two free letters is to cancel. If cancelling does not finish, look for a group where the power of a product collects cleanly.

**Answer.** (a) True. (b) False.

(a) $xyxy = xxyy$; cancel $x$ on the left and $y$ on the right: $yx = xy$.

(b) Cancelling gives only $yxyx = xxyy$, that is $(yx)^2 = x^2 y^2$, which does not force commutativity. Let $U_3(\mathbb{F}_3)$ be the group of upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_3$, and write $(a, b, z)$ for the matrix with $a$, $b$, $z$ in places $(1, 2)$, $(2, 3)$, $(1, 3)$, so that $(a, b, z)(a', b', z') = (a + a', b + b', z + z' + ab')$. Multiplying out, the commutator $[x, y] = xyx^{-1}y^{-1}$ of $(a, b, z)$ and $(a', b', z')$ is $(0, 0, ab' - a'b)$; it commutes with every element, since the term $ab'$ of the product vanishes when either factor has $a = b = 0$, and its cube is $(0, 0, 3(ab' - a'b)) = (0, 0, 0)$. So the collection formula for central commutators ([[grp.solvable.power-of-product-with-central-commutator]]) gives $(xy)^3 = x^3 y^3 [y, x]^3 = x^3 y^3$ for all $x, y$; and the group is not abelian, since $[(1,0,0), (0,1,0)] = (0, 0, 1)$. (Both sides are in fact $e$, since the group has exponent $3$.)

**Techniques.** None from the registry for (a), which cancels; [[tech.compute-with-central-commutators]] for (b).

**Where else.** [[grp.foundations.exponent-two-abelian]], the other classical consequence of cancelling in squares; [[grp.zoo.false-exponent-p-means-abelian]]; Exercise 13.

</details>

## Where it lives

The move is [[tech.compute-with-central-commutators]] in the registry. Places where it is used, or where the plan of the library calls for it:

- **Its identities.** [[grp.solvable.central-commutator-powers]] and [[grp.solvable.power-of-product-with-central-commutator]], with the witnesses [[grp.solvable.false-commutator-is-multiplicative]], [[grp.solvable.false-commutator-power-rule-without-centrality]] and [[grp.solvable.false-power-of-product-without-centrality]]; [[grp.nilpotent.class-two-identities]] and [[grp.pgroups.class-two-identities]].
- **The pairing.** [[grp.pgroups.class-two-commutator-pairing]], [[grp.nilpotent.class-two-commutator-pairing]], [[grp.extensions.commutators-depend-on-cosets]], [[grp.extensions.commutator-pairing]], [[grp.pgroups.extraspecial-symplectic-form]].
- **Power maps.** [[grp.nilpotent.power-map-in-class-two]], [[grp.pgroups.p-th-power-map-class-two]], [[grp.pgroups.omega-of-order-p-cubed]], [[grp.pgroups.order-p-cubed-invariants]]; the failures [[grp.nilpotent.false-power-of-product-in-class-two]] and [[grp.pgroups.false-p-th-power-map-homomorphism]].
- **The standard groups.** [[grp.zoo.heisenberg-p-exponent]], [[grp.solvable.eg-commutators-in-heisenberg]], [[grp.pgroups.false-heisenberg-exponent-p-for-all-p]], [[grp.zoo.q8-versus-d4]], [[grp.extensions.false-pairing-determines-class]], [[grp.nilpotent.unitriangular-over-integers]].
- **One element at a time.** [[grp.nilpotent.grun-lemma.proof-commutator-map-is-a-homomorphism]] and the proposed [[tech.commutator-map-is-a-homomorphism]]; Problem 3, the class-$2$ case of [[grp.nilpotent.coprime-orders-commute]].
- **In this lesson.** Problems 1 to 3; the five worked instances; Exercises 1, 3, 5, 8, 10 (steps 1 to 3), 11, 12, 13 and part (b) of Exercise 14.

## Check record

**State.** This lesson has been written, scripted and attacked once. The attacker examined every unit; every objection below is resolved (fixed or answered), no objection is open and no unit is disputed. Every unit is marked `attacked`; those whose concrete claims are all asserted by the script under their own id are marked `attacked,script`. The fixes below have not yet been re-attacked. Nothing here has been read by a mathematician.

**Attack (2026-12-05).** A second agent, given only the path of the lesson, examined it. It worked blind on Problems 1 to 3 and on all fourteen exercises: it removed every `<details>` block and solved each problem and exercise before opening any solution. It re-derived the worked instances, the false statements and the near-technique comparisons while reading them, and it opened the script only after its own computations, which it checked with scripts of its own. It raised sixteen objections.

1. *gap*, [[x.tech.compute-with-central-commutators.13]] (c). "Then (a) fails in both directions" was shown in one direction only: $S_3$ with $n = 3$ shows that $d \mid n(n-1)/2$ is not sufficient, but in $S_3$ every $n$ that gives an endomorphism has $3 \mid n(n-1)/2$, so $S_3$ does not show that it is not necessary. Fixed: (c) now says that the criterion is neither sufficient nor necessary, keeps $S_3$ for the first, and adds $A_4$ for the second: $d = 2$, $A_4$ has exponent $6$, and $x \mapsto x^6$ (trivial) and $x \mapsto x^7$ (the identity) are endomorphisms although $15$ and $21$ are odd. The script asserts that the endomorphisms $x \mapsto x^n$ of $A_4$ are exactly those with $n \equiv 0, 1 \pmod 6$, the exponents, and $A_4' = V_4$.
2. *nit*, [[tech.compute-with-central-commutators.false-odd-p-without-exponent-p]]. "It is the smallest witness" implied uniqueness; the attacker built a second witness of order $729$, not isomorphic to $U_3(\mathbb{Z}/9)$ (it has an element of order $27$, while $U_3(\mathbb{Z}/9)$ has exponent $9$). Fixed: "It is a witness of least order". The second witness is not used in the lesson; the script builds it as the attacker did, on triples over $\mathbb{Z}/9$ with a carry term in the product, and asserts that the product is associative (by the cocycle identity on all triples of pairs), that the group has class $2$ and a centre of order $9$, that $(XY)^3 \ne X^3 Y^3$, and that $X$ has order $27$.
3. *error* (minor), "Near techniques" (not a unit), the paragraph on [[tech.expand-one-plus-nilpotent-binomially]]. "For an abstract group of class $2$, such as $Q_8$ ..., there is no matrix $N$ to expand" was false for $Q_8$, which lies in $U_4(\mathbb{F}_2)$. Fixed: the sentence now says that a group given only by a hypothesis, such as the group of Problem 3, comes with no matrix to expand, and notes that a concrete group may still be found inside a unitriangular group, with $I + E_{13} + E_{34}$ and $I + E_{12} + E_{24} + E_{34}$ generating a copy of $Q_8$ in $U_4(\mathbb{F}_2)$, which the script asserts.
4. *unclear*, [[tech.compute-with-central-commutators.false-squaring-in-class-two]], "The step that breaks". "If every commutator has order dividing $2$, then $x \mapsto x^4$ is a homomorphism" omitted centrality and is then false ($A_4$). Fixed: "if every commutator is central and has order dividing $2$"; the unit now gives $A_4$, with $x = (1\,2\,3)$ and $y = (1\,2)(3\,4)$, to show that centrality is needed, and $D_4 \times C_8$ as a group where $x \mapsto x^4$ is a homomorphism that is not trivial. The script asserts both.
5. *gap*, this record and the script's block for the move. The bilinearity of rule 1 was checked on the first $25$ elements of each group (of every seventh element in the largest); for $U_3(\mathbb{Z}/5)$ and $U_3(\mathbb{F}_3) \times C_3$ these lie in an abelian subgroup, so the check there was vacuous. A probe of the old slices found the same fault in the pairing check of [[tech.compute-with-central-commutators.eg-commutator-pairing]], whose first $40$ elements of $U_3(\mathbb{F}_3) \times C_9$ all commute; the power checks on the first $30$ elements were not vacuous in any of the ten groups. Fixed: the script now takes samples of $25$, $30$ and $40$ elements chosen at random with a fixed seed across the whole group (all of it when smaller), and asserts that each sample contains a pair that does not commute. The paragraph "Script" below says so.
6. *gap*, this record, "Units marked `script`". The record stated the meaning of `script` and then listed exceptions; several claims were not asserted under their unit's id: that $U_3(\mathbb{Z}/9)$ has exponent $9$ (asserted only under Exercise 13), and in Exercise 2 $N^2 = E_{13} + E_{24}$, $N^3 = E_{14}$, $N^4 = 0$, $B^9 = (I + E_{14})^3 = I$, $A = (1, 1, 0)$ with $A^3 = (3, 3, 3)$, and $(I + E_{13})(I + E_{34}) = I + E_{13} + E_{34} + E_{14}$. Fixed: the script now asserts each of these under the unit's id, and also, under Exercise 1, the commutator formula on all pairs and the exponent $7$, and under Exercise 6, every step of the solution ($b a^k = a^{-k} b$, $(a^k b)^2 = a^3$, $b^3 = a^3 b$, $[b, a]^3 = e$, $b a^{-2} b^{-1} = a^2$). The paragraph on units marked `script` below now says exactly what is and is not asserted: the minimality arguments of the three false statements are proofs about all groups, not claims about a named group, and the script does not check them.
7. *nit*, this record. Exercise 13 checks $U_3(\mathbb{Z}/9)$ on a sample of pairs, and Problem 3 checks $U_3(\mathbb{Z}/4) \times C_{24}$ on every fifth element, without the record saying so. Fixed: the record now says so, and the script's output lines for both say it too.
8. *nit*, the script's output line for [[x.tech.compute-with-central-commutators.11]]. It said "distractor G fails in D4"; the distractors are C and F. Fixed.
9. *unclear*, many units. Symbols and rules were taken from text outside the unit (FORMAT section 9): the triple notation and $U_3(R)$, the names $r, s, i, j, k$, $E_{ij}$, $Z_2(G)$, "rule 1" or "rule 2 of the move", and "as in Problem 1" or "as in Problem 2". Fixed: each unit now says what its symbols are where they first appear: $U_3(R)$ as the upper unitriangular matrices with $(a, b, z)$ the matrix with $a$, $b$, $z$ in places $(1, 2)$, $(2, 3)$, $(1, 3)$ and the product rule written out; $D_4 = \langle r, s \rangle$ and $Q_8$ described; $E_{ij}$ and $Z_2(G)$ defined; the convention $[x, y] = xyx^{-1}y^{-1}$ stated. Every reference to a rule of the move now gives the identity itself with the unit it comes from ([[grp.solvable.central-commutator-powers]], [[grp.solvable.power-of-product-with-central-commutator]], [[grp.solvable.commutator-identities]]), and every reference to an opening problem is replaced by the identity or a unit id. Answered in part: references to other exercises by number ("Exercise 12") and to the section "Near techniques" are kept, since both are in this file and easy to find.
10. *nit*, [[tech.compute-with-central-commutators.eg-squares-in-d4-and-q8]], [[tech.compute-with-central-commutators.false-odd-p-without-exponent-p]] and the move (not a unit). Units were cited by position ("the second worked instance", "the first worked instance", "the last worked instance below"). Fixed: each is now cited by its id.
11. *nit*, [[tech.compute-with-central-commutators.false-odd-p-without-exponent-p]], last sentence. It used a word that FORMAT section 9 rules out. Fixed: "the map $x \mapsto x^9$ is the trivial homomorphism, since the group has exponent $9$", with the power formula that shows the exponent.
12. *nit*, the move (not a unit), "What it gives". "$n(n-1)/2$ ... is not [a multiple of $n$] when $n$ is even" is false at $n = 0$. Fixed there and in the answer to "What did the three solutions share?": "when $n$ is even and non-zero". The script asserts the statement for $0 < \lvert n \rvert \le 40$.
13. *nit*, [[x.tech.compute-with-central-commutators.02]] and "Near techniques". "The move is unavailable because $U_4(\mathbb{F}_3)$ has class $3$" ignored the version for two elements, which applies to $B$ in $81$ ways. Fixed: both places now say that in every such factorisation $B = xy$ one of $x$, $y$ has order $9$, since $x^3 = y^3 = e$ would give $B^3 = [y^3, x] = e$, so the version for two elements only moves the question to another element of order $9$. The script asserts the count $81$ and the orders.
14. *nit*, [[x.tech.compute-with-central-commutators.10]]. Step 4 also says that $G$ is generated by two elements, which does not follow from $G/Z(G) \cong C_p \times C_p$ alone, and a reader might flag that half as the error. Fixed: the solution now says that this half is sound here and why: $[x, y]$ is a non-trivial element of $G' = Z(G)$, of order $p$ by step 1, so $Z(G) \le \langle x, y \rangle$. The script asserts, in $C_9 \rtimes C_3$, that any two elements whose cosets generate $G/Z(G)$ generate $G$.
15. *nit*, [[x.tech.compute-with-central-commutators.04]] and [[x.tech.compute-with-central-commutators.06]], the technique tags. Exercise 4 tagged a technique that is only proposed, and Exercise 6 tagged [[tech.rewrite-to-a-normal-form]], whose recorded move counts the normal forms, which the solution does not do. Fixed: both now say "None from the registry" and describe the move made; Exercise 4 names the proposed technique as proposed and not yet in the registry, and Exercise 6 says why the registry technique does not fit.
16. *nit*, [[x.tech.compute-with-central-commutators.13]], "What else a reader might find". $\lvert \Omega_1(G) \rvert \cdot \lvert G^p \rvert = \lvert G \rvert$ needs $G$ finite, and $\Omega_1$ and $G^p$ were not defined. Fixed: the paragraph now says "for finite $G$", restricts the names to finite $p$-groups, and defines $\Omega_1(G)$ and $G^p$. The script asserts the product of the orders of kernel and image in five cases.

**Script.** `checks/compute-with-central-commutators.py` runs in about twenty-five seconds and prints one line for each unit it checks, and one each for the move, the three problems and the near-technique comparisons. It builds every group concretely: permutations composed right to left ($S_3$, $S_4$, $A_4$, $D_4$, $D_5$, $D_8$), quaternions ($Q_8$), triples with the Heisenberg product over $\mathbb{Z}/n$ for $n = 2, 3, 4, 5, 7, 9$ and over $\mathbb{Z}$, pairs with a twisted product ($C_{p^2} \rtimes C_p$ for $p = 3, 5$, $C_3 \rtimes C_8$, $\mathrm{Dic}_3$), direct products, and unitriangular matrices over $\mathbb{F}_2$ and $\mathbb{F}_3$. It uses the convention $[x, y] = x y x^{-1} y^{-1}$ throughout and checks against it the sign of every formula of the move on ten groups of class $2$: rule 3 and the agreement of the two conventions on all pairs; the bilinearity of rule 1 on all triples from a sample of $25$ elements, and $[x^m, y^n] = [x, y]^{mn}$ and $(xy)^n = x^n y^n [y, x]^{n(n-1)/2}$ for $-3 \le m, n \le 4$ on all pairs from a sample of $30$ elements. In groups of up to $25$ (respectively $30$) elements the sample is the whole group; in larger ones it is chosen at random with a fixed seed across the whole group, and the script asserts that it contains a pair that does not commute. It checks that the triples multiply as the matrices they stand for. Some checks run on samples, and say so in their output: Problem 3 on every fifth element of $U_3(\mathbb{Z}/4) \times C_{24}$; [[tech.compute-with-central-commutators.eg-commutator-pairing]] on $40$ elements spread across each group; Exercise 5 on every third element for $y$; Exercise 13 on $U_3(\mathbb{Z}/9)$, whose power maps are tested on every fourth element times every ninth.

**Units marked `attacked,script`.** For these, every concrete claim, that is every statement about a named group, element or number, is asserted by the script under the unit's id. The three false statements: for $S_3$, that all commutators lie in $A_3$ and have order $1$ or $3$, the products named, the trivial centre and the conjugation of $[y, x]$ by $x$; for $D_4$ and $Q_8$, their commutators and centres, class $2$, $\lvert G' \rvert = 2$ and the products named, that $S_3$ has trivial centre and $S_3' = A_3$, that $x \mapsto x^4$ is an endomorphism of $D_4$, $Q_8$, $C_2 \times D_4$ and $D_4 \times C_8$ (with an image of order $2$ in the last), and the products named in $A_4$; for $U_3(\mathbb{Z}/9)$, the order $729$, the centre, the commutator formula on all pairs, the cube formula on all elements, $(XY)^3 = (3, 3, 6) \ne (3, 3, 0) = X^3 Y^3$, the exponent $9$, and, as a check of the steps of the minimality argument on this group, that $X Z(G)$ has order $9$ and that $Y^j \in \langle X \rangle Z(G)$ only for $9 \mid j$. Each of the three also argues that its witness has least order. These arguments are proofs about all groups, from [[grp.classification.order-up-to-7]] for the first two and by a counting argument for every odd $p$ for the third; they are not claims about a named group, the attacker re-derived them, and the script does not check them. Exercises 1, 2, 6 and 14: every number and every claim about the groups named, including, for Exercise 2, the $81$ factorisations of $B$ with $x$ or $y$ of order $9$. Part (a) of Exercise 14 is a proof by cancellation, true in every group, and is not scripted; Exercise 14 was marked `none` before the attack and is marked `attacked,script` since the fixes, its part (b) being asserted in full. The general identities these units cite, such as $(xy)^n = x^n y^n [y, x]^{n(n-1)/2}$, are taken from the units named and are checked by the script only on the groups listed above.

**Units marked `attacked` only, for which the script checks instances.** Each makes a claim for a whole family that a script cannot assert in full. [[tech.compute-with-central-commutators.eg-heisenberg-exponent]]: the power formula for every element and $-6 \le n < 12$, the exponent, centre and derived subgroup for $p = 2, 3, 5, 7$, and for $p = 2$ the order statistics ($1$, $5$, $2$, as in $D_4$), the orders of $X$, $Y$, $XY$, and that $X, Y$ generate. [[tech.compute-with-central-commutators.eg-commutator-pairing]]: that $[x, y]$ depends only on cosets of the centre and $[y, x] = [x, y]^{-1}$, on samples of $40$ elements, and that $\exp(G')$ divides $\exp(G/Z(G))$, on the ten groups; $G' = \langle [x, y] \rangle$ for five groups generated by two elements; the determinant formula in $U_3(\mathbb{F}_3)$ and $U_3(\mathbb{F}_5)$. [[tech.compute-with-central-commutators.eg-power-map-into-the-centre]]: the power maps of $U_3(\mathbb{F}_3) \times C_9$, $C_9 \rtimes C_3$, $C_{25} \rtimes C_5$, $U_3(\mathbb{F}_3)$, $U_3(\mathbb{F}_5)$, with images and kernels. [[tech.compute-with-central-commutators.eg-squares-in-d4-and-q8]]: for $D_4$ and $Q_8$, that $q$ is well defined, the formula for $q(uv)$, the pairing, the squares and the order statistics; that every non-abelian group of order $8$ is covered is the classification, not checked. [[tech.compute-with-central-commutators.eg-second-centre]]: $D_8$ and $S_3 \times D_4$, for the element named and for every element of $Z_2(G)$. Exercise 3: seven groups with centre of index $p^2$. Exercise 4: $S_3$, $S_3 \times C_2$, $S_3 \times C_3$, $S_3 \times C_4$, $\mathrm{Dic}_3$ and $C_3 \rtimes C_8$, including the subgroup $D$. Exercise 5: the three examples, and the bound on a sample of pairs in that group. Exercise 7: six groups of orders $8$, $27$ and $125$. Exercise 8: four groups, and the failure in $D_4$. Exercise 9: five groups and the count in $S_4$. Exercise 10: the groups $C_{p^2} \rtimes C_p$ for $p = 3, 5$, and for $p = 3$ that any two elements whose cosets generate $G/Z(G)$ generate $G$. Exercise 11: the identity for $-5 \le m \le 5$ in $D_4$, $Q_8$, $U_3(\mathbb{F}_3)$, and the failure of lines C and F. Exercise 12: $\lvert m \rvert, \lvert n \rvert \le 8$. Exercise 13: the criterion of (a) for $0 \le n \le 2\exp(G)$ in nine groups ($U_3(\mathbb{Z}/9)$ on a sample of pairs), the exponents in (b), the power maps of $S_3$ and $A_4$ in (c), and the orders of kernel and image in five cases.

The opening problems and the near-technique comparisons are not units; their concrete claims are asserted too: in Problem 1 the counts of elements of order $p$ in the five groups of order $27$ and of order $125$ (the abelian ones as products of cyclic groups) and the sets $\lbrace x : x^2 = e \rbrace$ in $D_4$ and $Q_8$; in Problem 2 the condition on $k$ for $\lvert k \rvert \le 40$ and $p = 2, 3, 5, 7$; in Problem 3 the claim on eleven groups of class $2$, one of them sampled; under "Near techniques" the orders of $A$ and $B$, $B^3 = I + E_{14}$, the non-central commutator in $U_4(\mathbb{F}_3)$, the $81$ factorisations of $B$, the copy of $Q_8$ in $U_4(\mathbb{F}_2)$, and the normal closure in $A_4$; under "The move", that $n(n-1)/2$ is a multiple of $n$ exactly for odd $n$, for $0 < \lvert n \rvert \le 40$.

**Not checked.** The statements cited from other clusters, taken from the units named, some of them planned and not yet written; in particular the classification of the groups of order $p^3$ and of order at most $7$, which the minimality arguments and the count of involutions use.
