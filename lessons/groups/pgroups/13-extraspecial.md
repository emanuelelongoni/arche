---
id: lesson.grp.pgroups.extraspecial
title: Extraspecial groups
cluster: grp.pgroups
state: draft
assumes:
  - id: grp.pgroups.class-two-identities
    reason: Every proof of the lesson computes with central commutators. The rules [xy, z] = [x, z][y, z], [x^m, y] = [x, y]^m and (xy)^m = x^m y^m [y, x]^(m(m-1)/2) are used in the proofs of the form, of the decomposition, of the normal form and of the power form.
  - id: grp.pgroups.class-two-commutator-pairing
    reason: The form on G/Z(G) of the main theorem is the commutator pairing of that theorem, written with exponents; Proof A of the theorem on the form cites it for the three properties.
  - id: grp.pgroups.non-abelian-order-p-cubed-shape
    reason: The proof of the decomposition uses that a non-abelian group of order p^3 has centre of order p; the example on order p^3 uses that Z = G' = Phi there.
  - id: grp.pgroups.p-th-power-map-class-two
    reason: The power form is linear for odd p because x -> x^p is then a homomorphism; the classification and Exercise 14 use this.
  - id: grp.pgroups.order-p-cubed
    reason: The classification names the factors of order p^3 by that theorem, and for n = 1 it is that theorem; the example on C_4 o D_4 recognises Q_8 by its six elements of order 4.
  - id: grp.pgroups.omega-of-order-p-cubed
    reason: Step 1 of the proof of the classification, for odd p, uses that in a non-abelian group of order p^3 and exponent p^2 the elements with g^p = e form a subgroup of order p^2.
  - id: grp.pgroups.central-quotient-of-order-p-squared
    reason: The comparison of the two proofs of the class count, and Exercise 9, point to that theorem, where the class of a non-central element is a coset of G' for the same reason; no proof here depends on it.
  - id: grp.pgroups.elementary-abelian
    reason: G/Z(G) is treated as a vector space over F_p, its subgroups as subspaces and homomorphisms from it to Z(G) as linear functionals.
  - id: grp.pgroups.elementary-abelian-subgroup-count
    reason: Exercises 10 and 13 use the numbers of lines, planes and hyperplanes of F_p^4.
  - id: grp.pgroups.frattini-of-p-group
    reason: The definition is unpacked with Phi(G) = G^p G' and with the fact that G/Phi(G) is elementary abelian; the proofs that a subgroup or a central product is extraspecial compute Phi this way.
  - id: grp.pgroups.normal-meets-centre
    reason: Exercise 5 uses that a non-trivial normal subgroup of a p-group meets the centre.
  - id: grp.pgroups.normal-of-order-p-central
    reason: Exercise 7 uses that a normal subgroup of order p of a p-group is central.
  - id: grp.pgroups.centre-index-at-least-p-squared
    reason: The example on C_4 o D_4 and Exercise 13 use that the centre of a non-abelian p-group has index at least p^2.
  - id: grp.pgroups.order-16-list
    reason: The false statement on order p^4 quotes the list of the nine non-abelian groups of order 16 from that lesson, which is not yet written.
  - id: grp.products.direct-product
    reason: The external central product is a quotient of a direct product.
  - id: grp.products.centre-of-product
    reason: The subgroup divided out in the definition of the central product lies in Z(G) x Z(H), the centre of G x H.
  - id: grp.products.internal-direct-product
    reason: Exercise 14 recognises a direct product from two commuting subgroups that generate and have intersection {e}.
  - id: grp.homs.first-isomorphism
    reason: The proof about central products identifies HK with a quotient of H x K; several proofs compare the index of a kernel with the order of an image.
  - id: grp.homs.correspondence
    reason: Subgroups of G that contain Z(G) are matched with subgroups of G/Z(G) in the theorem on classes and abelian subgroups and in Exercises 5, 10 and 13.
  - id: grp.homs.inner-automorphisms
    reason: Exercise 15 uses that the inner automorphisms form a group isomorphic to G/Z(G).
  - id: grp.cosets.product-formula
    reason: The proof of the decomposition computes |HC| = |H||C|/|H cap C|.
  - id: grp.cosets.lagrange
    reason: Orders of subgroups and of elements of a p-group are powers of p; used throughout.
  - id: grp.actions.orbit-counting
    reason: Proof B of the class count writes the number of classes as the average order of a centraliser.
  - id: grp.solvable.derived-subgroup
    reason: The definition uses the derived subgroup G'.
  - id: grp.nilpotent.frattini-subgroup-definition
    reason: The definition uses the Frattini subgroup Phi(G).
  - id: grp.zoo.d4
    reason: D_4 is one of the two extraspecial groups of order 8 and a building block of the examples.
  - id: grp.zoo.q8
    reason: Q_8 is the other extraspecial group of order 8.
  - id: grp.zoo.heisenberg-p
    reason: The Heisenberg group is the extraspecial group of order p^3 and exponent p, for odd p.
  - id: grp.zoo.dn
    reason: The dihedral groups of order 16 and 32 are the witnesses of a false statement and of Exercise 7.
techniques: [tech.turn-the-commutator-into-a-form, tech.find-a-central-element-in-a-normal-subgroup, tech.ask-what-the-proof-used, tech.do-linear-algebra-over-fp, tech.compute-with-central-commutators, tech.count-elements-by-order, tech.induct-on-the-order, tech.rewrite-to-a-normal-form, tech.change-the-presentation, tech.separate-existence-completeness-distinctness, tech.distinguish-by-an-invariant, tech.fibres-are-cosets, tech.map-into-a-product-by-components, tech.compare-sizes-to-force-equality, tech.count-orbits-by-averaging, tech.count-two-ways, tech.realise-inside-a-concrete-group, tech.search-the-small-groups-first, tech.drop-a-hypothesis, tech.translate-into-commutator-language, tech.lift-from-a-quotient]
connections:
  - from: grp.pgroups.extraspecial-symplectic-form
    rel: specialises
    to: grp.pgroups.class-two-commutator-pairing
    reason: The commutator pairing G/Z x G/Z -> G' exists whenever G' lies in Z(G); for an extraspecial group both G/Z and G' are vector spaces over F_p, G' of dimension one, and the pairing becomes an alternating bilinear form with trivial radical.
  - from: grp.pgroups.extraspecial-classification
    rel: generalises
    to: grp.pgroups.order-p-cubed
    reason: For n = 1 the two extraspecial groups of order p^3 are the two non-abelian groups of order p^3 of that theorem, and the invariants that separate them (involutions for p = 2, exponent for odd p) are the same.
  - from: grp.pgroups.extraspecial-central-product-decomposition
    rel: uses
    to: grp.pgroups.non-abelian-order-p-cubed-shape
    reason: Each factor <x_i, y_i> is a non-abelian group of order p^3, and the proof needs that its centre has order p to identify that centre with Z(G).
  - from: grp.pgroups.extraspecial-normal-form
    rel: generalises
    to: grp.pgroups.heisenberg-recognition
    reason: For n = 1 and data (0, 0) the normal form x^a y^b z^c, its product rule and the isomorphism it gives are those of the recognition theorem for the Heisenberg group.
  - from: grp.pgroups.central-product
    rel: same-idea-as
    to: grp.products.central-product
    reason: Both define the central product as (G x H)/D with D the pairs (a, t(a)^-1), and inside a group as two commuting subgroups that generate; this lesson states only what it needs for centres of order p.
  - from: grp.pgroups.false-central-products-of-different-factors-differ
    rel: same-idea-as
    to: grp.products.d4-d4-is-q8-q8
    reason: Both exhibit the generators r_1, s_1 r_2 and r_2, s_2 r_1 of two commuting quaternion subgroups of D_4 o D_4.
  - from: grp.pgroups.extraspecial-classes
    rel: generalises
    to: grp.pgroups.central-quotient-of-order-p-squared
    reason: In both, the class of a non-central element x is the coset x G', because g -> [x, g] is a homomorphism onto G'; there the central quotient has order p^2, here it has order p^(2n).
checks:
  scripts: [checks/extraspecial.py]
  attack: {date: 2026-12-10, objections: 6, open: 0, note: "first mathematical attack with SageMath"}
---

# Extraspecial groups

Throughout, $p$ is a prime and all groups are finite. Commutators are $[x, y] = x y x^{-1} y^{-1}$ ([[grp.solvable.commutator]]), as in [[lesson.grp.pgroups.class-two-and-order-p-cubed]], so that $xy = [x, y]\,yx$ and $x y x^{-1} = [x, y]\, y$. The blueprint of this cluster writes $x^{-1} y^{-1} x y$; in a group whose commutators are central the two agree, as that lesson shows, and that covers every extraspecial group. The only groups of this lesson with non-central commutators are the dihedral groups $D_8$ and $D_{16}$; there $[r, s] = r^2$ is computed in this lesson's convention (the other gives $r^{-2}$), and the subgroup $G'$ is the same in both. $G'$ is the derived subgroup ([[grp.solvable.derived-subgroup]]) and $\Phi(G)$ the Frattini subgroup ([[grp.nilpotent.frattini-subgroup-definition]]); for a $p$-group, $\Phi(G) = G^p G'$ is generated by the $p$-th powers and the commutators, and $G/\Phi(G)$ is elementary abelian ([[grp.pgroups.frattini-of-p-group]]).

The groups used:

- $D_4 = \langle r, s \rangle$ with $|r| = 4$, $|s| = 2$, $s r s^{-1} = r^{-1}$ ([[grp.zoo.d4]]); its centre is $\lbrace e, r^2 \rbrace$.
- $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ with $i^2 = j^2 = k^2 = ijk = -1$ ([[grp.zoo.q8]]); its centre is $\lbrace 1, -1 \rbrace$.
- For odd $p$: the Heisenberg group $H_p$, of order $p^3$ and exponent $p$ ([[grp.zoo.heisenberg-p]]), and the group $M_{p^3} = C_{p^2} \rtimes C_p$, generated by $x$ of order $p^2$ and $y$ of order $p$ with $y x y^{-1} = x^{1+p}$, of order $p^3$ and exponent $p^2$. By [[grp.pgroups.order-p-cubed]] these are the two non-abelian groups of order $p^3$, as $D_4$ and $Q_8$ are the two of order $8$.
- $D_8$ and $D_{16}$, the dihedral groups of order $16$ and $32$ ([[grp.zoo.dn]]).

## Two cases first

<!-- unit: kind=pair id=grp.pgroups.pair-gluing-two-groups-of-order-8 check=attacked,script -->
**Two groups of order $8$, and three ways of gluing two of them.**

*Case 1: $D_4$ and $Q_8$.* Each has a centre of order $2$; write $z$ for its non-identity element ($z = r^2$ in $D_4$, $z = -1$ in $Q_8$). In each, the square of every element lies in $\lbrace e, z \rbrace$, and so does every commutator. Sort the eight elements by their square:

| group | elements $g$ with $g^2 = e$ | elements $g$ with $g^2 = z$ |
|---|---|---|
| $D_4$ | $e,\ r^2,\ s,\ rs,\ r^2 s,\ r^3 s$ (six) | $r,\ r^3$ (two) |
| $Q_8$ | $1,\ -1$ (two) | $\pm i,\ \pm j,\ \pm k$ (six) |

*Case 2: gluing along the centres.* Let $A$ and $B$ each be $D_4$ or $Q_8$, with central elements $z_A$ and $z_B$. In the direct product $A \times B$ the element $(z_A, z_B)$ is central of order $2$, and we pass to the quotient by $\lbrace (e, e), (z_A, z_B) \rbrace$. So an element of the new group is a pair $(g, h)$, where $(g, h)$ and $(g z_A, h z_B)$ count as the same element. The new group has $64 / 2 = 32$ elements, and in it $(z_A, e)$ and $(e, z_B)$ have become one element: the two centres have been glued together.

The element given by $(g, h)$ has square given by $(g^2, h^2)$, and this is the identity of the new group exactly when $(g^2, h^2)$ is $(e, e)$ or $(z_A, z_B)$. So we count the pairs $(g, h)$ whose two squares are "the same" (both trivial, or both the central element), using the table:

| glued groups | pairs with $g^2 = e = h^2$ | pairs with $g^2 = z_A$, $h^2 = z_B$ | elements of the new group with square $e$ | of order $2$ |
|---|---|---|---|---|
| $D_4$ and $D_4$ | $6 \cdot 6 = 36$ | $2 \cdot 2 = 4$ | $40 / 2 = 20$ | $19$ |
| $D_4$ and $Q_8$ | $6 \cdot 2 = 12$ | $2 \cdot 6 = 12$ | $24 / 2 = 12$ | $11$ |
| $Q_8$ and $Q_8$ | $2 \cdot 2 = 4$ | $6 \cdot 6 = 36$ | $40 / 2 = 20$ | $19$ |

(Each element of the new group is given by exactly two pairs, which is why the counts are halved; the last column leaves out the identity.)

**Prompt.** $D_4$ and $Q_8$ are not isomorphic, and yet gluing two copies of $D_4$ and gluing two copies of $Q_8$ give groups with the same number of elements of each order. Are those two groups of order $32$ isomorphic? In the count, what was actually used about $D_4$ and $Q_8$? And in all five groups (the two of order $8$, the three of order $32$), which subgroup contains every square and every commutator?

<details>
<summary>What the two cases share</summary>

In all five groups there is one central subgroup $Z$ of order $2$ which is the whole centre, contains every commutator and contains every square. The quotient by it has every square trivial, so it is a vector space over $\mathbb{F}_2$, of dimension $2$ for the groups of order $8$ and $4$ for those of order $32$. The count used only the function "is $g^2$ equal to $e$ or to $z$", which depends only on the coset $gZ$: a function from that vector space to $\mathbb{F}_2$. For $D_4$ it takes the value $0$ three times and $1$ once; for $Q_8$ it is the other way round. What matters for the glued group is the difference (number of zeros) $-$ (number of ones), which is $2$ for $D_4$ and $-2$ for $Q_8$, and these differences multiply under gluing: $2 \cdot 2 = (-2)(-2) = 4$ and $2 \cdot (-2) = -4$.

The two groups with $19$ involutions are isomorphic ([[grp.pgroups.false-central-products-of-different-factors-differ]]): inside $D_4$ glued to $D_4$ there are two quaternion subgroups that commute with each other. The lesson shows that for every $n$ there are exactly two groups of order $2^{1+2n}$ of this kind, and exactly two of order $p^{1+2n}$ for every odd prime $p$.

</details>

## Statements

<!-- unit: kind=definition id=grp.pgroups.extraspecial-group check=attacked,script -->
**Definition (extraspecial group).** A finite $p$-group $G$ is *extraspecial* if

$$Z(G) = G' = \Phi(G) \quad\text{and this subgroup has order } p .$$

Three consequences are used all the time. Let $G$ be extraspecial and $Z = Z(G)$.

1. $G$ is not abelian, since $G' \ne \lbrace e \rbrace$. In particular the trivial group and the groups of order $p$ and $p^2$ are not extraspecial.
2. Every commutator of $G$ lies in $Z$, so the identities for central commutators hold in $G$ ([[grp.pgroups.class-two-identities]]).
3. $G/Z = G/\Phi(G)$ is elementary abelian ([[grp.pgroups.frattini-of-p-group]]); in particular $x^p \in Z$ for every $x \in G$.

The three subgroups need not be compared separately: a $p$-group with $Z(G) = G'$ of order $p$ is extraspecial, and so is one with $Z(G) = \Phi(G)$ of order $p$ (Exercises 4 and 6). But neither $|Z(G)| = p$ alone, nor $|G'| = p$ alone, nor $G' = \Phi(G)$ of order $p$ is enough ([[grp.pgroups.false-centre-of-order-p-extraspecial]], [[grp.pgroups.false-derived-of-order-p-extraspecial]]).

<!-- unit: kind=definition id=grp.pgroups.central-product check=attacked,script -->
**Definition and proposition (central product).**

*External.* Let $G$ and $H$ be groups, $A \le Z(G)$ and $B \le Z(H)$ central subgroups, and $\theta : A \to B$ an isomorphism. The set

$$D_\theta = \lbrace (a, \theta(a)^{-1}) : a \in A \rbrace$$

is a subgroup of $Z(G) \times Z(H)$, which is the centre of $G \times H$ ([[grp.products.centre-of-product]]), so it is normal in $G \times H$. The *central product of $G$ and $H$ along $\theta$* is the quotient

$$G \circ_\theta H = (G \times H)/D_\theta .$$

The case of this lesson is $A = Z(G)$ and $B = Z(H)$, both of order $p$: the central product *with the centres identified by $\theta$*. For $p = 2$ there is only one isomorphism $\theta$. We write $G \circ H$ when there is only one $\theta$ or when the result is known not to depend on it up to isomorphism, as it is for extraspecial groups ([[grp.pgroups.extraspecial-classification]]); in general it does depend on $\theta$ (Exercise 8).

*Internal.* A group $P$ is the *internal central product* of subgroups $H_1, \dots, H_n$ if $P = H_1 H_2 \cdots H_n$ and every element of $H_i$ commutes with every element of $H_j$ whenever $i \ne j$.

*The two agree.*

1. In $P = G \circ_\theta H$ the maps $g \mapsto (g, e)D_\theta$ and $h \mapsto (e, h)D_\theta$ are injective homomorphisms. Their images $\bar G$ and $\bar H$ commute elementwise, $P = \bar G \bar H$, and $\bar G \cap \bar H$ is the image of $A$, which is also the image of $B$: the element $a \in A$ and the element $\theta(a) \in B$ have the same image. For finite groups $|P| = |G|\,|H| / |A|$.
2. If $P$ is the internal central product of two subgroups $H$ and $K$, then $H \cap K \le Z(P)$, the map $(h, k) \mapsto hk$ is a surjective homomorphism $H \times K \to P$ with kernel $\lbrace (a, a^{-1}) : a \in H \cap K \rbrace$, and so $P \cong H \circ_\theta K$ with $A = B = H \cap K$ and $\theta$ the identity map. For finite groups $|P| = |H|\,|K| / |H \cap K|$.

The cluster on products treats central products in general ([[grp.products.central-product]], [[grp.products.central-product-recognition]]); only the two facts above are needed here, and they are proved below.

<!-- unit: kind=theorem id=grp.pgroups.central-product-of-extraspecial-groups check=attacked -->
**Theorem (a central product of extraspecial groups is extraspecial).** Let $P$ be a group that is the internal central product of two subgroups $H$ and $K$, both extraspecial $p$-groups for the same prime $p$, with

$$H \cap K = Z(H) = Z(K) .$$

Then $P$ is extraspecial, $Z(P) = H \cap K$, and $|P| = |H|\,|K|/p$. In particular, if $G$ and $H$ are extraspecial $p$-groups and $\theta : Z(G) \to Z(H)$ is an isomorphism, then $G \circ_\theta H$ is extraspecial of order $|G|\,|H|/p$.

The hypothesis $H \cap K = Z(H) = Z(K)$ is needed: the direct product $D_4 \times D_4$ is the internal central product of its two factors, which meet in $\lbrace e \rbrace$, and its centre has order $4$.

<!-- unit: kind=theorem id=grp.pgroups.extraspecial-symplectic-form check=attacked -->
**Theorem (the commutator form; the order is $p^{1+2n}$).** Let $G$ be an extraspecial $p$-group, $Z = Z(G)$, $z$ a generator of $Z$, and $V = G/Z$. Write $\bar x = xZ$, and write $V$ additively, so that $\overline{xy} = \bar x + \bar y$ and $\overline{x^k} = k \bar x$.

1. $V$ is a vector space over $\mathbb{F}_p$, and there is a well-defined map $f : V \times V \to \mathbb{F}_p$ with
   $$[x, y] = z^{f(\bar x, \bar y)} \qquad \text{for all } x, y \in G .$$
   It is *bilinear* (linear in each variable), *alternating* ($f(v, v) = 0$ for all $v$, and hence $f(u, v) = -f(v, u)$), and *non-degenerate* (if $f(u, v) = 0$ for every $v \in V$, then $u = 0$).
2. $\dim V$ is even and positive: $\dim V = 2n$ with $n \ge 1$. So $|G| = p^{1+2n}$.
3. $V$ has a basis $e_1, f_1, \dots, e_n, f_n$ with $f(e_i, f_i) = 1$ for every $i$ and $f$ equal to $0$ on every other pair of basis vectors, in either order, apart from $f(f_i, e_i) = -1$. Such a basis is called a *symplectic basis*.

Replacing $z$ by another generator $z^k$ of $Z$ replaces $f$ by $k^{-1} f$. Two elements $x, y$ commute exactly when $f(\bar x, \bar y) = 0$; for a subset $W \subseteq V$ we write $W^\perp = \lbrace v \in V : f(v, w) = 0 \text{ for all } w \in W \rbrace$.

Where the three parts of the definition enter: $G' \le Z(G)$ makes the commutator multiplicative in each variable; $\Phi(G) \le Z(G)$ makes $V$ a vector space; $|G'| = p$ makes the values of the form lie in $\mathbb{F}_p$; and non-degeneracy says that only the elements of $Z(G)$ commute with everything. The evenness of the dimension uses that $f$ is alternating, not just that $f(u, v) = -f(v, u)$: for $p = 2$ the two are different (Exercise 16).

<!-- unit: kind=theorem id=grp.pgroups.extraspecial-central-product-decomposition check=attacked -->
**Theorem (decomposition into groups of order $p^3$).** Let $G$ be an extraspecial group of order $p^{1+2n}$, $Z = Z(G)$ and $z$ a generator of $Z$. Call elements $x_1, y_1, \dots, x_n, y_n$ of $G$ a *symplectic family for $z$* if

$$[x_i, y_i] = z \ \text{ for every } i, \qquad\text{and}\qquad [x_i, x_j] = [y_i, y_j] = e \ \text{ for all } i, j, \qquad [x_i, y_j] = e \ \text{ for } i \ne j .$$

1. $G$ has a symplectic family for $z$.
2. For every symplectic family, the cosets $\bar x_1, \bar y_1, \dots, \bar x_n, \bar y_n$ form a symplectic basis of $G/Z$, and the subgroups $H_i = \langle x_i, y_i \rangle$ satisfy:
   - each $H_i$ is a non-abelian group of order $p^3$ with $Z(H_i) = Z$;
   - $H_i$ and $H_j$ commute elementwise for $i \ne j$;
   - $G = H_1 H_2 \cdots H_n$;
   - for $n \ge 2$ and each $i$, the intersection of $H_i$ with the product of the other $H_j$ is $Z$.

So $G$ is the internal central product of $n$ non-abelian subgroups of order $p^3$, any two of which meet in their common centre $Z$. By part 2 of [[grp.pgroups.central-product]], applied $n - 1$ times, $G \cong (\cdots((H_1 \circ H_2) \circ H_3) \cdots) \circ H_n$, with the centres identified at each step.

For $n = 1$ the theorem says that $G = \langle x, y \rangle$ for any two elements with $[x, y] = z$.

<!-- unit: kind=theorem id=grp.pgroups.extraspecial-normal-form check=attacked -->
**Theorem (normal form; the data of a symplectic family determine the group).** Let $G$ be an extraspecial group of order $p^{1+2n}$, $z$ a generator of $Z = Z(G)$, and $x_1, y_1, \dots, x_n, y_n$ a symplectic family for $z$. Since $x^p \in Z$ for every $x$, there are numbers $\varepsilon_i, \delta_i \in \lbrace 0, 1, \dots, p - 1 \rbrace$ with

$$x_i^p = z^{\varepsilon_i}, \qquad y_i^p = z^{\delta_i} .$$

Call the list $(\varepsilon_1, \delta_1), \dots, (\varepsilon_n, \delta_n)$ the *data* of the family. For integers $a_1, b_1, \dots, a_n, b_n, c$ put

$$w(a, b, c) = x_1^{a_1} y_1^{b_1}\, x_2^{a_2} y_2^{b_2} \cdots x_n^{a_n} y_n^{b_n}\, z^c .$$

1. Every element of $G$ equals $w(a, b, c)$ for exactly one choice of exponents with $0 \le a_i, b_i, c < p$.
2. For all integer exponents,
   $$w(a, b, c)\, w(a', b', c') = w\Bigl(a + a',\ b + b',\ c + c' - \sum_{i=1}^n b_i a'_i\Bigr),$$
   and $w(a, b, c)$ is unchanged if some $a_i$ is replaced by $a_i + p$ and $c$ by $c - \varepsilon_i$, or some $b_i$ by $b_i + p$ and $c$ by $c - \delta_i$, or $c$ by $c + p$.
3. If $G^\ast$ is an extraspecial group of the same order with a symplectic family $x_1^\ast, y_1^\ast, \dots$ for a generator $z^\ast$ of its centre, and the two families have the same data, then there is an isomorphism $G \to G^\ast$ with $x_i \mapsto x_i^\ast$, $y_i \mapsto y_i^\ast$ and $z \mapsto z^\ast$.

<!-- unit: kind=theorem id=grp.pgroups.extraspecial-power-form check=attacked -->
**Theorem (the $p$-th power map on $G/Z$).** Let $G$ be an extraspecial group of order $p^{1+2n}$, $z$ a generator of $Z = Z(G)$, $V = G/Z$ and $f$ the commutator form for $z$. There is a well-defined map $q : V \to \mathbb{F}_p$ with

$$x^p = z^{q(\bar x)} \qquad\text{for all } x \in G .$$

1. If $p$ is odd, $q$ is linear: $q(u + v) = q(u) + q(v)$.
2. If $p = 2$, then $q(u + v) = q(u) + q(v) + f(u, v)$ for all $u, v \in V$. In particular $q(u + v) = q(u) + q(v)$ whenever $f(u, v) = 0$.
3. The number of $x \in G$ with $x^p = e$ is $p$ times the number of $v \in V$ with $q(v) = 0$.
4. Let $x_1, y_1, \dots, x_n, y_n$ be a symplectic family for $z$ with data $(\varepsilon_i, \delta_i)$.
   - If $p$ is odd: when every $\varepsilon_i$ and $\delta_i$ is $0$, $q = 0$, $G$ has exponent $p$ and all $p^{1+2n}$ elements satisfy $x^p = e$. Otherwise $q \ne 0$, $G$ has exponent $p^2$, and exactly $p^{2n}$ elements satisfy $x^p = e$; they form a subgroup of index $p$.
   - If $p = 2$: put $s = \sum_i \varepsilon_i \delta_i$. The number of $v \in V$ with $q(v) = 0$ is $\tfrac12 \bigl(4^n + (-1)^s\, 2^n\bigr)$, the number of $x \in G$ with $x^2 = e$ is $4^n + (-1)^s\, 2^n$, and the number of elements of order $2$ is $4^n + (-1)^s\, 2^n - 1$.

For $p = 2$ the map $q$ is not linear, and the elements with $x^2 = e$ need not form a subgroup: in $D_4$ there are six of them, whereas in $Q_8$ they form the centre.

<!-- unit: kind=theorem id=grp.pgroups.extraspecial-classification check=attacked,script -->
**Theorem (classification of extraspecial groups).** Let $p$ be a prime and $n \ge 1$. Up to isomorphism there are exactly two extraspecial groups of order $p^{1+2n}$, and by [[grp.pgroups.extraspecial-symplectic-form]] every extraspecial $p$-group has such an order.

- *$p = 2$.* The two groups are the central product of $n$ copies of $D_4$, and the central product of $n - 1$ copies of $D_4$ and one copy of $Q_8$ (for $n = 1$: $D_4$ and $Q_8$). The first has $2^{2n} + 2^n - 1$ elements of order $2$ and the second has $2^{2n} - 2^n - 1$. Moreover $D_4 \circ D_4 \cong Q_8 \circ Q_8$, and a central product of copies of $D_4$ and $Q_8$, with centres identified, is isomorphic to the first group if the number of copies of $Q_8$ is even and to the second if it is odd.
- *$p$ odd.* The two groups are the central product of $n$ copies of $H_p$, which has exponent $p$, and the central product of $n - 1$ copies of $H_p$ and one copy of $M_{p^3} = C_{p^2} \rtimes C_p$, which has exponent $p^2$ and exactly $p^{2n}$ elements with $x^p = e$ (for $n = 1$: $H_p$ and $M_{p^3}$). Moreover $M_{p^3} \circ M_{p^3} \cong H_p \circ M_{p^3}$, and a central product of copies of $H_p$ and $M_{p^3}$ is isomorphic to the first group exactly when no copy of $M_{p^3}$ occurs.

Here "the central product of $n$ groups of order $p^3$" means the iterated external central product $(\cdots(E_1 \circ_{\theta_1} E_2) \cdots) \circ_{\theta_{n-1}} E_n$ with the centres identified at each step; by [[grp.pgroups.central-product-of-extraspecial-groups]] each step gives an extraspecial group, whose centre has order $p$, so the next step makes sense. The isomorphism type does not depend on the isomorphisms $\theta_i$ chosen, nor on the order of the factors. In terms of a symplectic family with data $(\varepsilon_i, \delta_i)$: for $p = 2$ the group is the first one exactly when $\sum_i \varepsilon_i \delta_i$ is even; for odd $p$ exactly when all $\varepsilon_i$ and $\delta_i$ are $0$.

For $n = 1$ the theorem is the non-abelian part of [[grp.pgroups.order-p-cubed]].

<!-- unit: kind=theorem id=grp.pgroups.extraspecial-classes check=attacked,script -->
**Theorem (classes, centralisers and abelian subgroups).** Let $G$ be an extraspecial group of order $p^{1+2n}$ and $Z = Z(G)$.

1. For $x \notin Z$ the centraliser $C_G(x)$ has index $p$, and the conjugacy class of $x$ is the coset $xZ$. So the classes of $G$ are the $p$ one-element classes in $Z$ and the $p^{2n} - 1$ cosets of $Z$ other than $Z$, and $G$ has $p^{2n} + p - 1$ conjugacy classes.
2. Let $A$ be a subgroup of $G$ with $Z \le A$, and $W = A/Z \le V = G/Z$. Then $A$ is abelian exactly when $f(u, v) = 0$ for all $u, v \in W$ (we say $W$ is *isotropic*); $C_G(A)/Z = W^\perp$; and $\dim W^\perp = 2n - \dim W$, so $|C_G(A)| = p^{2n+1}\, p / |A|$.
3. Every abelian subgroup of $G$ has order at most $p^{n+1}$. A subgroup $A$ that is abelian and maximal among the abelian subgroups (no abelian subgroup of $G$ contains it strictly) contains $Z$, has order exactly $p^{n+1}$, and satisfies $C_G(A) = A$.

So the maximal abelian subgroups of $G$ all have the same order, $p^{n+1}$; they are not all isomorphic in general ([[grp.pgroups.eg-extraspecial-groups-of-order-32]]).

## Proofs

<!-- unit: kind=proof id=grp.pgroups.central-product.proof-multiplication-map-and-its-kernel of=grp.pgroups.central-product check=attacked -->
**Proof of the two statements about central products.**

*Idea.* Inside the quotient, compute with pairs; for the converse, multiplication $H \times K \to P$ is a homomorphism because the two subgroups commute, and its kernel is read off directly.

*Statement 1.* Write $D = D_\theta$. First, $D$ is a subgroup: $(a, \theta(a)^{-1})(a', \theta(a')^{-1}) = (aa', \theta(a)^{-1}\theta(a')^{-1}) = (aa', \theta(aa')^{-1})$, because $B$ is abelian and $\theta$ is a homomorphism; and $(a, \theta(a)^{-1})^{-1} = (a^{-1}, \theta(a^{-1})^{-1})$. The map $g \mapsto (g, e)D$ is the composite of the homomorphism $g \mapsto (g, e)$ and the quotient map, so it is a homomorphism. If $(g, e) \in D$ then $g = a$ and $e = \theta(a)^{-1}$ for some $a \in A$; since $\theta$ is injective, $a = e$, so $g = e$. So the map is injective, and likewise $h \mapsto (e, h)D$. In $G \times H$ we have $(g, e)(e, h) = (g, h) = (e, h)(g, e)$, so $\bar G$ and $\bar H$ commute elementwise and every element $(g, h)D$ of $P$ lies in $\bar G \bar H$. Finally $(g, e)D = (e, h)D$ exactly when $(g, h^{-1}) = (e, h)^{-1}(g, e) \in D$, that is, when $g = a \in A$ and $h^{-1} = \theta(a)^{-1}$, that is, $h = \theta(a)$. So $\bar G \cap \bar H = \lbrace (a, e)D : a \in A \rbrace$, and $(a, e)D = (e, \theta(a))D$. Since $|D| = |A|$, $|P| = |G|\,|H|/|A|$.

*Statement 2.* Let $a \in H \cap K$. As an element of $H$ it commutes with every element of $K$; as an element of $K$ it commutes with every element of $H$; so it commutes with every product $hk$, and $P = HK$. Hence $H \cap K \le Z(P)$. Define $\mu : H \times K \to P$ by $\mu(h, k) = hk$. For $h, h' \in H$ and $k, k' \in K$,

$$\mu\bigl((h, k)(h', k')\bigr) = h h' k k' = h k h' k' = \mu(h, k)\,\mu(h', k') ,$$

where the middle step moves $h'$ past $k$, which commute. So $\mu$ is a homomorphism, and it is surjective because $P = HK$. If $hk = e$ then $h = k^{-1} \in H \cap K$, so the kernel is $\lbrace (a, a^{-1}) : a \in H \cap K \rbrace$, which is $D_\theta$ for $A = B = H \cap K$ and $\theta$ the identity. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $P \cong (H \times K)/D_\theta = H \circ_\theta K$, and $|P| = |H|\,|K|/|H \cap K|$. $\blacksquare$

*Uses.* [[grp.products.direct-product]], [[grp.products.centre-of-product]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.pgroups.central-product-of-extraspecial-groups.proof-test-against-each-factor of=grp.pgroups.central-product-of-extraspecial-groups check=attacked -->
**Proof that a central product of extraspecial groups is extraspecial.**

*Idea.* Because $H$ and $K$ commute, a commutator or a $p$-th power of a product $hk$ splits into its $H$-part and its $K$-part; so the centre, the commutators and the $p$-th powers of $P$ are found one factor at a time.

Put $Z = H \cap K = Z(H) = Z(K)$, of order $p$. By part 2 of [[grp.pgroups.central-product]], $|P| = |H|\,|K|/p$, so $P$ is a $p$-group, and $Z \le Z(P)$. Every element of $P$ is $hk$ with $h \in H$, $k \in K$.

*The centre.* Let $hk \in Z(P)$ and $h' \in H$. Then $h k h' = h' h k$. Since $k$ commutes with $h'$, the left side is $h h' k$, so $h h' = h' h$. This holds for every $h' \in H$, so $h \in Z(H) = Z$. In the same way $k \in Z(K) = Z$. So $hk \in Z$, and $Z(P) = Z$.

*The derived subgroup.* For $h, h' \in H$ and $k, k' \in K$, moving the elements of $K$ past those of $H$,

$$[hk, h'k'] = h k\, h' k'\, k^{-1} h^{-1}\, k'^{-1} h'^{-1} = (h h' h^{-1} h'^{-1})(k k' k^{-1} k'^{-1}) = [h, h']\,[k, k'] .$$

Both factors lie in $Z$, because $H' = Z = K'$. So every commutator of $P$ lies in $Z$ and $P' \le Z$; and $P' \ge H' = Z$. Hence $P' = Z$.

*The Frattini subgroup.* Since $h$ and $k$ commute, $(hk)^p = h^p k^p$, and $h^p \in \Phi(H) = Z$, $k^p \in \Phi(K) = Z$ by part 1 of [[grp.pgroups.frattini-of-p-group]]. So every $p$-th power of $P$ lies in $Z$, and by the same theorem $\Phi(P) = P^p P' = Z$.

So $Z(P) = P' = \Phi(P) = Z$ has order $p$, and $P$ is extraspecial. For the last sentence of the theorem: by part 1 of [[grp.pgroups.central-product]], $G \circ_\theta H$ is the internal central product of $\bar G \cong G$ and $\bar H \cong H$, and $\bar G \cap \bar H$ is the image of $Z(G)$, which is $Z(\bar G)$, and equally the image of $Z(H)$, which is $Z(\bar H)$. $\blacksquare$

*Uses.* [[grp.pgroups.central-product]], [[grp.pgroups.frattini-of-p-group]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.pgroups.extraspecial-symplectic-form.proof-radical-of-the-commutator-pairing-is-the-centre of=grp.pgroups.extraspecial-symplectic-form check=attacked -->
**Proof A of the theorem on the commutator form: the pairing, then linear algebra.**

*Idea.* The commutator pairing of a group with central commutators is multiplicative in each variable and alternating, and the only elements whose pairing with every element is the identity are those of the centre. Written with exponents of $z$ this is a non-degenerate alternating form, and such a form splits off planes one at a time, so the dimension is even.

*Part 1.* $V = G/\Phi(G)$ is elementary abelian by [[grp.pgroups.frattini-of-p-group]], so it is a vector space over $\mathbb{F}_p$ in which $k \bar x = \overline{x^k}$ ([[grp.pgroups.elementary-abelian]]). Since $G' \le Z(G)$, [[grp.pgroups.class-two-commutator-pairing]] applies: $\beta(\bar x, \bar y) = [x, y]$ is a well-defined map $V \times V \to G' = Z$, multiplicative in each variable, with $\beta(u, u) = e$, and $\beta(u, v) = e$ for all $v$ only if $u = 0$. Every element of $Z = \langle z \rangle$ is $z^k$ for exactly one $k \in \mathbb{F}_p$; define $f(u, v)$ by $\beta(u, v) = z^{f(u, v)}$. Multiplicativity of $\beta$ in the first variable reads $z^{f(u + u', v)} = z^{f(u, v)} z^{f(u', v)}$, so $f(u + u', v) = f(u, v) + f(u', v)$, and likewise in the second variable; an additive map between vector spaces over $\mathbb{F}_p$ is linear (part 3 of [[grp.pgroups.elementary-abelian]]). So $f$ is bilinear, $f(u, u) = 0$, and $f$ is non-degenerate. Expanding $0 = f(u + v, u + v) = f(u, u) + f(u, v) + f(v, u) + f(v, v) = f(u, v) + f(v, u)$ gives $f(v, u) = -f(u, v)$. If $z$ is replaced by $z_1 = z^k$ with $k \not\equiv 0 \pmod p$, then $z^{f(u,v)} = z_1^{k^{-1} f(u, v)}$, so the new form is $k^{-1} f$.

*Parts 2 and 3.* We prove: if $W$ is a non-zero vector space of finite dimension over $\mathbb{F}_p$ with a non-degenerate alternating bilinear form $f$, then $\dim W$ is even and $W$ has a symplectic basis. Since $G$ is not abelian, $V \ne 0$, so this gives parts 2 and 3, with $|G| = |Z|\,|V| = p \cdot p^{2n}$.

Induct on $\dim W$. Take $u \ne 0$ in $W$. By non-degeneracy there is $v$ with $f(u, v) \ne 0$; dividing $v$ by this scalar, $f(u, v) = 1$. The vectors $u, v$ are linearly independent: if $v = cu$ then $f(u, v) = c\, f(u, u) = 0$, because $f$ is alternating. Let $P$ be the plane they span and

$$P^\perp = \lbrace w \in W : f(w, u) = 0 = f(w, v) \rbrace .$$

For any $w \in W$ put $w' = w - f(w, v)\,u + f(w, u)\,v$. Using $f(u, u) = 0 = f(v, v)$, $f(u, v) = 1$ and $f(v, u) = -1$:

$$f(w', u) = f(w, u) + f(w, u)\,f(v, u) = 0, \qquad f(w', v) = f(w, v) - f(w, v)\,f(u, v) = 0 .$$

So $w' \in P^\perp$ and $w \in P + P^\perp$. If $au + bv \in P^\perp$ then $0 = f(au + bv, v) = a$ and $0 = f(au + bv, u) = -b$; so $P \cap P^\perp = 0$. Hence $W = P \oplus P^\perp$ and $\dim P^\perp = \dim W - 2$. The form restricted to $P^\perp$ is alternating, and it is non-degenerate: if $w \in P^\perp$ and $f(w, w'') = 0$ for all $w'' \in P^\perp$, then also $f(w, P) = 0$, so $f(w, W) = 0$ and $w = 0$. If $P^\perp = 0$, then $\dim W = 2$ and $u, v$ is a symplectic basis. Otherwise, by induction, $\dim P^\perp$ is even and $P^\perp$ has a symplectic basis $e_2, f_2, \dots$; together with $e_1 = u$, $f_1 = v$ it is a symplectic basis of $W$, because $f$ vanishes between $P$ and $P^\perp$. $\blacksquare$

*Uses.* [[grp.pgroups.class-two-commutator-pairing]], [[grp.pgroups.frattini-of-p-group]], [[grp.pgroups.elementary-abelian]].
*Packaging.* Direct for part 1; induction on the dimension for parts 2 and 3.

<!-- unit: kind=proof id=grp.pgroups.extraspecial-symplectic-form.proof-duality-across-a-maximal-abelian-subgroup of=grp.pgroups.extraspecial-symplectic-form check=attacked -->
**Proof B of part 2 (the order is $p^{1+2n}$): a maximal abelian subgroup sits exactly half way.**

*Idea.* Take an abelian subgroup $A$ that is as large as possible. Commutation pairs $G/A$ with $A/Z$, and each of the two embeds in the group of homomorphisms from the other to $Z$. A vector space and its space of functionals have the same size, so $|G/A| = |A/Z|$.

This proof does not use the form $f$, parts 1 and 3, or Proof A.

Let $A$ be an abelian subgroup of $G$ such that no abelian subgroup contains it strictly; one exists because $G$ is finite. Put $Z = Z(G)$.

*Step 1: $Z \le A$ and $C_G(A) = A$.* If $g \in C_G(A)$, then $\langle A, g \rangle$ is abelian, since its generators commute with one another; by maximality $g \in A$. So $C_G(A) \le A$, and $A \le C_G(A)$ because $A$ is abelian. Also $Z \le C_G(A) = A$.

*Step 2: two quotients that are vector spaces.* $A/Z$ is a subgroup of the elementary abelian group $G/Z$. Since $G' = Z \le A$, $A$ is normal in $G$ and $G/A$ is a quotient of $G/Z$, so it is elementary abelian too. For an elementary abelian group $E$ of order $p^k$, the homomorphisms $E \to Z$ are the linear maps from a $k$-dimensional space to a $1$-dimensional one ([[grp.pgroups.elementary-abelian]]); a linear map is fixed by the images of a basis, which may be chosen freely, so there are $p^k = |E|$ of them.

*Step 3: $G/A$ embeds in the homomorphisms $A/Z \to Z$.* For $g \in G$ define $\psi_g : A/Z \to Z$ by $\psi_g(aZ) = [a, g]$. It is well defined, because $[az', g] = [a, g][z', g] = [a, g]$ for $z' \in Z$, and it is a homomorphism, because $[aa', g] = [a, g][a', g]$ ([[grp.pgroups.class-two-identities]], part 2). Since $[a, gh] = [a, g][a, h]$, we have $\psi_{gh} = \psi_g \psi_h$ (the product of functions with values in the abelian group $Z$), so $g \mapsto \psi_g$ is a homomorphism from $G$ to the group of homomorphisms $A/Z \to Z$. Its kernel is the set of $g$ commuting with every $a \in A$, which is $C_G(A) = A$. So $|G/A|$ is at most the number of homomorphisms $A/Z \to Z$, which is $|A/Z|$ by Step 2.

*Step 4: $A/Z$ embeds in the homomorphisms $G/A \to Z$.* For $a \in A$ define $\chi_a : G/A \to Z$ by $\chi_a(gA) = [a, g]$. It is well defined because $[a, ga'] = [a, g][a, a'] = [a, g]$ for $a' \in A$, as $A$ is abelian; it is a homomorphism, and $a \mapsto \chi_a$ is a homomorphism, as in Step 3. Its kernel is the set of $a \in A$ commuting with every $g \in G$, which is $A \cap Z = Z$. So $|A/Z| \le |G/A|$.

*Step 5.* So $|G/A| = |A/Z| = p^n$ for some $n \ge 0$, and $|G| = |Z| \cdot |A/Z| \cdot |G/A| = p^{1+2n}$. If $n = 0$ then $G = Z$ would be abelian; so $n \ge 1$. $\blacksquare$

The proof also shows that every maximal abelian subgroup of $G$ has order $p \cdot p^n = p^{n+1}$, which is part of [[grp.pgroups.extraspecial-classes]].

*Uses.* [[grp.pgroups.class-two-identities]], [[grp.pgroups.elementary-abelian]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct; two inequalities that force an equality.

**Comparing the two proofs.** Proof A turns the group into linear algebra and then never looks at the group again: the evenness is a fact about alternating forms, proved by splitting off a plane, and it produces a symplectic basis, which the decomposition and the classification need. Proof B stays in the group and counts: it uses the pairing only between $A/Z$ and $G/A$, never a basis, and it proves less (the order, and the order of a maximal abelian subgroup) with less. Proof A generalises to any group with $G' \le Z(G)$ and $|G'| = p$, where it gives $[G : Z(G)] = p^{2k}$ ([[x.grp.pgroups.class-two-and-order-p-cubed.16]]). Proof B generalises in another direction: a maximal abelian subgroup that is normal is its own centraliser in any $p$-group, and $G/A$ then embeds in $\operatorname{Aut}(A)$ ([[grp.pgroups.maximal-normal-abelian-self-centralising]]). The proof of the decomposition theorem below proves the order formula a third time, but its idea is that of Proof A, carried out in the group.

<!-- unit: kind=proof id=grp.pgroups.extraspecial-central-product-decomposition.proof-split-off-a-hyperbolic-pair of=grp.pgroups.extraspecial-central-product-decomposition check=attacked -->
**Proof of the decomposition theorem.**

*Idea.* Two elements that do not commute generate a non-abelian subgroup $H$ of order $p^3$. Its centraliser $C$ has index $p^2$ and meets $H$ in $Z$, so $G = HC$; and $C$ is again extraspecial, or is $Z$. Induct.

*Part 1, by induction on $|G|$.* Let $G$ be extraspecial and $z$ a generator of $Z$; assume part 1 for extraspecial groups of smaller order. We do not assume that $|G|$ has the form $p^{1+2n}$; the proof shows it again.

*Step 1: a pair.* Take $x \in G \setminus Z$. Some $y \in G$ has $[x, y] \ne e$. Then $[x, y] = z^d$ with $d \not\equiv 0 \pmod p$; choose $d'$ with $d d' \equiv 1 \pmod p$ and replace $y$ by $y^{d'}$. By part 3 of [[grp.pgroups.class-two-identities]], $[x, y^{d'}] = [x, y]^{d'} = z$. So we may take $[x, y] = z$.

*Step 2: $H = \langle x, y \rangle$ has order $p^3$ and centre $Z$.* Since $z = [x, y] \in H$, $Z \le H$. The quotient $H/Z$ is generated by $\bar x$ and $\bar y$, two elements of order at most $p$ of the abelian group $G/Z$, so $|H/Z| \le p^2$. If $|H/Z| \le p$, then $H/Z = \langle \bar x \rangle$ (as $\bar x \ne 0$), so $y = x^k c$ with $c \in Z$, and $y$ would commute with $x$. So $|H/Z| = p^2$ and $|H| = p^3$. $H$ is not abelian, so $|Z(H)| = p$ by part 1 of [[grp.pgroups.non-abelian-order-p-cubed-shape]]; and $Z \le Z(H)$. So $Z(H) = Z$.

*Step 3: $C = C_G(H)$ has index $p^2$, and $G = HC$.* An element commutes with every element of $H$ exactly when it commutes with $x$ and with $y$, since the elements commuting with a given element form a subgroup. Define

$$\varphi : G \to Z \times Z, \qquad \varphi(g) = ([x, g], [y, g]) .$$

By part 2 of [[grp.pgroups.class-two-identities]], $[x, gh] = [x, g][x, h]$, so $\varphi$ is a homomorphism. Its kernel is $C$. So $[G : C] \le |Z \times Z| = p^2$. Next, $H \cap C$ is the set of elements of $H$ commuting with all of $H$, which is $Z(H) = Z$. By the product formula ([[grp.cosets.product-formula]]) the set $HC$ has $|H|\,|C|/|H \cap C| = p^2 |C| \ge |G|$ elements. So $HC = G$ and $[G : C] = p^2$.

*Step 4: $C$ is $Z$ or is extraspecial.* An element of $Z(C)$ commutes with $C$ and, lying in $C$, with $H$; so it commutes with $HC = G$. So $Z(C) \le Z$, and $Z \le C$ is central in $C$: $Z(C) = Z$. If $C = Z$, then $G = HZ = H$ and $x, y$ is a symplectic family ($n = 1$, $|G| = p^3$). Otherwise $C \ne Z(C)$, so $C$ is not abelian; then $\lbrace e \rbrace \ne C' \le G' = Z$, so $C' = Z$. Every $p$-th power in $G$ lies in $Z$, so $\Phi(C) = C^p C' = Z$ ([[grp.pgroups.frattini-of-p-group]]). So $C$ is extraspecial, of order $|G|/p^2$, with centre $Z$.

*Step 5.* By induction $C$ has a symplectic family $x_2, y_2, \dots, x_m, y_m$ for $z$, where $|C| = p^{1 + 2(m-1)}$. Put $x_1 = x$, $y_1 = y$. All of $x_2, \dots, y_m$ lie in $C$ and so commute with $x_1$ and $y_1$. So $x_1, y_1, \dots, x_m, y_m$ is a symplectic family of $G$ for $z$, and $|G| = p^2 |C| = p^{1+2m}$, so $m = n$.

*Part 2.* Let $x_1, \dots, y_n$ be a symplectic family for $z$. In terms of the form $f$ of [[grp.pgroups.extraspecial-symplectic-form]], the defining relations say $f(\bar x_i, \bar y_i) = 1$ and $f = 0$ on all other pairs, apart from $f(\bar y_i, \bar x_i) = -1$. These $2n$ vectors are linearly independent: if $\sum_i (a_i \bar x_i + b_i \bar y_i) = 0$, applying $f(\,\cdot\,, \bar y_j)$ gives $a_j = 0$ and applying $f(\,\cdot\,, \bar x_j)$ gives $-b_j = 0$. Since $\dim G/Z = 2n$, they form a basis, and it is a symplectic basis.

- $H_i$ contains $z = [x_i, y_i]$, so $Z \le H_i$, and $H_i/Z$ is spanned by the independent vectors $\bar x_i, \bar y_i$; so $|H_i| = p^3$. It is not abelian, and as in Step 2, $Z(H_i) = Z$.
- For $i \ne j$ the generators of $H_i$ commute with the generators of $H_j$, so $H_i$ and $H_j$ commute elementwise.
- Since the $H_i$ commute with one another, $H_1 H_2 \cdots H_n$ is a subgroup. It contains $Z$, and its image in $G/Z$ contains a basis, so it is $G$.
- Let $n \ge 2$ and let $K_i$ be the product of the $H_j$ with $j \ne i$. The image of $H_i$ in $G/Z$ is the span of $\bar x_i, \bar y_i$, and the image of $K_i$ is the span of the other basis vectors; these two subspaces meet in $0$. So $H_i \cap K_i \le Z$, and $Z \le H_i \cap K_i$.

The last sentence of the theorem follows by induction on $n$: $G$ is the internal central product of $K = H_1 \cdots H_{n-1}$ and $H_n$, with $K \cap H_n = Z$, so $G \cong K \circ H_n$ by part 2 of [[grp.pgroups.central-product]]; Here $K$ contains $Z$ and its image in $G/Z$ has dimension $2n - 2$, so $|K| = |G|/p^2$; and $K \le C_G(H_n)$, which has index $p^2$ by Step 3 applied to the pair $x_n, y_n$. So $K = C_G(H_n)$, which is extraspecial by Step 4, with the symplectic family $x_1, \dots, y_{n-1}$; so the induction applies to $K$. $\blacksquare$

*Uses.* [[grp.pgroups.class-two-identities]], [[grp.pgroups.non-abelian-order-p-cubed-shape]], [[grp.pgroups.frattini-of-p-group]], [[grp.cosets.product-formula]], [[grp.pgroups.central-product]], [[grp.pgroups.extraspecial-symplectic-form]] (in part 2, for the dimension).
*Packaging.* Induction on the order of the group for part 1; direct for part 2.

Only one idea is offered for this theorem. Steps 1 to 4 are the group form of the step "$W = P \oplus P^\perp$" in Proof A of the theorem on the form: $H/Z$ is the plane $P$, and $C/Z$ is $P^\perp$. Proving part 1 from Proof A instead (lift a symplectic basis of $V$ to elements of $G$) is the same idea in the other packaging.

<!-- unit: kind=proof id=grp.pgroups.extraspecial-normal-form.proof-collect-and-compare-products of=grp.pgroups.extraspecial-normal-form check=attacked -->
**Proof of the normal form theorem.**

*Idea.* The relations of a symplectic family, with its data, are enough to rewrite any product of two words $w(a, b, c)$ as a word of the same shape. Two groups in which the same rewriting rules hold, and in which the words with reduced exponents are distinct, have the same multiplication table.

*Part 1.* By part 2 of [[grp.pgroups.extraspecial-central-product-decomposition]], $\bar x_1, \bar y_1, \dots, \bar x_n, \bar y_n$ is a basis of $V = G/Z$. The image of $x_1^{a_1} y_1^{b_1} \cdots x_n^{a_n} y_n^{b_n}$ in $V$ is $\sum_i (a_i \bar x_i + b_i \bar y_i)$. Every vector of $V$ has exactly one such expression with $0 \le a_i, b_i < p$; so every coset of $Z$ contains exactly one product $x_1^{a_1} \cdots y_n^{b_n}$ with exponents in that range, and its $p$ elements are that product times $z^c$ for $0 \le c < p$.

*Part 2.* For $j \ne i$, both $x_j$ and $y_j$ commute with $x_i$ and $y_i$, and $z$ is central. So in the product $w(a, b, c)\,w(a', b', c')$ the block $x_i^{a'_i} y_i^{b'_i}$ of the second word can be moved to the left past all blocks of the first word with index greater than $i$, and

$$w(a, b, c)\, w(a', b', c') = \prod_{i=1}^n \bigl( x_i^{a_i}\, y_i^{b_i}\, x_i^{a'_i}\, y_i^{b'_i} \bigr) \cdot z^{c + c'} .$$

Inside one block, $y_i^{b_i} x_i^{a'_i} = [y_i^{b_i}, x_i^{a'_i}]\, x_i^{a'_i} y_i^{b_i}$, and by parts 1 and 3 of [[grp.pgroups.class-two-identities]], $[y_i^{b_i}, x_i^{a'_i}] = [y_i, x_i]^{b_i a'_i} = z^{-b_i a'_i}$. As $z$ is central, the block equals $x_i^{a_i + a'_i} y_i^{b_i + b'_i} z^{-b_i a'_i}$, which gives the product formula. For the reductions: $x_i^{a_i + p} = x_i^{a_i} z^{\varepsilon_i}$ and $z$ is central, so raising $a_i$ by $p$ multiplies $w$ by $z^{\varepsilon_i}$, which is undone by lowering $c$ by $\varepsilon_i$; the same for $b_i$ with $\delta_i$; and $z^p = e$.

*Part 3.* By part 1 for $G$ and for $G^\ast$, there is a bijection $\varphi : G \to G^\ast$ with $\varphi(w(a, b, c)) = w^\ast(a, b, c)$ for all exponents with $0 \le a_i, b_i, c < p$, where $w^\ast$ is the word in the starred family. We claim the same equation holds for all integer exponents. Given integers, write $a_i = a_i^\circ + p k_i$ and $b_i = b_i^\circ + p l_i$ with $0 \le a_i^\circ, b_i^\circ < p$, and let $c^\circ$ be the residue of $c + \sum_i (k_i \varepsilon_i + l_i \delta_i)$ modulo $p$. By the reductions of part 2, $w(a, b, c) = w(a^\circ, b^\circ, c^\circ)$ in $G$; and since the starred family has the same data, the same reductions give $w^\ast(a, b, c) = w^\ast(a^\circ, b^\circ, c^\circ)$ in $G^\ast$. So $\varphi(w(a, b, c)) = \varphi(w(a^\circ, b^\circ, c^\circ)) = w^\ast(a^\circ, b^\circ, c^\circ) = w^\ast(a, b, c)$. Now the product formula of part 2, which holds in both groups with the same right-hand side, gives

$$\varphi\bigl(w(a, b, c)\, w(a', b', c')\bigr) = w^\ast\Bigl(a + a', b + b', c + c' - \sum b_i a'_i\Bigr) = \varphi(w(a, b, c))\,\varphi(w(a', b', c')) .$$

So $\varphi$ is a bijective homomorphism, and it sends $x_i$, $y_i$, $z$ to $x_i^\ast$, $y_i^\ast$, $z^\ast$. $\blacksquare$

*Uses.* [[grp.pgroups.extraspecial-central-product-decomposition]], [[grp.pgroups.class-two-identities]].
*Packaging.* Direct.

For $n = 1$ this is the argument of [[grp.pgroups.heisenberg-recognition]], with the extra exponents $\varepsilon, \delta$.

<!-- unit: kind=proof id=grp.pgroups.extraspecial-power-form.proof-expand-the-power-of-a-product of=grp.pgroups.extraspecial-power-form check=attacked -->
**Proof of the theorem on the $p$-th power map.**

*Idea.* In a group with central commutators $(xy)^p = x^p y^p [y, x]^{p(p-1)/2}$. For odd $p$ the last factor is trivial; for $p = 2$ it is $[y, x]$. For $p = 2$ the zeros of $q$ are counted by the sum of $(-1)^{q(v)}$, which is a product over the planes of a symplectic basis.

*$q$ is well defined.* $x^p \in Z$ for every $x$, so $x^p = z^k$ for one $k \in \mathbb{F}_p$. If $c \in Z$ then $(xc)^p = x^p c^p = x^p$, because $c$ is central and $c^p = e$. So $k$ depends only on $\bar x$.

*Parts 1 and 2.* By part 4 of [[grp.pgroups.class-two-identities]], $(xy)^p = x^p\, y^p\, [y, x]^{p(p-1)/2}$. If $p$ is odd, $p$ divides $p(p-1)/2$ and $[y, x]^p = e$, so $(xy)^p = x^p y^p$ and $q(\bar x + \bar y) = q(\bar x) + q(\bar y)$; an additive map $V \to \mathbb{F}_p$ is linear. If $p = 2$, the exponent is $1$ and $[y, x] = z^{f(\bar y, \bar x)} = z^{-f(\bar x, \bar y)} = z^{f(\bar x, \bar y)}$, since $-1 = 1$ in $\mathbb{F}_2$. So $q(\bar x + \bar y) = q(\bar x) + q(\bar y) + f(\bar x, \bar y)$.

*Part 3.* $x^p = e$ exactly when $q(\bar x) = 0$, and each $v \in V$ is $\bar x$ for exactly $p$ elements $x$.

*Part 4, $p$ odd.* By definition of the data, $q(\bar x_i) = \varepsilon_i$ and $q(\bar y_i) = \delta_i$; these vectors form a basis of $V$ and $q$ is linear. So $q = 0$ exactly when all the data are $0$. If $q = 0$, every $x$ has $x^p = e$, and $G$, which is not trivial, has exponent $p$. If $q \ne 0$, it is a surjective linear map $V \to \mathbb{F}_p$, its kernel has $p^{2n-1}$ elements, and by part 3 exactly $p^{2n}$ elements of $G$ satisfy $x^p = e$; they form the kernel of the homomorphism $x \mapsto x^p$ from $G$ to $Z$ ([[grp.pgroups.p-th-power-map-class-two]]), a subgroup of index $p$. Some $x$ has $x^p \ne e$, and $x^{p^2} = (x^p)^p = e$ for all $x$ as $x^p \in Z$; so the exponent is $p^2$.

*Part 4, $p = 2$.* Let $P_i$ be the plane spanned by $\bar x_i, \bar y_i$, so that $V = P_1 \oplus \cdots \oplus P_n$ and $f(u, u') = 0$ for $u \in P_i$, $u' \in P_j$, $i \ne j$. By part 2, applied $n - 1$ times, $q(u_1 + \cdots + u_n) = q(u_1) + \cdots + q(u_n)$ for $u_i \in P_i$: at each step $f(u_1 + \cdots + u_{k-1}, u_k) = 0$. On $P_i$ the four values are $q(0) = 0$, $q(\bar x_i) = \varepsilon_i$, $q(\bar y_i) = \delta_i$ and $q(\bar x_i + \bar y_i) = \varepsilon_i + \delta_i + 1$. Put

$$d_i = \sum_{u \in P_i} (-1)^{q(u)} = 1 + (-1)^{\varepsilon_i} + (-1)^{\delta_i} - (-1)^{\varepsilon_i + \delta_i} .$$

For $(\varepsilon_i, \delta_i) = (0,0), (1,0), (0,1), (1,1)$ this is $1 + 1 + 1 - 1 = 2$, $\ 1 - 1 + 1 + 1 = 2$, $\ 1 + 1 - 1 + 1 = 2$, $\ 1 - 1 - 1 - 1 = -2$. So $d_i = 2\,(-1)^{\varepsilon_i \delta_i}$. Let $N_0$ and $N_1$ be the numbers of $v \in V$ with $q(v) = 0$ and with $q(v) = 1$. Then

$$N_0 - N_1 = \sum_{v \in V} (-1)^{q(v)} = \sum_{u_1 \in P_1} \cdots \sum_{u_n \in P_n} (-1)^{q(u_1)} \cdots (-1)^{q(u_n)} = d_1 d_2 \cdots d_n = 2^n (-1)^s ,$$

and $N_0 + N_1 = |V| = 4^n$. So $N_0 = \tfrac12 (4^n + (-1)^s 2^n)$. By part 3 the number of $x$ with $x^2 = e$ is $2 N_0$, and one of these is $e$. $\blacksquare$

*Uses.* [[grp.pgroups.class-two-identities]], [[grp.pgroups.p-th-power-map-class-two]], [[grp.pgroups.extraspecial-central-product-decomposition]], [[grp.pgroups.extraspecial-symplectic-form]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.pgroups.extraspecial-classification.proof-identify-coincidences-among-central-products of=grp.pgroups.extraspecial-classification check=attacked -->
**Proof of the classification, first half: both groups exist, and there are at most two.**

*Idea.* Every extraspecial group has a symplectic family, and by the normal form theorem the data of the family determine the group. A good choice of the pair inside each factor of order $p^3$ leaves two kinds of data for a factor; then a change of generators inside the product of two factors turns two "special" factors into two plain ones (for $p = 2$) or into one special and one plain (for odd $p$). So the data can be brought to one of two lists.

Fix $p$ and $n \ge 1$.

*Existence.* $D_4$ and $Q_8$, and for odd $p$ the groups $H_p$ and $M_{p^3}$, are non-abelian of order $p^3$, hence extraspecial ([[grp.pgroups.non-abelian-order-p-cubed-shape]], part 1). By [[grp.pgroups.central-product-of-extraspecial-groups]], if $E$ is extraspecial of order $p^{1+2k}$ and $F$ is extraspecial of order $p^3$, then $E \circ_\theta F$ is extraspecial of order $p^{1+2(k+1)}$ for any isomorphism $\theta$ of the centres. By induction on $n$, every iterated central product of $n$ groups of order $p^3$ named in the theorem is an extraspecial group of order $p^{1+2n}$.

*At most two.* Let $G$ be any extraspecial group of order $p^{1+2n}$ and $z$ a generator of $Z = Z(G)$. By [[grp.pgroups.extraspecial-central-product-decomposition]], $G$ has a symplectic family $x_1, \dots, y_n$ for $z$, with subgroups $H_i = \langle x_i, y_i \rangle$ that are non-abelian of order $p^3$ with centre $Z$.

*Step 1: a standard pair in each $H_i$.* Fix $i$ and write $H = H_i$. We find $x, y \in H$ with $[x, y] = z$ and with data $(\varepsilon, \delta)$ equal to $(1, 0)$ or $(1, 1)$ if $p = 2$, and to $(0, 0)$ or $(1, 0)$ if $p$ is odd. Replacing $x_i, y_i$ by $x, y$ keeps the family symplectic: $x, y$ lie in $H_i$, so they commute with the other members, and $[x, y] = z$.

- *$p = 2$.* Here $z$ is the only element of $H' = Z$ other than $e$, so any two non-commuting elements of $H$ have commutator $z$; and two elements of $H$ whose images in $H/Z$ are different and non-zero generate $H$ modulo $Z$, so they do not commute (otherwise $H$ would be abelian). $H$ has an element $x$ of order $4$: otherwise all squares are trivial, and then $ab = (ab)^{-1} = b^{-1} a^{-1} = ba$ for all $a, b$. Now $x^2 \in Z$ and $x^2 \ne e$, so $x^2 = z$. If $H$ has an element $y$ of order $2$ outside $Z$, then $y \notin \langle x \rangle = \lbrace e, x, z, xz \rbrace$, because the only element of order $2$ of $\langle x \rangle$ is $z$; as $\langle x \rangle$ is the union of the cosets $Z$ and $xZ$, this says $\bar y \notin \lbrace 0, \bar x \rbrace$, so $[x, y] = z$; the data are $(1, 0)$. If every element of $H$ outside $Z$ has order $4$, take any $y \in H$ outside $\langle x \rangle$; then $y$ has order $4$, so $y^2 = z$ as for $x$, and $\bar y \notin \lbrace 0, \bar x \rbrace$, so $[x, y] = z$; the data are $(1, 1)$.
- *$p$ odd.* The map $h \mapsto h^p$ is a homomorphism $H \to Z$ ([[grp.pgroups.p-th-power-map-class-two]]). If $H$ has exponent $p$, keep $x = x_i$, $y = y_i$: the data are $(0, 0)$. Otherwise the kernel $K$ of $h \mapsto h^p$ has order $p^2$ and contains $Z$ ([[grp.pgroups.omega-of-order-p-cubed]]). Take $y \in K \setminus Z$ and $x \in H \setminus K$. Then $\bar y \ne 0$, and $\bar x$ is not a multiple of $\bar y$ because $K/Z = \langle \bar y \rangle$; so $\bar x, \bar y$ span $H/Z$ and $x, y$ do not commute. Write $x^p = z^c$ and $[x, y] = z^d$ with $c, d \not\equiv 0$. Replace $x$ by $x^a$ with $ac \equiv 1$; then $x^p = z$ and $[x, y] = z^{ad}$. Replace $y$ by $y^b$ with $abd \equiv 1$; then $[x, y] = z$ and $y^p = e$ still. The data are $(1, 0)$.

Call a pair *special* if its data are $(1, 1)$ (for $p = 2$) or $(1, 0)$ (for odd $p$), and *plain* otherwise. After Step 1 the family has data that are plain or special at each index.

*Step 2: two special pairs, $p = 2$.* Suppose the pairs with indices $i \ne j$ are both special: $x_i^2 = y_i^2 = x_j^2 = y_j^2 = z$. Put

$$u_i = x_i, \quad v_i = y_i x_j, \qquad u_j = x_j, \quad v_j = y_j x_i .$$

Using multiplicativity of the commutator and the relations of the family (recall $z^{-1} = z$):

$$[u_i, v_i] = [x_i, y_i][x_i, x_j] = z, \qquad [u_j, v_j] = [x_j, y_j][x_j, x_i] = z, \qquad [u_i, u_j] = e,$$

$$[u_i, v_j] = [x_i, y_j][x_i, x_i] = e, \qquad [v_i, u_j] = [y_i, x_j][x_j, x_j] = e,$$

$$[v_i, v_j] = [y_i, y_j]\,[y_i, x_i]\,[x_j, y_j]\,[x_j, x_i] = e \cdot z \cdot z \cdot e = e .$$

All four new elements lie in $H_i H_j$, so they commute with the members of the family at other indices. So replacing the two pairs by $(u_i, v_i)$ and $(u_j, v_j)$ gives a symplectic family again. Its data at $i$ and $j$: $u_i^2 = z$, and, since $y_i$ and $x_j$ commute, $v_i^2 = y_i^2 x_j^2 = z \cdot z = e$; likewise $u_j^2 = z$, $v_j^2 = e$. So both pairs are now plain, with data $(1, 0)$.

*Step 2: two special pairs, $p$ odd.* Suppose $x_i^p = x_j^p = z$ and $y_i^p = y_j^p = e$. Put

$$u_i = x_i, \quad v_i = y_i y_j, \qquad u_j = x_j x_i^{-1}, \quad v_j = y_j .$$

Then $[u_i, v_i] = [x_i, y_i][x_i, y_j] = z$; $[u_j, v_j] = [x_j, y_j][x_i, y_j]^{-1} = z$; $[u_i, u_j] = e$; $[u_i, v_j] = [x_i, y_j] = e$; $[v_i, v_j] = e$; and

$$[v_i, u_j] = [y_i, x_j]\,[y_i, x_i]^{-1}\,[y_j, x_j]\,[y_j, x_i]^{-1} = e \cdot z \cdot z^{-1} \cdot e = e .$$

So this is again a symplectic family. Since $x \mapsto x^p$ is a homomorphism on $G$ for odd $p$, $u_i^p = z$, $v_i^p = e$, $u_j^p = z z^{-1} = e$, $v_j^p = e$: the pair at $i$ is special and the pair at $j$ is plain, with data $(0, 0)$.

*Step 3.* Each use of Step 2 lowers the number of special pairs (by two, or by one). So after finitely many uses at most one pair is special. Renumbering the pairs, which keeps the family symplectic, put the special pair last if there is one. The data are then

$$L_+ = \text{(plain, \dots, plain)} \qquad\text{or}\qquad L_- = \text{(plain, \dots, plain, special)},$$

where plain means $(1, 0)$ for $p = 2$ and $(0, 0)$ for odd $p$. By part 3 of [[grp.pgroups.extraspecial-normal-form]], any two extraspecial groups of order $p^{1+2n}$ that have symplectic families with data $L_+$ are isomorphic, and the same for $L_-$. So there are at most two isomorphism classes.

*The named groups.* An iterated central product of groups $E_1, \dots, E_n$ of order $p^3$ is the internal central product of the images of the $E_k$, which pairwise commute and all contain the centre (part 1 of [[grp.pgroups.central-product]], at each step). Choosing in each image a standard pair for $z$ as in Step 1 gives a symplectic family in which the pair at index $k$ is special exactly when $E_k \cong Q_8$ (for $p = 2$: $Q_8$ has no element of order $2$ outside its centre and $D_4$ has one) or $E_k \cong M_{p^3}$ (for odd $p$: exponent $p^2$). In particular $n$ copies of $D_4$, or of $H_p$, give data $L_+$, and $n - 1$ such copies with one $Q_8$, or one $M_{p^3}$, give $L_-$. So the two groups named in the theorem have data $L_+$ and $L_-$, whatever identifications $\theta$ are used, and every extraspecial group of order $p^{1+2n}$ is isomorphic to one of them. Step 2 gives the remaining claims: two copies of $Q_8$ can be exchanged for two of $D_4$, so $Q_8 \circ Q_8 \cong D_4 \circ D_4$ and only the parity of the number of copies of $Q_8$ matters; two copies of $M_{p^3}$ can be exchanged for one $M_{p^3}$ and one $H_p$, so $M_{p^3} \circ M_{p^3} \cong H_p \circ M_{p^3}$ and only whether a copy of $M_{p^3}$ occurs matters. $\blacksquare$

*Uses.* [[grp.pgroups.extraspecial-central-product-decomposition]], [[grp.pgroups.extraspecial-normal-form]], [[grp.pgroups.central-product-of-extraspecial-groups]], [[grp.pgroups.central-product]], [[grp.pgroups.class-two-identities]], [[grp.pgroups.p-th-power-map-class-two]], [[grp.pgroups.omega-of-order-p-cubed]], [[grp.pgroups.non-abelian-order-p-cubed-shape]].
*Packaging.* Direct: existence by induction on $n$; completeness by reducing the data of a symplectic family.

<!-- unit: kind=proof id=grp.pgroups.extraspecial-classification.proof-distinct-by-counting-solutions-of-x-to-the-p of=grp.pgroups.extraspecial-classification check=attacked -->
**Proof of the classification, second half: the two groups are different.**

*Idea.* The number of solutions of $x^p = e$ is the same in isomorphic groups, and the theorem on the $p$-th power map computes it from the data of a symplectic family.

Let $G_+$ and $G_-$ be extraspecial groups of order $p^{1+2n}$ with symplectic families of data $L_+$ and $L_-$, as in the first half.

*$p$ odd.* In $L_+$ all data are $0$; in $L_-$ one $\varepsilon_i$ is $1$. By part 4 of [[grp.pgroups.extraspecial-power-form]], $G_+$ has exponent $p$ and all its $p^{1+2n}$ elements satisfy $x^p = e$, while $G_-$ has exponent $p^2$ and exactly $p^{2n}$ such elements.

*$p = 2$.* In $L_+$ every pair is $(1, 0)$, so $s = \sum \varepsilon_i \delta_i = 0$; in $L_-$ one pair is $(1, 1)$, so $s = 1$. By part 4 of [[grp.pgroups.extraspecial-power-form]], $G_+$ has $4^n + 2^n - 1$ elements of order $2$ and $G_-$ has $4^n - 2^n - 1$. These differ by $2^{n+1}$.

So $G_+ \not\cong G_-$. With the first half: there are exactly two extraspecial groups of order $p^{1+2n}$, with the numbers of involutions, or the exponents, stated in the theorem.

The same count gives the criterion in terms of an arbitrary symplectic family. Let $G$ be extraspecial with a symplectic family of data $(\varepsilon_i, \delta_i)$. By the first half $G \cong G_+$ or $G \cong G_-$. For $p = 2$, $G$ has $4^n + (-1)^s 2^n - 1$ involutions, so $G \cong G_+$ exactly when $s$ is even. For odd $p$, $G \cong G_+$ exactly when $G$ has exponent $p$, that is, when all the data are $0$. $\blacksquare$

*Uses.* [[grp.pgroups.extraspecial-power-form]], the first half.
*Packaging.* Direct; an invariant that takes different values.

**Comparing the proofs of the classification.** The two units above are the two halves of one proof (existence and completeness; distinctness), not two proofs. But one of its claims does get two proofs with different ideas. That $D_4 \circ D_4 \cong Q_8 \circ Q_8$ is shown in Step 2 by writing down new generators: the isomorphism is explicit. It also follows from the second half without any new generators: $Q_8 \circ Q_8$ has a symplectic family with data $(1,1), (1,1)$, so $s = 2$ is even and the group has $19$ involutions, and of the two groups of its order only $G_+ = D_4 \circ D_4$ has that many. The second argument needs "at most two" first, and gives no map; the first needs nothing but the commutator rules. For odd $p$ the same holds with the exponent in place of the number of involutions: $M_{p^3} \circ M_{p^3}$ has exponent $p^2$, so it is $G_-$. Exercise 14 gives yet another route for odd $p$, through the subgroup of elements with $x^p = e$.

<!-- unit: kind=proof id=grp.pgroups.extraspecial-classes.proof-commutators-with-a-fixed-element-fill-the-centre of=grp.pgroups.extraspecial-classes check=attacked -->
**Proof A of the theorem on classes, centralisers and abelian subgroups.**

*Idea.* For fixed $x$, the map $g \mapsto [x, g]$ is a homomorphism into $Z$; if $x$ is not central it is onto, so its kernel $C_G(x)$ has index $p$ and the conjugates $[g, x]\,x$ of $x$ fill the coset $Zx$. For subgroups, commuting is the vanishing of $f$, and the dimension of $W^\perp$ is found from non-degeneracy.

*Part 1.* Let $x \notin Z$. By part 2 of [[grp.pgroups.class-two-identities]], $\gamma_x : G \to Z$, $\gamma_x(g) = [x, g]$, is a homomorphism. Its kernel is $C_G(x)$. Since $x \notin Z$, some $[x, g] \ne e$, so the image is a non-trivial subgroup of $Z$, which has prime order; so $\gamma_x$ is onto and $[G : C_G(x)] = p$ ([[grp.homs.first-isomorphism]]). Every conjugate of $x$ is $g x g^{-1} = [g, x]\, x \in Zx = xZ$. The class of $x$ has $[G : C_G(x)] = p$ elements and lies in $xZ$, which has $p$ elements; so the class is $xZ$. There are $(p^{1+2n} - p)/p = p^{2n} - 1$ cosets of $Z$ other than $Z$, and each of the $p$ elements of $Z$ is a class by itself. Total: $p^{2n} + p - 1$.

*Part 2.* Two elements $x, y$ commute exactly when $f(\bar x, \bar y) = 0$. So $A$ is abelian exactly when $f$ vanishes on $W \times W$, and $g \in C_G(A)$ exactly when $f(\bar g, w) = 0$ for all $w \in W$, that is, $\bar g \in W^\perp$; as $Z \le C_G(A)$, this says $C_G(A)/Z = W^\perp$. For the dimension, let $W^\ast$ be the space of linear maps $W \to \mathbb{F}_p$, of dimension $\dim W$, and define

$$\rho : V \to W^\ast, \qquad \rho(v) = \bigl( w \mapsto f(v, w) \bigr) .$$

It is linear, and its kernel is $W^\perp$. It is onto: the map $V \to V^\ast$, $v \mapsto f(v, \,\cdot\,)$, is linear and injective by non-degeneracy, and $\dim V^\ast = \dim V$, so it is bijective; and every linear map $W \to \mathbb{F}_p$ extends to $V$ (extend a basis of $W$ to a basis of $V$ and send the new basis vectors to $0$). So a given $\lambda \in W^\ast$ extends to some $f(v, \,\cdot\,)$, and $\rho(v) = \lambda$. Hence $\dim W^\perp = \dim V - \dim W^\ast = 2n - \dim W$, and $|C_G(A)| = p \cdot p^{2n - \dim W} = p^{2n+2}/|A|$.

*Part 3.* Let $B$ be any abelian subgroup. Then $A = BZ$ is an abelian subgroup containing $Z$ and $B$. By part 2, $W = A/Z$ is isotropic, so $W \subseteq W^\perp$ and $\dim W \le 2n - \dim W$; so $\dim W \le n$ and $|B| \le |A| \le p^{n+1}$. Now let $A$ be abelian and maximal among abelian subgroups. Then $A = AZ$, so $Z \le A$; and as in Step 1 of Proof B of [[grp.pgroups.extraspecial-symplectic-form]], $C_G(A) = A$: an element $g$ centralising $A$ generates with $A$ an abelian subgroup, so $g \in A$. By part 2, $W^\perp = C_G(A)/Z = A/Z = W$, so $\dim W = 2n - \dim W$, $\dim W = n$ and $|A| = p^{n+1}$. $\blacksquare$

*Uses.* [[grp.pgroups.class-two-identities]], [[grp.pgroups.extraspecial-symplectic-form]], [[grp.homs.first-isomorphism]], [[grp.homs.correspondence]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.pgroups.extraspecial-classes.proof-average-the-centraliser-orders of=grp.pgroups.extraspecial-classes check=attacked -->
**Proof B of the number of classes: the average order of a centraliser.**

*Idea.* The number of conjugacy classes of a finite group is the average of $|C_G(x)|$ over $x \in G$. Here a centraliser is the preimage of the subspace $\bar x^\perp$, which is a hyperplane when $\bar x \ne 0$.

This proves only the count $p^{2n} + p - 1$ of part 1, not that the classes are cosets.

The classes of $G$ are the orbits of $G$ acting on itself by conjugation, and the elements fixed by $x$ in this action are those of $C_G(x)$. By the orbit-counting formula ([[grp.actions.orbit-counting]]), the number of classes is

$$k = \frac{1}{|G|} \sum_{x \in G} |C_G(x)| .$$

For $x \in Z$, $C_G(x) = G$. For $x \notin Z$: $g$ commutes with $x$ exactly when $f(\bar x, \bar g) = 0$, so $C_G(x)$ is the preimage in $G$ of the kernel of the linear map $f(\bar x, \,\cdot\,) : V \to \mathbb{F}_p$. This map is not zero, by non-degeneracy, as $\bar x \ne 0$; so it is onto and its kernel has dimension $2n - 1$. So $|C_G(x)| = p \cdot p^{2n-1} = p^{2n}$. Therefore

$$k = \frac{p \cdot p^{2n+1} + (p^{2n+1} - p)\, p^{2n}}{p^{2n+1}} = p + p^{2n} - 1 . \qquad\blacksquare$$

*Uses.* [[grp.actions.orbit-counting]], [[grp.pgroups.extraspecial-symplectic-form]].
*Packaging.* Direct; a count of the commuting pairs.

**Comparing the two proofs.** Proof A finds the non-central classes as cosets of $Z$. Its argument also gives that the non-central classes are cosets of $G'$ whenever $|G'|=p$ and $G'\le Z(G)$: the non-trivial image of $g\mapsto [x,g]$ is then all of $G'$ even if the centre is larger. Proof B counts the classes without finding them, and uses the form $f$ only to see that a non-central centraliser is a hyperplane. It is the method that still works when the classes are not cosets of one subgroup: the same average was used for the groups of order $p^3$ in [[grp.pgroups.non-abelian-order-p-cubed-shape.proof-classes-by-counting-commuting-pairs]]. The two computations of $|C_G(x)|$ (a kernel of a map onto $Z$; a hyperplane of $V$) are one fact in two languages.

## Examples and false neighbours

<!-- unit: kind=example id=grp.pgroups.eg-extraspecial-groups-of-order-p-cubed check=attacked,script -->
**Example (order $p^3$: every non-abelian group is extraspecial).** By part 1 of [[grp.pgroups.non-abelian-order-p-cubed-shape]], a non-abelian group of order $p^3$ has $Z(G) = G' = \Phi(G)$ of order $p$. So the extraspecial groups of order $p^3$ are exactly the non-abelian groups of that order: $D_4$ and $Q_8$ for $p = 2$, and $H_p$ and $M_{p^3} = C_{p^2} \rtimes C_p$ for odd $p$ ([[grp.pgroups.order-p-cubed]]). Here $n = 1$, and the theorems of this lesson give back what is known:

| group | data of a standard pair | elements with $x^p = e$ | classes $p^2 + p - 1$ | maximal abelian subgroups |
|---|---|---|---|---|
| $D_4$ | $(1, 0)$: $r^2 = z$, $s^2 = e$ | $4 + 2 = 6$ | $5$ | $3$, of order $4$ |
| $Q_8$ | $(1, 1)$: $i^2 = j^2 = z$ | $4 - 2 = 2$ | $5$ | $3$, of order $4$ |
| $H_3$ | $(0, 0)$ | $27$ | $11$ | $4$, of order $9$ |
| $C_9 \rtimes C_3$ | $(1, 0)$ | $9$ | $11$ | $4$, of order $9$ |

In $D_4$ the commutator form on $V = D_4/Z = \lbrace 0, \bar r, \bar s, \bar r + \bar s \rbrace$ has $f(\bar r, \bar s) = 1$, and $q(\bar r) = 1$, $q(\bar s) = 0$, $q(\bar r + \bar s) = 1 + 0 + 1 = 0$: indeed $(rs)^2 = e$. In $Q_8$, $q$ is $1$ on all three non-zero vectors. The maximal abelian subgroups are the preimages of the lines of $V$, of which there are $p + 1$ (every line is isotropic, because $f$ is alternating). The orders of the elements are $(1, 5, 2)$ of orders $(1, 2, 4)$ in $D_4$, $(1, 1, 6)$ in $Q_8$, $(1, 26)$ of orders $(1, 3)$ in $H_3$, and $(1, 8, 18)$ of orders $(1, 3, 9)$ in $C_9 \rtimes C_3$.

<!-- unit: kind=example id=grp.pgroups.eg-extraspecial-groups-of-order-32 check=attacked,script -->
**Example (order $32$: $D_4 \circ D_4$ and $D_4 \circ Q_8$).** Take two copies of $D_4$, with generators $r_1, s_1$ and $r_2, s_2$, and glue the centres: $z = r_1^2 = r_2^2$. In $G_+ = D_4 \circ D_4$ the elements $r_1, s_1, r_2, s_2$ form a symplectic family with data $(1, 0), (1, 0)$. In $G_- = D_4 \circ Q_8$, with $Q_8$ generated by $i, j$ and $z = r_1^2 = i^2 = j^2$, the family $r_1, s_1, i, j$ has data $(1, 0), (1, 1)$. From the theorems, with $n = 2$:

| | $D_4 \circ D_4$ | $D_4 \circ Q_8$ |
|---|---|---|
| $s = \sum \varepsilon_i \delta_i$ | $0$ | $1$ |
| zeros of $q$ on $V = \mathbb{F}_2^4$ | $(16 + 4)/2 = 10$ | $(16 - 4)/2 = 6$ |
| elements of orders $1, 2, 4$ | $1,\ 19,\ 12$ | $1,\ 11,\ 20$ |
| conjugacy classes | $16 + 2 - 1 = 17$ | $17$ |
| order of a maximal abelian subgroup | $2^3 = 8$ | $8$ |

Every element has order dividing $4$ because $x^2 \in Z$. Each group has $15$ maximal abelian subgroups (Exercise 10). They are not all alike: an abelian subgroup $A \ge Z$ of order $8$ is elementary abelian exactly when $q$ vanishes on $A/Z$, and otherwise it is $C_4 \times C_2$ (it has exponent $4$ and is not cyclic, since $A/Z$ is not cyclic). A count by the script shows that $D_4 \circ D_4$ has six maximal abelian subgroups isomorphic to $C_2^3$ and nine isomorphic to $C_4 \times C_2$, and that all fifteen of $D_4 \circ Q_8$ are $C_4 \times C_2$. One elementary abelian subgroup of $D_4 \circ D_4$ is $\langle z, s_1, s_2 \rangle$: its image in $V$ is spanned by $\bar s_1, \bar s_2$, on which $f$ and $q$ vanish. In $D_4 \circ Q_8$ there is none, for the following reason. Such a subgroup would give two different non-zero vectors $u, v$ of $V$ with $q(u) = q(v) = 0$ and $f(u, v) = 0$. The non-zero zeros of $q$ are the images of the ten non-central involutions, five vectors: $\bar s_1$, $\bar r_1 + \bar s_1$, and $\bar r_1 + w$ for the three non-zero $w$ in the span of $\bar\imath, \bar\jmath$ (a vector $u_1 + u_2$, with $u_1$ in the first plane and $u_2$ in the second, has $q = q(u_1) + q(u_2)$, and $q$ is $1$ at $\bar r_1$ and at all three $w$). Any two different ones among these five have $f = 1$: $f(\bar s_1, \bar r_1 + \bar s_1) = f(\bar s_1, \bar r_1 + w) = f(\bar r_1 + \bar s_1, \bar r_1 + w) = f(\bar s_1, \bar r_1) = 1$, and $f(\bar r_1 + w, \bar r_1 + w') = f(w, w') = 1$ for $w \ne w'$. So no two non-central involutions of $D_4 \circ Q_8$ in different cosets of $Z$ commute.

<!-- unit: kind=example id=grp.pgroups.eg-extraspecial-groups-of-order-243 check=attacked,script -->
**Example (order $3^5$).** For $p = 3$ and $n = 2$ the two groups are $H_3 \circ H_3$, of exponent $3$, with $242$ elements of order $3$, and $H_3 \circ M_{27}$, of exponent $9$, in which $3^4 = 81$ elements satisfy $x^3 = e$: so $80$ elements of order $3$ and $162$ of order $9$. The central product $M_{27} \circ M_{27}$ has the same counts as $H_3 \circ M_{27}$, as it must, being isomorphic to it. Both groups have $3^4 + 3 - 1 = 83$ conjugacy classes, and their maximal abelian subgroups have order $27$; there are $40$ of them in each (Exercise 10). For $p = 3$ the centres of two groups can be identified in two ways ($z \mapsto z'$ or $z \mapsto z'^2$); the script builds both and finds the same group each time, as the classification says.

<!-- unit: kind=example id=grp.pgroups.eg-pauli-group-not-extraspecial check=attacked,script -->
**Non-example (the group $C_4 \circ D_4$ of order $16$).** Let $C_4 = \langle c \rangle$ and glue it to $D_4 = \langle r, s \rangle$ along the subgroups of order $2$: $A = \langle c^2 \rangle$, $B = \langle r^2 \rangle = Z(D_4)$, $\theta(c^2) = r^2$. Here $A$ is not the whole centre of $C_4$, so this is a central product in the general sense of [[grp.pgroups.central-product]], not one "with centres identified". The group $P = C_4 \circ_\theta D_4$ has order $4 \cdot 8 / 2 = 16$; in it $c$, $r$, $s$ satisfy $c^2 = r^2 = z$, and $c$ commutes with everything. So $Z(P)$ contains $\langle c \rangle$, of order $4$, and $P$ is not abelian; hence $|Z(P)| = 4$ exactly ([[grp.pgroups.centre-index-at-least-p-squared]]) and $P$ is not extraspecial, although $P' = \Phi(P) = \langle z \rangle$ has order $2$ (commutators and squares are computed as in the proof of [[grp.pgroups.central-product-of-extraspecial-groups]]: $[c^k g, c^l h] = [g, h]$ and $(c^k g)^2 = c^{2k} g^2$ for $g, h \in D_4$).

This is the group generated by the Pauli matrices $X$, $Z$ and the scalar $i$ in $GL_2(\mathbb{C})$, with $c \mapsto i$, $s \mapsto X$, $r \mapsto ZX$. It is also $C_4 \circ Q_8$, and it has $7$ elements of order $2$ and $8$ of order $4$: this is Exercise 11.

<!-- unit: kind=false-statement id=grp.pgroups.false-central-products-of-different-factors-differ check=attacked,script -->
**False statement.** "$D_4 \circ D_4$ and $Q_8 \circ Q_8$ are different groups."

*Why it is tempting.* $D_4$ and $Q_8$ are not isomorphic, and for a direct product the factors can be recovered up to isomorphism from the product when they are indecomposable; one expects the same of a central product. The tempting argument: "an isomorphism $D_4 \circ D_4 \to Q_8 \circ Q_8$ would carry the factors $D_4$ to the factors $Q_8$."

*Witness.* The two groups are isomorphic. In $D_4 \circ D_4$, with $z = r_1^2 = r_2^2$, put

$$u_1 = r_1, \quad v_1 = s_1 r_2, \qquad u_2 = r_2, \quad v_2 = s_2 r_1 .$$

Since $s_1$ commutes with $r_2$, $v_1^2 = s_1^2 r_2^2 = z$; likewise $v_2^2 = z$, and $u_1^2 = u_2^2 = z$. Also $[u_1, v_1] = [r_1, s_1] = z$ and $[u_2, v_2] = z$, while $u_1, v_1$ commute with $u_2, v_2$: for instance $[v_1, v_2] = [s_1, r_1][r_2, s_2] = z \cdot z = e$. So $\langle u_1, v_1 \rangle$ and $\langle u_2, v_2 \rangle$ are two non-abelian subgroups of order $8$ in which the generators have square $z$; each has six elements of order $4$ ($u^{\pm 1}$, $v^{\pm 1}$, $(uv)^{\pm 1}$, as $(uv)^2 = u^2 v^2 [v, u] = z$), so each is $Q_8$. They commute elementwise, meet in $\langle z \rangle$ and generate $D_4 \circ D_4$ (they contain $r_1$, $r_2$, $s_1 = v_1 r_2^{-1}$, $s_2 = v_2 r_1^{-1}$). By part 2 of [[grp.pgroups.central-product]], $D_4 \circ D_4 \cong Q_8 \circ Q_8$. Both have order $32$ and $19$ involutions. The script checks that $i_1, j_1, i_2, j_2 \mapsto u_1, v_1, u_2, v_2$ is an isomorphism.

*The step that fails.* The factors of a central product are not determined by the group: an isomorphism need not carry factors to factors, and $D_4 \circ D_4$ has several decompositions as a central product of two subgroups of order $8$, some into two copies of $D_4$ and one into two copies of $Q_8$ (Exercise 13). What is determined is the parity of the number of quaternion factors. $D_4 \circ Q_8$, with $11$ involutions, is a different group.

<!-- unit: kind=false-statement id=grp.pgroups.false-centre-of-order-p-extraspecial check=attacked,script -->
**False statement.** "A $p$-group whose centre has order $p$ is extraspecial."

*Why it is tempting.* For order $p^3$ it is true: a non-abelian group of order $p^3$ has centre of order $p$ and is extraspecial. And in an extraspecial group the centre is the smallest it can be.

*Witness.* $D_8 = \langle r, s \rangle$ of order $16$, with $|r| = 8$ and $s r s^{-1} = r^{-1}$. Its centre is $\lbrace e, r^4 \rbrace$, of order $2$. But $[r, s] = r\,(s r^{-1} s^{-1}) = r^2$, so $D_8' = \langle r^2 \rangle$ has order $4$, and $\Phi(D_8) = \langle r^2 \rangle$ too.

*The step that fails.* From $|Z(G)| = p$ nothing follows about $G/Z(G)$ being abelian: $D_8/Z(D_8) \cong D_4$. In an extraspecial group $G' \le Z(G)$, so the central quotient is abelian; a small centre in a larger group tends to mean the opposite, that the group is far from abelian.

<!-- unit: kind=false-statement id=grp.pgroups.false-derived-of-order-p-extraspecial check=attacked,script -->
**False statement.** "A $p$-group whose derived subgroup has order $p$ is extraspecial." Also false with the stronger hypothesis $G' = \Phi(G)$ of order $p$.

*Why it is tempting.* If $|G'| = p$ then $G'$ is a normal subgroup of order $p$, so it is central ([[grp.pgroups.normal-of-order-p-central]]); so $G' \le Z(G)$, the commutator pairing is defined, and it looks as if everything in the proof of the theorem on the form goes through.

*Witness.* $G = C_2 \times D_4$. Then $G' = \lbrace 0 \rbrace \times \langle r^2 \rangle$ has order $2$, every square $(a, g)^2 = (0, g^2)$ lies in it, so $\Phi(G) = G'$; but $Z(G) = C_2 \times \langle r^2 \rangle$ has order $4$.

*The step that fails.* The pairing lives on $G/Z(G)$, not on $G/G'$. The commutator pairing on the abelian group $G/G'$ also exists, with radical $Z(G)/G'$. The quotient $G/G'$ need not itself be a vector space over $\mathbb{F}_p$. The definition asks for $Z(G) \le G'$ precisely to exclude this. What survives is that $[G : Z(G)]$ is $p^{2k}$ ([[x.grp.pgroups.class-two-and-order-p-cubed.16]]): here $16/4 = 2^2$.

<!-- unit: kind=false-statement id=grp.pgroups.false-extraspecial-of-order-p-fourth check=attacked,script -->
**False statement.** "There is an extraspecial group of order $p^4$."

*Why it is tempting.* There are groups of order $p^4$ with centre of order $p$ ($D_8$ for $p = 2$), and groups of order $p^4$ with derived subgroup of order $p$ ($C_2 \times D_4$); one expects some group to have both. Extraspecial groups of order $p^3$ and $p^5$ exist.

*Witness that it is false.* No group can be the witness: by [[grp.pgroups.extraspecial-symplectic-form]] the order of an extraspecial group is $p^{1+2n}$, an odd power of $p$. For $p = 2$ this can be seen on the list. There are nine non-abelian groups of order $16$ ([[grp.pgroups.order-16-list]]): $D_8$, the semidihedral group $SD_{16}$, $Q_{16}$, the modular group $M_{16}$, $C_2 \times D_4$, $C_2 \times Q_8$, $C_4 \circ D_4$, $C_4 \rtimes C_4$ and $(C_4 \times C_2) \rtimes C_2$. The script builds nine pairwise non-isomorphic non-abelian groups of order $16$ of these shapes and finds that in each the centre or the derived subgroup has order $4$: for $D_8$, $SD_{16}$, $Q_{16}$ the derived subgroup, and for the other six the centre.

*The step that fails.* "Centre of order $p$" and "derived subgroup of order $p$" pull in opposite directions at order $p^4$. If both held, then $G' = Z(G)$ (a normal subgroup of order $p$ is central), $G$ would be extraspecial (Exercise 4), and $G/Z$ would be a space of dimension $3$ with a non-degenerate alternating form; but such a form needs even dimension.

## Exercises

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each of the groups $D_4$, $Q_8$, $C_2 \times D_4$, $D_8$ (dihedral of order $16$), $C_4 \circ D_4$ (the group of order $16$ of the non-example above) and $H_5$, give the orders of $Z(G)$, $G'$ and $\Phi(G)$, and say whether the group is extraspecial. Then say why none of $C_8$, $C_4 \times C_2$, $C_2^3$ is extraspecial.

<details>
<summary>Solution</summary>

| group | order of $Z(G)$ | of $G'$ | of $\Phi(G)$ | extraspecial |
|---|---|---|---|---|
| $D_4$ | $2$ | $2$ | $2$ | yes |
| $Q_8$ | $2$ | $2$ | $2$ | yes |
| $C_2 \times D_4$ | $4$ | $2$ | $2$ | no |
| $D_8$ | $2$ | $4$ | $4$ | no |
| $C_4 \circ D_4$ | $4$ | $2$ | $2$ | no |
| $H_5$ | $5$ | $5$ | $5$ | yes |

$D_4$, $Q_8$ and $H_5$ are non-abelian of order $p^3$, so $Z = G' = \Phi$ has order $p$ ([[grp.pgroups.non-abelian-order-p-cubed-shape]], part 1). For $C_2 \times D_4$: the centre is $C_2 \times Z(D_4)$, commutators are $(0, [g, h])$ and squares are $(0, g^2)$, so $G' = \Phi(G) = \lbrace 0 \rbrace \times \langle r^2 \rangle$. For $D_8 = \langle r, s \rangle$ with $|r| = 8$: the centre is $\lbrace e, r^4 \rbrace$; $[r, s] = r^2$ and every commutator is a power of $r^2$ (the quotient by $\langle r^2 \rangle$ has order $4$, so it is abelian), so $G' = \langle r^2 \rangle$; the squares are the $r^{2k}$ and $(r^k s)^2 = e$, so $\Phi(G) = G^2 G' = \langle r^2 \rangle$. For $C_4 \circ D_4$: see the non-example, $Z = \langle c \rangle$ and $G' = \Phi(G) = \langle z \rangle$. The three failures are of two kinds: the centre is too big while $G' = \Phi(G)$ has order $p$ (twice), or the centre has order $p$ and $G'$ is too big.

An abelian group has $G' = \lbrace e \rbrace$, which does not have order $p$.

**Techniques.** None from the registry. The solution reads the three subgroups off the definitions, with $\Phi(G) = G^p G'$.

**Where else.** [[grp.pgroups.frattini-of-p-group]]; [[grp.pgroups.false-centre-of-order-p]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** In $G = D_4 \circ D_4$, generated by $r_1, s_1, r_2, s_2$ with $z = r_1^2 = r_2^2$, the cosets of $r_1, s_1, r_2, s_2$ form a basis of $V = G/Z$.

(a) Write the $4 \times 4$ matrix with entries $f(u, v)$ for $u, v$ running over this basis (the *Gram matrix* of $f$), and its determinant in $\mathbb{F}_2$.

(b) Do the same for the cosets of $r_1,\ r_1 s_1,\ r_1 r_2,\ s_2$. Is this a basis of $V$? Is it a symplectic basis?

<details>
<summary>Solution</summary>

(a) $[r_i, s_i] = z$ and elements with different indices commute, so, in the order $\bar r_1, \bar s_1, \bar r_2, \bar s_2$,

$$\begin{pmatrix} 0 & 1 & 0 & 0 \\ 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 1 \\ 0 & 0 & 1 & 0 \end{pmatrix}, \qquad \det = 1 .$$

(Over $\mathbb{F}_2$, $-1 = 1$, so the matrix is symmetric with zero diagonal.) The determinant is the product of the determinants of the two blocks, each $-1 = 1$.

(b) Use bilinearity. Write $u_1 = \bar r_1$, $u_2 = \bar r_1 + \bar s_1$, $u_3 = \bar r_1 + \bar r_2$, $u_4 = \bar s_2$. Then $f(u_1, u_2) = f(\bar r_1, \bar s_1) = 1$; $f(u_1, u_3) = 0$; $f(u_1, u_4) = 0$; $f(u_2, u_3) = f(\bar r_1, \bar r_1) + f(\bar r_1, \bar r_2) + f(\bar s_1, \bar r_1) + f(\bar s_1, \bar r_2) = 0 + 0 + 1 + 0 = 1$; $f(u_2, u_4) = 0$; $f(u_3, u_4) = f(\bar r_2, \bar s_2) = 1$. So the Gram matrix is

$$\begin{pmatrix} 0 & 1 & 0 & 0 \\ 1 & 0 & 1 & 0 \\ 0 & 1 & 0 & 1 \\ 0 & 0 & 1 & 0 \end{pmatrix} .$$

Expanding along the first row, the determinant is $-\det\begin{pmatrix} 1 & 1 & 0 \\ 0 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix} = -(1 \cdot (0 - 1)) = 1$. A set of vectors whose Gram matrix is invertible is linearly independent (a linear relation among the vectors gives the same relation among the rows), so these four vectors form a basis of the $4$-dimensional space $V$. It is not a symplectic basis: $f(u_2, u_3) = 1$, while in a symplectic basis $e_1, f_1, e_2, f_2$ the second and third vectors pair to $0$.

**Techniques.** [[tech.compute-with-central-commutators]] (commutators of products are products of commutators); [[tech.do-linear-algebra-over-fp]].

**Where else.** [[grp.pgroups.eg-commutator-pairing-in-d4-and-heisenberg]]; [[grp.pgroups.extraspecial-symplectic-form.proof-radical-of-the-commutator-pairing-is-the-centre]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** Let $G$ be $D_4 \circ D_4$ with the family $r_1, s_1, r_2, s_2$, or $D_4 \circ Q_8$ with the family $r_1, s_1, i, j$. Write a vector of $V = G/Z$ as $(a_1, b_1, a_2, b_2) \in \mathbb{F}_2^4$, the coset of $x_1^{a_1} y_1^{b_1} x_2^{a_2} y_2^{b_2}$. In each case write $q(a_1, b_1, a_2, b_2)$ as a polynomial, count its zeros by hand, and deduce the number of elements of order $2$ of $G$.

<details>
<summary>Solution</summary>

On one plane with data $(\varepsilon, \delta)$, part 2 of [[grp.pgroups.extraspecial-power-form]] gives $q(a \bar x + b \bar y) = a\varepsilon + b\delta + ab$ for $a, b \in \lbrace 0, 1 \rbrace$: the four values are $0$, $\varepsilon$, $\delta$, $\varepsilon + \delta + 1$. Vectors in different planes pair to $0$ under $f$, so $q$ of a sum is the sum of the values on the two planes.

- $D_4 \circ D_4$: data $(1, 0), (1, 0)$, so $q = a_1 + a_1 b_1 + a_2 + a_2 b_2$.
- $D_4 \circ Q_8$: data $(1, 0), (1, 1)$, so $q = a_1 + a_1 b_1 + a_2 + b_2 + a_2 b_2$.

On a plane of type $D_4$, $a + ab$ is $0$ at $(0,0), (0,1), (1,1)$ and $1$ at $(1, 0)$: three zeros, one $1$. On a plane of type $Q_8$, $a + b + ab$ is $0$ only at $(0, 0)$: one zero, three $1$s. A vector of $V$ is a zero of $q$ when its two parts have the same value. So the numbers of zeros are

$$3 \cdot 3 + 1 \cdot 1 = 10 \quad (D_4 \circ D_4), \qquad 3 \cdot 1 + 1 \cdot 3 = 6 \quad (D_4 \circ Q_8) .$$

Each zero of $q$ is the coset of two elements with $x^2 = e$, so there are $20$ and $12$ such elements, and $19$ and $11$ elements of order $2$. These agree with $4^2 \pm 2^2 - 1$.

**Techniques.** [[tech.count-elements-by-order]]; [[tech.do-linear-algebra-over-fp]].

**Where else.** [[grp.pgroups.pair-gluing-two-groups-of-order-8]], the same count done with pairs; [[grp.pgroups.two-groups-of-maximal-class-data]]; [[grp.products.d4-d4-is-q8-q8]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.04 form=prove marking=judged level=2 check=attacked -->
**Exercise 4.** Let $G$ be a finite $p$-group with $G' = Z(G)$ of order $p$. Prove that $G/Z(G)$ is elementary abelian, and deduce that $G$ is extraspecial.

<details>
<summary>Solution</summary>

Since $G' \le Z(G)$, the identities for central commutators hold. For $x, y \in G$, $[x^p, y] = [x, y]^p$ by part 3 of [[grp.pgroups.class-two-identities]], and $[x, y]^p = e$ because $[x, y]$ lies in $G'$, of order $p$. So $x^p$ commutes with every $y$: $x^p \in Z(G)$. Hence in $G/Z(G)$ every element has $p$-th power the identity; and $G/Z(G) = G/G'$ is abelian. So $G/Z(G)$ is elementary abelian.

By part 3 of [[grp.pgroups.frattini-of-p-group]], a normal subgroup with elementary abelian quotient contains $\Phi(G)$; so $\Phi(G) \le Z(G)$. And $\Phi(G) = G^p G' \ge G' = Z(G)$. So $\Phi(G) = Z(G) = G'$, of order $p$.

**Techniques.** [[tech.compute-with-central-commutators]]: the commutator is multiplicative, so a bound on the order of commutators bounds the exponent of $G/Z(G)$.

**Where else.** [[grp.pgroups.central-quotient-of-order-p-squared.proof-two-generators-modulo-the-centre]]; [[grp.nilpotent.class-two-commutator-pairing]], where the exponents of $G/Z(G)$ and of $G'$ are shown equal.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.05 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 5.** Let $G$ be an extraspecial group of order $p^{1+2n}$ with centre $Z$.

(a) Prove that every normal subgroup $N \ne \lbrace e \rbrace$ of $G$ contains $Z$.

(b) Prove that every subgroup of $G$ that contains $Z$ is normal.

(c) Deduce that the number of normal subgroups of $G$ is one more than the number of subspaces of $\mathbb{F}_p^{2n}$, and that $G/N$ is elementary abelian for every normal subgroup $N \ne \lbrace e \rbrace$.

<details>
<summary>Solution</summary>

(a) A non-trivial normal subgroup of a finite $p$-group meets the centre in more than the identity ([[grp.pgroups.normal-meets-centre]]). So $N \cap Z \ne \lbrace e \rbrace$; as $Z$ has prime order, $N \cap Z = Z$.

(b) Let $Z \le S \le G$, $s \in S$ and $g \in G$. Then $g s g^{-1} = [g, s]\, s$ and $[g, s] \in G' = Z \le S$. So $g s g^{-1} \in S$.

(c) By (a) and (b) the normal subgroups are $\lbrace e \rbrace$ and the subgroups containing $Z$. The latter correspond to the subgroups of $G/Z$ ([[grp.homs.correspondence]]), which are the subspaces of the vector space $G/Z \cong \mathbb{F}_p^{2n}$ ([[grp.pgroups.elementary-abelian]], part 2). For $N \ne \lbrace e \rbrace$ normal, $N \ge Z$, and $G/N$ is a quotient of the elementary abelian group $G/Z$.

For order $32$ this gives $1 + 67 = 68$ normal subgroups (Exercise 13 counts the subspaces).

**Techniques.** [[tech.find-a-central-element-in-a-normal-subgroup]] for (a); [[tech.translate-into-commutator-language]] for (b): $S$ is normal exactly when $[G, S] \le S$, and here $[G, S] \le G'$; [[tech.lift-from-a-quotient]] for (c).

**Where else.** [[grp.pgroups.normal-of-order-p-central]]; [[grp.pgroups.non-abelian-order-p-cubed-shape]], part 3, where the maximal subgroups all contain the centre.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** True or false? Give a proof or a witness.

(a) Every non-abelian group of order $p^3$ is extraspecial.

(b) A finite $p$-group with $Z(G) = \Phi(G)$ of order $p$ is extraspecial.

(c) A finite $p$-group with $G' = \Phi(G)$ of order $p$ is extraspecial.

(d) Every non-abelian subgroup of an extraspecial group is extraspecial.

(e) An extraspecial group of order $p^5$ has an abelian subgroup of order $p^4$.

(f) Two extraspecial groups of the same order in which $x^p = e$ has the same number of solutions are isomorphic.

<details>
<summary>Solution</summary>

(a) **True.** Part 1 of [[grp.pgroups.non-abelian-order-p-cubed-shape]].

(b) **True.** If $G$ were abelian, then $G = Z(G)$ would have order $p$, and a group of order $p$ has $\Phi = \lbrace e \rbrace$ (its only maximal subgroup is trivial), not of order $p$. So $G' \ne \lbrace e \rbrace$. Since $G/\Phi(G)$ is abelian, $G' \le \Phi(G) = Z(G)$, which has order $p$; so $G' = Z(G)$.

(c) **False.** $C_2 \times D_4$: $G' = \Phi(G)$ has order $2$ and the centre has order $4$ ([[grp.pgroups.false-derived-of-order-p-extraspecial]]).

(d) **False.** In $D_4 \circ D_4$ let $S = \langle r_1, s_1, r_2 \rangle$. It is not abelian, and $r_2$ commutes with $r_1$, $s_1$ and itself, so $r_2 \in Z(S)$; also $z \in Z(S)$ and $r_2$ has order $4$, so $|Z(S)| \ge 4$. (In fact $S = \langle r_2 \rangle \langle r_1, s_1 \rangle \cong C_4 \circ D_4$, of order $16$.) What is true: a non-abelian subgroup $S$ has $S' = Z$ and $\Phi(S) = Z$, and $S$ is extraspecial exactly when the form $f$ restricted to $SZ/Z$ is non-degenerate.

(e) **False.** By part 3 of [[grp.pgroups.extraspecial-classes]] with $n = 2$, an abelian subgroup has order at most $p^3$.

(f) **True.** By [[grp.pgroups.extraspecial-classification]] there are two groups of each order $p^{1+2n}$, and the numbers of solutions differ: $p^{1+2n}$ and $p^{2n}$ for odd $p$, $4^n + 2^n$ and $4^n - 2^n$ for $p = 2$.

**Techniques.** [[tech.search-the-small-groups-first]] for the witnesses; [[tech.distinguish-by-an-invariant]] in (f), used in the direction that needs the classification: an invariant that separates all the groups of a complete list identifies a group.

**Where else.** [[grp.pgroups.order-p-cubed.proof-distinct-by-exponent-and-commutativity]]; [[grp.pgroups.false-centre-of-order-p]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.07 form=example-hunt marking=rule level=1 check=attacked,script -->
**Exercise 7.** (a) Find a group of order $32$ whose centre has order $2$ and which is not extraspecial.

(b) Find a group of order $32$ with $|Z(G)| = 2 = |G'|$ that is not extraspecial, or show that there is none.

<details>
<summary>Solution</summary>

(a) The dihedral group $D_{16} = \langle r, s \rangle$ with $|r| = 16$, $s r s^{-1} = r^{-1}$. A rotation $r^k$ commutes with $s$ only if $r^k = r^{-k}$, and $r^k s$ never commutes with $r$ (as $r\, r^k s = r^{k+1} s$ and $r^k s\, r = r^{k-1} s$); so the centre is $\lbrace e, r^8 \rbrace$. But $[r, s] = r^2$, so $G'$ contains $\langle r^2 \rangle$, of order $8$. So $G' \ne Z(G)$. (The semidihedral and the generalised quaternion group of order $32$ would do as well.)

(b) There is none. If $|G'| = 2$, then $G'$ is a normal subgroup of order $p = 2$ in a $2$-group, so it is central ([[grp.pgroups.normal-of-order-p-central]]): $G' \le Z(G)$. Both have order $2$, so $G' = Z(G)$, and $G$ is extraspecial by Exercise 4.

**Techniques.** [[tech.search-the-small-groups-first]] for (a). For (b), none from the registry: it applies one theorem and Exercise 4.

**Where else.** [[grp.pgroups.false-centre-of-order-p-extraspecial]], the same family one size down; [[grp.pgroups.two-groups-of-maximal-class-data]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.08 form=find-flaw marking=rule level=3 check=attacked,script -->
**Exercise 8.** Here is a claim with a proof.

*Claim.* Let $G$ and $H$ be finite groups and let $\theta, \theta' : Z(G) \to Z(H)$ be two isomorphisms. Then $G \circ_\theta H \cong G \circ_{\theta'} H$.

*Proof.*

1. The map $\alpha = \theta'^{-1} \circ \theta$ is an automorphism of the group $Z(G)$, and $\theta'(\alpha(a)) = \theta(a)$ for all $a \in Z(G)$.
2. Let $\sigma$ be an automorphism of $G$ whose restriction to $Z(G)$ is $\alpha$.
3. The map $\Psi : G \times H \to G \times H$, $\Psi(g, h) = (\sigma(g), h)$, is an automorphism of $G \times H$.
4. $\Psi$ maps $D_\theta$ onto $D_{\theta'}$: $\Psi(a, \theta(a)^{-1}) = (\alpha(a), \theta(a)^{-1}) = (a', \theta'(a')^{-1})$ with $a' = \alpha(a)$, and $a'$ runs over $Z(G)$ as $a$ does.
5. So $\Psi$ induces an isomorphism $(G \times H)/D_\theta \to (G \times H)/D_{\theta'}$.

Exactly one step is wrong. Which, and why? Show that the claim itself is false, with $G = H = C_2 \times D_4$.

<details>
<summary>Solution</summary>

**Step 2 is wrong**: it takes for granted that every automorphism of $Z(G)$ extends to an automorphism of $G$. The other steps are correct (given $\sigma$).

*Witness.* Let $G = H = C_2 \times D_4$, let $c$ generate the factor $C_2$ and $z = r^2$. Then $Z(G) = \lbrace e, c, z, cz \rbrace$ and $G' = \lbrace e, z \rbrace$. Let $\theta$ be the identity of $Z(G)$ and let $\theta'$ exchange $c$ and $z$ (and fix $cz$). Then $\alpha$ exchanges $c$ and $z$. No automorphism of $G$ does this, because every automorphism maps $G'$ to itself, and $z \in G'$, $c \notin G'$.

The two central products are not isomorphic. In a quotient $(G \times H)/D$ the derived subgroup is the image of $(G \times H)' = G' \times H' = \lbrace (e,e), (z,e), (e,z), (z,z) \rbrace$, which has order $4/|(G' \times H') \cap D|$.

- $D_\theta = \lbrace (a, a^{-1}) \rbrace = \lbrace (e,e), (c,c), (z,z), (cz,cz) \rbrace$ meets $G' \times H'$ in $\lbrace (e,e), (z,z) \rbrace$. So $G \circ_\theta H$ has derived subgroup of order $2$.
- $D_{\theta'} = \lbrace (a, \theta'(a)^{-1}) \rbrace = \lbrace (e,e), (c,z), (z,c), (cz,cz) \rbrace$ meets $G' \times H'$ in $\lbrace (e,e) \rbrace$. So $G \circ_{\theta'} H$ has derived subgroup of order $4$.

Both groups have order $16 \cdot 16/4 = 64$.

*When the argument is sound.* If $Z(G)$ has order $2$, there is only one $\theta$. If $G$ is $H_p$, the map $(a, b, c) \mapsto (ka, b, kc)$ is an automorphism for each $k \not\equiv 0$, and it acts on the centre by $c \mapsto kc$; so for $G = H_p$ step 2 can be carried out and the proof is correct. For extraspecial groups in general the lesson reaches the conclusion another way, from the classification.

**Techniques.** [[tech.distinguish-by-an-invariant]] (the order of the derived subgroup) for the witness; [[tech.drop-a-hypothesis]]: the claim is true for centres of order $2$ and for extraspecial groups, and the exercise removes that hypothesis.

**Where else.** [[grp.products.central-product-depends-on-amalgam]]; [[grp.pgroups.false-derived-of-order-p-extraspecial]], the same group as witness.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** Let $G$ be extraspecial with centre $Z$, let $x, y \in G$ with $[x, y] \ne e$, and put $H = \langle x, y \rangle$ and $C = C_G(H)$. The lines below, in the right order, prove that $G = HC$; the proof first deals with $H$, then with $C$. Two of the lines do not belong to the proof. Give the order of the seven lines that do, and say what is wrong with the other two.

- **A.** Its kernel is the set of elements commuting with $x$ and with $y$, which is $C$; so $[G : C] \le p^2$.
- **B.** Since $H$ is not abelian and has order $p^3$, its centre has order $p$; it contains $Z$, so $Z(H) = Z$.
- **C.** The set $HC$ has $|H|\,|C|/|H \cap C| = p^2 |C| \ge |G|$ elements, so $G = HC$.
- **D.** The map $g \mapsto ([x, g], [y, g])$ is a homomorphism $G \to Z \times Z$, because the commutator is multiplicative in its second variable.
- **E.** $H$ and $C$ are normal subgroups of $G$ with $H \cap C = \lbrace e \rbrace$, so $HC$ is their direct product.
- **F.** $Z$ has prime order and contains $[x, y] \ne e$, so $Z = \langle [x, y] \rangle \le H$.
- **G.** An element of $H \cap C$ is an element of $H$ commuting with all of $H$; so $H \cap C = Z(H) = Z$.
- **H.** The map $g \mapsto [x, g]\,[y, g]$ is a homomorphism $G \to Z$ with kernel $C$, so $[G : C] \le p$.
- **I.** $H/Z$ is generated by $\bar x$ and $\bar y$, which are linearly independent in $G/Z$ because $f(\bar x, \bar y) \ne 0$; so $|H/Z| = p^2$ and $|H| = p^3$.

<details>
<summary>Solution</summary>

**F, I, B, D, A, G, C.**

F shows $Z \le H$, which I needs to pass from $|H/Z|$ to $|H|$. B needs the order from I. D and A give the index of $C$; G needs $Z(H)$ from B and the definition of $C$; C needs $|H| = p^3$, $[G : C] \le p^2$ and $|H \cap C| = p$. (The block D, A could also be placed before F; the instruction to deal with $H$ first fixes the order.)

**E does not belong.** $H$ and $C$ are indeed normal (they contain $Z = G'$), but their intersection is not $\lbrace e \rbrace$: $H \cap C = Z$ has order $p$. $G$ is a central product of $H$ and $C$, not a direct product; a direct product $H \times C$ would have centre of order at least $p^2$.

**H does not belong.** The map is a homomorphism, but its kernel is the set of $g$ with $[x, g] = [y, g]^{-1}$, that is $[xy, g] = e$: the centraliser of $xy$, of index $p$. It is larger than $C$, which has index $p^2$. One homomorphism into $Z$ cannot record two independent conditions; the pair of commutators is needed.

**Techniques.** [[tech.map-into-a-product-by-components]] (line D: the kernel of the pair of maps is the intersection of the two kernels); [[tech.compare-sizes-to-force-equality]] (line C).

**Where else.** [[grp.pgroups.extraspecial-central-product-decomposition.proof-split-off-a-hyperbolic-pair]], of which this is Steps 2 and 3; [[grp.pgroups.central-quotient-of-order-p-squared]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.10 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 10.** How many maximal abelian subgroups has an extraspecial group of order $p^3$? Of order $p^5$? (The answers are polynomials in $p$ and do not depend on which of the two groups is taken.)

<details>
<summary>Solution</summary>

By parts 2 and 3 of [[grp.pgroups.extraspecial-classes]], the maximal abelian subgroups are the preimages in $G$ of the isotropic subspaces of dimension $n$ of $V = G/Z$: a maximal abelian subgroup contains $Z$ and has order $p^{n+1}$, so it is such a preimage; and the preimage of an isotropic subspace of dimension $n$ is abelian of order $p^{n+1}$, the largest order an abelian subgroup can have, so it is maximal.

*Order $p^3$ ($n = 1$).* Every line $\langle v \rangle$ of $V = \mathbb{F}_p^2$ is isotropic, because $f(av, bv) = ab\, f(v, v) = 0$. A plane over $\mathbb{F}_p$ has $(p^2 - 1)/(p - 1) = p + 1$ lines. Answer: $p + 1$.

*Order $p^5$ ($n = 2$).* We count the isotropic planes $W$ of $V = \mathbb{F}_p^4$ by counting the pairs $(L, W)$ with $L$ a line, $W$ an isotropic plane and $L \subset W$, in two ways.

First fix $L = \langle v \rangle$. An isotropic plane containing $L$ lies in $L^\perp$. Conversely a plane $W = L + \langle w \rangle$ with $w \in L^\perp$ is isotropic, since $f(v, v) = f(w, w) = 0 = f(v, w)$. By part 2 of the theorem $\dim L^\perp = 4 - 1 = 3$, and $L \subset L^\perp$. The planes between $L$ and $L^\perp$ correspond to the lines of the $2$-dimensional space $L^\perp / L$, so there are $p + 1$ of them. There are $(p^4 - 1)/(p - 1) = (p + 1)(p^2 + 1)$ lines $L$ in $V$ ([[grp.pgroups.elementary-abelian-subgroup-count]]). So the number of pairs is $(p + 1)(p^2 + 1) \cdot (p + 1)$.

Now fix $W$: it contains $p + 1$ lines. So the number of pairs is (number of isotropic planes) $\cdot\, (p + 1)$. Hence there are

$$(p + 1)(p^2 + 1)$$

isotropic planes, and that many maximal abelian subgroups: $15$ for $p = 2$ and $40$ for $p = 3$. The count used only the form $f$, which is the same for the two groups of each order (both have symplectic bases); so the answer does not depend on the group.

**Techniques.** [[tech.count-two-ways]]; [[tech.turn-the-commutator-into-a-form]] (maximal abelian subgroups become isotropic planes, a proposal of this cluster); [[tech.do-linear-algebra-over-fp]]; [[tech.lift-from-a-quotient]].

**Where else.** [[grp.pgroups.elementary-abelian-subgroup-count]], where subspaces are counted by counting pairs of another kind; [[grp.linear.counting-subspaces]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.11 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 11.** Let $P = C_4 \circ D_4$ be the group of order $16$ of the non-example: it is generated by a central element $c$ of order $4$ and by $r, s$ with $|r| = 4$, $|s| = 2$, $s r s^{-1} = r^{-1}$ and $c^2 = r^2$; every element is $c^k g$ with $g \in \langle r, s \rangle \cong D_4$, and $c^k g = c^l h$ exactly when $(c^l, h) = (c^k, g)$ or $(c^l, h) = (c^{k+2}, r^2 g)$.

(a) Find the number of elements of each order in $P$.

(b) Find a subgroup $Q \cong Q_8$ of $P$ with $P = \langle c \rangle Q$, and deduce that $C_4 \circ D_4 \cong C_4 \circ Q_8$, where the second central product also glues the subgroups of order $2$.

(c) Is $P$ isomorphic to $C_2 \times D_4$ or to $C_2 \times Q_8$?

<details>
<summary>Solution</summary>

Write $z = c^2 = r^2$.

(a) Since $c$ is central, $(c^k g)^2 = c^{2k} g^2$. Count the pairs $(c^k, g)$, with $k$ modulo $4$ and $g \in D_4$, for which this is $e$. If $k$ is even, $c^{2k} = e$ and we need $g^2 = e$: $2 \cdot 6 = 12$ pairs. If $k$ is odd, $c^{2k} = z$ and we need $g^2 = z$: $2 \cdot 2 = 4$ pairs. Each element of $P$ comes from exactly two pairs, so $16/2 = 8$ elements have square $e$: the identity and $7$ elements of order $2$. Every element has $x^4 = c^{4k} g^4 = e$, so the other $8$ elements have order $4$.

(b) Put $t = cs$. Then $t^2 = c^2 s^2 = z = r^2$ and $t r t^{-1} = s r s^{-1} = r^{-1}$, because $c$ is central. Let $Q = \langle r, t \rangle$. Since $t$ normalises $\langle r \rangle$ and $t^2 \in \langle r \rangle$, $Q = \langle r \rangle \cup \langle r \rangle t$; and $t \notin \langle r \rangle$, since $t$ does not commute with $r$. So $|Q| = 8$ and $Q$ is not abelian. For each $a$, $(r^a t)^2 = r^a (t r^a t^{-1})\, t^2 = r^a r^{-a} z = z$, so the four elements $r^a t$ have order $4$, as do $r$ and $r^{-1}$. A non-abelian group of order $8$ with six elements of order $4$ is $Q_8$ ([[grp.pgroups.order-p-cubed]]).

The subgroup $\langle c \rangle Q$ contains $c$, $r$ and $s = c^{-1} t$, so it is $P$. $\langle c \rangle$ and $Q$ commute elementwise. Their intersection consists of central elements of $Q$, so it lies in $Z(Q) = \langle z \rangle$, and it contains $z = c^2$. By part 2 of [[grp.pgroups.central-product]], $P \cong \langle c \rangle \circ_\theta Q$ with the subgroups $\langle c^2 \rangle$ and $Z(Q)$ identified: this is $C_4 \circ Q_8$.

(c) Neither. $C_2 \times D_4$ has $2 \cdot 6 - 1 = 11$ elements of order $2$ and $C_2 \times Q_8$ has $2 \cdot 2 - 1 = 3$, while $P$ has $7$. (Also the centre of $P$ is cyclic of order $4$, and the centres of the other two are $C_2 \times C_2$.)

**Techniques.** [[tech.count-elements-by-order]] for (a) and (c); [[tech.change-the-presentation]] for (b): the generator $s$ is replaced by $cs$.

**Where else.** [[grp.pgroups.false-central-products-of-different-factors-differ]], where $s_1$ is replaced by $s_1 r_2$ in the same way; [[grp.products.false-central-product-determines-factors]]; [[grp.pgroups.cyclic-maximal-subgroup.proof-distinct-by-involutions-and-centre]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.12 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 12.** Let $R = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ and $S = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$, real matrices, and let $I$ be the $2 \times 2$ identity matrix. For $2 \times 2$ matrices $A = (a_{ij})$ and $B$, let $A \otimes B$ be the $4 \times 4$ matrix made of the four blocks $a_{ij} B$; it satisfies $(A \otimes B)(A' \otimes B') = AA' \otimes BB'$. Prove that the four matrices

$$R \otimes I, \quad S \otimes I, \quad I \otimes R, \quad I \otimes S$$

generate a group of order $32$. Find its centre and the number of its elements of order $2$, and identify the group.

<details>
<summary>Solution</summary>

*The group $\langle R, S \rangle$.* $R^2 = -I$, so $R$ has order $4$; $S^2 = I$; and $S R S^{-1} = S R S = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} = R^{-1}$. So $D = \langle R, S \rangle = \lbrace R^a, R^a S \rbrace$ has order $8$ and is $D_4$ ([[grp.zoo.d4]]), with centre $\lbrace I, -I \rbrace$.

*Two commuting copies.* By the product rule, $A \mapsto A \otimes I$ and $B \mapsto I \otimes B$ are homomorphisms from $D$ into $GL_4(\mathbb{R})$, and both are injective (the blocks of $A \otimes I$ show the entries of $A$; $I \otimes B$ has $B$ as a diagonal block). Let $H_1$ and $H_2$ be their images, two copies of $D_4$. They commute elementwise: $(A \otimes I)(I \otimes B) = A \otimes B = (I \otimes B)(A \otimes I)$. The group generated by the four matrices is $P = H_1 H_2$.

*The intersection.* Suppose $A \otimes I = I \otimes B$ with $A, B \in D$. The left side has blocks $a_{11} I, a_{12} I, a_{21} I, a_{22} I$ and the right side has blocks $B, 0, 0, B$. So $a_{12} = a_{21} = 0$ and $B = a_{11} I = a_{22} I$: both $A$ and $B$ are the same scalar matrix. The scalar matrices in $D$ are $\pm I$. So $H_1 \cap H_2 = \lbrace I_4, -I_4 \rbrace$, which is $Z(H_1)$ and $Z(H_2)$.

*Conclusion.* $P$ is the internal central product of two extraspecial groups $H_1, H_2 \cong D_4$ with $H_1 \cap H_2 = Z(H_1) = Z(H_2)$. By [[grp.pgroups.central-product-of-extraspecial-groups]], $P$ is extraspecial of order $8 \cdot 8/2 = 32$ with centre $\lbrace I_4, -I_4 \rbrace$. The four generators form a symplectic family with data $(1, 0), (1, 0)$, since $(R \otimes I)^2 = -I_4$ and $(S \otimes I)^2 = I_4$. So $P \cong D_4 \circ D_4$, and by [[grp.pgroups.extraspecial-classification]] it has $16 + 4 - 1 = 19$ elements of order $2$.

**Techniques.** [[tech.realise-inside-a-concrete-group]]: the abstract central product is found as a group of matrices, where the gluing of the centres is automatic because $(-I) \otimes I = I \otimes (-I)$.

**Where else.** [[grp.pgroups.eg-pauli-group-not-extraspecial]], a central product realised by $2 \times 2$ complex matrices; [[grp.zoo.q8]], realised by matrices; [[grp.products.central-product-recognition]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.13 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 13.** Let $G$ be an extraspecial group of order $32$, with centre $Z$ and $V = G/Z \cong \mathbb{F}_2^4$.

(a) How many subgroups of $G$ contain $Z$, of each order? Which of them are normal? Which are abelian?

(b) Describe the non-abelian subgroups of order $8$ and of order $16$ as far as you can: what are their centres, and how are the ones of order $8$ related to one another?

(c) What can be said about the subgroups that do not contain $Z$?

(d) Which of your answers depend on whether $G$ is $D_4 \circ D_4$ or $D_4 \circ Q_8$?

<details>
<summary>Solution</summary>

One line of development; the finer counts at the end of (b), (c) and (d) were confirmed by listing all subgroups with the script.

(a) The subgroups containing $Z$ correspond to the subspaces of $V$ ([[grp.homs.correspondence]]), and a subspace of dimension $k$ gives a subgroup of order $2^{k+1}$. $\mathbb{F}_2^4$ has $1$, $15$, $35$, $15$, $1$ subspaces of dimension $0, 1, 2, 3, 4$ ([[grp.pgroups.elementary-abelian-subgroup-count]]): $15$ non-zero vectors give $15$ lines; hyperplanes are the kernels of the $15$ non-zero linear maps to $\mathbb{F}_2$; and planes number $(15 \cdot 14)/(3 \cdot 2) = 35$. So $67$ subgroups contain $Z$: one of order $2$, $15$ of order $4$, $35$ of order $8$, $15$ of order $16$, and $G$. All are normal (Exercise 5), and with $\lbrace e \rbrace$ they are all the normal subgroups: $68$.

A subgroup containing $Z$ is abelian exactly when its image is isotropic. The zero subspace and all $15$ lines are isotropic; so are $15$ of the planes (Exercise 10); no subspace of dimension $3$ or $4$ is, since an isotropic subspace has dimension at most $2$. So $1 + 15 + 15 = 31$ of the $67$ are abelian.

(b) *Order $8$.* The other $35 - 15 = 20$ planes $P$ are spanned by $u, v$ with $f(u, v) = 1$, so $f$ is non-degenerate on $P$. Their preimages are non-abelian of order $8$, hence extraspecial: each is $D_4$ or $Q_8$. For such a $P$, $V = P \oplus P^\perp$ and $P^\perp$ is again a plane on which $f$ is non-degenerate (Proof A of the theorem on the form). So the $20$ subgroups fall into $10$ pairs $\lbrace H, C_G(H) \rbrace$ of subgroups that commute elementwise and generate $G$: these are the $10$ ways of writing $G$ as a central product of two subgroups of order $8$.

*Order $16$.* A hyperplane is $v^\perp$ for exactly one non-zero $v$ (by non-degeneracy, $v \mapsto f(v, \cdot)$ is a bijection from $V$ to its linear maps). Its preimage is $C_G(x)$ for $\bar x = v$. Its centre is the preimage of the vectors of $v^\perp$ orthogonal to all of $v^\perp$, which is $(v^\perp)^\perp = \langle v \rangle$ (it contains $v$ and has dimension $4 - 3 = 1$): so $Z(C_G(x)) = \langle x \rangle Z$, of order $4$. It is cyclic if $x$ has order $4$ and a Klein four-group if $x$ is an involution. So the $15$ subgroups of order $16$ are the centralisers of the non-central elements, they are not abelian, and each has centre of order $4$.

Choose $w$ with $f(v,w)=1$, and put $L=\langle v,w\rangle$ in $V$. Then $v^\perp=\langle v\rangle\oplus L^\perp$, where $L^\perp$ is a non-degenerate plane. Its preimage $T$ in $G$ is $D_4$ or $Q_8$, and $C_G(x)=\langle x\rangle Z\,T$. If $q(v)=1$, this is a central product of $C_4$ with $T$, isomorphic to $C_4\circ D_4$ by Exercise 11. If $q(v)=0$, it is the direct product $\langle x\rangle\times T$, since $x$ is an involution outside $T$ and commutes with it. In this case the preimage of $L$ is $D_4$: it is non-abelian of order $8$ and has the non-central involution $x$. The preimages of $L$ and $L^\perp$ give a decomposition $G\cong D_4\circ T$, so the type of $T$ is determined by the classification.

(c) Let $S$ be a subgroup not containing $Z$. Then $S \cap Z = \lbrace e \rbrace$, so $S$ is not normal unless $S = \lbrace e \rbrace$ (Exercise 5), and $S$ maps injectively to $V$; so $S$ is elementary abelian, $SZ = S \times Z$ is elementary abelian, and the image $W$ of $S$ is a subspace on which both $f$ and $q$ vanish. In particular $|S| \le 4$. The subgroups of order $2$ of this kind are generated by the non-central involutions.

(d) The counts in (a) and the pairing of the order-$8$ subgroups in (b) use only $f$. The subgroup types in (b) and the existence and counts of subgroups in (c) also depend on $q$.

- $D_4 \circ D_4$: $q$ has $10$ zeros, so $9$ non-zero ones: $18$ non-central involutions, and $6$ cyclic subgroups of order $4$ (from the $6$ vectors with $q = 1$). Of the $10$ pairs in (b), nine consist of two copies of $D_4$ and one of two copies of $Q_8$: $18$ subgroups $D_4$ and $2$ subgroups $Q_8$. Here is why there are exactly two $Q_8$: a quaternion subgroup corresponds to a plane whose three non-zero vectors have $q = 1$; one pair $\lbrace P, P^\perp \rbrace$ of such planes exists because $D_4 \circ D_4 \cong Q_8 \circ Q_8$, and it uses up all six vectors with $q = 1$; a third such plane would have to contain vectors from both $P$ and $P^\perp$, but two vectors with $q = 1$ in one plane of this kind have $f = 1$ (from $q(u + v) = q(u) + q(v) + f(u, v)$ with all three values $1$), while $f$ vanishes between $P$ and $P^\perp$. Of the subgroups of order $16$, nine have centre $C_2 \times C_2$ (they are $C_2 \times D_4$) and six have centre $C_4$ (they are $C_4 \circ D_4$). There are $6$ elementary abelian subgroups of order $8$; each contains $4$ Klein four-groups that avoid $z$, so there are $24$ subgroups of order $4$ not containing $Z$, and $1 + 18 + 24 = 43$ subgroups not containing $Z$: $110$ subgroups in all.
- $D_4 \circ Q_8$: $q$ has $6$ zeros: $10$ non-central involutions and $10$ cyclic subgroups of order $4$. Every one of the $10$ pairs in (b) consists of one $D_4$ and one $Q_8$. Of the subgroups of order $16$, five have centre $C_2 \times C_2$ (they are $C_2 \times Q_8$) and ten have centre $C_4$ (they are $C_4 \circ D_4$). No two non-central involutions in different cosets of $Z$ commute ([[grp.pgroups.eg-extraspecial-groups-of-order-32]]), so the only subgroups not containing $Z$ are $\lbrace e \rbrace$ and the $10$ of order $2$: $78$ subgroups in all.

*What else a reader might find.* The same analysis for odd $p$ (where $q$ is linear and the elements with $x^p = e$ form a subgroup); the number of isotropic subspaces of each dimension in $\mathbb{F}_p^{2n}$; that the pairs $\lbrace H, C_G(H) \rbrace$ of (b) give all the ways of writing $G$ as a central product of two proper non-abelian subgroups.

**Techniques.** [[tech.lift-from-a-quotient]]; [[tech.turn-the-commutator-into-a-form]] (abelian subgroups are isotropic subspaces, centralisers are orthogonal complements); [[tech.do-linear-algebra-over-fp]]; [[tech.count-elements-by-order]] for (d).

**Where else.** [[grp.pgroups.elementary-abelian-subgroup-count]]; [[grp.pgroups.non-abelian-order-p-cubed-shape]], part 3, the same analysis for $n = 1$; [[grp.pgroups.order-16-invariants]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.14 form=prove marking=judged level=4 check=attacked,script -->
**Exercise 14.** Let $p$ be odd and let $G$ be an extraspecial group of order $p^{1+2n}$ and exponent $p^2$. Put $K = \lbrace x \in G : x^p = e \rbrace$.

(a) Show that $K$ is a subgroup of index $p$ containing $Z = Z(G)$, and that $Z(K)$ is elementary abelian of order $p^2$.

(b) For $n = 1$, identify $K$. For $n \ge 2$, show that $K = E \times \langle w \rangle$, where $w$ has order $p$ and $E$ is extraspecial of order $p^{2n-1}$ and exponent $p$.

(c) Deduce, without the change of generators used in the proof of the classification, that $G$ has a symplectic family in which exactly one of the $2n$ members has order $p^2$.

<details>
<summary>Solution</summary>

Let $z$ generate $Z$, let $V = G/Z$, and let $f$ and $q$ be the commutator form and the $p$-th power map.

(a) Since $p$ is odd, $x \mapsto x^p$ is a homomorphism $G \to Z$ ([[grp.pgroups.p-th-power-map-class-two]]). It is not trivial, as the exponent is $p^2$, and $Z$ has order $p$; so it is onto and its kernel $K$ has index $p$. $Z \le K$ because $z^p = e$. In $V$, $K/Z = \ker q$, a hyperplane.

Since $v \mapsto f(v, \cdot)$ is a bijection from $V$ onto the linear maps $V \to \mathbb{F}_p$ (injective by non-degeneracy, and the two spaces have the same dimension), there is exactly one $\omega \in V$ with $q(v) = f(\omega, v)$ for all $v$. It is not $0$, as $q \ne 0$. So $\ker q = \omega^\perp$, and $\omega \in \omega^\perp$ because $f(\omega, \omega) = 0$.

An element $k \in K$ is central in $K$ exactly when $\bar k$ is orthogonal to $K/Z = \omega^\perp$, that is, $\bar k \in (\omega^\perp)^\perp$. This subspace contains $\omega$ and has dimension $2n - (2n - 1) = 1$ (part 2 of [[grp.pgroups.extraspecial-classes]]), so it is $\langle \omega \rangle$, which lies in $K/Z$. Hence $Z(K)$ is the preimage of $\langle \omega \rangle$: it has order $p^2$, it is abelian, and it lies in $K$, so all its elements have $p$-th power $e$. So $Z(K)$ is elementary abelian of order $p^2$. Choose $w \in K$ with $\bar w = \omega$; then $w$ has order $p$ and $Z(K) = Z \times \langle w \rangle$.

(b) For $n = 1$, $K$ has order $p^2$ and $K = Z(K) \cong C_p \times C_p$.

Let $n \ge 2$. Choose a subspace $U$ of $\omega^\perp$ with $\omega^\perp = \langle \omega \rangle \oplus U$, so $\dim U = 2n - 2$, and let $E$ be the preimage of $U$ in $G$; then $Z \le E \le K$ and $|E| = p^{2n-1}$. If $w^k \in E$, then $k\omega \in U \cap \langle \omega \rangle = 0$, so $p \mid k$ and $w^k = e$: $E \cap \langle w \rangle = \lbrace e \rbrace$. So $E\langle w \rangle$ has order $p^{2n} = |K|$ and is $K$; and $w$ is central in $K$. So $K = E \times \langle w \rangle$ ([[grp.products.internal-direct-product]]).

$E$ is extraspecial. The centre of a direct product is the product of the centres, so $|Z(K)| = |Z(E)| \cdot p$ and $|Z(E)| = p$; as $Z \le E$ is central, $Z(E) = Z$. $E$ has order $p^{2n-1} \ge p^3 > p$, so it is not abelian, and $\lbrace e \rbrace \ne E' \le G' = Z$ gives $E' = Z$. All $p$-th powers in $E \le K$ are trivial, so $\Phi(E) = E^p E' = Z$. So $E$ is extraspecial of order $p^{1 + 2(n-1)}$, and it has exponent $p$.

(c) For $n = 1$: take $y = w \in K \setminus Z$ and any $x \notin K$; they do not commute (otherwise $G = \langle x, y \rangle Z$ would be abelian), and after replacing $y$ by a power, $[x, y] = z$; $x$ has order $p^2$ and $y$ has order $p$.

For $n \ge 2$: let $x_2, y_2, \dots, x_n, y_n$ be a symplectic family of $E$ for $z$; all have order $p$. Their images span $U$, and $f$ is non-degenerate on $U$ (it is the form of the extraspecial group $E$). The subspace $U^\perp$ has dimension $2$, contains $\omega$ (as $U \subseteq \omega^\perp$), and meets $U$ in $0$; so $V = U \oplus U^\perp$ and $f$ is non-degenerate on the plane $U^\perp$. Choose $\eta \in U^\perp$ with $f(\eta, \omega) = 1$, and $x_1 \in G$ with $\bar x_1 = \eta$; put $y_1 = w$. Then $[x_1, y_1] = z$, both commute with $x_2, \dots, y_n$ (as $\eta, \omega \in U^\perp$), so $x_1, y_1, \dots, x_n, y_n$ is a symplectic family of $G$. Finally $q(\eta) = f(\omega, \eta) = -1 \ne 0$, so $x_1$ has order $p^2$, and $y_1 = w$ and all the others have order $p$. (Replacing $x_1$ by $x_1^{-1}$ and $y_1$ by $y_1^{-1}$ gives the data $(1, 0), (0, 0), \dots, (0, 0)$ of the proof of the classification.)

**Techniques.** [[tech.turn-the-commutator-into-a-form]] and [[tech.do-linear-algebra-over-fp]]: the homomorphism $x \mapsto x^p$ is a linear functional, it is represented by a vector through the form, and the centre of $K$ is an orthogonal complement; [[tech.compute-with-central-commutators]].

**Where else.** [[grp.pgroups.omega-of-order-p-cubed]], the case $n = 1$; [[grp.pgroups.modular-group-properties]], where the elements with $x^p = e$ of another family of groups form $C_p \times C_p$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.15 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 15.** Let $G$ be an extraspecial group with centre $Z$, and let $\sigma$ be an automorphism of $G$ such that $\sigma(g) \in gZ$ for every $g \in G$. Prove that $\sigma$ is an inner automorphism.

<details>
<summary>Solution</summary>

Let $|G| = p^{1+2n}$ and let $\mathcal{A}$ be the set of automorphisms $\sigma$ with $\sigma(g) \in gZ$ for all $g$.

*Inner automorphisms lie in $\mathcal{A}$.* For $h \in G$, $h g h^{-1} = [h, g]\, g \in Zg$. The inner automorphisms form a group isomorphic to $G/Z(G)$ ([[grp.homs.inner-automorphisms]]), so there are $p^{2n}$ of them.

*$\mathcal{A}$ has at most $p^{2n}$ elements.* For $\sigma \in \mathcal{A}$ define $\lambda_\sigma : G \to Z$ by $\lambda_\sigma(g) = g^{-1}\sigma(g)$. It is a homomorphism: since $\lambda_\sigma(g)$ is central,

$$\lambda_\sigma(gh) = h^{-1} g^{-1} \sigma(g) \sigma(h) = h^{-1} \lambda_\sigma(g)\, \sigma(h) = \lambda_\sigma(g)\, h^{-1}\sigma(h) = \lambda_\sigma(g)\,\lambda_\sigma(h) .$$

And $\sigma$ is recovered from $\lambda_\sigma$ by $\sigma(g) = g \lambda_\sigma(g)$, so $\sigma \mapsto \lambda_\sigma$ is injective. A homomorphism from $G$ to the abelian group $Z$ of exponent $p$ is trivial on commutators and on $p$-th powers, hence on $\Phi(G) = Z$; so it is given by a homomorphism $G/Z \to Z$, a linear map from a space of dimension $2n$ to one of dimension $1$. There are $p^{2n}$ of those. So $|\mathcal{A}| \le p^{2n}$.

The $p^{2n}$ inner automorphisms lie in $\mathcal{A}$, which has at most $p^{2n}$ elements. So $\mathcal{A}$ is exactly the set of inner automorphisms.

**Techniques.** [[tech.compare-sizes-to-force-equality]]: an inclusion between two finite sets, and a bound on the larger one by the size of the smaller. Also [[tech.do-linear-algebra-over-fp]] for the count of homomorphisms.

**Where else.** [[grp.pgroups.extraspecial-symplectic-form.proof-duality-across-a-maximal-abelian-subgroup]], which also counts homomorphisms into $Z$; [[grp.pgroups.aut-acts-on-frattini-quotient]], on the automorphisms that induce the identity on $G/\Phi(G)$ in any $p$-group.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.16 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 16.** Let $W$ be a vector space of dimension $m$ over $\mathbb{F}_p$ with a non-degenerate bilinear form $f$ satisfying $f(u, v) = -f(v, u)$ for all $u, v$. Here is a proof that $m$ is even when $p$ is odd, with one step left out.

1. Choose a basis $w_1, \dots, w_m$ and let $A$ be the matrix with entries $f(w_i, w_j)$. Then $A^{T} = -A$.
2. $\det A = \det A^{T} = \det(-A) = (-1)^m \det A$.
3. (Missing.)
4. So $m$ is even.

(a) Supply step 3. Where is it used that $p$ is odd, and where that $f$ is non-degenerate?

(b) For $p = 2$, give a non-degenerate bilinear form with $f(u, v) = -f(v, u)$ on a space of odd dimension. Which property of the commutator form excludes your example?

<details>
<summary>Solution</summary>

(a) *Step 3.* "Since $f$ is non-degenerate, $\det A \ne 0$. If $m$ were odd, step 2 would read $\det A = -\det A$, so $2 \det A = 0$; as $p$ is odd, $2$ is invertible in $\mathbb{F}_p$ and $\det A = 0$, a contradiction."

Non-degeneracy gives $\det A \ne 0$: if $A c = 0$ for a non-zero column $c$, the vector $v = \sum c_j w_j$ has $f(w_i, v) = 0$ for all $i$, so $f(u, v) = 0$ for all $u$, and then $f(v, u) = -f(u, v) = 0$ for all $u$, so $v = 0$ by non-degeneracy, which is impossible for $c \ne 0$. Oddness of $p$ is used to divide by $2$.

(b) For $p = 2$, $-1 = 1$, so the condition $f(u, v) = -f(v, u)$ only says that $f$ is symmetric, and step 2 reads $\det A = \det A$. On the $1$-dimensional space $\mathbb{F}_2$ the form $f(a, b) = ab$ is symmetric and non-degenerate. It is not alternating: $f(1, 1) = 1$. The commutator form has $f(v, v) = 0$ because $[x, x] = e$, and Proof A of the theorem on the form uses exactly this (to see that $u, v$ are independent and that $P \cap P^\perp = 0$). For odd $p$ the two conditions are equivalent: $f(v, v) = -f(v, v)$ gives $2 f(v, v) = 0$.

**Techniques.** None from the registry: a determinant identity from linear algebra. The habit of asking where each hypothesis was used is [[tech.ask-what-the-proof-used]].

**Where else.** [[grp.pgroups.extraspecial-symplectic-form.proof-radical-of-the-commutator-pairing-is-the-centre]], which works for every $p$; [[x.grp.pgroups.class-two-and-order-p-cubed.16]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.extraspecial.17 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 17.** An extraspecial group has exactly $131$ conjugacy classes. What is its order, and what is the order of its largest abelian subgroups?

<details>
<summary>Solution</summary>

The number of classes is $p^{2n} + p - 1$, so $p^{2n} + p = 132$ with $p$ prime and $n \ge 1$. Then $p^2 \le p^{2n} < 132$, so $p \le 11$. Try each prime: $132 - 2 = 130$, $132 - 3 = 129$, $132 - 5 = 127$, $132 - 7 = 125 = 5^3$ are not even powers of $2, 3, 5, 7$ respectively ($130$ and $129$ are not powers of $2$ or $3$ at all, $127$ is not a power of $5$, and $125$ is not a power of $7$). And $132 - 11 = 121 = 11^2$. So $p = 11$, $n = 1$: the group has order $11^3 = 1331$, and its largest abelian subgroups have order $p^{n+1} = 121$.

**Techniques.** None from the registry: the solution substitutes into the formulas of [[grp.pgroups.extraspecial-classes]].

**Where else.** [[grp.pgroups.non-abelian-order-p-cubed-shape]], part 4, the class count $p^2 + p - 1$.

</details>

## Techniques in this lesson

**[[tech.do-linear-algebra-over-fp]]: recognise an elementary abelian quotient as a vector space over $\mathbb{F}_p$ and use dimension, bases, subspaces and linear maps.** This is the frame of the whole lesson: $G/Z$ is a vector space, the commutator is a form on it, the $p$-th power is a function on it, subgroups containing $Z$ are subspaces. Used in Proof A of the theorem on the form, in the proofs of the power form and of the theorem on classes and abelian subgroups, and in Exercises 2, 3, 10, 13, 14 and 15. Where else: [[grp.pgroups.elementary-abelian]]; [[grp.pgroups.burnside-basis]]; [[grp.linear.aut-of-elementary-abelian]].

**[[tech.compute-with-central-commutators]]: when all commutators are central, the commutator is multiplicative in each variable and $(xy)^m = x^m y^m [y, x]^{m(m-1)/2}$.** Used in every proof: the bilinearity of $f$, the homomorphisms $g \mapsto [x, g]$, the product rule of the normal form, the formula for $q(u + v)$, and the changes of generators in the classification; and in Exercises 2, 4 and 14. Where else: [[grp.pgroups.class-two-identities]]; [[grp.pgroups.p-th-power-map-class-two]]; [[grp.nilpotent.class-two-commutator-pairing]].

**[[tech.induct-on-the-order]].** The decomposition theorem splits off one subgroup of order $p^3$ and applies the induction hypothesis to its centraliser, which is extraspecial of smaller order; Proof A of the theorem on the form is the same induction on the dimension. Where else: [[grp.pgroups.subgroups-of-every-order]]; [[grp.pgroups.normalisers-grow]].

**[[tech.rewrite-to-a-normal-form]]: push every word into a fixed shape and count the shapes.** The normal form theorem writes every element as $x_1^{a_1} y_1^{b_1} \cdots z^c$ and reads the multiplication off the relations. Where else: [[grp.pgroups.heisenberg-recognition]]; [[grp.pgroups.cyclic-index-p-normal-form]].

**[[tech.change-the-presentation]]: replace generators by better ones until the relations are recognised.** Steps 1 and 2 of the first half of the classification ($y_i \mapsto y_i x_j$, and for odd $p$ $x_j \mapsto x_j x_i^{-1}$), the witness of the false statement on $D_4 \circ D_4$ and $Q_8 \circ Q_8$, and Exercise 11(b). Where else: [[grp.pgroups.non-abelian-order-p-cubed-odd.proof-kernel-of-the-p-th-power-map]]; [[grp.pgroups.cyclic-maximal-subgroup.proof-action-on-the-cyclic-subgroup]]; [[grp.products.d4-d4-is-q8-q8]].

**[[tech.separate-existence-completeness-distinctness]].** The classification is proved as three claims: both groups exist (central products), every extraspecial group is one of them (reduction of the data), and the two differ (a count). Where else: [[grp.pgroups.order-p-cubed]]; [[grp.pgroups.order-p-squared-classification]].

**[[tech.distinguish-by-an-invariant]] and [[tech.count-elements-by-order]].** The two groups of each order are told apart by the number of solutions of $x^p = e$; the count is done on $G/Z$, as the number of zeros of $q$. Used in the second half of the classification, in the pair, in the examples, and in Exercises 3, 6, 8, 11 and 13. Where else: [[grp.pgroups.order-p-cubed.proof-distinct-by-exponent-and-commutativity]]; [[grp.pgroups.cyclic-maximal-subgroup.proof-distinct-by-involutions-and-centre]]; [[grp.pgroups.counting-elements-of-order-p]].

**[[tech.fibres-are-cosets]]: the fibres of a homomorphism are the cosets of its kernel.** In Proof A of the theorem on classes, $g \mapsto [x, g]$ is onto $Z$ with kernel $C_G(x)$, so the centraliser has index $p$. Where else: [[grp.pgroups.central-quotient-of-order-p-squared]]; [[grp.actions.orbit-stabiliser]].

**[[tech.map-into-a-product-by-components]].** Step 3 of the decomposition maps $G$ to $Z \times Z$ by two commutators; the kernel is the intersection of two centralisers, so its index is at most $p^2$ (Exercise 9 shows what goes wrong with one map). Proof B of the theorem on the form does the same with all of $A/Z$ at once. Where else: [[grp.pgroups.frattini-of-p-group]], where the maps onto $C_p$ are combined.

**[[tech.compare-sizes-to-force-equality]].** $|HC| \ge |G|$ gives $G = HC$; a class of $p$ elements inside a coset of $p$ elements is the coset; two inequalities give $|G/A| = |A/Z|$ in Proof B; and Exercise 15. Where else: [[grp.pgroups.central-quotient-of-order-p-squared]]; [[grp.cosets.lagrange]].

**[[tech.count-orbits-by-averaging]].** Proof B of the number of classes. Where else: [[grp.actions.orbit-counting]]; [[grp.pgroups.non-abelian-order-p-cubed-shape.proof-classes-by-counting-commuting-pairs]].

**[[tech.count-two-ways]].** Exercise 10 counts the pairs (line, isotropic plane containing it). Where else: [[grp.pgroups.counting-subgroups]]; [[grp.pgroups.elementary-abelian-subgroup-count]].

**[[tech.lift-from-a-quotient]].** Subgroups containing $Z$ are the preimages of subspaces of $G/Z$: part 2 of the theorem on classes and abelian subgroups, Exercises 5, 10 and 13. Where else: [[grp.homs.correspondence]]; [[grp.pgroups.subgroups-of-every-order]].

**[[tech.realise-inside-a-concrete-group]].** Exercise 12 finds $D_4 \circ D_4$ as a group of $4 \times 4$ matrices; the non-example finds $C_4 \circ D_4$ as the group generated by the Pauli matrices and $i$. Where else: [[grp.zoo.q8]]; [[grp.zoo.heisenberg-p]].

**[[tech.search-the-small-groups-first]] and [[tech.drop-a-hypothesis]].** The false statements and Exercises 6, 7 and 8 drop one of the three equalities of the definition, or the hypothesis on the centres, and find the witnesses among $D_8$, $C_2 \times D_4$, $C_4 \circ D_4$ and $D_{16}$. Where else: [[grp.pgroups.false-centre-of-order-p]]; [[grp.products.central-product-depends-on-amalgam]].

**[[tech.translate-into-commutator-language]] and [[tech.find-a-central-element-in-a-normal-subgroup]].** Exercise 5. The second is a proposal of this cluster, not yet in the registry. Where else: [[grp.pgroups.normal-meets-centre]]; [[grp.pgroups.normal-of-order-p-central]].

[[tech.ask-what-the-proof-used]] is named in the solution of Exercise 16. Exercises 1, 7(b), 16 and 17 use no technique of the registry; each says so in its solution.

One move of this lesson is not in the registry and is proposed in `proposals.yaml`: **[[tech.turn-the-commutator-into-a-form]]**, "when $G' \le Z(G)$, read $[x, y]$ as a bilinear alternating form on $G/Z(G)$, so that commuting becomes orthogonality, centralisers become orthogonal complements and abelian subgroups become isotropic subspaces". It is what Proof A of the theorem on the form, the theorem on classes and abelian subgroups, and Exercises 10, 13 and 14 have in common, beyond plain linear algebra over $\mathbb{F}_p$.

## Connections

- **What the lesson uses.** The calculus of central commutators and the commutator pairing ([[grp.pgroups.class-two-identities]], [[grp.pgroups.class-two-commutator-pairing]]); the description of $\Phi(G)$ for a $p$-group ([[grp.pgroups.frattini-of-p-group]]); vector spaces over $\mathbb{F}_p$ ([[grp.pgroups.elementary-abelian]]); and the groups of order $p^3$ ([[grp.pgroups.non-abelian-order-p-cubed-shape]], [[grp.pgroups.order-p-cubed]], [[grp.pgroups.omega-of-order-p-cubed]]), which are both the case $n = 1$ and the building blocks.
- **What it generalises and specialises.** The form $f$ specialises the commutator pairing of any group with $G' \le Z(G)$ ([[grp.pgroups.class-two-commutator-pairing]], [[grp.nilpotent.class-two-commutator-pairing]]) to the case where it is a non-degenerate form with values in $\mathbb{F}_p$. The classification generalises the list of non-abelian groups of order $p^3$. The normal form generalises [[grp.pgroups.heisenberg-recognition]]. The description of the classes generalises part 3 of [[grp.pgroups.central-quotient-of-order-p-squared]].
- **Overlap with the cluster on products.** Central products are planned there in general ([[grp.products.central-product]], [[grp.products.central-product-recognition]], [[grp.products.central-product-centre]]), and so are the isomorphism $D_4 \circ D_4 \cong Q_8 \circ Q_8$ ([[grp.products.d4-d4-is-q8-q8]]) and the order and centre of a central product of groups of order $p^3$ ([[grp.products.central-product-of-order-p-cubed]]). This lesson proves what it needs of these, for centres of order $p$, in [[grp.pgroups.central-product]] and [[grp.pgroups.central-product-of-extraspecial-groups]].
- **What uses it.** The outline of the groups of order $16$ ([[grp.pgroups.order-16-list]]) uses the central product $C_4 \circ D_4$ and the fact that no group of order $16$ is extraspecial. In a $p$-group with $|G'| = p$ the same form lives on $G/Z(G)$ and gives $[G : Z(G)] = p^{2k}$ ([[x.grp.pgroups.class-two-and-order-p-cubed.16]]).
- **What it is easily confused with.** A centre of order $p$ is not enough, nor a derived subgroup of order $p$ ([[grp.pgroups.false-centre-of-order-p-extraspecial]], [[grp.pgroups.false-derived-of-order-p-extraspecial]]). A central product is not a direct product: the factors share their centre, and they are not determined by the group ([[grp.pgroups.false-central-products-of-different-factors-differ]]). For $p = 2$ the function $q$ is not linear, and the elements with $x^2 = e$ do not form a subgroup; for odd $p$ it is linear and they do ([[grp.pgroups.p-th-power-map-class-two]]).
- **Outside group theory.** Parts 2 and 3 of the theorem on the form are the standard facts about symplectic vector spaces (even dimension, symplectic bases, maximal isotropic subspaces of half the dimension); for $p = 2$ the function $q$ is a quadratic form whose associated bilinear form is $f$, and the sign $(-1)^s$ that separates the two groups is what is called the Arf invariant of $q$. The matrices of Exercise 12 and of the non-example are the Pauli matrices and their tensor products, used in quantum computing; the lesson uses nothing from there. No other connection outside group theory was looked for.

## Check record

**Attack, 10 December 2026.** The mathematical review re-derived the product law, orthogonal decomposition, basis substitutions, and subgroup counts, and supplied a proof of the order-$16$ subgroup types in Exercise 13. [SageMath checks](../../audit/cas/sage/pgroups-13.py) independently enumerate extraspecial groups and subgroups, and verify counts from their quadratic and alternating forms.

**Script.** `checks/extraspecial.py` is plain Python and runs in about ten to fifteen seconds. It builds:

- the models $E(p, \text{data})$: tuples $(a_1, b_1, \dots, a_n, b_n, c)$ with the product rule of the normal form theorem, with associativity asserted in full up to order $32$ and on $20000$ random triples above;
- central products as quotients of direct products by a central subgroup, independently of that product rule: $D_4 \circ D_4$, $D_4 \circ Q_8$, $Q_8 \circ Q_8$ (order $32$); the four triple products of order $128$; $H_3 \circ H_3$, $H_3 \circ M_{27}$, $M_{27} \circ M_{27}$ with both identifications of the centres (order $243$); $C_4 \circ D_4$ and $C_4 \circ Q_8$;
- nine non-abelian groups of order $16$, $D_{16}$, the semidihedral group of order $32$, two groups of real or complex matrices, and two central products of $C_2 \times D_4$ with itself, of order $64$.

A line of its output starting `ok` names a unit whose concrete claims were asserted; a line starting `instances` names a general statement that was only tested on the groups listed.

Units marked `script`, and what is asserted:

- the pair: the table of squares in $D_4$ and $Q_8$ and the $19$, $11$, $19$ involutions;
- the definition of an extraspecial group: that $D_4$, $Q_8$, $H_3$, $C_9 \rtimes C_3$, $H_5$, $C_{25} \rtimes C_5$ satisfy it; the definition of the central product: in the six central products of order $32$ and $243$ the factors embed, commute, generate and meet in the centre (the general statements 1 and 2 are proved, not scripted);
- the classification: every central product built reduces, by the substitutions of the proof, to data $L_+$ or $L_-$ and is isomorphic to the model with that data by the map of generators; the numbers of involutions for $n = 1, 2, 3$; the exponents and the number of solutions of $x^3 = e$ for $p = 3$, $n = 1, 2$, and the exponents for $p = 5$, $n = 1$; the criterion by $\sum \varepsilon_i \delta_i$. The theorem for general $p$ and $n$ is not scripted;
- the theorem on classes: the class numbers $5, 11, 29$ (order $p^3$), $17$, $65$, $83$; that each non-central class is a coset of the centre; and, by listing all abelian subgroups of the groups of order $8$, $27$, $32$, $243$ and of two groups of order $128$, that the maximal ones have order $p^{n+1}$ and are their own centralisers. Part 2 and the general statement are not scripted;
- the four examples and the four false statements: every count and order in them, the isomorphisms $Q_8 \circ Q_8 \to D_4 \circ D_4$ and $C_4 \circ Q_8 \to C_4 \circ D_4$ by the stated generators, the six and nine (and fifteen) maximal abelian subgroups of each type at order $32$, the $40$ at order $243$, and the nine groups of order $16$. That those nine are all the non-abelian groups of order $16$ is quoted, not checked;
- Exercises 1, 2, 3, 6, 7, 8, 10, 11, 12, 13, 17: the stated answers and witnesses. Exercise 5 is checked on six groups by listing all subgroups; Exercise 14 at order $243$; Exercise 15 on six groups. These three contain general proofs, which the script does not check.

Units without a `script` mark: the theorems on the central product of extraspecial groups, on the form, on the decomposition, on the normal form and on the power form, and all eleven proofs. They are general statements and arguments. The script tests them as instances: $51$ random runs of the splitting of the decomposition proof on $17$ groups (each step asserted), the Gram matrix of each family found, bilinearity of the commutator, the uniqueness of the normal form and the product formula, and the formulas for $q$. The script does not check Exercises 4, 9 and 16.

**Departures from the plan**

- The central product ([[grp.pgroups.central-product]]) is defined for any pair of isomorphic central subgroups, not only for centres of order $p$, because the plan's own example $C_4 \circ D_4$ needs that; the unit also states and proves the passage between the external and the internal form.
- Three theorems are added, each with a proof: [[grp.pgroups.central-product-of-extraspecial-groups]] (the plan had it as a true-or-false item), [[grp.pgroups.extraspecial-normal-form]] (needed for "at most two": the plan's idea line passes from "the same factors" to "isomorphic" without it) and [[grp.pgroups.extraspecial-power-form]] (the plan's second proof of the classification, made a statement).
- Proofs added: [[grp.pgroups.central-product.proof-multiplication-map-and-its-kernel]], [[grp.pgroups.extraspecial-symplectic-form.proof-duality-across-a-maximal-abelian-subgroup]], [[grp.pgroups.extraspecial-classes.proof-average-the-centraliser-orders]].
- The classification states in addition that the central product of extraspecial groups does not depend on the identification of the centres, the coincidence $M_{p^3} \circ M_{p^3} \cong H_p \circ M_{p^3}$ explicitly, and the criterion by the data of a symplectic family.
- [[grp.pgroups.extraspecial-symplectic-form]] has a part 3 (a symplectic basis exists) beyond the plan; [[grp.pgroups.extraspecial-central-product-decomposition]] is stated through symplectic families (elements $x_i, y_i$ with prescribed commutators), with the plan's statement as its consequence; [[grp.pgroups.extraspecial-classes]] has a part 2 (centralisers of subgroups containing $Z$) beyond the plan.
- The pair shows three gluings ($D_4$ with $D_4$, $D_4$ with $Q_8$, $Q_8$ with $Q_8$) where the plan has two.
- The plan's two proofs of the classification are kept with their slugs but are presented as two halves of one proof, which is what they are.
- Exercise themes: "check the definition for each group of order 16" became Exercise 1 on a selection, with the nine non-abelian groups in the false statement; "a central product of extraspecial groups is extraspecial" became a theorem; "maximal abelian subgroups have order $p^{n+1}$" is proved in the theorem and Exercise 10 counts them instead; the find-the-flaw exercise uses $C_2 \times D_4$ as the group with a larger centre; "the order is $p^{1+2n}$" is proved three times in the Proofs section and Exercise 16 treats the determinant argument instead; "prove that $D_4 \circ D_4 \cong Q_8 \circ Q_8$ by finding two commuting quaternion subgroups" is not an exercise: it is the witness of the first false statement and Step 2 of the classification, and Exercise 11 asks for the same move in $C_4 \circ D_4$; the class count is proved in the theorem (twice) and Exercise 17 only applies it. Exercises 14, 15, 16 and 17 are not in the plan. An example on order $243$ is added.
- The plan's technique ids `tech.linearise-over-f-p`, `tech.move-central-commutators` and `tech.count-involutions` are not in the registry; `tech.do-linear-algebra-over-fp`, `tech.compute-with-central-commutators` and `tech.count-elements-by-order` are used. One technique is proposed.
- Commutators are $x y x^{-1} y^{-1}$, as in lessons 09 and 10, not $x^{-1} y^{-1} x y$ as in the header of the plan.
- Planned `assumes`: all are listed (`grp.pgroups.central-quotient-of-order-p-squared` only as a pointer: no proof depends on it). Others are added; see the front matter.
