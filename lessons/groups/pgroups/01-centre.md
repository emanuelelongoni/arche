---
id: lesson.grp.pgroups.centre
title: The centre of a p-group is not trivial
cluster: grp.pgroups
state: draft
assumes:
  - id: grp.cosets.lagrange
    reason: Both proofs of the criterion for a finite p-group get "every element has p-power order" from |G| = p^n through Lagrange's theorem, and every proof here uses that subgroups and centralisers of a group of order p^n have p-power order.
  - id: grp.actions.cauchy
    reason: Proof A of the criterion gets an element of order q from a prime q dividing |G|. Exercises 6 and 15 also use it.
  - id: grp.actions.orbit-stabiliser
    reason: "The size of the conjugacy class of x is [G : C_G(x)], the index of the stabiliser of x under conjugation; every proof about class sizes starts from this."
  - id: grp.actions.class-equation
    reason: Proof A of the centre theorem, Proof B of the criterion and the proof of the class-number theorem write |G| as |Z(G)| plus the sizes of the non-central classes.
  - id: grp.actions.fixed-point-congruence
    reason: Proof B of the centre theorem applies it to conjugation; Exercises 7, 8, 9, 11 and 15(b) use it.
  - id: grp.cosets.centre
    reason: Every statement here is about Z(G); the proofs use that it is a subgroup, and Proof A of the index theorem and Exercises 6 and 14 that it is normal.
  - id: grp.cosets.centraliser
    reason: The bound on class sizes and Proof B of the index theorem use that C_G(x) is a subgroup containing Z(G) and x.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: Proof A of the index theorem and Exercise 14 use that G/Z(G) cyclic forces G abelian.
  - id: grp.homs.first-isomorphism
    reason: Proof B of the criterion counts the image of a homomorphism from a product of cyclic groups onto an abelian group.
  - id: grp.cosets.normal-subgroup
    reason: Proof A of the index theorem and Exercise 14 form G/Z(G), which needs Z(G) normal; Exercise 5 and Exercise 9(c) start from a normal subgroup.
  - id: grp.cosets.quotient-group
    reason: Proof A of the index theorem and Exercise 14 work in G/Z(G); Exercise 5 and the false statement about G/Z(G) work in quotient groups, and Exercise 8 in the quotient V/L of an abelian group.
  - id: grp.homs.simple-group
    reason: Exercise 6 uses the definition of a simple group.
  - id: grp.products.semidirect-product
    reason: Exercise 13 and the false statement on infinite p-groups build their groups as semidirect products.
  - id: grp.actions.stabilisers-conjugate
    reason: Exercise 16(b) uses that the stabilisers of points in one orbit are conjugate, hence equal in an abelian group.
techniques: [tech.class-equation, tech.act-by-conjugation-on-elements, tech.count-fixed-points-mod-p, tech.rule-out-cyclic-central-quotient, tech.take-a-minimal-counterexample, tech.test-against-infinite-groups, tech.search-the-small-groups-first, tech.assemble-from-normal-subgroup-and-quotient, tech.act-on-normal-subgroup-by-automorphisms, tech.stabilise-a-flag, tech.build-a-semidirect-product, tech.expand-one-plus-nilpotent-binomially, tech.compare-the-order-with-n-factorial, tech.build-a-set-to-act-on, tech.orbit-sizes-divide-the-order, tech.count-two-ways, tech.tabulate-and-guess]
connections:
  - from: grp.pgroups.centre-nontrivial
    rel: uses
    to: grp.actions.class-equation
    reason: Proof A reduces the class equation modulo p, using that every non-central class has size a positive power of p.
  - from: grp.pgroups.centre-nontrivial
    rel: specialises
    to: grp.actions.fixed-point-congruence
    reason: Proof B is the congruence for the action of G on itself by conjugation, whose fixed points are the elements of Z(G).
  - from: grp.pgroups.normal-meets-centre
    rel: generalises
    to: grp.pgroups.centre-nontrivial
    reason: Taking N = G in "a non-trivial normal subgroup N of a finite p-group G meets Z(G) non-trivially" gives Z(G) non-trivial; Exercise 9(c) proves the general statement by the same congruence.
  - from: grp.pgroups.class-sizes-powers-of-p
    rel: illuminates
    to: grp.pgroups.order-p-squared
    reason: For n = 2 the bound p <= |class| <= p^(n-2) leaves no room for a non-central class, so a group of order p^2 is abelian; the remark after the proof of the class-size theorem says so.
  - from: grp.pgroups.centre-index-at-least-p-squared
    rel: uses
    to: grp.cosets.quotient-by-centre-cyclic
    reason: Proof A rules out index p because a group of prime order is cyclic.
  - from: grp.pgroups.p-group-iff-prime-power-order
    rel: uses
    to: grp.actions.cauchy
    reason: Proof A of the harder direction is Cauchy's theorem applied to a prime q other than p dividing |G|.
  - from: grp.nilpotent.p-groups-nilpotent
    rel: uses
    to: grp.pgroups.centre-nontrivial
    reason: The upper central series of a finite p-group climbs to G because each quotient G/Z_i(G) is again a p-group and, when not trivial, has non-trivial centre.
  - from: grp.pgroups.centre-nontrivial
    rel: contrasts-with
    to: grp.pgroups.false-infinite-p-group-has-centre
    reason: The element-wise definition of a p-group makes sense for infinite groups, but the theorem needs finiteness; the restricted wreath product is an infinite p-group of exponent p^2 with trivial centre.
checks:
  scripts: [checks/centre.py]
  attack: {date: 2026-12-05, objections: 14, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 11 units round 1 changed or found an error or gap in, the Techniques entries, the front matter and the Check record"}
---

# The centre of a p-group is not trivial

Throughout, $p$ is a prime, $G$ is a group with identity $e$, and $Z(G) = \lbrace z \in G : zg = gz \text{ for all } g \in G \rbrace$ is its centre ([[grp.cosets.centre]]). For $x \in G$, $C_G(x)$ is the centraliser of $x$, the subgroup of elements commuting with $x$ ([[grp.cosets.centraliser]]), and the conjugacy class of $x$ is $\lbrace g x g^{-1} : g \in G \rbrace$. When $G$ acts on itself by conjugation, $g \cdot x = g x g^{-1}$, the orbit of $x$ is its class and the stabiliser of $x$ is $C_G(x)$, so for a finite group the class of $x$ has $[G : C_G(x)]$ elements ([[grp.actions.orbit-stabiliser]]). The *class equation* of a finite group is the list of the sizes of its classes, written as a sum equal to $|G|$ ([[grp.actions.class-equation]]).

## Two cases first

<!-- unit: kind=pair id=grp.pgroups.pair-dihedral-and-heisenberg check=attacked,script -->
**Two class equations.**

*Case 1: the symmetries of a square.* Let $D_4$ be the group of the eight symmetries of a square, with corners labelled $1, 2, 3, 4$ anticlockwise; $r = (1\,2\,3\,4)$ is the quarter turn and $s = (2\,4)$ is the reflection in the diagonal through corners $1$ and $3$. Then $r^4 = s^2 = e$ and $s r s^{-1} = r^{-1}$, and the elements are $r^i$ and $r^i s$ for $0 \le i \le 3$. Every element is a product of $r$ and $s$, so a set closed under conjugation by $r$ and by $s$ is closed under conjugation by every element. Conjugating by $r$ fixes each $r^i$, and sends $r^i s$ to $r \cdot r^i s \cdot r^{-1} = r^{i+1} \cdot s r^{-1} = r^{i+1} \cdot r s = r^{i+2} s$. Conjugating by $s$ sends $r^i$ to $r^{-i}$, and sends $r^i s$ to $s \cdot r^i s \cdot s^{-1} = s r^i = r^{-i} s$. From these four rules the classes are

$$\lbrace e \rbrace, \quad \lbrace r^2 \rbrace, \quad \lbrace r, r^3 \rbrace, \quad \lbrace s, r^2 s \rbrace, \quad \lbrace rs, r^3 s \rbrace ,$$

and the class equation is $8 = 1 + 1 + 2 + 2 + 2$. The centre is $\lbrace e, r^2 \rbrace$.

*Case 2: a group of order $27$.* Let $H$ be the group of $3 \times 3$ upper triangular matrices over the field $\mathbb{F}_3$ with $1$ on the diagonal ([[grp.zoo.heisenberg-p]]). Write $(a, b, c)$ for the matrix with rows $(1, a, c)$, $(0, 1, b)$, $(0, 0, 1)$. There are $27$ elements, one for each triple $(a, b, c) \in \mathbb{F}_3^3$ of entries above the diagonal. Multiplying matrices gives $(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a b')$, so the inverse of $(x, y, z)$ is $(-x, -y, -z + xy)$, and a short computation gives

$$(x, y, z)\,(a, b, c)\,(x, y, z)^{-1} = (a,\ b,\ c + xb - ay) .$$

If $(a, b) = (0, 0)$ the right side is $(0, 0, c)$ whatever $x, y, z$ are, so the three matrices $(0, 0, c)$ are central and each forms a class by itself. If $(a, b) \ne (0, 0)$, then $xb - ay$ takes every value in $\mathbb{F}_3$ as $(x, y)$ varies, so the class of $(a, b, c)$ is $\lbrace (a, b, t) : t \in \mathbb{F}_3 \rbrace$, of size $3$. The $24$ non-central elements fall into $8$ classes of size $3$, and the class equation is $27 = 1 + 1 + 1 + 3 + 3 + 3 + 3 + 3 + 3 + 3 + 3$.

**Prompt.** Look at the sizes of the classes in each case. Which numbers occur? How many classes of size $1$ are there, and could there have been exactly one?

<details>
<summary>What the two cases share</summary>

In both cases every class size is a power of the prime that gives the order of the group: $1$ and $2$ in a group of order $2^3$; $1$ and $3$ in a group of order $3^3$. That is forced: a class has $[G : C_G(x)]$ elements, which divides $|G|$ by Lagrange's theorem, and the divisors of $p^n$ are the powers of $p$.

The classes of size $1$ are exactly the central elements, and there are $2$ of them in Case 1 and $3$ in Case 2: a multiple of $p$ each time. There could not have been exactly one. Every class of size more than $1$ has size divisible by $p$, and so does the total, so the number of classes of size $1$ is the total minus a multiple of $p$, which is a multiple of $p$. It is at least $1$, because $\lbrace e \rbrace$ is a class, so it is at least $p$. This is the theorem of this lesson.

</details>

## Statements

<!-- unit: kind=definition id=grp.pgroups.p-group check=attacked -->
**Definition ($p$-element, $p$-group, $p$-subgroup).** Let $p$ be a prime.

1. A *$p$-element* of a group is an element of finite order $p^k$ with $k \ge 1$. The identity, of order $p^0 = 1$, is not a $p$-element.
2. *(Element-wise formulation.)* A group $G$ is a *$p$-group* if every element of $G$ other than $e$ is a $p$-element; equivalently, every element of $G$ has finite order, and that order is a power of $p$. This formulation is the definition for every group, finite or infinite.
3. *(Formulation by order, for finite groups.)* A finite group $G$ is a $p$-group if $|G| = p^n$ for some integer $n \ge 0$. For finite groups the two formulations agree, by [[grp.pgroups.p-group-iff-prime-power-order]]; for infinite groups only the element-wise one makes sense.
4. A *$p$-subgroup* of a group is a subgroup that is a $p$-group.

A *finite $p$-group* is a finite group that is a $p$-group. The trivial group is a $p$-group for every prime $p$. A non-trivial $p$-group is a $p$-group for one prime only, because an element of order $p^k$ with $k \ge 1$ does not also have order $q^j$ for a prime $q \ne p$.

<!-- unit: kind=theorem id=grp.pgroups.p-group-iff-prime-power-order check=attacked -->
**Theorem (the two formulations agree for finite groups).** Let $G$ be a finite group and $p$ a prime. Every element of $G$ has order a power of $p$ if and only if $|G|$ is a power of $p$.

The direction from the order to the elements uses only Lagrange's theorem. The other direction is the substantial one: from a prime $q \ne p$ dividing $|G|$ one must reach a contradiction, either by producing an element of order $q$ (Proof A) or by counting with the class equation (Proof B).

<!-- unit: kind=theorem id=grp.pgroups.centre-nontrivial check=attacked -->
**Theorem (the centre of a $p$-group is not trivial).** Let $G$ be a finite $p$-group with $G \ne \lbrace e \rbrace$. Then $p$ divides $|Z(G)|$. In particular $|Z(G)| \ge p$, so $Z(G)$ contains at least $p - 1$ elements other than $e$.

All three hypotheses are needed: $G$ finite, $G$ a $p$-group, $G$ non-trivial. The section "Examples and false neighbours" drops each in turn.

<!-- unit: kind=theorem id=grp.pgroups.class-sizes-powers-of-p check=attacked -->
**Theorem (class sizes in a group of order $p^n$).** Let $G$ be a group of order $p^n$ with $n \ge 0$.

1. Every conjugacy class of $G$ has size $p^k$ for some $k$ with $0 \le k \le n$, and the class of $x$ has size $1$ exactly when $x \in Z(G)$.
2. $|Z(G)| \equiv |G| \pmod p$.
3. If $x \notin Z(G)$, the class of $x$ has size $p^k$ with $1 \le k \le n - 2$.

So a non-central class can exist only when $n \ge 3$, and then no class has size $p^{n-1}$ or $p^n$.

<!-- unit: kind=theorem id=grp.pgroups.centre-index-at-least-p-squared check=attacked -->
**Theorem (the centre has index at least $p^2$).** Let $G$ be a finite $p$-group that is not abelian. Then $[G : Z(G)] \ge p^2$. Consequently, for $n \ge 1$, no group of order $p^n$ has a centre of order $p^{n-1}$.

The proof of the first statement shows more: in any group whatever, the index of the centre is never a prime.

<!-- unit: kind=theorem id=grp.pgroups.class-number-congruence check=attacked -->
**Theorem (the number of classes).** Let $G$ be a group of order $p^n$, and let $k(G)$ be the number of its conjugacy classes.

1. $k(G) \equiv 1 \pmod{p - 1}$. (For $p = 2$ this says nothing; for $p = 3$ it says that $k(G)$ is odd.)
2. If $G$ is not abelian, then $n \ge 3$ and
$$k(G) \le p^{n-1} + p^{n-2} - p^{n-3},$$
with equality if and only if $[G : Z(G)] = p^2$.

## Proofs

<!-- unit: kind=proof id=grp.pgroups.p-group-iff-prime-power-order.proof-lagrange-and-cauchy of=grp.pgroups.p-group-iff-prime-power-order check=attacked -->
**Proof A of the criterion: Lagrange one way, Cauchy the other.**

*Idea.* An element's order divides the group's order; and a prime dividing the group's order is the order of some element.

*If $|G| = p^n$.* Let $g \in G$. The order of $g$ is the order of the subgroup $\langle g \rangle$, which divides $|G| = p^n$ by Lagrange's theorem ([[grp.cosets.lagrange]]). The positive divisors of $p^n$ are $1, p, \dots, p^n$, by unique factorisation. So $|g|$ is a power of $p$.

*If every element has order a power of $p$.* Suppose $|G|$ is not a power of $p$. Then some prime $q \ne p$ divides $|G|$, because $|G| \ge 1$ and a positive integer whose only prime factor is $p$ is a power of $p$. By Cauchy's theorem ([[grp.actions.cauchy]]) $G$ has an element of order $q$. The number $q$ is not a power of $p$, since $q \ne 1$ and the only prime factor of $q$ is $q$. This contradicts the hypothesis. So $|G|$ is a power of $p$. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.actions.cauchy]].
*Packaging.* Direct for the first direction; contradiction for the second.

<!-- unit: kind=proof id=grp.pgroups.p-group-iff-prime-power-order.proof-minimal-counterexample of=grp.pgroups.p-group-iff-prime-power-order check=attacked -->
**Proof B of the harder direction: a smallest counterexample and the class equation.**

*Idea.* An abelian group whose elements have $p$-power order is the image of a product of cyclic $p$-groups, so its order divides a power of $p$. A non-abelian counterexample of least order would have every proper subgroup a $p$-group, so every non-central class would have size divisible by a forbidden prime $q$, and the class equation would push $q$ into $|Z(G)|$.

The first direction is proved as in Proof A. For the second, we first treat abelian groups.

*Step 1: abelian groups.* Let $A$ be a finite abelian group in which every element has order a power of $p$, and list its elements as $a_1, \dots, a_m$. Let $P = \langle a_1 \rangle \times \dots \times \langle a_m \rangle$ be the direct product of the cyclic subgroups they generate, of order $|a_1| \cdots |a_m|$, a product of powers of $p$. Define $\varphi : P \to A$ by $\varphi(x_1, \dots, x_m) = x_1 x_2 \cdots x_m$. It is a homomorphism: $\varphi((x_i)(y_i)) = x_1 y_1 x_2 y_2 \cdots x_m y_m = (x_1 \cdots x_m)(y_1 \cdots y_m)$, because $A$ is abelian and the factors may be reordered. It is surjective, because $a_i = \varphi(e, \dots, a_i, \dots, e)$. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]) $A$ is isomorphic to $P / \ker \varphi$, so $|A| \cdot |\ker \varphi| = |P|$ by Lagrange's theorem, and $|A|$ divides a power of $p$. So $|A|$ is a power of $p$.

*Step 2: all finite groups.* Suppose the statement fails, and let $G$ be a finite group of least order in which every element has order a power of $p$ but $|G|$ is not a power of $p$. Let $q \ne p$ be a prime dividing $|G|$. Every proper subgroup $K$ of $G$ inherits the hypothesis, since its elements are elements of $G$, and $|K| < |G|$; by the choice of $G$, $|K|$ is a power of $p$. By Step 1, $G$ is not abelian, so $Z(G) \ne G$.

Now look at the class equation ([[grp.actions.class-equation]]):

$$|G| = |Z(G)| + \sum_{i} [G : C_G(x_i)],$$

where $x_1, x_2, \dots$ are representatives of the classes with more than one element. For each $i$, $x_i \notin Z(G)$, so some element does not commute with $x_i$ and $C_G(x_i)$ is a proper subgroup; hence $|C_G(x_i)|$ is a power of $p$, and $q$ does not divide it. Since $|G| = |C_G(x_i)| \cdot [G : C_G(x_i)]$ and the prime $q$ divides $|G|$, it divides $[G : C_G(x_i)]$. So $q$ divides $|G|$ and every term of the sum, hence $q$ divides $|Z(G)|$. But $Z(G)$ is a proper subgroup, so $|Z(G)|$ is a power of $p$, which $q$ does not divide. This contradiction shows that no counterexample exists. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.homs.first-isomorphism]], [[grp.actions.class-equation]]; not [[grp.actions.cauchy]].
*Packaging.* Minimal counterexample (induction on $|G|$), with the abelian case done first and directly.

**Comparing the two proofs.** Proof A is short because Cauchy's theorem does the work: the whole difficulty of the harder direction is to find an element whose order is divisible by $q$, and Cauchy's theorem supplies one of order exactly $q$. Proof B never names such an element; it shows instead that the prime $q$ cannot be spread over the class equation. Proof B runs along the same lines as one of the standard proofs of Cauchy's theorem, so the two proofs are less independent than they look. What Proof B shows that Proof A hides is where finiteness and the class equation enter, and that the abelian case needs no counting at all. Both generalise word for word from one prime $p$ to a set of primes $\pi$: a finite group all of whose element orders have only prime factors in $\pi$ has order with only prime factors in $\pi$. Proof A needs Cauchy's theorem, applied to one prime outside $\pi$ that divides $|G|$; Proof B needs nothing new. Proof B as written proves only the consequence of Cauchy's theorem that Proof A uses: if a prime $q \ne p$ divides $|G|$, some element has order that is not a power of $p$. Its generalisation, with $\pi$ the set of all primes other than $q$, gives more: if $q$ divides $|G|$, some element $g$ has order with a prime factor outside $\pi$, that is, order divisible by $q$, say $|g| = qm$; then $g^m$ has order $q$. That is Cauchy's theorem itself, proved without it, since Steps 1 and 2 use only Lagrange's theorem, the first isomorphism theorem and the class equation.

<!-- unit: kind=proof id=grp.pgroups.centre-nontrivial.proof-class-equation of=grp.pgroups.centre-nontrivial check=attacked -->
**Proof A of the centre theorem: reduce the class equation modulo $p$.**

*Idea.* Every class of more than one element has size a positive power of $p$, so modulo $p$ only the central elements are counted.

Let $|G| = p^n$ with $n \ge 1$; this is possible because $G$ is a non-trivial finite $p$-group ([[grp.pgroups.p-group-iff-prime-power-order]]). The classes partition $G$. The class of $x$ has $[G : C_G(x)]$ elements by [[grp.actions.orbit-stabiliser]] applied to conjugation, and this number divides $p^n$ by Lagrange's theorem, so it is $p^k$ for some $k \ge 0$. It equals $1$ exactly when $g x g^{-1} = x$ for every $g$, that is, when $x \in Z(G)$. So the central elements are the classes of size $1$, and every other class has size $p^k$ with $k \ge 1$. Adding up the class sizes ([[grp.actions.class-equation]]):

$$p^n = |Z(G)| + \sum_i p^{k_i}, \qquad k_i \ge 1 \text{ for every } i .$$

Here $p$ divides $p^n$ (since $n \ge 1$) and every $p^{k_i}$, so it divides $|Z(G)| = p^n - \sum_i p^{k_i}$. Since $e \in Z(G)$, the number $|Z(G)|$ is positive, and a positive multiple of $p$ is at least $p$. So $Z(G)$ has at least $p$ elements, of which at least $p - 1$ are not $e$. $\blacksquare$

*Uses.* [[grp.pgroups.p-group-iff-prime-power-order]], [[grp.actions.orbit-stabiliser]], [[grp.cosets.lagrange]], [[grp.actions.class-equation]].
*Packaging.* Direct: a count reduced modulo $p$.

<!-- unit: kind=proof id=grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation of=grp.pgroups.centre-nontrivial check=attacked -->
**Proof B of the centre theorem: the fixed points of conjugation.**

*Idea.* The central elements are the fixed points of $G$ acting on itself by conjugation, and a finite $p$-group acting on a finite set has as many fixed points as points, modulo $p$.

Let $|G| = p^n$ with $n \ge 1$. The group $G$ acts on the finite set $G$ by $g \cdot x = g x g^{-1}$: $e x e^{-1} = x$, and $(gh) x (gh)^{-1} = g (h x h^{-1}) g^{-1}$. An element $x$ is a fixed point of this action when $g x g^{-1} = x$ for every $g \in G$, that is, when $x \in Z(G)$. By the fixed-point congruence ([[grp.actions.fixed-point-congruence]]), the number of fixed points of an action of a finite $p$-group on a finite set $X$ is congruent to $|X|$ modulo $p$. Here that reads $|Z(G)| \equiv |G| = p^n \equiv 0 \pmod p$. As in Proof A, $|Z(G)| \ge 1$ because $e$ is central, so $|Z(G)| \ge p$. $\blacksquare$

*Uses.* [[grp.pgroups.p-group-iff-prime-power-order]], [[grp.actions.fixed-point-congruence]].
*Packaging.* Direct: an application of a general congruence to one action.

**Comparing the two proofs.** These are one idea in two packagings, not two ideas. The fixed-point congruence is itself proved by splitting the set into orbits, each of size $1$ or a multiple of $p$; for the conjugation action the orbits are the classes, and that is exactly Proof A. Proof A keeps the count in view, and so gives more for free: it shows which classes have size $1$ and that the others have sizes that are positive powers of $p$, which the bound on class sizes and the count of classes below both use. Proof B shows that the theorem is one case of a statement about any action of a $p$-group, and that is the form that generalises: Exercise 9 lets a $p$-group act by automorphisms on another $p$-group, and gets a fixed element other than $e$ by the same congruence. A proof that does not count the elements of $G$ modulo $p$ in some form is not given in this lesson.

<!-- unit: kind=proof id=grp.pgroups.class-sizes-powers-of-p.proof-centraliser-index of=grp.pgroups.class-sizes-powers-of-p check=attacked -->
**Proof of the theorem on class sizes.**

*Idea.* A class has the size of the index of a centraliser. A non-central centraliser sits strictly between the centre and $G$, and the centre already has at least $p$ elements, so the centraliser has at least $p^2$ elements.

*Statement 1.* As in Proof A of the centre theorem: the class of $x$ has $[G : C_G(x)]$ elements, a divisor of $p^n$, so it is $p^k$ with $0 \le k \le n$, and it has one element exactly when $x$ commutes with everything.

*Statement 2.* For $n = 0$ both sides are $1$. For $n \ge 1$, the class equation reduced modulo $p$ gives $|Z(G)| \equiv 0 \equiv |G|$, as in Proof A of [[grp.pgroups.centre-nontrivial]].

*Statement 3.* Let $x \notin Z(G)$; then $n \ge 1$, since the trivial group has no element outside its centre. The class of $x$ has size $p^k$ with $k \ge 1$, by statement 1. For the upper bound, $C_G(x)$ is a subgroup that contains $Z(G)$, because central elements commute with $x$, and contains $x$, which is not in $Z(G)$. So $Z(G)$ is a proper subgroup of $C_G(x)$. Both have order a power of $p$, and $|Z(G)|$ divides $|C_G(x)|$ by Lagrange's theorem, so $|C_G(x)| \ge p \cdot |Z(G)|$. By [[grp.pgroups.centre-nontrivial]], $|Z(G)| \ge p$. So $|C_G(x)| \ge p^2$ and the class of $x$ has size $p^n / |C_G(x)| \le p^{n-2}$. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]], [[grp.cosets.lagrange]], [[grp.cosets.centraliser]], [[grp.pgroups.centre-nontrivial]].
*Packaging.* Direct.

**A remark on $n = 2$.** For $n \le 2$ statement 3 asks for $1 \le k \le n - 2 \le 0$, which no $k$ satisfies. So a group of order $p^2$ has no non-central class: it is abelian. That is the theorem of [[grp.pgroups.order-p-squared]], reached here as a by-product.

<!-- unit: kind=proof id=grp.pgroups.centre-index-at-least-p-squared.proof-cyclic-quotient-by-centre of=grp.pgroups.centre-index-at-least-p-squared check=attacked -->
**Proof A of the index theorem: a quotient of prime order is cyclic.**

*Idea.* If $G/Z(G)$ had prime order it would be cyclic, and a group whose quotient by its centre is cyclic is abelian.

Let $G$ be any group, and suppose $[G : Z(G)] = q$ for a prime $q$. The centre is normal, so $G/Z(G)$ is a group of order $q$. A group of prime order is cyclic: any element other than the identity generates a subgroup whose order divides $q$ by Lagrange's theorem and is not $1$, so it is $q$. By [[grp.cosets.quotient-by-centre-cyclic]], $G$ is abelian. Then $Z(G) = G$ and $[G : Z(G)] = 1$, not $q$. So the index of the centre of a group is never a prime.

Now let $G$ be a finite $p$-group that is not abelian. Then $[G : Z(G)]$ divides $|G|$, so it is a power of $p$; it is not $1$, since $Z(G) \ne G$; and it is not $p$, by the paragraph above. So it is at least $p^2$.

For the consequence, let $|G| = p^n$ with $n \ge 1$. If $G$ is abelian then $|Z(G)| = p^n \ne p^{n-1}$. If not, $|Z(G)| = p^n / [G : Z(G)] \le p^{n-2}$. Either way $|Z(G)| \ne p^{n-1}$. $\blacksquare$

*Uses.* [[grp.cosets.quotient-by-centre-cyclic]], [[grp.cosets.lagrange]], [[grp.cosets.normal-subgroup]].
*Packaging.* Contradiction, then a case split.

<!-- unit: kind=proof id=grp.pgroups.centre-index-at-least-p-squared.proof-centraliser-of-outside-element of=grp.pgroups.centre-index-at-least-p-squared check=attacked -->
**Proof B of the index theorem: a centraliser strictly between.**

*Idea.* Any element outside the centre has a centraliser strictly between $Z(G)$ and $G$, so the index of the centre is a product of two indices, each greater than $1$.

Let $G$ be a finite $p$-group that is not abelian, and choose $x \notin Z(G)$. The centraliser $C_G(x)$ contains $Z(G)$ and contains $x$, so $Z(G) \subsetneq C_G(x)$. Since $x$ is not central, some $y \in G$ does not commute with $x$, and $y \notin C_G(x)$; so $C_G(x) \subsetneq G$. All three groups have order a power of $p$, and by Lagrange's theorem

$$[G : Z(G)] = [G : C_G(x)] \cdot [C_G(x) : Z(G)],$$

a product of two powers of $p$, each greater than $1$. So $[G : Z(G)] \ge p \cdot p = p^2$. The consequence follows as in Proof A. $\blacksquare$

*Uses.* [[grp.cosets.centraliser]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof A works in the quotient $G/Z(G)$ and uses the lemma that a cyclic central quotient forces commutativity; it proves that the index of the centre is never prime, in every group, finite or not. Proof B stays inside $G$, uses nothing but centralisers and Lagrange's theorem, and gives a finer fact: every element outside the centre has a centraliser strictly between $Z(G)$ and $G$. For finite groups Proof B also shows the index is never prime (it is a product of two integers greater than $1$), so for finite groups they prove the same thing by different ideas. Proof B is the one that feeds the bound on class sizes and the count of classes. Proof A says more about the quotient: in any group, $G/Z(G)$ is never a non-trivial cyclic group, which rules out far more than prime order.

<!-- unit: kind=proof id=grp.pgroups.class-number-congruence.proof-reduce-class-sizes-mod-p-minus-1 of=grp.pgroups.class-number-congruence check=attacked -->
**Proof of the theorem on the number of classes.**

*Idea.* Every power of $p$ is $1$ modulo $p - 1$, so the class equation read modulo $p - 1$ counts the classes. For the bound, count at most $|Z(G)|$ classes of size $1$ and give every other class at least $p$ elements.

*Statement 1.* Since $p \equiv 1 \pmod{p - 1}$, every power $p^k$ is $\equiv 1 \pmod{p - 1}$. By [[grp.pgroups.class-sizes-powers-of-p]] every class has size a power of $p$, so adding up the $k(G)$ class sizes gives $p^n \equiv k(G) \pmod{p-1}$. And $p^n \equiv 1$. So $k(G) \equiv 1 \pmod{p - 1}$.

*Statement 2.* Let $G$ be non-abelian and write $z = |Z(G)|$. There is a non-central class, whose size $p^k$ satisfies $1 \le k \le n - 2$ by [[grp.pgroups.class-sizes-powers-of-p]]; so $n \ge 3$. There are exactly $z$ classes of size $1$, and the remaining $p^n - z$ elements lie in classes of size at least $p$, so there are at most $(p^n - z)/p$ of those. Hence

$$k(G) \le z + \frac{p^n - z}{p} = p^{n-1} + z\left(1 - \frac{1}{p}\right).$$

The right side increases with $z$, and $z \le p^{n-2}$ by [[grp.pgroups.centre-index-at-least-p-squared]]. Putting $z = p^{n-2}$ gives $p^{n-1} + p^{n-2} - p^{n-3}$.

*Equality.* If $k(G)$ equals the bound, both inequalities used are equalities, so $z = p^{n-2}$, that is $[G : Z(G)] = p^2$. Conversely, suppose $[G : Z(G)] = p^2$. For $x \notin Z(G)$, Proof B of the index theorem gives $Z(G) \subsetneq C_G(x) \subsetneq G$ with orders powers of $p$, so $|C_G(x)| = p^{n-1}$ and the class of $x$ has exactly $p$ elements. Then $k(G) = p^{n-2} + (p^n - p^{n-2})/p$, which is the bound. $\blacksquare$

*Uses.* [[grp.actions.class-equation]], [[grp.pgroups.class-sizes-powers-of-p]], [[grp.pgroups.centre-index-at-least-p-squared]].
*Packaging.* Direct: the class equation read modulo $p - 1$, then a bound.

## Examples and false neighbours

<!-- unit: kind=example id=grp.pgroups.eg-heisenberg-class-equation check=attacked,script -->
**Example (the Heisenberg group of order $p^3$).** Case 2 of the pair works for every prime $p$. Let $H_p$ be the group of $3 \times 3$ upper triangular matrices over $\mathbb{F}_p$ with $1$ on the diagonal, written $(a, b, c)$ as there, with $(a, b, c)(a', b', c') = (a + a', b + b', c + c' + ab')$. It has $p^3$ elements and the inverse of $(x, y, z)$ is $(-x, -y, -z + xy)$. Multiplying out,

$$(x, y, z)(a, b, c)(x, y, z)^{-1} = (a,\ b,\ c + xb - ay).$$

If $(a, b) \ne (0, 0)$, then as $(x, y)$ runs over $\mathbb{F}_p^2$ the value $xb - ay$ runs over all of $\mathbb{F}_p$ (one of $a, b$ is invertible), so the class of $(a, b, c)$ is $\lbrace (a, b, t) : t \in \mathbb{F}_p \rbrace$, of size $p$. If $(a, b) = (0, 0)$ the element is central. So $Z(H_p) = \lbrace (0, 0, c) \rbrace$ has order $p$, the class equation is

$$p^3 = \underbrace{1 + \dots + 1}_{p} + \underbrace{p + \dots + p}_{p^2 - 1},$$

and $k(H_p) = p + p^2 - 1$. Here $[H_p : Z(H_p)] = p^2$, and the bound of [[grp.pgroups.class-number-congruence]] with $n = 3$, namely $p^2 + p - 1$, is attained.

<!-- unit: kind=example id=grp.pgroups.eg-c2-times-d4 check=attacked,script -->
**Example (a group of order $16$ with a centre of order $4$).** Let $G = C_2 \times D_4$, with $C_2 = \lbrace 1, t \rbrace$ and $D_4$ as in the pair. Conjugation acts on each factor separately: $(a, x)(b, y)(a, x)^{-1} = (b, xyx^{-1})$, because $C_2$ is abelian. So the class of $(b, y)$ is $\lbrace b \rbrace$ times the class of $y$ in $D_4$. The centre is $C_2 \times \lbrace e, r^2 \rbrace$, of order $4$, and every element of it has order at most $2$, so it is not cyclic. The class equation is

$$16 = 1 + 1 + 1 + 1 + 2 + 2 + 2 + 2 + 2 + 2 ,$$

with $k(G) = 10$. Here $[G : Z(G)] = 4 = p^2$ and the bound $p^{n-1} + p^{n-2} - p^{n-3} = 8 + 4 - 2 = 10$ is attained.

<!-- unit: kind=example id=grp.pgroups.eg-unitriangular-centre check=attacked,script -->
**Example (the centre of the unitriangular group).** Let $n \ge 2$ and let $U$ be the group of $n \times n$ upper triangular matrices over $\mathbb{F}_p$ with $1$ on the diagonal. It has order $p^{n(n-1)/2}$, one free entry above the diagonal in each of $n(n-1)/2$ places. Let $E_{ij}$ be the matrix with $1$ in place $(i, j)$ and $0$ elsewhere. Then

$$Z(U) = \lbrace I + a E_{1n} : a \in \mathbb{F}_p \rbrace ,$$

of order $p$, whatever $n$ is.

*Why.* Write a central element as $I + M$ with $M$ strictly upper triangular. It commutes with $I + E_{i,i+1}$ for each $i$ from $1$ to $n - 1$, so $M E_{i,i+1} = E_{i,i+1} M$. The matrix $M E_{i,i+1}$ has column $i + 1$ equal to column $i$ of $M$ and every other column $0$; the matrix $E_{i,i+1} M$ has row $i$ equal to row $i + 1$ of $M$ and every other row $0$. Compare the entries in column $i + 1$ outside row $i$: on the left they are the entries $M_{a i}$ with $a \ne i$, on the right $0$. So column $i$ of $M$ is $0$ (its entry in row $i$ is on the diagonal, hence already $0$). This holds for $i = 1, \dots, n - 1$, so only the last column of $M$ can be non-zero. Comparing the entries in row $i$ outside column $i + 1$ in the same way shows that row $i + 1$ of $M$ is $0$, for $i = 1, \dots, n - 1$; so only the first row of $M$ can be non-zero. Hence $M = a E_{1n}$. Conversely, for every $u \in U$, the product $E_{1n} u$ has first row equal to the last row of $u$, which is $(0, \dots, 0, 1)$, so $E_{1n} u = E_{1n}$; and $u E_{1n}$ has last column equal to the first column of $u$, which is $(1, 0, \dots, 0)$, so $u E_{1n} = E_{1n}$. So $I + a E_{1n}$ commutes with every $u$.

For $n = 3$ this is the centre of $H_p$ found above. The group $U$ has order $p^{n(n-1)/2}$ and centre of order $p$ whatever $n$ is, so the theorem's lower bound $|Z| \ge p$ is attained in groups of every order $p^{n(n-1)/2}$.

<!-- unit: kind=example id=grp.pgroups.eg-two-primes-centreless check=attacked,script -->
**Non-example (two primes, trivial centre).** $S_3$ has class equation $6 = 1 + 2 + 3$ and $A_4$ has class equation $12 = 1 + 3 + 4 + 4$. In each, the identity is the only central element. Their orders involve two primes, and the class sizes are not all divisible by one prime, so nothing forces a second class of size $1$.

<!-- unit: kind=example id=grp.pgroups.eg-infinite-p-groups check=attacked -->
**Example (infinite $p$-groups).** The element-wise definition allows infinite $p$-groups. Let $C_{p^\infty}$ be the group of complex numbers $\omega$ with $\omega^{p^k} = 1$ for some $k \ge 0$, under multiplication ([[grp.zoo.q-and-q-mod-z]]). Every element has order a power of $p$, the group is infinite, and it is abelian, so its centre is everything. Another is the group of all sequences $(a_1, a_2, \dots)$ of elements of $\mathbb{F}_p$ with only finitely many $a_i \ne 0$, under addition: every element other than $0$ has order $p$. Neither has an order that is a power of $p$, so for infinite groups the formulation by order is not available. The false statement below shows that an infinite $p$-group may have trivial centre.

<!-- unit: kind=false-statement id=grp.pgroups.false-infinite-p-group-has-centre check=attacked -->
**False: "a $p$-group, finite or infinite, has non-trivial centre when it is not trivial"** (the hypothesis that $G$ is finite, dropped).

*Why it is tempting.* The element-wise definition says nothing about finiteness, and the theorem's statement mentions only $Z(G)$ and $p$.

*Witness.* Let $A$ be the infinite group of finitely supported sequences over $\mathbb{F}_p$ from the example above, written additively. Let $B$ be the group, under pointwise addition, of functions $f : A \to \mathbb{F}_p$ that are non-zero at only finitely many points. The group $A$ acts on $B$ by translation, $(a \cdot f)(x) = f(x - a)$; each $a$ acts as an automorphism of $B$, and $(a + b) \cdot f = a \cdot (b \cdot f)$. Let $W$ be the semidirect product of $B$ by $A$ ([[grp.products.semidirect-product]]): pairs $(f, a)$, with

$$(f, a)(g, b) = (f + a \cdot g,\ a + b) .$$

(This $W$ is the restricted wreath product of $C_p$ by $A$, [[grp.products.wreath-product]].)

*Every element has order dividing $p^2$.* By induction on $k$, $(f, a)^k = \left(\sum_{i=0}^{k-1} (ia) \cdot f,\ ka\right)$: the case $k = 1$ is the element itself, and multiplying by $(f, a)$ on the right adds $(ka) \cdot f$ to the first entry and $a$ to the second. Since $pa = 0$ in $A$, $(f, a)^p = (h, 0)$ for some $h \in B$, and $(h, 0)^p = (ph, 0) = (0, 0)$ since $p h = 0$ in $B$. So every element has order $1$, $p$ or $p^2$, and $W$ is an infinite $p$-group.

*The centre is trivial.* Let $(f, a)$ be central. For every $b \in A$,

$$(f, a)(0, b) = (f,\ a + b), \qquad (0, b)(f, a) = (b \cdot f,\ a + b),$$

so $b \cdot f = f$ for every $b$. If $f(x) \ne 0$ for some $x$, then $f(x - b) = (b \cdot f)(x) = f(x) \ne 0$ for every $b \in A$, so $f$ is non-zero at every point of $A$, which is infinite; that contradicts the finiteness of the support. So $f = 0$. Next let $\delta \in B$ be the function equal to $1$ at $0$ and $0$ elsewhere. Then $(0, a)(\delta, 0) = (a \cdot \delta, a)$ and $(\delta, 0)(0, a) = (\delta, a)$. The function $a \cdot \delta$ equals $1$ at $a$ and $0$ elsewhere, so it equals $\delta$ only if $a = 0$. So the only central element is $(0, 0)$.

*Where the argument fails.* Proof A writes $|G| = |Z(G)| + \sum p^{k_i}$ and reduces modulo $p$. In $W$ there is no such equation: $W$ is infinite, and so are some of its classes; conjugating $(\delta, 0)$ by $(0, b)$ gives $(b \cdot \delta, 0)$, a different element for each of the infinitely many $b$. The step that fails is "every class has size a power of $p$", which needs the index of a centraliser to divide a power of $p$; Proof B fails at the same place, because the fixed-point congruence is a statement about finite sets. Bounded exponent does not rescue the theorem either: every element of $W$ has order at most $p^2$. With $A$ finite the same construction has a non-trivial centre, the constant functions; the script checks this for two finite $A$, as an illustration only.

<!-- unit: kind=false-statement id=grp.pgroups.false-prime-power-class-sizes check=attacked,script -->
**False: "a finite group all of whose class sizes are prime powers has non-trivial centre"** (the hypothesis that one prime does for all, dropped).

*Why it is tempting.* The proof seems to need only that each non-central class size is a power of a prime greater than $1$.

*Witness.* $S_3$: its classes have sizes $1$, $3$ (the transpositions) and $2$ (the $3$-cycles), all prime powers, and its centre is trivial.

*Where the argument fails.* Reducing $6 = |Z(G)| + 3 + 2$ modulo $2$ leaves the $3$, and modulo $3$ leaves the $2$: there is no prime dividing every non-central class size, so no modulus removes them all. What is true: if a prime $p$ divides $|G|$ and divides every non-central class size, then $p$ divides $|Z(G)|$, with the same proof.

<!-- unit: kind=false-statement id=grp.pgroups.false-centre-of-order-p check=attacked,script -->
**False: "the centre of a non-abelian $p$-group has order exactly $p$."**

*Why it is tempting.* It holds in every first example: $D_4$, $Q_8$, $H_p$ and every non-abelian group of order $p^3$ (Exercise 14).

*Witness.* $C_2 \times D_4$, of order $16$, has a centre of order $4$ (example above). For odd $p$, $C_p \times H_p$, of order $p^4$, has centre $C_p \times Z(H_p)$, of order $p^2$.

*Where the argument fails.* The theorems give $p \le |Z(G)| \le p^{n-2}$ for a non-abelian group of order $p^n$. For $n = 3$ the two bounds coincide and force $|Z(G)| = p$; that is the whole source of the pattern. For $n \ge 4$ there is room, and the witnesses use it. So no witness has order $p^3$, and order $16$ is the least for $p = 2$.

<!-- unit: kind=false-statement id=grp.pgroups.false-central-quotient-centreless check=attacked,script -->
**False: "$G / Z(G)$ has trivial centre."**

*Why it is tempting.* Dividing out by the centre seems to remove every element that commutes with everything.

*Witness.* $D_4$, with $Z(D_4) = \lbrace e, r^2 \rbrace$. The quotient has order $4$; every element of $D_4$ squares into $\lbrace e, r^2 \rbrace$, so every element of the quotient has order at most $2$, and the quotient is $V_4$, which is abelian and is its own centre.

*Where the argument fails.* A coset $xZ(G)$ is central in $G/Z(G)$ when $x g x^{-1} g^{-1} \in Z(G)$ for every $g$, not when $x g x^{-1} g^{-1} = e$. In $D_4$, $r s r^{-1} s^{-1} = r^2$, which is central but not $e$. For finite $p$-groups the statement fails every time it can: if $G$ is non-abelian then $G/Z(G)$ is a non-trivial $p$-group, so by [[grp.pgroups.centre-nontrivial]] it has a non-trivial centre. Taking the preimage of that centre, and repeating, is the upper central series of [[grp.nilpotent.central-series]].

**Dropping the hypotheses of the centre theorem.** Without finiteness: the wreath product above. Without "$p$-group": $S_3$ and $A_4$. Without "non-trivial": the trivial group, whose centre has order $1$, not divisible by $p$.

## Exercises

<!-- unit: kind=exercise id=x.grp.pgroups.centre.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Find the class equation and the centre of each group.

(a) The quaternion group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$, with $i^2 = j^2 = k^2 = ijk = -1$.
(b) The dihedral group $D_8$ of order $16$, the symmetries of a regular octagon, with $r$ the rotation by an eighth of a turn and $s$ a reflection, so that $r^8 = s^2 = e$ and $s r s^{-1} = r^{-1}$.

<details>
<summary>Solution</summary>

**Answer.** (a) $8 = 1 + 1 + 2 + 2 + 2$, with $Z(Q_8) = \lbrace 1, -1 \rbrace$. (b) $16 = 1 + 1 + 2 + 2 + 2 + 4 + 4$, with $Z(D_8) = \lbrace e, r^4 \rbrace$.

(a) The elements $1$ and $-1$ are real quaternions, and real quaternions commute with every quaternion, so both are central. In the quaternions $ij = k = -ji$, $jk = i = -kj$ and $ki = j = -ik$, and $j^{-1} = -j$ because $j^2 = -1$. So $j i j^{-1} = -(ji)j = kj = -i$, and the class of $i$ contains $i$ and $-i$. The centraliser of $i$ contains the four elements $\pm 1, \pm i$ and does not contain $j$, since $ij = k \ne -k = ji$; its order divides $8$ by Lagrange's theorem, is at least $4$ and is less than $8$, so it is $4$. The class of $i$ therefore has $8/4 = 2$ elements, $i$ and $-i$. The same argument with the letters permuted cyclically gives the classes of $j$ and $k$. So the classes are $\lbrace 1 \rbrace$, $\lbrace -1 \rbrace$, $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$, $\lbrace \pm k \rbrace$.

(b) Every element is a product of $r$ and $s$, so a set closed under conjugation by $r$ and by $s$ is closed under conjugation by every element. Conjugating by $r$ fixes each rotation $r^i$, and sends $r^i s$ to $r \cdot r^i s \cdot r^{-1} = r^{i+1} \cdot s r^{-1} = r^{i+1} \cdot r s = r^{i+2} s$, since $s r^{-1} = r s$. Conjugating by $s$ sends $r^i$ to $r^{-i}$, and sends $r^i s$ to $s \cdot r^i s \cdot s^{-1} = s r^i = r^{-i} s$. The sets below are closed under these four rules, and within each set the rules carry any element to any other, so they are exactly the classes. The classes of rotations are $\lbrace e \rbrace$, $\lbrace r^4 \rbrace$ (as $r^{-4} = r^4$), $\lbrace r, r^7 \rbrace$, $\lbrace r^2, r^6 \rbrace$, $\lbrace r^3, r^5 \rbrace$; the class of $s$ is $\lbrace s, r^2 s, r^4 s, r^6 s \rbrace$ and that of $rs$ is $\lbrace rs, r^3 s, r^5 s, r^7 s \rbrace$. No conjugate of a rotation is a reflection, since the rotations form a subgroup of index $2$, which is normal. The two singletons are the centre. The classes of size $4 = 2^{4-2}$ show that the bound of [[grp.pgroups.class-sizes-powers-of-p]] is attained.

**Techniques.** None from the registry. The conjugates are computed from the defining relations; in (a) the class size is also checked against the index of a centraliser.

**Where else.** The data sheets [[grp.zoo.q8]] and [[grp.zoo.dn]]. The rotations of $D_8$ form a cyclic subgroup of index $2$; the $p$-groups with a cyclic subgroup of index $p$ are taken up in [[grp.pgroups.cyclic-maximal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** Which of these lists can be the list of class sizes of some group, written as a class equation? Give a group for each that can, and a reason for each that cannot.

(a) $9 = 1 + 2 + 3 + 3$
(b) $16 = 1 + 1 + 2 + 4 + 8$
(c) $27 = 1 + 1 + 1 + 3 + 3 + 9 + 9$
(d) $8 = 1 + 1 + 2 + 2 + 2$
(e) $25 = 1 + 1 + 1 + 1 + 1 + 5 + 5 + 5 + 5$
(f) $16 = 1 + 1 + 1 + 1 + 2 + 2 + 2 + 2 + 2 + 2$

<details>
<summary>Solution</summary>

**Answer.** Only (d) and (f): (d) is the class equation of $D_4$ and of $Q_8$, and (f) is that of $C_2 \times D_4$.

In each list the number of $1$s is the order of the centre and the other numbers are the non-central class sizes, by [[grp.pgroups.class-sizes-powers-of-p]].

(a) A class size divides the group order, being the index of a centraliser; $2$ does not divide $9$.
(b) Here $n = 4$, $p = 2$, and a non-central class has size at most $p^{n-2} = 4$; the $8$ is too large. (Directly: a class of size $8$ would have a centraliser of order $2$, but the centraliser contains the centre, of order $2$, and the element itself, which is not central.)
(c) Here $n = 3$, $p = 3$, and a non-central class has size at most $3$; the $9$s are too large.
(e) Here $n = 2$, and a group of order $p^2$ has no non-central class at all (the remark after the proof of the class-size theorem); a group of order $25$ is abelian, with $25$ classes.
(d) and (f) were computed in the pair and in the example on $C_2 \times D_4$.

**Techniques.** [[tech.class-equation]].

**Where else.** The same bounds decide which orders the centre can have, in [[x.grp.pgroups.centre.13]] and [[grp.pgroups.order-p-cubed]]. For groups that are not $p$-groups the general tests are weaker: each class size and the number of $1$s, which is $|Z(G)|$, divide $|G|$; each class size divides $|G|/|Z(G)|$, because $Z(G) \le C_G(x)$; and $|G|/|Z(G)|$ is not a prime ([[grp.pgroups.centre-index-at-least-p-squared]]). A list can pass all of these and still not occur: $12 = 1 + 1 + 2 + 2 + 2 + 2 + 2$ passes them, but none of the five groups of order $12$ ([[grp.classification.order-12]]) has that class equation.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** True or false? Give a proof or a witness.

(a) The centre of a finite $p$-group is cyclic.
(b) A finite group all of whose conjugacy classes have size a power of $2$ is a $2$-group.
(c) A group of order $p^n$ with $n \ge 1$ has at least $p$ conjugacy classes of size $1$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True.

(a) $V_4 = C_2 \times C_2$ is an abelian $2$-group, so it is its own centre, and it is not cyclic: each of its elements has order at most $2$. For a non-abelian witness, $C_2 \times D_4$ has a centre of order $4$ in which every element has order at most $2$ (example above).

(b) $C_3$: every class has size $1 = 2^0$, but $|C_3| = 3$. A non-abelian witness is $C_3 \times D_4$, of order $24$, whose classes have sizes $1$ and $2$, since conjugation acts only on the second factor.

(c) The classes of size $1$ are the elements of $Z(G)$, and $|Z(G)| \ge p$ by [[grp.pgroups.centre-nontrivial]].

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The centre of a $p$-group can be any finite abelian $p$-group: an abelian group is its own centre. When the centre is cyclic, a $p$-group has only one minimal normal subgroup ([[grp.pgroups.minimal-normal-order-p]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.04 form=prove marking=judged level=2 check=attacked -->
**Exercise 4.** Let $f : G \to H$ be a homomorphism of groups, not necessarily finite.

(a) Suppose $G$ is a $p$-group. Must $H$ be a $p$-group? Must $f(G)$ be one?
(b) Suppose $H$ is a $p$-group. Show that $G$ is a $p$-group if and only if $\ker f$ is a $p$-group.

<details>
<summary>Solution</summary>

Use the element-wise definition [[grp.pgroups.p-group]] throughout, so that nothing depends on finiteness.

(a) $f(G)$ must be a $p$-group; $H$ need not be. Let $y \in f(G)$, say $y = f(g)$, and let $|g| = p^k$. Then $y^{p^k} = f(g^{p^k}) = f(e) = e$, so $|y|$ is finite and divides $p^k$, hence is a power of $p$. For $H$: the inclusion of $C_2 = \lbrace e, (1\,2) \rbrace$ in $S_3$ is a homomorphism from a $2$-group to a group that is not a $2$-group (it contains $(1\,2\,3)$, of order $3$). So $H$ is a $p$-group when $f$ is surjective, and in general only its subgroup $f(G)$ is.

(b) If $G$ is a $p$-group, then so is its subgroup $\ker f$, since the order of an element does not depend on the group it is viewed in. Conversely, suppose $\ker f$ is a $p$-group, and let $g \in G$. The element $f(g)$ of $H$ has order $p^k$ for some $k \ge 0$, so $f(g^{p^k}) = f(g)^{p^k} = e$, and $g^{p^k} \in \ker f$. So $g^{p^k}$ has order $p^j$ for some $j \ge 0$, and $g^{p^{k+j}} = (g^{p^k})^{p^j} = e$. So $|g|$ is finite and divides $p^{k+j}$, hence is a power of $p$. $\blacksquare$

**Techniques.** None from the registry. Each part follows an element through the homomorphism and uses that $g^m = e$ forces $|g|$ to divide $m$.

**Where else.** Part (b) with $f$ the quotient map is [[x.grp.pgroups.centre.05]]. Part (a) is used in [[x.grp.pgroups.centre.08]], where a $p$-group acting on a vector space acts also on a quotient space. The same two facts, for solvable groups in place of $p$-groups, are [[grp.solvable.closure-properties]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** Let $N$ be a normal subgroup of a group $G$.

(a) Show that $G$ is a $p$-group if and only if $N$ and $G/N$ are both $p$-groups. Do not assume that $G$ is finite.
(b) For finite $G$, give a second proof using orders.
(c) Is it enough that $N$ and $G/N$ both have prime power order?

<details>
<summary>Solution</summary>

(a) *If $G$ is a $p$-group.* $N$ is a subgroup, so its elements have $p$-power order. For $gN \in G/N$, if $|g| = p^k$ then $(gN)^{p^k} = g^{p^k} N = N$, so the order of $gN$ divides $p^k$. *Conversely.* Let $g \in G$. The coset $gN$ has order $p^k$ for some $k$, so $g^{p^k} N = N$ and $g^{p^k} \in N$. Since $N$ is a $p$-group, $g^{p^k}$ has order $p^j$ for some $j$, and then $g^{p^{k+j}} = e$, so $|g|$ divides $p^{k+j}$. Nothing here used finiteness.

(b) If $G$ is finite, $|G| = |N| \cdot |G/N|$ by Lagrange's theorem. By [[grp.pgroups.p-group-iff-prime-power-order]], each of the three groups is a $p$-group exactly when its order is a power of $p$; and $|G|$ is a power of $p$ if and only if both factors are, by unique factorisation.

(c) No: the prime must be the same. In $C_6$ the subgroup $N$ of order $3$ is normal, $|N| = 3$ and $|C_6 / N| = 2$, but $C_6$ has an element of order $6$.

**Techniques.** [[tech.assemble-from-normal-subgroup-and-quotient]].

**Where else.** The same passage from $N$ and $G/N$ to $G$ is how solvability is shown to be closed under extensions ([[grp.solvable.closure-properties]]), and it is the step of every induction through a central subgroup in this cluster ([[grp.pgroups.subgroups-of-every-order]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.06 form=prove marking=judged level=2 check=attacked -->
**Exercise 6.** (a) Show that a group of order $p^n$ with $n \ge 2$ is not simple.
(b) Find all finite simple groups whose order is a power of a prime.
(c) Show that the order of a finite non-abelian simple group is divisible by at least two distinct primes.

<details>
<summary>Solution</summary>

A group is simple when it is not trivial and its only normal subgroups are $\lbrace e \rbrace$ and itself ([[grp.homs.simple-group]]).

(a) Let $|G| = p^n$ with $n \ge 2$. The centre $Z(G)$ is a normal subgroup (it is fixed by every conjugation, since $g z g^{-1} = z$ for $z$ central), and it is not trivial by [[grp.pgroups.centre-nontrivial]]. If $Z(G) \ne G$, it is a normal subgroup other than $\lbrace e \rbrace$ and $G$, so $G$ is not simple. If $Z(G) = G$, then $G$ is abelian, so every subgroup is normal. By Cauchy's theorem $G$ has an element of order $p$, and the subgroup it generates has order $p$, which is neither $1$ nor $p^n$ because $n \ge 2$. Again $G$ is not simple.

(b) The cyclic groups $C_p$, $p$ prime. A group of order $p$ is cyclic and its only subgroups have orders $1$ and $p$ by Lagrange's theorem, so it is simple. A group of order $1$ is not simple by definition, and one of order $p^n$ with $n \ge 2$ is not simple by (a).

(c) Let $G$ be a finite non-abelian simple group. It is not trivial, so $|G| > 1$ has a prime factor. If $|G|$ were a power of one prime, then by (b) $G$ would be cyclic of prime order, hence abelian. So at least two primes divide $|G|$. $\blacksquare$

**Techniques.** None from the registry. The solution applies [[grp.pgroups.centre-nontrivial]] to produce a normal subgroup.

**Where else.** Much more is true: by [[grp.solvable.burnside-paqb]] a group whose order has only two prime factors is solvable, so a non-abelian finite simple group has order divisible by at least three primes, and [[grp.sylow.no-simple-below-60]] shows that $60$ is the least such order. Using a normal subgroup that the hypotheses hand over, here the centre, is the move of [[grp.sylow.normal-iff-unique]] as well.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.07 form=prove marking=judged level=1 check=attacked -->
**Exercise 7.** A group of order $p^n$ acts on a finite set $X$ whose number of elements is not divisible by $p$. Prove that some point of $X$ is fixed by every element of the group. Then show that the hypothesis on $|X|$ cannot be dropped.

<details>
<summary>Solution</summary>

By the fixed-point congruence ([[grp.actions.fixed-point-congruence]]), the number of points fixed by every element is congruent to $|X|$ modulo $p$. Since $p$ does not divide $|X|$, that number is not divisible by $p$, so it is not $0$. Equivalently: each orbit has size dividing $p^n$ by [[grp.actions.orbit-stabiliser]], so each has size $1$ or a multiple of $p$; if there were no orbit of size $1$, $|X|$ would be a sum of multiples of $p$.

The hypothesis is needed: $C_p$ acting on itself by left multiplication has $p$ points and no fixed point, since $g h = h$ forces $g = e$.

**Techniques.** [[tech.count-fixed-points-mod-p]].

**Where else.** With $X$ the set of Sylow $p$-subgroups this argument proves the congruence in [[grp.sylow.counting]]; with $X$ a vector space it is [[x.grp.pgroups.centre.08]]; with $X$ the cosets of a subgroup it is the proof in [[grp.pgroups.normalisers-grow]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.08 form=prove marking=judged level=3 check=attacked -->
**Exercise 8.** Let $V$ be a vector space of dimension $d \ge 1$ over $\mathbb{F}_p$, and let $P$ be a finite $p$-group of invertible linear maps of $V$, under composition.

(a) Show that some non-zero vector of $V$ is fixed by every element of $P$.
(b) Show that $V$ has a basis in which every element of $P$ has an upper triangular matrix with $1$ on the diagonal. Deduce that every $p$-subgroup of $GL_d(\mathbb{F}_p)$ is conjugate to a subgroup of the group of such matrices.

<details>
<summary>Solution</summary>

(a) $P$ acts on the set $V$, which has $p^d$ elements. By the fixed-point congruence the set $F$ of vectors fixed by all of $P$ has $|F| \equiv p^d \equiv 0 \pmod p$. The zero vector is in $F$, since linear maps fix $0$, so $|F| \ge 1$ and hence $|F| \ge p \ge 2$. So $F$ contains a non-zero vector.

(b) By induction on $d$. Fix $v_1 \ne 0$ in $F$, by (a). If $d = 1$, then $v_1$ is a basis and every element of $P$ fixes it, so its matrix is $(1)$.

Let $d \ge 2$, and let $L$ be the line spanned by $v_1$. Each $g \in P$ maps $L$ to itself, so it induces a linear map $\bar g$ of $W = V / L$ by $\bar g (v + L) = g v + L$, well defined because $g L = L$; and $g \mapsto \bar g$ is a homomorphism from $P$ to the invertible linear maps of $W$. Its image $\bar P$ is a $p$-group, as the image of a $p$-group under a homomorphism, and it is finite. By the induction hypothesis $W$, of dimension $d - 1$, has a basis $w_2, \dots, w_d$ such that for each $g$ and each $j$,

$$\bar g\, w_j - w_j \in \operatorname{span}(w_2, \dots, w_{j-1}) .$$

Choose $v_j \in V$ with $v_j + L = w_j$. Then $v_1, \dots, v_d$ is a basis of $V$, and for $j \ge 2$, $g v_j - v_j$ lies in $\operatorname{span}(v_2, \dots, v_{j-1}) + L = \operatorname{span}(v_1, \dots, v_{j-1})$, while $g v_1 = v_1$. So the matrix of $g$ in this basis has $1$ in each diagonal place and $0$ below the diagonal.

For the deduction, let $P \le GL_d(\mathbb{F}_p)$ be a $p$-subgroup, acting on column vectors. Let $T$ be the invertible matrix whose columns are the basis $v_1, \dots, v_d$ just found. For $g \in P$, the matrix of $g$ in this basis is $T^{-1} g T$, which is upper unitriangular. So $T^{-1} P T$ lies in the group of upper unitriangular matrices. $\blacksquare$

**Techniques.** [[tech.count-fixed-points-mod-p]], [[tech.stabilise-a-flag]].

**Where else.** The group of upper unitriangular matrices has order $p^{d(d-1)/2}$, the largest power of $p$ dividing $|GL_d(\mathbb{F}_p)|$, so it is a Sylow $p$-subgroup, and (b) says every $p$-subgroup lies in a conjugate of it ([[grp.sylow.sylow-of-gl]], [[grp.sylow.containment]]). A finite $p$-group acting on a finite $p$-group by automorphisms is [[x.grp.pgroups.centre.09]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $P$ be a finite $p$-group and let $N$ be a non-trivial finite $p$-group. Suppose $P$ acts on $N$ so that each element of $P$ acts as an automorphism of $N$.

(a) Show that some element of $N$ other than $e$ is fixed by every element of $P$.
(b) Show that (a), for a suitable choice of $P$, $N$ and action, gives the theorem that a non-trivial finite $p$-group has non-trivial centre.
(c) Let $N$ be a normal subgroup of a finite $p$-group $G$ with $N \ne \lbrace e \rbrace$. Show that $N \cap Z(G) \ne \lbrace e \rbrace$.

<details>
<summary>Solution</summary>

(a) Let $F$ be the set of elements of $N$ fixed by every element of $P$. An automorphism fixes $e$, so $e \in F$. The set $N$ is finite of order $p^m$ with $m \ge 1$, so by the fixed-point congruence $|F| \equiv p^m \equiv 0 \pmod p$. Since $|F| \ge 1$, $|F| \ge p$, and $F$ contains at least $p - 1$ elements other than $e$.

(b) Take $P = N = G$, with $G$ acting on itself by conjugation; each conjugation $x \mapsto g x g^{-1}$ is an automorphism of $G$. The fixed elements are those of $Z(G)$, so (a) says $Z(G) \ne \lbrace e \rbrace$.

(c) Let $G$ act on $N$ by conjugation. This is well defined because $N$ is normal, and each conjugation restricts to an automorphism of $N$. $N$ is a non-trivial finite $p$-group, as a non-trivial subgroup of a finite $p$-group. An element $x \in N$ is fixed by every $g$ exactly when it commutes with every $g$, that is, when $x \in N \cap Z(G)$. By (a), this intersection contains an element other than $e$. $\blacksquare$

**Techniques.** [[tech.count-fixed-points-mod-p]], [[tech.act-on-normal-subgroup-by-automorphisms]].

**Where else.** Part (c) is the theorem [[grp.pgroups.normal-meets-centre]]. Part (a) with $N$ an elementary abelian group is [[x.grp.pgroups.centre.08]]. Part (a) also shows that in a semidirect product of a $p$-group $N$ by a $p$-group $P$ some non-identity element of $N$ commutes with all of $P$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.10 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 10.** The following argument claims that every non-trivial finite group has non-trivial centre. Exactly one step is wrong. Which, and why?

> Let $G$ be a finite group with $|G| > 1$, and let $x_1, \dots, x_m$ be representatives of the conjugacy classes with more than one element.
> (1) The classes partition $G$, and the classes with one element are those of the elements of $Z(G)$.
> (2) So $|G| = |Z(G)| + \sum_{i=1}^{m} [G : C_G(x_i)]$, since the class of $x_i$ has $[G : C_G(x_i)]$ elements.
> (3) Let $p$ be a prime dividing $|G|$.
> (4) Each $[G : C_G(x_i)]$ is a divisor of $|G|$ greater than $1$, so $p$ divides it.
> (5) So $p$ divides $|G| - \sum_{i=1}^{m} [G : C_G(x_i)] = |Z(G)|$.
> (6) Since $e \in Z(G)$, $|Z(G)| \ge 1$; so $|Z(G)| \ge p \ge 2$.

<details>
<summary>Solution</summary>

**Answer.** Step (4).

A divisor of $|G|$ greater than $1$ need not be divisible by a given prime factor $p$ of $|G|$: it is divisible by some prime factor of $|G|$, which may differ from class to class. In $S_3$ the non-central classes have sizes $2$ and $3$; with $p = 2$ the class of size $3$ is not divisible by $p$, and with $p = 3$ the class of size $2$ is not. Steps (1), (2), (3), (5) and (6) are correct as written: (5) follows from (4) and (2), and (6) from (5). The conclusion is false: $S_3$ has trivial centre.

When $|G|$ is a power of $p$, every divisor of $|G|$ greater than $1$ is divisible by $p$, step (4) becomes true, and the argument is Proof A of [[grp.pgroups.centre-nontrivial]].

**Techniques.** [[tech.class-equation]].

**Where else.** [[grp.pgroups.false-prime-power-class-sizes]] is the same slip in a weaker form. The correct use of a prime that divides every non-central class size appears in [[grp.pgroups.normal-meets-centre]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.11 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 11.** Let $G$ be a group of order $p^n$ with $n \ge 1$. The lines below, in the right order, prove that $|Z(G)| \ge p$. Two lines do not belong. Give the order, and name the two lines.

- **A.** Those fixed points are the elements $x$ with $g x g^{-1} = x$ for every $g \in G$, that is, the elements of $Z(G)$.
- **B.** Each conjugacy class is a subgroup of $G$, so its size divides $|G|$.
- **C.** Let $G$ act on the set of its own elements by $g \cdot x = g x g^{-1}$; this is an action of a group of order $p^n$ on a set with $p^n$ elements.
- **D.** So $p$ divides $|Z(G)|$.
- **E.** By the fixed-point congruence, the number of fixed points of this action is congruent to $p^n$ modulo $p$, so it is divisible by $p$.
- **F.** By Cauchy's theorem $G$ has an element of order $p$, and that element is central.
- **G.** Since $e \in Z(G)$, the number $|Z(G)|$ is positive, and a positive multiple of $p$ is at least $p$.

<details>
<summary>Solution</summary>

**Answer.** C, E, A, D, G. Lines B and F do not belong.

C sets up the action. E needs an action to speak of and introduces "the fixed points of this action". A begins "Those fixed points", so it follows E. D combines E (the number is divisible by $p$) with A (the number is $|Z(G)|$). G turns "divisible by $p$" into "at least $p$". Line B is false: a class other than $\lbrace e \rbrace$ does not contain $e$, so it is not a subgroup. Line F is unjustified: Cauchy's theorem gives an element of order $p$, but nothing makes it central; in $D_4$ the reflection $s$ has order $2$ and is not central.

**Techniques.** [[tech.act-by-conjugation-on-elements]], [[tech.count-fixed-points-mod-p]].

**Where else.** The same five lines with $G$ acting on a normal subgroup prove [[grp.pgroups.normal-meets-centre]]. Congruences of the same kind for numbers of subgroups are in [[grp.pgroups.counting-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.12 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 12.** Supply the missing step in this proof that a non-central class of a group of order $p^n$ has at most $p^{n-2}$ elements.

> Let $x \notin Z(G)$. The centraliser $C_G(x)$ is a subgroup containing $Z(G)$, and $\underline{\qquad\qquad}$. Both orders are powers of $p$ and $|Z(G)|$ divides $|C_G(x)|$, so $|C_G(x)| \ge p\,|Z(G)| \ge p^2$, using $|Z(G)| \ge p$. Hence the class of $x$ has $p^n / |C_G(x)| \le p^{n-2}$ elements.

<details>
<summary>Solution</summary>

**Answer.** "$C_G(x)$ contains $x$, which is not in $Z(G)$, so $C_G(x) \ne Z(G)$."

Without this step the inequality $|C_G(x)| \ge p\,|Z(G)|$ has no warrant: a subgroup containing $Z(G)$ could be $Z(G)$ itself. Since $x$ commutes with itself, $x \in C_G(x)$; since $x \notin Z(G)$, the inclusion $Z(G) \subseteq C_G(x)$ is strict, and a strictly larger power of $p$ that is a multiple of $|Z(G)|$ is at least $p\,|Z(G)|$.

**Techniques.** None from the registry. The step reads off the definition of a centraliser.

**Where else.** The same strict inclusion is Proof B of [[grp.pgroups.centre-index-at-least-p-squared]], and it is the first step of [[grp.pgroups.centraliser-sandwich]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.13 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 13.** For which $m$ with $0 \le m \le 4$ is there a group of order $p^4$ whose centre has order $p^m$? For each such $m$ give a group, for $p = 2$ and for odd $p$; for each other $m$ show that there is none.

<details>
<summary>Solution</summary>

**Answer.** Exactly $m = 1, 2, 4$.

*Impossible values.* $m = 0$ is ruled out by [[grp.pgroups.centre-nontrivial]], and $m = 3$ by [[grp.pgroups.centre-index-at-least-p-squared]], since a centre of order $p^3$ would have index $p$.

*$m = 4$.* Any abelian group of order $p^4$, such as $C_{p^4}$.

*$m = 2$.* $C_p \times K$, where $K$ is a non-abelian group of order $p^3$: $K = D_4$ for $p = 2$ and $K = H_p$ for odd $p$ (indeed $H_p$ works for every $p$). The centre of a direct product is the product of the centres, because $(a, x)$ commutes with every $(b, y)$ exactly when $a$ commutes with every $b$ and $x$ with every $y$. So the centre is $C_p \times Z(K)$, of order $p \cdot p = p^2$.

*$m = 1$, $p = 2$.* $D_8$, of order $16$, with centre $\lbrace e, r^4 \rbrace$ (Exercise 1).

*$m = 1$, $p$ odd.* Let $V = \mathbb{F}_p^3$ with basis $e_1, e_2, e_3$, let $N$ be the linear map with $N e_1 = 0$, $N e_2 = e_1$, $N e_3 = e_2$, and let $J = I + N$. Then $N^3 = 0$, and by the binomial theorem $J^p = I + pN + \binom{p}{2} N^2 = I$, because $p$ divides $p$ and, as $p$ is odd, divides $\binom{p}{2} = p(p-1)/2$. Since $J \ne I$, $J$ has order $p$. Let $G$ be the semidirect product of $V$ by $\langle J \rangle$: pairs $(v, J^i)$ with $(v, J^i)(w, J^j) = (v + J^i w, J^{i+j})$. It has order $p^3 \cdot p = p^4$. If $(v, J^i)$ is central, it commutes with every $(w, I)$: $(v + J^i w, J^i) = (w + v, J^i)$, so $J^i w = w$ for all $w$, which forces $J^i = I$. Then $(v, I)$ commutes with $(0, J)$: $(v, J) = (Jv, J)$, so $Nv = 0$ and $v \in \operatorname{span}(e_1)$. Conversely $(a e_1, I)$ commutes with everything, because $J^i e_1 = e_1$. So $|Z(G)| = p$.

For $p = 2$ this construction fails: $J^2 = I + N^2 \ne I$, so $J$ has order $4$ and the group has order $32$. That is one of the places where $p = 2$ behaves differently.

**Techniques.** [[tech.build-a-semidirect-product]], [[tech.expand-one-plus-nilpotent-binomially]].

**Where else.** For order $16$ all fourteen groups, with their centres, are listed in [[lesson.grp.pgroups.order-16-outline]]; $D_8$ reappears among the groups with a cyclic subgroup of index $p$ in [[grp.pgroups.cyclic-maximal-subgroup]]. Raising $I + N$ to a power by the binomial theorem also finds the orders of unitriangular matrices in [[grp.sylow.sylow-of-gl]] and of units congruent to $1$ in [[grp.homs.aut-of-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.14 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 14.** Let $G$ be a non-abelian group of order $p^3$. Find the order of $Z(G)$, the sizes of the non-central classes, and the number of conjugacy classes. Check your answer against $D_4$ and $Q_8$, and check that it satisfies the congruence for the number of classes.

<details>
<summary>Solution</summary>

**Answer.** $|Z(G)| = p$; every non-central class has $p$ elements; there are $p^2 + p - 1$ classes.

$|Z(G)|$ is a power of $p$; it is not $1$ by [[grp.pgroups.centre-nontrivial]], not $p^3$ since $G$ is not abelian, and not $p^2$: then the quotient group $G/Z(G)$, which exists because $Z(G)$ is normal ([[grp.cosets.centre]]), would have order $p$, so it would be cyclic, and a group whose quotient by its centre is cyclic is abelian ([[grp.cosets.quotient-by-centre-cyclic]]). So it is $p$. A non-central class has size $p^k$ with $1 \le k \le 3 - 2 = 1$ by [[grp.pgroups.class-sizes-powers-of-p]], so every non-central class has $p$ elements. There are $p$ central classes and $(p^3 - p)/p = p^2 - 1$ others, so $p^2 + p - 1$ in all.

For $p = 2$ this gives centre of order $2$ and $5$ classes, as for $D_4$ (the pair) and $Q_8$ (Exercise 1). Modulo $p - 1$, $p^2 + p - 1 \equiv 1 + 1 - 1 = 1$, as [[grp.pgroups.class-number-congruence]] requires. The script checks the answer on the two non-abelian groups of order $27$ and of order $125$ as well.

**Techniques.** [[tech.class-equation]], [[tech.rule-out-cyclic-central-quotient]].

**Where else.** That $G/Z(G)$ is then $C_p \times C_p$ is in [[grp.pgroups.non-abelian-order-p-cubed-shape]]; the groups themselves are classified in [[grp.pgroups.order-p-cubed]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.15 form=true-false marking=rule level=3 check=attacked,script -->
**Exercise 15.** True or false? Give a proof or a witness.

(a) In a group of order $p^n$ with $n \ge 1$, the number of central elements of order $p$ is congruent to $-1$ modulo $p$.
(b) In every finite group whose order is divisible by $p$, the number of elements of order $p$ is congruent to $-1$ modulo $p$.

<details>
<summary>Solution</summary>

**Answer.** Both are true.

(a) Let $Z = Z(G)$, an abelian group of order divisible by $p$ ([[grp.pgroups.centre-nontrivial]]), and let $\Omega = \lbrace z \in Z : z^p = e \rbrace$. Because $Z$ is abelian, $(zw)^p = z^p w^p$, so $\Omega$ is closed under products; it contains $e$ and inverses, so it is a subgroup. Each of its elements has order $1$ or $p$, so it is a $p$-group, and its order is $p^r$ for some $r$ by [[grp.pgroups.p-group-iff-prime-power-order]]. By Cauchy's theorem applied to $Z$, there is an element of order $p$ in $Z$, so $r \ge 1$. The central elements of order $p$ are the elements of $\Omega$ other than $e$, and there are $p^r - 1 \equiv -1 \pmod p$ of them.

(b) Let $X$ be the set of $p$-tuples $(x_1, \dots, x_p)$ of elements of $G$ with $x_1 x_2 \cdots x_p = e$. The first $p - 1$ entries may be chosen freely and then $x_p$ is determined, so $|X| = |G|^{p-1}$, which is divisible by $p$. The group $C_p$ acts on $X$ by moving the first entry to the end: if $x_1 x_2 \cdots x_p = e$ then $x_2 \cdots x_p x_1 = x_1^{-1} (x_1 x_2 \cdots x_p) x_1 = e$. The fixed points are the constant tuples $(x, \dots, x)$ with $x^p = e$. By the fixed-point congruence, the number of $x \in G$ with $x^p = e$ is congruent to $|X| \equiv 0$ modulo $p$. Removing $x = e$, the number of elements of order $p$ is congruent to $-1$.

Part (a) is not a case of (b): (a) counts only the central elements of order $p$.

**Techniques.** [[tech.build-a-set-to-act-on]], [[tech.count-fixed-points-mod-p]].

**Where else.** The set of tuples in (b) is the one used to prove [[grp.actions.cauchy]]. For $p$-groups the count of all subgroups of order $p$, which is (b) divided by $p - 1$, is in [[grp.pgroups.counting-elements-of-order-p]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.16 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 16.** An action of a group on a set is *faithful* if only the identity fixes every point.

(a) Show that a non-trivial finite $p$-group has no faithful action on a set with fewer than $p$ elements.
(b) Show that $C_p \times C_p$ has no faithful action on a set with fewer than $2p$ elements, and that it has one on a set with $2p$ elements.

<details>
<summary>Solution</summary>

(a) Let $G \ne \lbrace e \rbrace$ act faithfully on a finite set $X$. Some $g \ne e$ moves some point $x$, so the orbit of $x$ has more than one element. Its size divides $|G|$ by [[grp.actions.orbit-stabiliser]], so it is a power of $p$ greater than $1$, at least $p$. So $|X| \ge p$.

(b) *The bound.* Let $G = C_p \times C_p$ act faithfully on a finite set $X$. Each orbit has size $1$, $p$ or $p^2$. If some orbit has size $p^2$ then $|X| \ge p^2 \ge 2p$. Otherwise every orbit has size $1$ or $p$. Not all have size $1$, since the action is faithful and $G \ne \lbrace e \rbrace$. Let $O$ be an orbit of size $p$ and $x \in O$. Its stabiliser $G_x$ has order $p^2 / p = p$. Since $G$ is abelian, all points of $O$ have the same stabiliser, because stabilisers along an orbit are conjugate ([[grp.actions.stabilisers-conjugate]]) and conjugation in an abelian group does nothing. So $G_x$ fixes every point of $O$, as well as every fixed point of the action. If $O$ were the only orbit of size $p$, then $G_x$, of order $p$, would fix every point of $X$, and the action would not be faithful. So there are at least two orbits of size $p$, and $|X| \ge 2p$.

*A second proof of the bound.* A faithful action on a set with $m$ elements gives an injective homomorphism into $S_m$, so $p^2$ divides $m!$ by Lagrange's theorem. The power of $p$ in $m!$ is the number of multiples of $p$ up to $m$, plus the number of multiples of $p^2$, and so on, and it is at least $2$ only when $m \ge 2p$.

*The example.* Let $X$ be the disjoint union of two sets of $p$ points, each arranged in a cycle, and let $(a, b) \in C_p \times C_p$ turn the first cycle $a$ steps and the second $b$ steps. Only $(0, 0)$ fixes every point.

For $p = 2$ the two bounds of (b), $2p$ and $p^2$, are both $4$.

**Techniques.** [[tech.orbit-sizes-divide-the-order]], [[tech.compare-the-order-with-n-factorial]].

**Where else.** The cyclic group $C_{p^2}$ needs $p^2$ points, more than $2p$ when $p \ge 3$: a permutation of order $p^2$ has a cycle of length $p^2$, because its order is the least common multiple of its cycle lengths ([[grp.permutations.order-from-cycle-type]]). Comparing a group order with a factorial, as in the second proof of (b), is how [[grp.actions.n-factorial]] and [[grp.sylow.no-simple-below-60]] find non-trivial kernels.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.centre.17 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 17.** For a finite group $G$, let $\mathrm{cp}(G)$ be the proportion of ordered pairs $(x, y) \in G \times G$ with $xy = yx$.

(a) Compute $\mathrm{cp}(G)$ for $D_4$, $Q_8$, $D_8$, $C_2 \times D_4$, $H_3$ and $S_3$.
(b) Find a formula for $\mathrm{cp}(G)$ in terms of the number $k(G)$ of conjugacy classes.
(c) Guess the largest value of $\mathrm{cp}(G)$ over non-abelian groups of order a power of a fixed prime $p$, and which groups attain it. Prove your guess.
(d) What is the largest value over all non-abelian finite groups?

<details>
<summary>Solution</summary>

(b) Count the set of commuting pairs by its first entry: for each $x$ there are $|C_G(x)|$ elements $y$ commuting with $x$. So the number of pairs is $\sum_{x \in G} |C_G(x)|$. By [[grp.actions.orbit-stabiliser]], $|C_G(x)| = |G| / |\mathrm{cl}(x)|$, where $\mathrm{cl}(x)$ is the class of $x$. Summing over the elements of one class gives $|\mathrm{cl}(x)| \cdot |G| / |\mathrm{cl}(x)| = |G|$, so the total is $k(G) \cdot |G|$ and

$$\mathrm{cp}(G) = \frac{k(G)}{|G|} .$$

(a) Using the class numbers found earlier: $D_4$ and $Q_8$ have $5$ classes, so $5/8$; $D_8$ has $7$, so $7/16$; $C_2 \times D_4$ has $10$, so $10/16 = 5/8$; $H_3$ has $11$, so $11/27$; $S_3$ has $3$, so $1/2$.

(c) *Guess.* In the table, the values for $p = 2$ never exceed $5/8$, and the groups attaining it ($D_4$, $Q_8$, $C_2 \times D_4$) are those with $[G : Z(G)] = 4$; $D_8$, with $[G : Z(G)] = 8$, falls short. For $p = 3$, $H_3$ gives $11/27$. Guess: the maximum is $(p^2 + p - 1)/p^3$, attained exactly when $[G : Z(G)] = p^2$. For $p = 2$ this is $5/8$ and for $p = 3$ it is $11/27$.

*Proof.* Let $G$ be non-abelian of order $p^n$. By [[grp.pgroups.class-number-congruence]], $k(G) \le p^{n-1} + p^{n-2} - p^{n-3}$, with equality exactly when $[G : Z(G)] = p^2$. Dividing by $p^n$ gives $\mathrm{cp}(G) \le 1/p + 1/p^2 - 1/p^3 = (p^2 + p - 1)/p^3$, with the same case of equality. The value is attained for every $p$, by $H_p$.

(d) $5/8$. Let $G$ be finite and non-abelian, and $z = |Z(G)|$. The index $[G : Z(G)]$ is not $1$ and is not a prime (Proof A of [[grp.pgroups.centre-index-at-least-p-squared]]), so it is at least $4$ and $z \le |G|/4$. Every non-central class has at least $2$ elements. So $k(G) \le z + (|G| - z)/2 = |G|/2 + z/2 \le |G|/2 + |G|/8$, and $\mathrm{cp}(G) \le 5/8$, attained by $D_4$.

*What else a reader might find.* For $p$ odd the bound $(p^2 + p - 1)/p^3$ is much smaller than $5/8$. The proof of (d) adapts to every non-abelian group of odd order: there every non-central class has at least $3$ elements, being an odd divisor of $|G|$ greater than $1$, and $[G : Z(G)]$ is an odd number that is neither $1$ nor a prime, so at least $9$; that gives $\mathrm{cp}(G) \le 1/3 + (2/3)(1/9) = 11/27$. So a non-abelian group with $\mathrm{cp}(G) > 11/27$ has even order. The proof of (d) shows that equality $\mathrm{cp}(G) = 5/8$ needs $[G : Z(G)] = 4$, so $G/Z(G)$ is $V_4$.

**Techniques.** [[tech.count-two-ways]], [[tech.tabulate-and-guess]], [[tech.class-equation]].

**Where else.** Counting commuting pairs is the case of [[grp.actions.orbit-counting]] for the action by conjugation: the number of orbits is the average number of fixed points. Bounding a class number by giving every non-central class its least possible size is the proof of [[grp.pgroups.class-number-congruence]].

</details>

## Techniques in this lesson

**[[tech.class-equation]]: write $|G|$ as $|Z(G)|$ plus the non-central class sizes, and use what is known about those sizes.** It is proposed in this cluster's `proposals.yaml`, since the registry has no entry for it. Used here in Proof A of the centre theorem (reduction modulo $p$), in Proof B of the criterion (a prime $q$ dividing every non-central class size), in the theorem on the number of classes (reduction modulo $p - 1$, and a bound), and in Exercises 2, 10, 14 and 17. Where else: [[grp.pgroups.normal-meets-centre]], where the equation is restricted to a normal subgroup; [[grp.actions.cauchy]], one of whose standard proofs runs along the same lines as Proof B of the criterion.

**[[tech.act-by-conjugation-on-elements]]: let the group act on itself by conjugation.** The orbits are the classes, the stabilisers are the centralisers, the fixed points are the central elements. Used here in both proofs of the centre theorem and in Exercise 11. Where else: [[grp.actions.class-equation]]; [[grp.pgroups.centraliser-sandwich]].

**[[tech.count-fixed-points-mod-p]]: a finite $p$-group acting on a finite set has as many fixed points as points, modulo $p$.** Used here in Proof B of the centre theorem and in Exercises 7, 8, 9, 11 and 15. Where else: [[grp.sylow.counting]]; [[grp.pgroups.normalisers-grow]]; [[grp.pgroups.counting-subgroups]].

**[[tech.rule-out-cyclic-central-quotient]]: a central quotient that is cyclic forces commutativity.** Used here in Proof A of the index theorem and in Exercise 14. Where else: [[grp.pgroups.order-p-squared]]; [[grp.pgroups.non-abelian-order-p-cubed-shape]].

**[[tech.take-a-minimal-counterexample]].** Used in Proof B of the criterion: every proper subgroup of a smallest counterexample satisfies the conclusion. Where else: [[grp.solvable.hall-existence]].

**[[tech.test-against-infinite-groups]].** Used in the false statement on infinite $p$-groups, where the element-wise definition survives and the theorem does not. Where else: [[grp.zoo.q-and-q-mod-z]].

**[[tech.search-the-small-groups-first]].** Used in Exercise 3, where $V_4$, $C_3$ and $C_3 \times D_4$ settle (a) and (b). Where else: [[grp.zoo.counterexamples]].

**[[tech.assemble-from-normal-subgroup-and-quotient]].** Used in Exercise 5: being a $p$-group passes from $N$ and $G/N$ to $G$. Where else: [[grp.solvable.closure-properties]].

**[[tech.act-on-normal-subgroup-by-automorphisms]].** Used in Exercise 9(c), where $G$ acts on a normal subgroup $N$ by conjugation. Where else: [[grp.pgroups.normal-of-order-p-central]].

**[[tech.stabilise-a-flag]].** Used in Exercise 8(b): the basis built there is a chain of subspaces fixed by $P$, with $P$ acting as the identity on each quotient. Where else: [[grp.sylow.sylow-of-gl]].

**[[tech.build-a-semidirect-product]].** Used in Exercise 13 to build a group of order $p^4$ with centre of order $p$ for odd $p$, and in the false statement on infinite $p$-groups. Where else: [[grp.pgroups.order-p-cubed]].

**[[tech.expand-one-plus-nilpotent-binomially]].** Used in Exercise 13: $J = I + N$ with $N^3 = 0$ has $J^p = I + pN + \binom{p}{2} N^2$, which is $I$ for odd $p$ and not for $p = 2$. Where else: [[grp.sylow.sylow-of-gl]]; [[grp.homs.aut-of-cyclic]].

**[[tech.compare-the-order-with-n-factorial]].** Used in the second proof of Exercise 16(b): a faithful action on $m$ points embeds the group in $S_m$, so $p^2$ must divide $m!$. Where else: [[grp.actions.n-factorial]]; [[grp.sylow.no-simple-below-60]].

**[[tech.build-a-set-to-act-on]].** Used in Exercise 15(b): the $p$-tuples with product $e$. Where else: [[grp.actions.cauchy]].

**[[tech.orbit-sizes-divide-the-order]].** Used in Exercise 16: orbit sizes of a $p$-group are $1$ or multiples of $p$. Where else: [[grp.actions.fixed-point-congruence]].

**[[tech.count-two-ways]] and [[tech.tabulate-and-guess]].** Used in Exercise 17: the commuting pairs are counted by first entry and by classes, and a table of small cases suggests the bound. Where else: [[grp.actions.orbit-counting]].

Exercises 1, 4, 6 and 12 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the lesson uses.** The class equation ([[grp.actions.class-equation]]) and, in its second packaging, the fixed-point congruence ([[grp.actions.fixed-point-congruence]]); both rest on [[grp.actions.orbit-stabiliser]] and Lagrange's theorem. The criterion for finite $p$-groups uses Cauchy's theorem ([[grp.actions.cauchy]]) in Proof A, and in Proof B the first isomorphism theorem and the class equation instead. Proof A of the index theorem uses [[grp.cosets.quotient-by-centre-cyclic]].
- **What uses it.** Nearly everything in this cluster. The remark after the class-size theorem already gives [[grp.pgroups.order-p-squared]]. [[grp.pgroups.normal-meets-centre]] generalises the centre theorem from $G$ to any non-trivial normal subgroup (Exercise 9(c) proves it here). The induction through a central subgroup of order $p$ in [[grp.pgroups.subgroups-of-every-order]] starts from it, and so does the proof that finite $p$-groups are nilpotent ([[grp.nilpotent.p-groups-nilpotent]]): the quotient $G/Z(G)$ is again a $p$-group, so it has a non-trivial centre, and the upper central series rises to $G$.
- **What it specialises.** Proof B shows the centre theorem is the fixed-point congruence for one action. Exercise 9 is the version for any action by automorphisms on a $p$-group.
- **What it is easily confused with.** That $p$ divides $|Z(G)|$ does not say $|Z(G)| = p$ ([[grp.pgroups.false-centre-of-order-p]]), and it does not say $G/Z(G)$ is centreless ([[grp.pgroups.false-central-quotient-centreless]]). The theorem needs one prime for all classes ([[grp.pgroups.false-prime-power-class-sizes]]) and a finite group ([[grp.pgroups.false-infinite-p-group-has-centre]]).
- **Outside group theory.** The linear version, Exercise 8, says that a finite $p$-group of matrices over $\mathbb{F}_p$ can be put in unitriangular form; this is the start of the theory of representations in characteristic $p$. No other connection outside group theory was looked for.

## Check record

**Attack, round 1 (2026-12-04).** A second agent re-derived every unit of the lesson, with its own computer checks of the groups, centres, class equations and constructions, and found no false theorem, proof or answer. Every unit is marked `attacked`. It raised 11 objections; all are fixed, none is open or disputed.

1. `x.grp.pgroups.centre.02`, error: the "Where else" called the divisibility test the only general test for groups that are not $p$-groups; $|Z(G)|$ divides $|G|$ and each class size divides $|G|/|Z(G)|$ as well, and $6 = 1 + 1 + 2 + 2$ and $6 = 1 + 1 + 1 + 3$ pass the first and fail the second. Fixed: the general tests are now listed (with the index of the centre never prime), and the claim that a list can pass them and not occur has a witness, $12 = 1 + 1 + 2 + 2 + 2 + 2 + 2$; the script asserts both order-6 lists fail, that the order-12 list passes, and that none of the five groups of order $12$ has it.
2. `grp.pgroups.p-group-iff-prime-power-order`, unclear: the remark said the harder direction needs an element whose order is not a power of $p$, which Proof B does not produce. Fixed: the remark now names both routes, an element of order $q$ (Proof A) or counting (Proof B).
3. `x.grp.pgroups.centre.01`, gap: in (b) the classes of reflections were found only by conjugating with powers of $r$, and the Techniques line claimed a centraliser check in (b). Fixed: all four conjugation rules (by $r$ and by $s$, on rotations and on reflections) are given, with why closure under the generators suffices; the Techniques line now says the centraliser check is in (a); the script asserts the four rules.
4. `grp.pgroups.pair-dihedral-and-heisenberg`, nit: Case 1 used two of the four conjugation rules to claim whole classes, and Case 2 derived the count $27$ from the multiplication rule. Fixed: Case 1 gives all four rules and the generator argument; Case 2 counts the free entries; the script asserts the rules and the multiplication on all of $H_3$.
5. `grp.pgroups.p-group-iff-prime-power-order.proof-minimal-counterexample` (comparison), nit: the generalised Proof A uses Cauchy's theorem for one prime, not for each prime outside $\pi$. Fixed.
6. Techniques section, `tech.class-equation`, unclear: Proof B of the criterion is not a proof of Cauchy's theorem. Fixed: it now says a standard proof of Cauchy's theorem runs along the same lines.
7. `grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation` (Idea) and the Techniques entry `tech.count-fixed-points-mod-p`, nit: finiteness dropped from the congruence. Fixed in both places.
8. `x.grp.pgroups.centre.08` ("Where else"), nit: the Sylow property follows from the order count, not from (b). Fixed.
9. `x.grp.pgroups.centre.13`, `.16`, `.14` (technique tags), nit: Exercise 13 makes the move `tech.expand-one-plus-nilpotent-binomially` and Exercise 16 the move `tech.compare-the-order-with-n-factorial` without tagging them; Exercise 14 was tagged `tech.rule-out-cyclic-central-quotient` but only cited the index theorem. Fixed: the two tags are added, to the front matter and to the Techniques section with other places; Exercise 14 now makes the move itself ($|Z(G)| = p^2$ would make $G/Z(G)$ cyclic of order $p$).
10. Front matter `assumes` and *Uses.* lines, nit: several omissions and misattributions. Fixed: Proof B of the centre theorem now uses the criterion; the class-number proof uses the class equation; `grp.cosets.normal-subgroup`, `grp.products.semidirect-product` and `grp.actions.stabilisers-conjugate` are added to `assumes`; the reasons for the fixed-point congruence (now with Exercise 15(b)), for the centre (Proof A of the index theorem needs it normal) and for quotient groups (Proof A of the index theorem and Exercise 8, not Exercise 4) are corrected.
11. Front matter against Check record, nit: `attack` recorded a finished attack with no objections while the record said none had been made. Fixed by this round: `attack` now records 11 objections, 0 open.

**Attack, round 2 (2026-12-05).** A second agent, given only the text, examined the eleven units that round 1 changed or found an error or gap in ([[grp.pgroups.pair-dihedral-and-heisenberg]], [[grp.pgroups.p-group-iff-prime-power-order]], [[grp.pgroups.p-group-iff-prime-power-order.proof-minimal-counterexample]], [[grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation]], [[grp.pgroups.class-number-congruence.proof-reduce-class-sizes-mod-p-minus-1]], `x.grp.pgroups.centre.01`, `.02`, `.08`, `.13`, `.14` and `.16`), the changed entries of the Techniques section, the front matter (`assumes`, `techniques`, `checks.attack`) and this record. It found no error and no gap, and every round-1 fix answers its objection. Its own scripts confirmed the rules, classes and centre of $D_4$; for $H_p$ with $p = 3, 5$ the product, inverse, conjugation, class equation and $p^2 + p - 1$ classes; Exercise 1 ($Q_8$ and $D_8$); the class equation of $C_2 \times D_4$; Exercise 2 (the lists and the class equations of $C_{12}$, $C_2 \times C_6$, $A_4$, $D_6$ and the dicyclic group of order $12$); the $p$-part of $|GL_d(\mathbb{F}_p)|$ in Exercise 8 for $p = 2, 3, 5$ and $d \le 6$; Exercise 13 for $p = 2, 3, 5$; Exercise 14 on both non-abelian groups of order $27$ and of order $125$; and Exercise 16 (the least faithful degrees by search, and the count of the power of $p$ in $m!$). It re-derived the other proofs in scope by hand. It raised three objections, one unclear point and two nits; all are fixed, none is open and no unit is disputed. The units changed in this round are [[grp.pgroups.p-group-iff-prime-power-order.proof-minimal-counterexample]] (the paragraph comparing the two proofs), `x.grp.pgroups.centre.14` and `x.grp.pgroups.centre.16`, with the front matter.

1. [[grp.pgroups.p-group-iff-prime-power-order.proof-minimal-counterexample]] (the paragraph comparing the two proofs), unclear: it still said that Proof B "proves the case of Cauchy's theorem that it needs", but Proof B produces no element of order $q$; it proves only the consequence that Proof A draws from Cauchy's theorem, and the sentence sat badly with the round-1 fix to the Techniques entry on [[tech.class-equation]]. Fixed: the paragraph now says that Proof B runs along the same lines as a standard proof of Cauchy's theorem, that as written it proves only that some element has order that is not a power of $p$, and that its generalisation to a set of primes $\pi$, taken as all primes other than $q$, gives an element of order $qm$, whose $m$-th power has order $q$: that is Cauchy's theorem, proved without it. The generalisation was checked by re-running both steps of Proof B with "$p$-power" replaced by "$\pi$-number" ($\pi$ may be infinite): Step 1 needs only that a divisor of a $\pi$-number is one, and Step 2 only a prime outside $\pi$ dividing $|G|$; neither uses Cauchy's theorem.
2. `x.grp.pgroups.centre.14` and front matter `assumes`, nit: the solution now forms $G/Z(G)$ and cites [[grp.cosets.quotient-by-centre-cyclic]], but the reasons for that unit, for [[grp.cosets.quotient-group]] and for [[grp.cosets.normal-subgroup]] did not mention Exercise 14. Fixed: the three reasons, and the reason for [[grp.cosets.centre]] (which is normal), now name Exercise 14, and the solution says that $G/Z(G)$ exists because $Z(G)$ is normal.
3. `x.grp.pgroups.centre.16`, part (b), *The bound*, nit: "let $O$ be an orbit of size $p$" did not say why one exists. Fixed: the solution now says that every orbit then has size $1$ or $p$, and that not all have size $1$ because the action is faithful and $G \ne \lbrace e \rbrace$.

**Script.** `checks/centre.py` builds the groups as sets closed under a multiplication rule and asserts the concrete claims of the units marked `script`: the classes and centre of $D_4$ and the class equation of $H_3$ in the pair; the conjugation formula, the classes and the class number $p^2 + p - 1$ of $H_p$ for $p = 3, 5$; the class equation and centre of $C_2 \times D_4$; the centre of the unitriangular group for $(n, p) = (3, 2), (3, 3), (4, 2), (4, 3), (5, 2)$; the centres and class sizes of $S_3$ and $A_4$; the witnesses to the false statements about prime power class sizes, the order of the centre and the central quotient of $D_4$; the conjugation rules of $D_4$ and $D_8$ and the multiplication of $H_3$; and the answers to Exercises 1, 2, 3, 10, 13, 14, 15, 16 and 17, including for Exercise 2 the general tests on the order-6 lists and the order-12 witness, checked against the class equations of $C_{12}$, $C_2 \times C_6$, $A_4$, $D_6$ and the dicyclic group of order $12$ (that these are all the groups of order $12$ is cited, not checked). For Exercise 13 it checks the group built from $J$ for $p = 3, 5$, and that for $p = 2$ the same construction has order $32$. For Exercise 14 it checks $D_4$, $Q_8$ and the two non-abelian groups of order $27$ and of order $125$. It also asserts instances that do not earn the mark `script`: the bound and congruence for the number of classes on seven groups, and, for the infinite wreath product, the same construction with $A$ finite (where the centre is the constant functions) and the two products computed in the false statement.
