---
id: lesson.grp.products.semidirect-isomorphism-criterion
title: When two semidirect products are isomorphic
cluster: grp.products
state: draft
assumes:
  - id: grp.products.semidirect-product
    reason: The whole lesson compares the groups N x|_phi H of that definition for different homomorphisms phi, and uses the notation C_n x|_t C_m for cyclic factors.
  - id: grp.products.semidirect-product-is-a-group
    reason: The proofs use the identity, the inverse of a pair and the order |N||H| of a finite semidirect product.
  - id: grp.products.semidirect-structure
    reason: Part 2 of the criterion and the proof of the converse use that conjugation by (e, h) acts on the copy of N as phi_h, and that the copy of N is normal with the copy of H as a complement.
  - id: grp.products.semidirect-universal-property
    reason: Proof B on inner actions and the solution of Exercise 17 obtain a homomorphism out of a semidirect product from homomorphisms on the two factors and condition (*).
  - id: grp.products.semidirect-relabel-factors
    reason: The criterion is the case N_0 = N, H_0 = H of that theorem; Proof B of the criterion repeats its idea in two steps.
  - id: grp.products.semidirect-abelian-iff
    reason: Several examples and exercises tell the product with trivial action from the others by its being abelian.
  - id: grp.products.semidirect-centre
    reason: The orders of centres in the examples and in Exercises 2, 4, 5 and 10 are read off its three conditions.
  - id: grp.products.semidirect-inverse-and-powers
    reason: The squares (x, 1)^2 in the pair and in Exercises 10 and 11 are instances of the power formula.
  - id: grp.products.internal-semidirect-product
    reason: Part 2 of the criterion is the external form of its part 3 (a decomposition determines its action), and the example of D_4 split in two ways uses its recognition of a semidirect product from a normal subgroup and a complement.
  - id: grp.products.complement
    reason: The converse is about the complements of the copy of N, as defined there.
  - id: grp.products.complements-are-isomorphic
    reason: The proof of the converse uses that a conjugate of a complement is a complement.
  - id: grp.products.complements-and-crossed-homomorphisms
    reason: The comparison of the two proofs on inner actions and Exercise 19 identify the sheared complement with the complement attached there to a crossed homomorphism, and Exercise 12 points to its count of conjugacy classes of complements.
  - id: grp.products.crossed-homomorphism
    reason: The map d(h) = t(h)^-1 in Proof A on inner actions, and the map d of Exercise 19, are crossed homomorphisms as defined there.
  - id: grp.products.retraction-gives-direct-factor
    reason: Exercise 19 is read as a criterion for the copy of N to be a direct factor, in the sense of that theorem.
  - id: grp.products.direct-product
    reason: The theorem on inner actions maps onto the external direct product N x H, and Exercise 5 uses the order of an element and the centre of a direct product.
  - id: grp.foundations.order-of-power
    reason: The proof on a cyclic acting group uses that a power g^k of an element of order d generates the same subgroup only if gcd(k, d) = 1.
  - id: grp.products.internal-direct-product
    reason: Proof A on inner actions recognises a direct product from two normal subgroups that meet in the identity and generate.
  - id: grp.products.normal-trivial-intersection-commute
    reason: Exercise 19 uses that two normal subgroups with trivial intersection commute elementwise.
  - id: grp.products.holomorph
    reason: Exercise 17 maps a semidirect product into the holomorph of N, the semidirect product of N by Aut(N).
  - id: grp.products.aut-of-elementary-abelian
    reason: The examples and Exercises 9 and 20 use that the automorphism group of C_p x C_p is GL_2(F_p).
  - id: grp.products.generalised-dihedral
    reason: One of the three groups C_3^2 x| C_2 is the generalised dihedral group of C_3 x C_3.
  - id: grp.products.crt
    reason: Exercise 10 passes from congruences modulo the prime powers dividing n to a congruence modulo n.
  - id: grp.homs.automorphism-group
    reason: Aut(N) and Aut(H) are groups; their product acts on the set of homomorphisms from H to Aut(N).
  - id: grp.homs.inner-automorphisms
    reason: The theorem on inner actions uses the conjugations c_n and that n -> c_n is a homomorphism from N to Aut(N) with kernel Z(N).
  - id: grp.homs.aut-of-cyclic
    reason: The automorphisms of Z/n are the multiplications by units, and those of a cyclic group of order m are the maps x -> x^k with k prime to m; used in the theorem on a cyclic acting group and in most computations.
  - id: grp.homs.homs-from-cyclic
    reason: A homomorphism from a cyclic group of order m is fixed by the image of a generator, which may be any element of order dividing m; used to list actions.
  - id: grp.homs.units-mod-p-cyclic
    reason: Exercises 8, 15 and 20 use that the unit group of Z/p is cyclic of order p - 1.
  - id: grp.homs.units-mod-odd-prime-power
    reason: Exercise 15 uses that the unit group of Z/p^2 is cyclic of order p(p - 1) for odd p.
  - id: grp.homs.aut-of-s3
    reason: Aut(S_3) consists of the six conjugations; used for the minimality remark of the third false statement.
  - id: grp.homs.aut-of-v4
    reason: Aut(V_4) is isomorphic to S_3; used in the examples.
  - id: grp.foundations.subgroups-of-cyclic
    reason: A cyclic group has at most one subgroup of each order; used for the theorem on an acting group of prime order and throughout the examples.
  - id: grp.zoo.z-automorphisms
    reason: The only automorphisms of Z are the identity and negation; used for the infinite cyclic case.
  - id: grp.sylow.conjugacy
    reason: The converse is applied when H is a p-group, where the complements are Sylow subgroups and so conjugate.
  - id: grp.sylow.containment
    reason: The remark on cyclic Sylow subgroups in the theorem on an acting group of prime order puts each subgroup of order p inside a Sylow p-subgroup.
  - id: grp.solvable.schur-zassenhaus-conjugacy
    reason: Quoted, not used in any proof, for the fact that complements of a normal subgroup of coprime order and index are conjugate.
  - id: grp.cosets.lagrange
    reason: Orders of elements and of subgroups divide the order of the group; used in the proof of the converse.
  - id: grp.zoo.dicn-uniqueness
    reason: The examples recognise the dicyclic groups of orders 12 and 20 from a generator a of order 2m and an element b with b^2 = a^m inverting a.
techniques: [tech.classify-actions-up-to-equivalence, tech.change-the-generator, tech.shear-the-complement, tech.distinguish-by-an-invariant, tech.transport-structure-along-an-isomorphism, tech.pin-down-a-map-by-generator-images, tech.define-on-generators-and-check-relations, tech.recognise-a-product-from-inside, tech.show-normal-by-uniqueness, tech.count-elements-by-order, tech.do-linear-algebra-over-fp, tech.argue-one-prime-at-a-time, tech.trap-a-commutator-in-two-normal-subgroups, tech.search-the-small-groups-first, tech.tabulate-and-guess, tech.drop-a-hypothesis]
connections:
  - from: grp.products.semidirect-isomorphism-criterion
    rel: specialises
    to: grp.products.semidirect-relabel-factors
    reason: The criterion is that theorem with N_0 = N and H_0 = H, so that the two relabelling isomorphisms are automorphisms and both products are built on the same pair of groups.
  - from: grp.products.semidirect-cyclic-acting-group
    rel: uses
    to: grp.homs.aut-of-cyclic
    reason: The proof changes the generator x of H to x^k with k prime to |H|, and x -> x^k is an automorphism of H by that theorem.
  - from: grp.products.inner-action-gives-direct-product
    rel: contrasts-with
    to: grp.products.semidirect-direct-iff-trivial-action
    reason: The given complement 1 x H is normal only for the trivial action, yet for an action phi_h = conjugation by t(h), t a homomorphism, the group is N x H through the complement of pairs (t(h)^-1, h).
  - from: grp.products.semidirect-isomorphism-converse
    rel: uses
    to: grp.sylow.conjugacy
    reason: When H is a p-group and p does not divide |N|, the complements of the copy of N are the Sylow p-subgroups, which are conjugate; this is the case of the converse that the lesson's examples use.
  - from: grp.products.semidirect-isomorphism-converse
    rel: uses
    to: grp.solvable.schur-zassenhaus-conjugacy
    reason: For coprime orders in general the conjugacy of complements assumed in the converse is that theorem (when N or H is solvable).
  - from: grp.products.count-semidirect-products
    rel: illuminates
    to: grp.classification.order-p-squared-q-scheme
    reason: The scheme lists the groups of order p^2 q by taking one action from each orbit; the count theorem here says why each group then appears once.
  - from: grp.products.unique-nontrivial-action-of-prime
    rel: generalises
    to: grp.products.nonabelian-group-of-order-pq
    reason: The uniqueness of the non-abelian group C_q x| C_p is the case N = C_q, where Aut(N) is cyclic and so has at most one subgroup of order p.
  - from: grp.products.false-isomorphic-images-same-product
    rel: same-idea-as
    to: grp.products.false-multiplier-order-determines-group
    reason: Both use the three groups C_8 x| C_2, whose multipliers 3, 5, 7 have the same order modulo 8 and give different groups.
checks:
  scripts: [checks/semidirect_isomorphism_criterion.py]
  attack: {date: 2026-12-10, objections: 5, open: 0, note: "Mathematical audit and SageMath checks of action counts, lattice indices and modular invariants."}
---

# When two semidirect products are isomorphic

A semidirect product $N \rtimes_\varphi H$ is built from two groups and a homomorphism $\varphi : H \to \operatorname{Aut}(N)$ ([[grp.products.semidirect-product]]). For fixed $N$ and $H$ there are usually several homomorphisms, and different homomorphisms can give the same group up to isomorphism. This lesson says when they must, when they cannot, and how to count the groups that arise. Building the groups of a given order with these tools is the next lesson ([[grp.products.nonabelian-group-of-order-pq]], [[grp.products.metacyclic-construction]]).

**Standing notation.** $N$ and $H$ are groups, and $\varphi, \psi : H \to \operatorname{Aut}(N)$ are homomorphisms, written $h \mapsto \varphi_h$ and $h \mapsto \psi_h$; such a homomorphism is also called an *action of $H$ on $N$*. As in [[grp.products.semidirect-product]], $N \rtimes_\varphi H$ is the set of pairs $(n, h)$ with $(n_1, h_1)(n_2, h_2) = (n_1 \varphi_{h_1}(n_2), h_1 h_2)$, with subgroups $\widehat{N} = \lbrace (n, e) \rbrace$ and $\widehat{H} = \lbrace (e, h) \rbrace$, and $C_n \rtimes_t C_m$ is $\mathbb{Z}/n \rtimes \mathbb{Z}/m$ with $(x, j)(y, k) = (x + t^j y, j + k)$; the number $t$ is called the *multiplier*. Throughout, $\alpha$ is an automorphism of $N$ and $\beta$ an automorphism of $H$, the letters of [[grp.products.semidirect-relabel-factors]]. For $n \in N$, $c_n$ is the inner automorphism $m \mapsto n m n^{-1}$ of $N$. An *involution* is an element of order $2$.

## Two cases first

<!-- unit: kind=pair id=grp.products.pair-c7-by-c3-and-c8-by-c2 check=attacked,script -->
**Changing the multiplier, twice.**

*Case 1: $C_7 \rtimes_2 C_3$ and $C_7 \rtimes_4 C_3$.* Modulo $7$ the powers of $2$ are $2, 4, 1$, so $2$ and $4$ both have order $3$ and both are allowed multipliers. The two groups are the set $\mathbb{Z}/7 \times \mathbb{Z}/3$ with the rules

$$(x, j)(y, k) = (x + 2^j y,\ j + k) \qquad\text{and}\qquad (x, j)(y, k) = (x + 4^j y,\ j + k) .$$

These are different multiplications: $(0, 1)(1, 0)$ is $(2, 1)$ under the first and $(4, 1)$ under the second. So the identity map of the set is not an isomorphism. But $4 \equiv 2^{-1} \pmod 7$, since $2 \cdot 4 = 8$, and so $4^{-j} \equiv 2^{j}$. Try the map $\theta(x, j) = (x, -j)$ from the first group to the second. It sends the first product $(x + 2^j y, j + k)$ to $(x + 2^j y, -j - k)$, and the product of the images in the second group is

$$(x, -j)(y, -k) = (x + 4^{-j} y,\ -j - k) = (x + 2^{j} y,\ -j - k) .$$

The two agree, so $\theta$ is a bijective homomorphism: the two groups are isomorphic. The generator of $C_3$ was replaced by its inverse, and the multiplier changed from $2$ to $4$ with it.

*Case 2: $C_8 \rtimes_t C_2$ for $t = 3, 5, 7$.* Each of $3, 5, 7$ squares to $1$ modulo $8$, so each is an allowed multiplier of order $2$. In $C_8 \rtimes_t C_2$ the square of an element outside $\widehat{N}$ is

$$(x, 1)(x, 1) = (x + t x,\ 0) = \bigl((1 + t)x,\ 0\bigr) ,$$

so $(x, 1)$ is an involution exactly when $(1 + t)x \equiv 0 \pmod 8$. For $t = 3$ this says $4x \equiv 0$: four solutions, $x = 0, 2, 4, 6$. For $t = 5$ it says $6x \equiv 0$: two solutions, $x = 0, 4$. For $t = 7$ it says $8x \equiv 0$: all eight $x$. Inside $\widehat{N}$ there is one involution, $(4, 0)$, in every case. So the three groups have

$$5, \qquad 3, \qquad 9$$

involutions. An isomorphism carries involutions to involutions, so no two of the three groups are isomorphic. Here no change of generator helps: $C_2$ has only one generator.

**Prompt.** In Case 1 the two multipliers gave one group; in Case 2 three multipliers gave three groups. In each case, describe the set of automorphisms of $N$ through which $H$ acts (the image of $H$ in $\operatorname{Aut}(N)$) for each multiplier. What do the multipliers $2$ and $4$ share that $3$, $5$, $7$ do not? Which automorphisms of $C_7$, $C_3$, $C_8$, $C_2$ could be used to relabel the elements?

<details>
<summary>What the two cases share, and what differs</summary>

In both cases the acting group is cyclic, so an action is fixed by one automorphism of $N$, the one attached to the generator; and in both cases the multipliers compared have the same order. The difference is in the images. In Case 1 the image of $C_3$ is $\lbrace 1, 2, 4 \rbrace$ for the multiplier $2$ and $\lbrace 1, 4, 2 \rbrace$ for the multiplier $4$: the same subgroup of $(\mathbb{Z}/7)^\times$, with a different generator singled out. Changing the generator of $C_3$, an automorphism of $C_3$, turns one action into the other. In Case 2 the images are $\lbrace 1, 3 \rbrace$, $\lbrace 1, 5 \rbrace$ and $\lbrace 1, 7 \rbrace$: three different subgroups of $(\mathbb{Z}/8)^\times$, all of order $2$. The group $C_2$ has no automorphism but the identity, and relabelling $C_8$ by an automorphism (multiplication by a unit $u$) replaces multiplication by $t$ with $u\,t\,u^{-1} = t$, which changes nothing.

The general rule is [[grp.products.semidirect-isomorphism-criterion]]: two actions that differ by an automorphism of $H$ and an automorphism of $N$ give isomorphic groups. For a finite cyclic acting group the actions are equivalent exactly when their images are conjugate subgroups of $\operatorname{Aut}(N)$ ([[grp.products.semidirect-cyclic-acting-group]]). Subgroups that are only isomorphic, as in Case 2, are not enough ([[grp.products.false-isomorphic-images-same-product]]).

</details>

## Statements

<!-- unit: kind=definition id=grp.products.equivalent-actions check=attacked,script -->
**Definition (equivalent actions).** Two homomorphisms $\varphi, \psi : H \to \operatorname{Aut}(N)$ are *equivalent*, written $\varphi \sim \psi$, if there are automorphisms $\alpha \in \operatorname{Aut}(N)$ and $\beta \in \operatorname{Aut}(H)$ with

$$\psi_{\beta(h)} = \alpha \circ \varphi_h \circ \alpha^{-1} \qquad\text{for all } h \in H . \qquad (\mathrm{E})$$

Equivalently $\psi_{\beta(h)} \circ \alpha = \alpha \circ \varphi_h$: acting by $h$ and then relabelling $N$ by $\alpha$ is the same as relabelling first and then acting by $\beta(h)$ through $\psi$. Solving $(\mathrm{E})$ for $\psi$, with $k = \beta(h)$:

$$\psi_k = \alpha \circ \varphi_{\beta^{-1}(k)} \circ \alpha^{-1} \qquad (k \in H) .$$

*An orbit relation.* Let $\operatorname{Hom}(H, \operatorname{Aut}(N))$ be the set of all homomorphisms $H \to \operatorname{Aut}(N)$. For $(\alpha, \beta) \in \operatorname{Aut}(N) \times \operatorname{Aut}(H)$ and $\varphi$ in this set, let $(\alpha, \beta) \cdot \varphi$ be the map $k \mapsto \alpha \circ \varphi_{\beta^{-1}(k)} \circ \alpha^{-1}$. It is a homomorphism $H \to \operatorname{Aut}(N)$, being the composite of the homomorphisms $\beta^{-1}$, $\varphi$ and conjugation by $\alpha$ in $\operatorname{Aut}(N)$. This is a left action of the group $\operatorname{Aut}(N) \times \operatorname{Aut}(H)$: the identity pair fixes $\varphi$, and

$$(\alpha', \beta') \cdot \bigl((\alpha, \beta) \cdot \varphi\bigr) : \ k \mapsto \alpha' \alpha\, \varphi_{\beta^{-1}(\beta'^{-1}(k))}\, \alpha^{-1} \alpha'^{-1} , \quad\text{which is}\quad (\alpha'\alpha,\ \beta'\beta) \cdot \varphi ,$$

because $\beta^{-1} \beta'^{-1} = (\beta'\beta)^{-1}$. By the displayed formula for $\psi_k$, $\varphi \sim \psi$ exactly when $\psi = (\alpha, \beta) \cdot \varphi$ for some pair. So $\sim$ is the relation "in the same orbit", and it is an equivalence relation.

*Two things equivalent actions share.* If $(\mathrm{E})$ holds then, since $\beta$ is onto $H$,

$$\psi(H) = \alpha\, \varphi(H)\, \alpha^{-1} \qquad\text{and}\qquad \ker \psi = \beta(\ker \varphi) :$$

the images are conjugate subgroups of $\operatorname{Aut}(N)$, and the kernels correspond under an automorphism of $H$. For the second, $\psi_{\beta(h)}$ is the identity exactly when $\alpha \varphi_h \alpha^{-1}$ is, that is, when $\varphi_h$ is. Neither condition implies equivalence. Equal kernels do not: in Case 2 of the pair the actions of $C_2$ on $C_8$ with multipliers $3$ and $5$ both have trivial kernel, and their images are not conjugate. Equal images do not ([[grp.products.false-same-image-same-product]]). For an infinite acting group not even both together do: in [[grp.products.false-conjugate-images-infinite-cyclic]] the two actions of $\mathbb{Z}$ have the same image and the same kernel $5\mathbb{Z}$.

<!-- unit: kind=theorem id=grp.products.semidirect-isomorphism-criterion check=attacked,script -->
**Theorem (equivalent actions give isomorphic products).** Let $\varphi, \psi : H \to \operatorname{Aut}(N)$ be homomorphisms.

1. If $\alpha \in \operatorname{Aut}(N)$ and $\beta \in \operatorname{Aut}(H)$ satisfy $(\mathrm{E})$, that is $\psi_{\beta(h)} = \alpha \varphi_h \alpha^{-1}$ for all $h \in H$, then

$$\theta : N \rtimes_\varphi H \to N \rtimes_\psi H, \qquad \theta(n, h) = \bigl(\alpha(n),\ \beta(h)\bigr)$$

is an isomorphism of groups. It carries $\widehat{N}$ onto $\widehat{N}$ and $\widehat{H}$ onto $\widehat{H}$.

2. Conversely, every isomorphism $\theta : N \rtimes_\varphi H \to N \rtimes_\psi H$ with $\theta(\widehat{N}) = \widehat{N}$ and $\theta(\widehat{H}) = \widehat{H}$ is of this form: there are unique $\alpha \in \operatorname{Aut}(N)$ and $\beta \in \operatorname{Aut}(H)$ with $\theta(n, h) = (\alpha(n), \beta(h))$, and they satisfy $(\mathrm{E})$.

So $\varphi \sim \psi$ if and only if there is an isomorphism between the two products that respects both factors. In particular equivalent actions give isomorphic groups. An isomorphism need not respect the factors, and the converse "isomorphic products come from equivalent actions" is false in general ([[grp.products.false-isomorphic-forces-equivalent-actions]]); when it holds is [[grp.products.semidirect-isomorphism-converse]].

Part 1 with $\beta = \mathrm{id}$ says that conjugate homomorphisms, $\psi_h = \alpha \varphi_h \alpha^{-1}$, give isomorphic products; with $\alpha = \mathrm{id}$ it says that $\varphi$ and $\varphi \circ \beta^{-1}$ do, for every automorphism $\beta$ of $H$.

<!-- unit: kind=theorem id=grp.products.semidirect-cyclic-acting-group check=attacked,script -->
**Theorem (a cyclic acting group).** Let $H = \langle x \rangle$ be cyclic and let $\varphi, \psi : H \to \operatorname{Aut}(N)$ be homomorphisms.

1. For any group $H$, cyclic or not: if $\varphi \sim \psi$ then $\varphi(H)$ and $\psi(H)$ are conjugate subgroups of $\operatorname{Aut}(N)$.
2. Suppose $H$ is **finite** cyclic. If $\varphi(H)$ and $\psi(H)$ are conjugate subgroups of $\operatorname{Aut}(N)$, then $\varphi \sim \psi$, and so $N \rtimes_\varphi H \cong N \rtimes_\psi H$. Explicitly: if $\alpha\, \varphi(H)\, \alpha^{-1} = \psi(H)$ then there is an integer $k$ prime to $|H|$ with $\psi_x^{\,k} = \alpha \varphi_x \alpha^{-1}$, and $(n, x^j) \mapsto (\alpha(n), x^{kj})$ is an isomorphism.
3. Suppose $H$ is **infinite** cyclic. Then $\varphi \sim \psi$ if and only if $\psi_x$ is conjugate in $\operatorname{Aut}(N)$ to $\varphi_x$ or to $\varphi_x^{-1}$.

So for a finite cyclic acting group the equivalence class of an action is the conjugacy class of its image, and nothing else about the action matters. Finiteness is used in part 2 to turn an exponent that is prime to the order of $\varphi_x$ into one that is prime to $|H|$; for $H$ infinite cyclic, conjugate images, and even equal images, do not suffice ([[grp.products.false-conjugate-images-infinite-cyclic]]). That $H$ is cyclic is used to know that a homomorphism is fixed by its value at $x$; for other $H$ part 2 fails ([[grp.products.false-same-image-same-product]]).

<!-- unit: kind=theorem id=grp.products.unique-nontrivial-action-of-prime check=attacked,script -->
**Theorem (an acting group of prime order).** Let $p$ be a prime and $N$ a group.

1. Every non-trivial homomorphism $C_p \to \operatorname{Aut}(N)$ is injective, and its image is a subgroup of order $p$. Two non-trivial homomorphisms are equivalent if and only if their images are conjugate. So the equivalence classes of non-trivial actions of $C_p$ on $N$ correspond one to one to the conjugacy classes of subgroups of order $p$ of $\operatorname{Aut}(N)$.
2. If all subgroups of order $p$ of $\operatorname{Aut}(N)$ are conjugate, then all semidirect products $N \rtimes_\varphi C_p$ with non-trivial $\varphi$ are isomorphic to each other.
3. The hypothesis of part 2 holds when $\operatorname{Aut}(N)$ is cyclic, and when $\operatorname{Aut}(N)$ is finite with cyclic Sylow $p$-subgroups (for instance when $p$ divides $|\operatorname{Aut}(N)|$ and $p^2$ does not).

The classes in part 1 are classes of *subgroups*, not of elements: the $p - 1$ generators of one subgroup of order $p$ give $p - 1$ homomorphisms, all equivalent. If $\operatorname{Aut}(N)$ has no element of order $p$, parts 1 and 2 say only that there is no non-trivial action.

<!-- unit: kind=theorem id=grp.products.inner-action-gives-direct-product check=attacked,script -->
**Theorem (an action by conjugation gives the direct product).** Let $t : H \to N$ be a **homomorphism**, and let $H$ act on $N$ by $\varphi_h = c_{t(h)}$, that is $\varphi_h(n) = t(h)\, n\, t(h)^{-1}$. (This $\varphi$ is a homomorphism $H \to \operatorname{Aut}(N)$, being the composite of $t$ with $n \mapsto c_n$.)

1. The map

$$\theta : N \rtimes_\varphi H \to N \times H, \qquad \theta(n, h) = \bigl(n\, t(h),\ h\bigr)$$

is an isomorphism onto the direct product. The set $K = \lbrace (t(h)^{-1}, h) : h \in H \rbrace$ is a complement of $\widehat{N}$ in $N \rtimes_\varphi H$ that is normal and commutes elementwise with $\widehat{N}$; it is $\theta^{-1}(1 \times H)$.

2. In particular, for every group $G$ the semidirect product $G \rtimes G$ in which $G$ acts on itself by conjugation, $\varphi_h(n) = h n h^{-1}$, is isomorphic to $G \times G$ by $(n, h) \mapsto (nh, h)$.

3. If $Z(N) = \lbrace e \rbrace$ and every $\varphi_h$ is an inner automorphism of $N$, then such a homomorphism $t$ exists, and so $N \rtimes_\varphi H \cong N \times H$.

Unless $\varphi$ is trivial, $\widehat{H}$ itself is not normal ([[grp.products.semidirect-direct-iff-trivial-action]]); the product is direct through the other complement $K$. The hypothesis that $t$ is a homomorphism cannot be weakened to "every $\varphi_h$ is inner" when $N$ has a centre ([[grp.products.false-inner-action-gives-direct-product]]).

<!-- unit: kind=theorem id=grp.products.semidirect-isomorphism-converse check=attacked,script -->
**Theorem (a converse, when the factors can be moved back into place).** Let $\varphi, \psi : H \to \operatorname{Aut}(N)$ be homomorphisms; write $G = N \rtimes_\varphi H$ and $G' = N \rtimes_\psi H$.

1. Let $\theta : G \to G'$ be an isomorphism such that $\theta(\widehat{N}) = \widehat{N}$ and such that the subgroup $\theta(\widehat{H})$ is conjugate in $G'$ to $\widehat{H}$. Then $\varphi \sim \psi$. More exactly, if $g\, \theta(\widehat{H})\, g^{-1} = \widehat{H}$ with $g \in G'$, then the isomorphism $u \mapsto g\, \theta(u)\, g^{-1}$ has the form $(n, h) \mapsto (\alpha(n), \beta(h))$ with $\alpha$, $\beta$ satisfying $(\mathrm{E})$.
2. Suppose $N$ and $H$ are finite and $\gcd(|N|, |H|) = 1$. Then in $G$, and likewise in $G'$, the subgroup $\widehat{N}$ is the set of all elements $u$ with $u^{|N|} = e$. So every isomorphism $\theta : G \to G'$ has $\theta(\widehat{N}) = \widehat{N}$.
3. Suppose $N$ and $H$ are finite with $\gcd(|N|, |H|) = 1$, and all complements of $\widehat{N}$ in $G'$ are conjugate. Then

$$N \rtimes_\varphi H \cong N \rtimes_\psi H \quad\Longleftrightarrow\quad \varphi \sim \psi .$$

4. The conjugacy hypothesis of part 3 holds whenever $|H|$ is a power of a prime.

*On the hypothesis of part 3.* It is known to hold for all finite $N$ and $H$ of coprime orders. When $N$ or $H$ is solvable this is [[grp.solvable.schur-zassenhaus-conjugacy]]. Of two coprime numbers at least one is odd, and a theorem of Feit and Thompson, not proved in this library, says that every group of odd order is solvable; so one of $N$, $H$ always is. This lesson proves and uses only the case of part 4.

Without coprimality the equivalence of part 3 fails, because an isomorphism may move $\widehat{N}$, or may move $\widehat{H}$ to a complement that is not conjugate to it ([[grp.products.false-isomorphic-forces-equivalent-actions]]). An isomorphism between the products is in general not itself a pair $(\alpha, \beta)$, even under the hypotheses of part 3: it becomes one only after an inner automorphism of $G'$ is applied.

<!-- unit: kind=theorem id=grp.products.count-semidirect-products check=attacked,script -->
**Theorem (counting the semidirect products of $N$ by $H$).** Let $N$ and $H$ be groups. Consider the groups $N \rtimes_\varphi H$ for all $\varphi \in \operatorname{Hom}(H, \operatorname{Aut}(N))$, and the action of $\operatorname{Aut}(N) \times \operatorname{Aut}(H)$ on this set of homomorphisms from [[grp.products.equivalent-actions]].

1. Sending the orbit of $\varphi$ to the isomorphism class of $N \rtimes_\varphi H$ is a well-defined surjection from the set of orbits onto the set of isomorphism classes of these groups. So the number of isomorphism classes is at most the number of orbits.
2. If $N$ and $H$ are finite of coprime orders and $|H|$ is a prime power (or, more generally, the complements of $\widehat{N}$ are conjugate in each product), this surjection is a bijection: the number of isomorphism classes equals the number of orbits.
3. If $H$ is finite cyclic of order $m$, then $\varphi \mapsto \varphi(H)$ induces a bijection from the set of orbits to the set of conjugacy classes of cyclic subgroups of $\operatorname{Aut}(N)$ whose order divides $m$.

In part 1 the inequality can be strict ([[grp.products.false-isomorphic-forces-equivalent-actions]]: two orbits, one group). The count is of groups of the form $N \rtimes H$ for this $N$ and this $H$; a group may also be a semidirect product of other pairs, as $D_4$ is both $C_4 \rtimes C_2$ and $V_4 \rtimes C_2$ ([[grp.products.eg-d4-from-two-normal-factors]]).

## Proofs

<!-- unit: kind=proof id=grp.products.semidirect-isomorphism-criterion.proof-check-the-explicit-map of=grp.products.semidirect-isomorphism-criterion check=attacked -->
**Proof A of the criterion: check the explicit map.**

*Idea.* Apply $(\alpha, \beta)$ to a product. The only place where the two multiplications differ is the twist, and relation $(\mathrm{E})$, in the form $\alpha \circ \varphi_h = \psi_{\beta(h)} \circ \alpha$, is exactly what moves $\alpha$ past the twist.

*Part 1.* Let $(n_1, h_1), (n_2, h_2) \in N \rtimes_\varphi H$. Their product is $(n_1 \varphi_{h_1}(n_2), h_1 h_2)$, and

$$\theta\bigl(n_1 \varphi_{h_1}(n_2),\ h_1 h_2\bigr) = \bigl(\alpha(n_1)\, \alpha(\varphi_{h_1}(n_2)),\ \beta(h_1)\beta(h_2)\bigr) ,$$

because $\alpha$ and $\beta$ are homomorphisms. By $(\mathrm{E})$ applied to $h_1$ and evaluated at $n_2$, $\alpha(\varphi_{h_1}(n_2)) = \psi_{\beta(h_1)}(\alpha(n_2))$. So the right side is

$$\bigl(\alpha(n_1)\, \psi_{\beta(h_1)}(\alpha(n_2)),\ \beta(h_1)\beta(h_2)\bigr) = \bigl(\alpha(n_1), \beta(h_1)\bigr)\bigl(\alpha(n_2), \beta(h_2)\bigr) ,$$

the product of $\theta(n_1, h_1)$ and $\theta(n_2, h_2)$ in $N \rtimes_\psi H$. So $\theta$ is a homomorphism. It is a bijection of the set $N \times H$ because $\alpha$ and $\beta$ are bijections; its inverse is $(n, h) \mapsto (\alpha^{-1}(n), \beta^{-1}(h))$. Hence $\theta$ is an isomorphism. It sends $(n, e)$ to $(\alpha(n), e)$ and $(e, h)$ to $(e, \beta(h))$, so it maps $\widehat{N}$ onto $\widehat{N}$ and $\widehat{H}$ onto $\widehat{H}$.

*Part 2.* Let $\theta$ be an isomorphism with $\theta(\widehat{N}) = \widehat{N}$ and $\theta(\widehat{H}) = \widehat{H}$. For $n \in N$ the element $\theta(n, e)$ lies in $\widehat{N}$, so it is $(\alpha(n), e)$ for exactly one $\alpha(n) \in N$; this defines a map $\alpha : N \to N$. It is the composite of $n \mapsto (n, e)$, of $\theta$ restricted to $\widehat{N}$, and of $(n, e) \mapsto n$, three isomorphisms (parts 1 of [[grp.products.semidirect-structure]] for the first and third), so $\alpha \in \operatorname{Aut}(N)$. In the same way $\theta(e, h) = (e, \beta(h))$ defines $\beta \in \operatorname{Aut}(H)$. Since $(n, h) = (n, e)(e, h)$ in both products (part 3 of the same theorem),

$$\theta(n, h) = \theta(n, e)\, \theta(e, h) = (\alpha(n), e)(e, \beta(h)) = (\alpha(n), \beta(h)) .$$

The maps $\alpha$ and $\beta$ are determined by $\theta$, so they are unique. For $(\mathrm{E})$, apply $\theta$ to the identity $(e, h)(n, e)(e, h)^{-1} = (\varphi_h(n), e)$ of part 5 of [[grp.products.semidirect-structure]], which holds in $N \rtimes_\varphi H$. The left side becomes $(e, \beta(h))(\alpha(n), e)(e, \beta(h))^{-1}$, which by the same part 5 in $N \rtimes_\psi H$ is $(\psi_{\beta(h)}(\alpha(n)), e)$. The right side becomes $(\alpha(\varphi_h(n)), e)$. So $\psi_{\beta(h)}(\alpha(n)) = \alpha(\varphi_h(n))$ for all $n$ and $h$, which is $(\mathrm{E})$. $\blacksquare$

*Uses.* [[grp.products.semidirect-product]] (the product rule), [[grp.products.semidirect-structure]] (parts 1, 2, 3 and 5).

*Packaging.* Direct, in both parts.

<!-- unit: kind=proof id=grp.products.semidirect-isomorphism-criterion.proof-two-relabellings of=grp.products.semidirect-isomorphism-criterion check=attacked -->
**Proof B of part 1 of the criterion: two relabellings.**

*Idea.* Renaming the elements of a group by a bijection gives an isomorphic group whose multiplication is the old one carried along the bijection. Rename only the elements of $N$, by $\alpha$: the result is again a semidirect product, with each $\varphi_h$ replaced by $\alpha \varphi_h \alpha^{-1}$. Rename only the elements of $H$, by $\beta$: the result is a semidirect product with the action composed with $\beta^{-1}$. Doing one and then the other gives $\psi$.

Recall what carrying a multiplication along a bijection means. If $G$ is a group and $f : G \to S$ a bijection onto a set, then $s \ast s' = f\bigl(f^{-1}(s)\, f^{-1}(s')\bigr)$ is a multiplication on $S$ for which $f(g) \ast f(g') = f(g g')$; so $(S, \ast)$ is a group and $f$ is an isomorphism onto it.

*Step 1: relabel $N$.* Let $f = \alpha \times \mathrm{id}$, the bijection $(n, h) \mapsto (\alpha(n), h)$ of the set $N \times H$, and carry the multiplication of $N \rtimes_\varphi H$ along it:

$$(m_1, h_1) \ast (m_2, h_2) = f\bigl((\alpha^{-1}(m_1), h_1)(\alpha^{-1}(m_2), h_2)\bigr) = f\bigl(\alpha^{-1}(m_1)\, \varphi_{h_1}(\alpha^{-1}(m_2)),\ h_1 h_2\bigr) = \bigl(m_1\, \alpha\varphi_{h_1}\alpha^{-1}(m_2),\ h_1 h_2\bigr) ,$$

using that $\alpha$ is a homomorphism in the last step. This is the multiplication of $N \rtimes_{\varphi'} H$, where $\varphi'_h = \alpha \varphi_h \alpha^{-1}$; and $\varphi'$ is a homomorphism $H \to \operatorname{Aut}(N)$, the composite of $\varphi$ with conjugation by $\alpha$. So $f$ is an isomorphism $N \rtimes_\varphi H \to N \rtimes_{\varphi'} H$.

*Step 2: relabel $H$.* Let $g = \mathrm{id} \times \beta$, the bijection $(n, h) \mapsto (n, \beta(h))$, and carry the multiplication of $N \rtimes_{\varphi'} H$ along it:

$$(n_1, k_1) \ast (n_2, k_2) = g\bigl((n_1, \beta^{-1}(k_1))(n_2, \beta^{-1}(k_2))\bigr) = g\bigl(n_1\, \varphi'_{\beta^{-1}(k_1)}(n_2),\ \beta^{-1}(k_1)\beta^{-1}(k_2)\bigr) = \bigl(n_1\, \varphi'_{\beta^{-1}(k_1)}(n_2),\ k_1 k_2\bigr) .$$

This is the multiplication of $N \rtimes_{\varphi''} H$ with $\varphi''_k = \varphi'_{\beta^{-1}(k)}$, the homomorphism $\varphi' \circ \beta^{-1}$. So $g$ is an isomorphism $N \rtimes_{\varphi'} H \to N \rtimes_{\varphi''} H$.

*Compose.* $\varphi''_k = \alpha\, \varphi_{\beta^{-1}(k)}\, \alpha^{-1}$, which is $\psi_k$ by $(\mathrm{E})$ in its solved form. So $g \circ f : (n, h) \mapsto (\alpha(n), \beta(h))$ is an isomorphism $N \rtimes_\varphi H \to N \rtimes_\psi H$. $\blacksquare$

*Uses.* [[grp.products.semidirect-product]]; [[tech.transport-structure-along-an-isomorphism]]. The general statement, with $\alpha$ and $\beta$ isomorphisms onto other groups, is [[grp.products.semidirect-relabel-factors]].

*Packaging.* Direct; two special cases composed.

**The two proofs compared.** Both compute with the product rule, and both use $(\mathrm{E})$ at one point only. Proof A verifies a formula that is handed to it. Proof B explains where the formula and the relation $(\mathrm{E})$ come from: the action of $\operatorname{Aut}(N) \times \operatorname{Aut}(H)$ on homomorphisms in [[grp.products.equivalent-actions]] is what renaming does to the twist, and the inverse on $\beta$ appears because the twist is indexed by the old names of the elements of $H$. Proof B needs no hypothesis linking $\varphi$ and $\psi$ in advance (it produces $\psi$), and it is the proof that extends word for word to isomorphisms onto other groups $N_0$, $H_0$. Proof A is the only one given here for part 2. The ideas are close; they are the verification of a map against the construction of it.

<!-- unit: kind=proof id=grp.products.semidirect-cyclic-acting-group.proof-change-the-generator of=grp.products.semidirect-cyclic-acting-group check=attacked -->
**Proof of the theorem on a cyclic acting group: change the generator.**

*Idea.* After conjugating by $\alpha$, the two actions send the generator $x$ to two generators of one cyclic subgroup of $\operatorname{Aut}(N)$, so one is a power of the other with exponent prime to the order of that subgroup. Replace the exponent by one that is prime to $|H|$; then $x \mapsto x^k$ is an automorphism of $H$ which turns one action into the other.

*Part 1.* Shown in [[grp.products.equivalent-actions]]: $(\mathrm{E})$ gives $\psi(\beta(H)) = \alpha \varphi(H) \alpha^{-1}$, and $\beta(H) = H$.

*A lemma on lifting units.* Let $d$ and $m$ be positive integers with $d$ dividing $m$, and let $k$ be an integer with $\gcd(k, d) = 1$. Then there is an integer $k'$ with $k' \equiv k \pmod d$ and $\gcd(k', m) = 1$.

*Proof of the lemma.* Let $s$ be the product of those primes that divide $m$ but divide neither $d$ nor $k$ ($s = 1$ if there are none), and put $k' = k + ds$. Then $k' \equiv k \pmod d$. Let $r$ be a prime dividing $m$; we show that $r$ does not divide $k'$, in three cases. If $r$ divides $d$, then $r$ does not divide $k$, since $\gcd(k, d) = 1$, while $r$ divides $ds$; so $r$ does not divide $k + ds$. If $r$ divides $k$ and not $d$, then $r$ is not one of the primes whose product is $s$, so $r$ does not divide $ds$, while $r$ divides $k$; so $r$ does not divide $k + ds$. If $r$ divides neither $d$ nor $k$, then $r$ divides $s$, hence $ds$, and not $k$; so again $r$ does not divide $k + ds$. No prime divides both $m$ and $k'$, so $\gcd(k', m) = 1$.

*Part 2.* Let $m = |H|$, and let $\alpha \in \operatorname{Aut}(N)$ with $\alpha \varphi(H) \alpha^{-1} = \psi(H)$. The subgroup $\varphi(H)$ is generated by $\varphi_x$, because $H$ is generated by $x$; likewise $\psi(H) = \langle \psi_x \rangle$. Let $d$ be the order of $\psi_x$. Then $d$ divides $m$, because $\psi_x^{\,m} = \psi_{x^m} = \psi_e = \mathrm{id}$. Conjugation by $\alpha$ is an automorphism of the group $\operatorname{Aut}(N)$, so $\alpha \varphi_x \alpha^{-1}$ generates $\alpha \varphi(H) \alpha^{-1} = \langle \psi_x \rangle$. Hence $\alpha \varphi_x \alpha^{-1} = \psi_x^{\,k}$ for some integer $k$, and since $\psi_x^{\,k}$ generates the cyclic group $\langle \psi_x \rangle$ of order $d$, $\gcd(k, d) = 1$ ([[grp.foundations.order-of-power]]: the order of $\psi_x^{\,k}$ is $d / \gcd(k, d)$). By the lemma there is $k'$ with $k' \equiv k \pmod d$ and $\gcd(k', m) = 1$. Since $\psi_x$ has order $d$, $\psi_x^{\,k'} = \psi_x^{\,k}$.

Because $\gcd(k', m) = 1$, the map $\beta : x^j \mapsto x^{k'j}$ is an automorphism of $H$ ([[grp.homs.aut-of-cyclic]]). Now $h \mapsto \psi_{\beta(h)}$ and $h \mapsto \alpha \varphi_h \alpha^{-1}$ are both homomorphisms $H \to \operatorname{Aut}(N)$, and they agree at $x$:

$$\psi_{\beta(x)} = \psi_{x^{k'}} = \psi_x^{\,k'} = \psi_x^{\,k} = \alpha \varphi_x \alpha^{-1} .$$

Two homomorphisms that agree on a generator agree everywhere. So $(\mathrm{E})$ holds, $\varphi \sim \psi$, and by part 1 of [[grp.products.semidirect-isomorphism-criterion]] the map $(n, x^j) \mapsto (\alpha(n), x^{k'j})$ is an isomorphism $N \rtimes_\varphi H \to N \rtimes_\psi H$. (The statement writes $k$ for this $k'$.)

*Part 3.* Let $H$ be infinite cyclic. Its automorphisms are the identity and inversion $x^j \mapsto x^{-j}$ ([[grp.zoo.z-automorphisms]]). If $(\mathrm{E})$ holds with $\beta = \mathrm{id}$, then $\psi_x = \alpha \varphi_x \alpha^{-1}$. If it holds with $\beta$ the inversion, then $\psi_{x^{-1}} = \alpha \varphi_x \alpha^{-1}$, and taking inverses, $\psi_x = \alpha \varphi_x^{-1} \alpha^{-1}$. Conversely, suppose $\psi_x = \alpha \varphi_x^{\,\varepsilon} \alpha^{-1}$ with $\varepsilon \in \lbrace 1, -1 \rbrace$, and let $\beta(x^j) = x^{\varepsilon j}$. Then $\psi_{\beta(x)} = \psi_x^{\,\varepsilon} = \alpha \varphi_x^{\,\varepsilon^2} \alpha^{-1} = \alpha \varphi_x \alpha^{-1}$, and as before two homomorphisms that agree at the generator agree on $H$; so $(\mathrm{E})$ holds. $\blacksquare$

*Uses.* [[grp.products.equivalent-actions]], [[grp.products.semidirect-isomorphism-criterion]] (part 1), [[grp.homs.aut-of-cyclic]], [[grp.foundations.order-of-power]], [[grp.zoo.z-automorphisms]]; [[tech.change-the-generator]].

*Packaging.* Direct. The lemma is proved prime by prime.

*Where finiteness enters.* In part 2 the exponent $k$ is known only modulo $d$, the order of the image, and it is prime to $d$. The lemma replaces it by an exponent prime to $m$. For infinite $H$ the only exponents that give automorphisms are $\pm 1$, and $k$ need not be congruent to $\pm 1$ modulo $d$.

<!-- unit: kind=proof id=grp.products.unique-nontrivial-action-of-prime.proof-one-subgroup-of-order-p-up-to-conjugacy of=grp.products.unique-nontrivial-action-of-prime check=attacked -->
**Proof of the theorem on an acting group of prime order.**

*Idea.* A non-trivial action of $C_p$ is the choice of a subgroup of order $p$ in $\operatorname{Aut}(N)$ together with a generator of it; the generator does not matter by the theorem on a cyclic acting group.

*Part 1.* Let $\varphi : C_p \to \operatorname{Aut}(N)$ be non-trivial. Its kernel is a subgroup of $C_p$ other than $C_p$, and the order of a subgroup divides $p$ ([[grp.cosets.lagrange]]), so the kernel is trivial: $\varphi$ is injective and its image has order $p$. Since $C_p$ is finite cyclic, parts 1 and 2 of [[grp.products.semidirect-cyclic-acting-group]] say that two homomorphisms from $C_p$ are equivalent if and only if their images are conjugate. So sending the equivalence class of a non-trivial $\varphi$ to the conjugacy class of the subgroup $\varphi(C_p)$ is well defined and injective. It is surjective onto the classes of subgroups of order $p$: if $P \le \operatorname{Aut}(N)$ has order $p$, choose $\gamma \ne \mathrm{id}$ in $P$; then $\gamma$ has order $p$ and generates $P$, and sending a generator of $C_p$ to $\gamma$ defines a homomorphism with image $P$ ([[grp.homs.homs-from-cyclic]]).

*Part 2.* By part 1, if all subgroups of order $p$ are conjugate then any two non-trivial actions are equivalent, and equivalent actions give isomorphic products by [[grp.products.semidirect-isomorphism-criterion]].

*Part 3.* A finite cyclic group has at most one subgroup of each order ([[grp.foundations.subgroups-of-cyclic]]), and an infinite cyclic group has no subgroup of order $p$ at all, since a non-identity power of its generator has infinite order. So in a cyclic $\operatorname{Aut}(N)$ there is at most one subgroup of order $p$. Now let $\operatorname{Aut}(N)$ be finite with cyclic Sylow $p$-subgroups, and let $P, P'$ be subgroups of order $p$. Each lies in a Sylow $p$-subgroup ([[grp.sylow.containment]]), say $P \le S$ and $P' \le S'$, and there is $\gamma$ with $\gamma S \gamma^{-1} = S'$ ([[grp.sylow.conjugacy]]). Then $\gamma P \gamma^{-1}$ and $P'$ are subgroups of order $p$ of the cyclic group $S'$, so they are equal. If $p$ divides $|\operatorname{Aut}(N)|$ and $p^2$ does not, the Sylow $p$-subgroups have order $p$ and are cyclic. $\blacksquare$

*Uses.* [[grp.products.semidirect-cyclic-acting-group]], [[grp.products.semidirect-isomorphism-criterion]], [[grp.homs.homs-from-cyclic]], [[grp.foundations.subgroups-of-cyclic]], [[grp.cosets.lagrange]], [[grp.sylow.containment]], [[grp.sylow.conjugacy]].

*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.inner-action-gives-direct-product.proof-shear-the-complement of=grp.products.inner-action-gives-direct-product check=attacked -->
**Proof A of the theorem on inner actions: shear the complement.**

*Idea.* Inside $G = N \rtimes_\varphi H$ the element $(e, h)$ acts on $\widehat{N}$ as conjugation by $t(h)$. Multiply it on the left by $(t(h)^{-1}, e)$ to cancel that: the elements $(t(h)^{-1}, h)$ commute with $\widehat{N}$, and because $t$ is a homomorphism they form a subgroup. A complement that commutes with $\widehat{N}$ makes the product direct.

*Part 1.* Define $s : H \to G$ by $s(h) = (t(h)^{-1}, h)$, and $K = s(H)$.

*$s$ is an injective homomorphism.* For $h, k \in H$,

$$s(h)\, s(k) = \bigl(t(h)^{-1}\, \varphi_h(t(k)^{-1}),\ hk\bigr) = \bigl(t(h)^{-1}\, t(h)\, t(k)^{-1}\, t(h)^{-1},\ hk\bigr) = \bigl((t(h)\, t(k))^{-1},\ hk\bigr) = \bigl(t(hk)^{-1},\ hk\bigr) = s(hk) ,$$

where the second step is the definition $\varphi_h = c_{t(h)}$ and the fourth uses that $t$ is a homomorphism. It is injective because the second coordinate of $s(h)$ is $h$. So $K$ is a subgroup of $G$ isomorphic to $H$.

*$K$ commutes elementwise with $\widehat{N}$.* For $n \in N$ and $h \in H$,

$$s(h)(n, e) = \bigl(t(h)^{-1}\, \varphi_h(n),\ h\bigr) = \bigl(t(h)^{-1}\, t(h)\, n\, t(h)^{-1},\ h\bigr) = \bigl(n\, t(h)^{-1},\ h\bigr) = (n, e)\, s(h) ,$$

the last step because $(n, e)(m, h) = (n \varphi_e(m), h) = (nm, h)$.

*$K$ is a complement of $\widehat{N}$.* An element of $K \cap \widehat{N}$ is $s(h)$ with second coordinate $e$, so $h = e$ and the element is $s(e) = (e, e)$. And every $(n, h)$ is $(n\, t(h), e)\, s(h)$, since $(n\, t(h), e)(t(h)^{-1}, h) = (n, h)$. So $\widehat{N} K = G$.

*$K$ is normal.* Every element of $G$ is $ak$ with $a \in \widehat{N}$ and $k \in K$. Conjugation by $k$ maps $K$ to itself, and conjugation by $a$ fixes every element of $K$, as $a$ commutes with it. So $gKg^{-1} = K$ for all $g$.

So $\widehat{N}$ and $K$ are normal subgroups of $G$ with $\widehat{N} \cap K = \lbrace e \rbrace$ and $\widehat{N} K = G$. By [[grp.products.internal-direct-product]], $(a, k) \mapsto ak$ is an isomorphism $\widehat{N} \times K \to G$. Composing with the isomorphisms $n \mapsto (n, e)$ and $s$ gives an isomorphism

$$\mu : N \times H \to G, \qquad \mu(n, h) = (n, e)\, s(h) = \bigl(n\, t(h)^{-1},\ h\bigr) .$$

The map $\theta(n, h) = (n\, t(h), h)$ satisfies $\mu(\theta(n, h)) = (n\, t(h)\, t(h)^{-1}, h) = (n, h)$ and $\theta(\mu(n, h)) = (n\, t(h)^{-1} t(h), h) = (n, h)$, so $\theta = \mu^{-1}$ is an isomorphism $G \to N \times H$, and $K = \mu(1 \times H) = \theta^{-1}(1 \times H)$.

*Part 2.* Take $N = H = G$ and $t = \mathrm{id}_G$, a homomorphism. Then $\varphi_h = c_h$ and $\theta(n, h) = (nh, h)$.

*Part 3.* The map $c : N \to \operatorname{Inn}(N)$, $n \mapsto c_n$, is a surjective homomorphism with kernel $Z(N)$ ([[grp.homs.inner-automorphisms]]). If $Z(N) = \lbrace e \rbrace$ it is an isomorphism. If every $\varphi_h$ is inner, $\varphi$ is a homomorphism from $H$ into $\operatorname{Inn}(N)$, and $t = c^{-1} \circ \varphi$ is a homomorphism $H \to N$ with $c_{t(h)} = \varphi_h$. Apply part 1. $\blacksquare$

*Uses.* [[grp.products.semidirect-product]], [[grp.products.internal-direct-product]], [[grp.homs.inner-automorphisms]]; [[tech.shear-the-complement]], [[tech.recognise-a-product-from-inside]].

*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.inner-action-gives-direct-product.proof-map-out-by-the-universal-property of=grp.products.inner-action-gives-direct-product check=attacked -->
**Proof B of part 1 of the theorem on inner actions: build the map on the two factors.**

*Idea.* A homomorphism out of $N \rtimes_\varphi H$ is a pair of homomorphisms on $N$ and on $H$ whose images satisfy the conjugation relation. Send $n$ to $(n, e)$ and $h$ to $(t(h), h)$ in the direct product: the first coordinate of the image of $h$ supplies the conjugation that $\widehat{H}$ performs in the semidirect product.

Define $a : N \to N \times H$, $a(n) = (n, e)$, and $b : H \to N \times H$, $b(h) = (t(h), h)$. Both are homomorphisms into the direct product because each coordinate is a homomorphism; for $b$ this uses that $t$ is one. In the direct product,

$$b(h)\, a(n)\, b(h)^{-1} = \bigl(t(h)\, n\, t(h)^{-1},\ h e h^{-1}\bigr) = \bigl(\varphi_h(n),\ e\bigr) = a\bigl(\varphi_h(n)\bigr) ,$$

which is condition $(\ast)$ of [[grp.products.semidirect-universal-property]]. So there is a homomorphism $\theta : N \rtimes_\varphi H \to N \times H$ with $\theta(n, h) = a(n)\, b(h) = (n\, t(h), h)$. It is a bijection, with inverse $(m, h) \mapsto (m\, t(h)^{-1}, h)$. So $\theta$ is an isomorphism.

The subgroup $1 \times H$ of $N \times H$ is normal and commutes elementwise with $N \times 1$. Its preimage under the isomorphism $\theta$ is $\lbrace (t(h)^{-1}, h) \rbrace = K$, and the preimage of $N \times 1$ is $\widehat{N}$. So $K$ is a normal complement of $\widehat{N}$ that commutes elementwise with it. $\blacksquare$

*Uses.* [[grp.products.semidirect-universal-property]], [[grp.products.direct-product]]; [[tech.define-on-generators-and-check-relations]].

*Packaging.* Direct.

**The two proofs compared.** These are one idea in two packagings: the complement $K$ of Proof A is the preimage of $1 \times H$ under the map of Proof B, and the element $(t(h), h)$ of Proof B is the image of $(e, h)$. Proof B is shorter, because the universal property does the checking of the homomorphism. Proof A shows why the map exists: it finds a second complement inside the group, and it shows at which step a homomorphism is needed. The map $d(h) = t(h)^{-1}$ of Proof A is a crossed homomorphism in the sense of [[grp.products.crossed-homomorphism]], and $K$ is the complement that [[grp.products.complements-and-crossed-homomorphisms]] attaches to it; Exercise 19 shows that a normal complement of $\widehat{N}$ always arises in this way.

<!-- unit: kind=proof id=grp.products.semidirect-isomorphism-converse.proof-move-the-complement-back of=grp.products.semidirect-isomorphism-converse check=attacked -->
**Proof of the converse: move the complement back.**

*Idea.* An isomorphism that respects both factors is a pair $(\alpha, \beta)$, by part 2 of the criterion. For coprime orders $\widehat{N}$ is respected for free, because it is the set of elements whose order divides $|N|$. The image of $\widehat{H}$ is some complement; if it is conjugate to $\widehat{H}$, follow the isomorphism by that conjugation and both factors are respected.

*Part 1.* Let $g \in G'$ with $g\, \theta(\widehat{H})\, g^{-1} = \widehat{H}$, and let $\theta'(u) = g\, \theta(u)\, g^{-1}$. This is the composite of $\theta$ with an inner automorphism of $G'$, so it is an isomorphism $G \to G'$. Since $\widehat{N}$ is normal in $G'$ (part 1 of [[grp.products.semidirect-structure]]), $\theta'(\widehat{N}) = g \widehat{N} g^{-1} = \widehat{N}$. And $\theta'(\widehat{H}) = \widehat{H}$ by the choice of $g$. By part 2 of [[grp.products.semidirect-isomorphism-criterion]], $\theta'(n, h) = (\alpha(n), \beta(h))$ for automorphisms $\alpha$, $\beta$ satisfying $(\mathrm{E})$. So $\varphi \sim \psi$.

*Part 2.* Let $u = (n, h) \in G$ with $u^{|N|} = e$. The projection $\pi : G \to H$, $(n, h) \mapsto h$, is a homomorphism (part 4 of [[grp.products.semidirect-structure]]), so $h^{|N|} = \pi(u)^{|N|} = e$. Also $h^{|H|} = e$ ([[grp.cosets.lagrange]]). As $\gcd(|N|, |H|) = 1$ there are integers $a, b$ with $a|N| + b|H| = 1$, and then $h = (h^{|N|})^a (h^{|H|})^b = e$. So $u \in \widehat{N}$. Conversely every element of $\widehat{N}$, a group of order $|N|$, satisfies $u^{|N|} = e$. So $\widehat{N}$ is the set of solutions of $u^{|N|} = e$ in $G$; the same argument applies in $G'$. An isomorphism $\theta : G \to G'$ maps the solutions of $u^{|N|} = e$ in $G$ bijectively onto those in $G'$, since $\theta(u)^{|N|} = \theta(u^{|N|})$ and $\theta$ is injective. So $\theta(\widehat{N}) = \widehat{N}$.

*Part 3.* If $\varphi \sim \psi$ the products are isomorphic by part 1 of [[grp.products.semidirect-isomorphism-criterion]]; this half needs no hypothesis. For the other half let $\theta : G \to G'$ be an isomorphism. By part 2, $\theta(\widehat{N}) = \widehat{N}$. The subgroup $\theta(\widehat{H})$ is a complement of $\widehat{N}$ in $G'$: $\theta(\widehat{H}) \cap \widehat{N} = \theta(\widehat{H} \cap \widehat{N}) = \lbrace e \rbrace$ and $\widehat{N}\, \theta(\widehat{H}) = \theta(\widehat{N} \widehat{H}) = \theta(G) = G'$, using that $\theta$ is a bijective homomorphism and that $\widehat{H}$ is a complement of $\widehat{N}$ in $G$ (part 3 of [[grp.products.semidirect-structure]]). By hypothesis all complements of $\widehat{N}$ in $G'$ are conjugate, and $\widehat{H}$ is one of them; so $\theta(\widehat{H})$ is conjugate to $\widehat{H}$. Part 1 gives $\varphi \sim \psi$.

*Part 4.* Let $|H| = p^k$ with $p$ prime. If $k = 0$, the only complement of $\widehat{N} = G'$ is the trivial subgroup. Let $k \ge 1$; then $p$ does not divide $|N|$, by coprimality. A complement $C$ of $\widehat{N}$ in $G'$ is isomorphic to $G'/\widehat{N} \cong H$ ([[grp.products.complements-are-isomorphic]]), so $|C| = p^k$, while $|G'| = |N|\, p^k$ with $p$ not dividing $|N|$. So the complements are Sylow $p$-subgroups of $G'$, and any two Sylow $p$-subgroups are conjugate ([[grp.sylow.conjugacy]]). $\blacksquare$

*Uses.* [[grp.products.semidirect-isomorphism-criterion]] (both parts), [[grp.products.semidirect-structure]], [[grp.products.complement]], [[grp.products.complements-are-isomorphic]], [[grp.cosets.lagrange]], [[grp.sylow.conjugacy]]; [[tech.show-normal-by-uniqueness]] for part 2.

*Packaging.* Direct.

*Only one proof is given.* The statement has one natural idea, and the two things it needs (a copy of $N$ that every isomorphism respects, and conjugate complements) are needed separately. Part 1 is stated without coprimality so that it can be used when the two are obtained in another way. The argument of [[grp.products.false-conjugate-images-infinite-cyclic]] is a variant: there $\widehat{N}$ is the set of elements of finite order, and the image of the generator of $\widehat{H}$ is followed directly.

<!-- unit: kind=proof id=grp.products.count-semidirect-products.proof-orbits-onto-isomorphism-classes of=grp.products.count-semidirect-products check=attacked -->
**Proof of the counting theorem.**

*Idea.* The criterion says that the isomorphism class is constant on orbits; the converse says that different orbits give different classes; for cyclic $H$ an orbit is named by the conjugacy class of the image.

*Part 1.* If $\varphi$ and $\psi$ are in one orbit they are equivalent ([[grp.products.equivalent-actions]]), so $N \rtimes_\varphi H \cong N \rtimes_\psi H$ by part 1 of [[grp.products.semidirect-isomorphism-criterion]]. So the isomorphism class of $N \rtimes_\varphi H$ depends only on the orbit of $\varphi$, and the map is well defined. It is surjective because every group considered is $N \rtimes_\varphi H$ for some $\varphi$.

*Part 2.* Under the hypotheses, if $N \rtimes_\varphi H \cong N \rtimes_\psi H$ then $\varphi \sim \psi$ by parts 3 and 4 of [[grp.products.semidirect-isomorphism-converse]], so $\varphi$ and $\psi$ are in one orbit. So the map of part 1 is injective.

*Part 3.* Let $H = \langle x \rangle$ have order $m$. For each $\varphi$ the image $\varphi(H) = \langle \varphi_x \rangle$ is cyclic, and its order, the order of $\varphi_x$, divides $m$ because $\varphi_x^{\,m} = \varphi_{x^m} = \mathrm{id}$. By part 1 of [[grp.products.semidirect-cyclic-acting-group]] the conjugacy class of $\varphi(H)$ depends only on the orbit of $\varphi$, and by part 2 two homomorphisms with conjugate images are in one orbit. So the map from orbits to conjugacy classes is well defined and injective. It is surjective: if $C = \langle \gamma \rangle \le \operatorname{Aut}(N)$ has order dividing $m$, then $\gamma^m = \mathrm{id}$, and $x \mapsto \gamma$ defines a homomorphism $H \to \operatorname{Aut}(N)$ with image $C$ ([[grp.homs.homs-from-cyclic]]). $\blacksquare$

*Uses.* [[grp.products.equivalent-actions]], [[grp.products.semidirect-isomorphism-criterion]], [[grp.products.semidirect-isomorphism-converse]], [[grp.products.semidirect-cyclic-acting-group]], [[grp.homs.homs-from-cyclic]]; [[tech.classify-actions-up-to-equivalence]].

*Packaging.* Direct.

## Examples and false neighbours

<!-- unit: kind=example id=grp.products.eg-c5-by-c4-actions check=attacked,script -->
**Example ($C_5 \rtimes C_4$: four actions, three groups).** The automorphisms of $\mathbb{Z}/5$ are the multiplications by $1, 2, 3, 4$ ([[grp.homs.aut-of-cyclic]]), and each of these has order dividing $4$, since $2^2 = 4$, $2^3 \equiv 3$, $2^4 \equiv 1 \pmod 5$. A homomorphism $\mathbb{Z}/4 \to \operatorname{Aut}(\mathbb{Z}/5)$ may send the generator $1$ to any of them ([[grp.homs.homs-from-cyclic]]). So there are four actions, with multipliers $t = 1, 2, 3, 4$.

*Orbits.* $\operatorname{Aut}(\mathbb{Z}/5)$ is abelian, so conjugating by $\alpha$ changes nothing. The automorphisms of $\mathbb{Z}/4$ are $j \mapsto j$ and $j \mapsto 3j$. Write $t_\varphi$ and $t_\psi$ for the multipliers of two actions. Relation $(\mathrm{E})$ with $\alpha = \mathrm{id}$ and $\beta(j) = 3j$, taken at $h = 1$, reads $\psi_3 = \varphi_1$, that is $t_\psi^{\,3} = t_\varphi$. Since $3^3 = 27 \equiv 2$, the multipliers $2$ and $3$ are in one orbit; $1^3 = 1$ and $4^3 = 64 \equiv 4$ are alone. The orbits are $\lbrace 1 \rbrace$, $\lbrace 2, 3 \rbrace$, $\lbrace 4 \rbrace$, which agrees with part 3 of [[grp.products.count-semidirect-products]]: the cyclic group $(\mathbb{Z}/5)^\times$ of order $4$ has three subgroups, $\lbrace 1 \rbrace$, $\lbrace 1, 4 \rbrace$ and the whole group, and $2$ and $3$ are the two generators of the whole group.

*The groups.* By part 1 of the criterion, $(x, j) \mapsto (x, 3j)$ is an isomorphism $C_5 \rtimes_2 C_4 \to C_5 \rtimes_3 C_4$. The orders $5$ and $4$ are coprime and $4$ is a prime power, so by part 2 of [[grp.products.count-semidirect-products]] the three orbits give three groups, no two isomorphic. They can also be told apart by hand, using [[grp.products.semidirect-centre]]: $(x, j)$ is central exactly when $t x = x$ and $t^j = 1$.

- $t = 1$: the direct product $C_5 \times C_4 \cong C_{20}$, abelian.
- $t = 4 \equiv -1$: the centre is $\lbrace (0, 0), (0, 2) \rbrace$, of order $2$. The element $a = (1, 2)$ has order $10$, the element $b = (0, 1)$ satisfies $b^2 = (0, 2) = a^5$ and $b a b^{-1} = a^{-1}$, so this is the dicyclic group of order $20$ ([[grp.zoo.dicn-uniqueness]]).
- $t = 2$ or $3$: the centre is trivial. This is the group of maps $x \mapsto ax + b$ of $\mathbb{Z}/5$, the Frobenius group of order $20$ ([[grp.zoo.f20]], [[grp.products.eg-order-20-affine]]).

The orders of the centres, $20$, $2$ and $1$, confirm that the three are different.

<!-- unit: kind=example id=grp.products.eg-c3-squared-by-c2 check=attacked,script -->
**Example ($(C_3 \times C_3) \rtimes C_2$: three groups).** Write $N = \mathbb{F}_3^2$, so that $\operatorname{Aut}(N) = GL_2(\mathbb{F}_3)$ ([[grp.products.aut-of-elementary-abelian]]). A homomorphism $C_2 \to GL_2(\mathbb{F}_3)$ sends the generator to a matrix $A$ with $A^2 = I$. By part 1 of [[grp.products.unique-nontrivial-action-of-prime]] the non-trivial actions, up to equivalence, are the conjugacy classes of subgroups of order $2$, that is, of matrices of order $2$.

If $A^2 = I$ then $(A - I)(A + I) = 0$. For a vector $v$ put $v_+ = 2(v + Av)$ and $v_- = 2(v - Av)$ (here $2 = 2^{-1}$ in $\mathbb{F}_3$); then $v = v_+ + v_-$, $A v_+ = v_+$ and $A v_- = -v_-$. So the plane is the sum of the eigenspaces for $1$ and $-1$, which meet only in $0$, and $A$ is diagonal in a basis of eigenvectors: $A$ is conjugate to $I$, to $-I$ or to $\operatorname{diag}(1, -1)$, according to the dimensions of the two eigenspaces. These three are not conjugate to each other (conjugate matrices have eigenspaces of the same dimensions). So there are two classes of matrices of order $2$: the class of $-I$, with one member, and the class of $\operatorname{diag}(1, -1)$. The script counts $13$ matrices of order $2$ in $GL_2(\mathbb{F}_3)$, so the second class has $12$ members.

Three orbits, and $9$ and $2$ are coprime with $2$ prime: by [[grp.products.count-semidirect-products]] there are exactly three groups of the form $(C_3 \times C_3) \rtimes C_2$.

- $A = I$: $C_3 \times C_3 \times C_2 \cong C_3 \times C_6$, abelian.
- $A = -I$: the generator of $C_2$ inverts every element of $N$. This is the generalised dihedral group of $C_3 \times C_3$ ([[grp.products.generalised-dihedral]]): all $9$ elements outside $\widehat{N}$ are involutions, and the centre is trivial.
- $A = \operatorname{diag}(1, -1)$: the first coordinate is fixed and the second inverted. The group is $C_3 \times (C_3 \rtimes_{-1} C_2) \cong C_3 \times S_3$, with centre of order $3$ and $3$ involutions.

<!-- unit: kind=example id=grp.products.eg-a4-and-dic3 check=attacked,script -->
**Example (one non-trivial form: $V_4 \rtimes C_3$ and $C_3 \rtimes C_4$).** $\operatorname{Aut}(V_4) \cong S_3$ ([[grp.homs.aut-of-v4]]) has exactly one subgroup of order $3$. By [[grp.products.unique-nontrivial-action-of-prime]] all non-trivial products $V_4 \rtimes C_3$ are isomorphic; the group is $A_4$ ([[grp.products.eg-a4]]). There are two non-trivial homomorphisms $C_3 \to S_3$, sending the generator to one $3$-cycle or to the other, and they differ by the inversion of $C_3$. With the trivial action there is also $V_4 \times C_3 \cong C_6 \times C_2$; so there are two groups $V_4 \rtimes C_3$.

$\operatorname{Aut}(C_3) = \lbrace \pm 1 \rbrace$, and a homomorphism $C_4 \to \lbrace \pm 1 \rbrace$ sends the generator to $1$ or to $-1$. So there is one non-trivial product $C_3 \rtimes_{-1} C_4$. Here the action is not injective: its kernel is the subgroup of order $2$ of $C_4$. The element $a = (1, 2)$ has order $6$, and $b = (0, 1)$ has $b^2 = (0, 2) = a^3$ and $b a b^{-1} = a^{-1}$, so this is the dicyclic group of order $12$ ([[grp.zoo.dicn-uniqueness]]); it has one involution and six elements of order $4$. With the trivial action there is $C_{12}$.

<!-- unit: kind=example id=grp.products.eg-d4-from-two-normal-factors check=attacked,script -->
**Example (the same group from different $N$).** The criterion and the counting theorem compare actions on one fixed pair $(N, H)$. They say nothing about a group that splits in two ways with different normal factors. The group $D_4$ is $C_4 \rtimes_{-1} C_2$ (rotations by a reflection) and also $V_4 \rtimes C_2$, with $C_2$ swapping two generators of $V_4$ ([[grp.products.eg-d4-two-ways]]). Concretely, in $V_4 \rtimes C_2$ with $V_4 = \mathbb{F}_2^2$ and the swap of coordinates, the element $r = ((1, 0), 1)$ has $r^2 = ((1, 0) + (0, 1), 0) = ((1, 1), 0)$, so $r$ has order $4$, and $s = ((0, 0), 1)$ satisfies $s r s^{-1} = ((0, 1), 1) = r^{-1}$; sending the generator of $C_4$ to $r$ and that of $C_2$ to $s$ is an isomorphism $C_4 \rtimes_{-1} C_2 \to V_4 \rtimes C_2$, as the script confirms. So a list of groups of a given order made by running over several pairs $(N, H)$ must be checked for repeats between different pairs; within one pair, distinct orbits rule out isomorphism under the hypotheses of part 2 of the counting theorem.

<!-- unit: kind=example id=grp.products.eg-group-acting-on-itself-by-conjugation check=attacked,script -->
**Example ($G \rtimes G$ under conjugation; the holomorph of $S_3$).** For any group $G$, part 2 of [[grp.products.inner-action-gives-direct-product]] gives $G \rtimes G \cong G \times G$ when $G$ acts on itself by conjugation. For abelian $G$ this is empty, since conjugation is then the trivial action. For $G = S_3$ the action is injective, because $Z(S_3)$ is trivial, and every automorphism of $S_3$ is a conjugation ([[grp.homs.aut-of-s3]]); so $h \mapsto c_h$ is an isomorphism $S_3 \to \operatorname{Aut}(S_3)$, and $S_3 \rtimes S_3$ under conjugation is the holomorph of $S_3$ with its second factor relabelled ([[grp.products.holomorph]], [[grp.products.semidirect-relabel-factors]]). So $\operatorname{Hol}(S_3) \cong S_3 \times S_3$, which is the case $G = S_3$ of [[grp.products.holomorph-of-complete-group]]. Under $(n, h) \mapsto (nh, h)$ the complement $\widehat{H} = \lbrace (e, h) \rbrace$ goes to the diagonal $\lbrace (h, h) \rbrace$ of $G \times G$, and the complement that commutes with $\widehat{N}$ is $\lbrace (h^{-1}, h) \rbrace$.

<!-- unit: kind=false-statement id=grp.products.false-isomorphic-forces-equivalent-actions check=attacked,script -->
**False: "if $N \rtimes_\varphi H \cong N \rtimes_\psi H$ then $\varphi \sim \psi$; in particular a non-trivial action never gives the direct product"** (the converse of the criterion, with no hypothesis on the orders).

*Why it is tempting.* The action can be read off from the group as conjugation of $\widehat{H}$ on $\widehat{N}$ (part 5 of [[grp.products.semidirect-structure]]), so it seems that the group remembers the action. And the product with trivial action is the only one in which $\widehat{H}$ is normal.

*Witness.* $N = S_3$, $H = \lbrace e, c \rbrace$ of order $2$, $\varphi_c$ = conjugation by the transposition $\tau = (1\,2)$, and $\psi$ trivial. The map $t : H \to S_3$ with $t(c) = \tau$ is a homomorphism, since $\tau^2 = e$. By [[grp.products.inner-action-gives-direct-product]], $(n, h) \mapsto (n\, t(h), h)$ is an isomorphism $S_3 \rtimes_\varphi C_2 \to S_3 \times C_2 = S_3 \rtimes_\psi C_2$. But $\varphi \not\sim \psi$: the trivial action is equivalent only to itself, because $\alpha \circ \mathrm{id} \circ \alpha^{-1} = \mathrm{id}$, and $\varphi_c \ne \mathrm{id}$ because $\tau$ is not central. The same is seen from the kernels: $\ker \varphi$ is trivial and $\ker \psi = H$. (This witness is Exercise 10(b) of [[lesson.grp.products.semidirect-product]].)

*Order $12$ is the smallest possible.* Suppose $|N|\,|H| \le 11$ and $H$ has two inequivalent actions on $N$. Then $|N| \ge 3$, as groups of order $1$ or $2$ have no automorphism but the identity, and $|H| \ge 2$; so $(|N|, |H|)$ is $(3, 2)$, $(3, 3)$, $(4, 2)$ or $(5, 2)$. For $N = C_3$, $C_4$ or $C_5$ with $H = C_2$, $\operatorname{Aut}(N)$ is cyclic of even order and has one element of order $2$: two actions. For $N = C_3$, $H = C_3$ there is only the trivial action, as $\operatorname{Aut}(C_3)$ has order $2$. For $N = V_4$, $H = C_2$ there are the trivial action and three others, sending the generator to one of the three elements of order $2$ of $\operatorname{Aut}(V_4) \cong S_3$; these three are conjugate, so there are two orbits. In every case there are at most two orbits, the trivial one, whose product is abelian, and one other, whose product is not abelian ([[grp.products.semidirect-abelian-iff]]). So below order $12$ inequivalent actions give non-isomorphic groups.

*Where the argument fails.* The group remembers the action of a *given* complement. An isomorphism may send $\widehat{H}$ to a different complement, and different complements can act differently: in $S_3 \times C_2$ the complement $1 \times C_2$ acts as the identity and the complement $\lbrace (e, e), (\tau, c) \rbrace$ acts as conjugation by $\tau$. These two complements are not conjugate (the first is normal). In the proof of [[grp.products.semidirect-isomorphism-converse]] this is the step "all complements are conjugate", which is where coprimality is used; here $|N| = 6$ and $|H| = 2$ are not coprime.

<!-- unit: kind=false-statement id=grp.products.false-same-image-same-product check=attacked,script -->
**False: "two actions of $H$ on $N$ with the same image in $\operatorname{Aut}(N)$ give isomorphic semidirect products"** (part 2 of [[grp.products.semidirect-cyclic-acting-group]] with "cyclic" dropped).

*Why it is tempting.* For finite cyclic $H$ it is true, and the image is what one sees of the action from inside $\operatorname{Aut}(N)$.

*Witness.* $N = \mathbb{Z}/3$ and $H = \langle u \rangle \times \langle v \rangle \cong C_4 \times C_2$, with $u$ of order $4$ and $v$ of order $2$. Let $\varphi$ send $u \mapsto -1$, $v \mapsto 1$, and let $\psi$ send $u \mapsto 1$, $v \mapsto -1$. Both have image $\lbrace \pm 1 \rbrace = \operatorname{Aut}(\mathbb{Z}/3)$. Write an element of either product as $(x, u^i v^j)$. Its square is

$$\bigl(x + (-1)^i x,\ u^{2i}\bigr) \ \text{ for } \varphi, \qquad \bigl(x + (-1)^j x,\ u^{2i}\bigr) \ \text{ for } \psi .$$

For the square to be the identity, $i$ must be even. For $\varphi$ that makes the first coordinate $2x$, which is $0$ only for $x = 0$: the elements with square $e$ are $(0, u^i v^j)$ with $i \in \lbrace 0, 2 \rbrace$, $j \in \lbrace 0, 1 \rbrace$, four of them, so there are $3$ involutions. For $\psi$: if $j = 0$ again $x = 0$, giving two elements; if $j = 1$ the first coordinate is $0$ for every $x$, giving $3 \cdot 2 = 6$ elements; so there are $8 - 1 = 7$ involutions. The groups are not isomorphic. They are $(C_3 \rtimes_{-1} C_4) \times C_2$, the dicyclic group of order $12$ times $C_2$, and $(C_3 \rtimes_{-1} C_2) \times C_4 \cong S_3 \times C_4$.

*Order $24$ is the smallest possible.* By part 2 of [[grp.products.semidirect-cyclic-acting-group]] a witness of finite order needs a non-cyclic $H$, and it needs $|N| \ge 3$. Two actions with the same image and both injective are equivalent: $\beta = \psi^{-1} \circ \varphi$ is then an automorphism of $H$ with $\psi \circ \beta = \varphi$. If $H = V_4$, a non-injective, non-trivial action has kernel of order $2$ and image of order $2$; the automorphisms of $V_4$ permute its three subgroups of order $2$ transitively ([[grp.homs.aut-of-v4]]), so some $\beta$ carries $\ker \varphi$ to $\ker \psi$, and then $\psi \circ \beta$ and $\varphi$ are two homomorphisms with the same kernel of index $2$ and the same image of order $2$, hence equal. If $H = S_3$, a non-injective non-trivial action has kernel $A_3$, the only normal subgroup other than the trivial one and $S_3$, and image of order $2$, and again two such actions with the same image are equal. The non-cyclic groups of order less than $8$ are $V_4$ and $S_3$. So $|H| \ge 8$ and $|N|\,|H| \ge 24$.

*Where the argument fails.* Proof of part 2: "a homomorphism is fixed by its value at $x$." With two generators, the same image can be reached with different kernels. Here $\ker \varphi = \langle u^2, v \rangle \cong V_4$ and $\ker \psi = \langle u \rangle \cong C_4$ are not isomorphic, so no automorphism of $H$ carries one to the other, and $\varphi \not\sim \psi$ by [[grp.products.equivalent-actions]]. (The orders $3$ and $8$ are coprime and $8$ is a prime power, so [[grp.products.semidirect-isomorphism-converse]] also shows the groups differ.) A third action, $u \mapsto -1$, $v \mapsto -1$, has kernel $\langle uv \rangle \cong C_4$ and is equivalent to $\psi$ by the automorphism $u \mapsto uv$, $v \mapsto v$; so $C_3 \rtimes (C_4 \times C_2)$ has three non-trivial actions and two non-abelian forms.

<!-- unit: kind=false-statement id=grp.products.false-isomorphic-images-same-product check=attacked,script -->
**False: "if $H$ is finite cyclic and $\varphi(H)$, $\psi(H)$ are isomorphic subgroups of $\operatorname{Aut}(N)$, then $N \rtimes_\varphi H \cong N \rtimes_\psi H$"** (part 2 of [[grp.products.semidirect-cyclic-acting-group]] with "conjugate" weakened to "isomorphic").

*Why it is tempting.* For $N = C_q$ with $q$ prime the automorphism group is cyclic, where two subgroups of the same order are equal; so in the first examples one meets, the order of the multiplier is all that matters.

*Witness.* Case 2 of the pair: $C_8 \rtimes_t C_2$ for $t = 3, 5, 7$. The three images $\lbrace 1, 3 \rbrace$, $\lbrace 1, 5 \rbrace$, $\lbrace 1, 7 \rbrace$ are subgroups of order $2$ of $(\mathbb{Z}/8)^\times$, isomorphic to each other. The groups have $5$, $3$ and $9$ involutions. They are the semidihedral group of order $16$, the modular group of order $16$ and the dihedral group $D_8$ ([[grp.pgroups.dihedral-quaternion-semidihedral]], [[grp.pgroups.modular-group]]). The same three groups are the witness of [[grp.products.false-multiplier-order-determines-group]].

*Order $16$ is the smallest possible.* A witness needs two cyclic subgroups of $\operatorname{Aut}(N)$ of the same order that are not conjugate. If $|N| \le 7$ then $N$ is cyclic, $V_4$ or $S_3$, and $\operatorname{Aut}(N)$ is cyclic ([[grp.homs.aut-of-cyclic]]: the unit groups of $\mathbb{Z}/n$ for $n \le 7$ have orders $1, 1, 2, 2, 4, 2, 6$ and are cyclic) or isomorphic to $S_3$ ([[grp.homs.aut-of-v4]], [[grp.homs.aut-of-s3]]). In a cyclic group two subgroups of the same order are equal, and in $S_3$ the three subgroups of order $2$ are conjugate and there is one subgroup of order $3$. So $|N| \ge 8$, and with $|H| \ge 2$ the order is at least $16$.

*Where the argument fails.* Proof of part 2: "conjugation by $\alpha$ carries $\varphi_x$ to a generator of $\psi(H)$." An isomorphism between the two images need not be conjugation by an element of $\operatorname{Aut}(N)$. In the abelian group $(\mathbb{Z}/8)^\times$ conjugation is the identity, so different subgroups are never conjugate.

<!-- unit: kind=false-statement id=grp.products.false-conjugate-images-infinite-cyclic check=attacked -->
**False: "if $H$ is cyclic and $\varphi(H) = \psi(H)$, then $N \rtimes_\varphi H \cong N \rtimes_\psi H$"** (part 2 of [[grp.products.semidirect-cyclic-acting-group]] with "finite" dropped).

*Why it is tempting.* The proof for finite $H$ seems to use only that a cyclic group has many generators.

*Witness.* $N = \mathbb{Z}/11$ and $H = \mathbb{Z}$, with generator $x = 1$. Modulo $11$ the powers of $4$ are $4, 5, 9, 3, 1$, so $4$ has order $5$ and $5 = 4^2$ generates the same subgroup $\lbrace 1, 3, 4, 5, 9 \rbrace$ of $(\mathbb{Z}/11)^\times$. Let $\varphi_x$ be multiplication by $4$ and $\psi_x$ multiplication by $5$. Then $\varphi(H) = \psi(H)$. Write $G = N \rtimes_\varphi H$ and $G' = N \rtimes_\psi H$, and suppose $\theta : G \to G'$ is an isomorphism.

An element $(n, j)$ with $j \ne 0$ has infinite order, because its image $j$ under the projection to $\mathbb{Z}$ has. So in both groups $\widehat{N}$ is the set of elements of finite order, and $\theta(\widehat{N}) = \widehat{N}$; say $\theta(n, 0) = (\alpha(n), 0)$ with $\alpha \in \operatorname{Aut}(N)$. Then $\theta$ induces an isomorphism $G/\widehat{N} \to G'/\widehat{N}$ of infinite cyclic groups, which sends a generator to a generator; so $\theta(0, 1) = (n_0, \varepsilon)$ with $\varepsilon = \pm 1$ and some $n_0 \in N$. Apply $\theta$ to $(0, 1)(n, 0)(0, 1)^{-1} = (\varphi_x(n), 0)$. Since $N$ is abelian, conjugation by $(n_0, \varepsilon)$ acts on $\widehat{N}$ as $\psi_x^{\,\varepsilon}$: indeed $(n_0, \varepsilon) = (n_0, 0)(0, \varepsilon)$, and $(n_0, 0)$ commutes with $\widehat{N}$. So $\psi_x^{\,\varepsilon}(\alpha(n)) = \alpha(\varphi_x(n))$ for all $n$, that is $\psi_x^{\,\varepsilon} = \alpha \varphi_x \alpha^{-1} = \varphi_x$, the last because $\operatorname{Aut}(\mathbb{Z}/11)$ is abelian. So $4 \equiv 5$ or $4 \equiv 5^{-1} = 9 \pmod{11}$. Neither holds. So $G \not\cong G'$.

*Where the argument fails.* The lemma on lifting units. Here $\psi_x^{\,k} = \varphi_x$ needs $k \equiv 3 \pmod 5$ (as $5^3 = 125 \equiv 4$), and the exponent must also give an automorphism of $H$. For $H$ of finite order $m$ the lemma finds such a $k$ prime to $m$; for $H = \mathbb{Z}$ only $k = \pm 1$ gives an automorphism, and $\pm 1 \not\equiv 3 \pmod 5$. Part 3 of the theorem is what remains true. The same argument applies to any finite cyclic $N$ and two multipliers that generate the same subgroup of units but are neither equal nor inverse to each other; such pairs exist when that subgroup has more than two generators, that is, when its order is $5$ or at least $7$.

<!-- unit: kind=false-statement id=grp.products.false-inner-action-gives-direct-product check=attacked,script -->
**False: "if every $\varphi_h$ is an inner automorphism of $N$, then $N \rtimes_\varphi H \cong N \times H$"** ([[grp.products.inner-action-gives-direct-product]] with the homomorphism $t$ dropped).

*Why it is tempting.* Each $\varphi_h$ is $c_{n}$ for some $n \in N$, so it looks as if $H$ could be absorbed into $N$ one element at a time.

*Witness.* $N = Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ and $H = \lbrace e, c \rbrace$ of order $2$, with $\varphi_c = c_i$, conjugation by $i$. This is a homomorphism, because $c_i \circ c_i = c_{i^2} = c_{-1}$ is the identity ($-1$ is central). In $Q_8 \rtimes_\varphi C_2$,

$$(q, c)^2 = \bigl(q \cdot i q i^{-1},\ e\bigr) ,$$

which is the identity exactly when $i q i^{-1} = q^{-1}$. That holds for $q = \pm 1$, fails for $q = \pm i$ (then $i q i^{-1} = q \ne q^{-1}$), and holds for $q = \pm j, \pm k$, since $i j i^{-1} = -j = j^{-1}$ and $i k i^{-1} = -k = k^{-1}$. So there are $6$ involutions outside $\widehat{N}$ and one, $(-1, e)$, inside: $7$ in all. In $Q_8 \times C_2$ an element $(q, h)$ has square $(q^2, e)$, which is the identity only for $q = \pm 1$: $3$ involutions. The groups are not isomorphic.

*Where the argument fails.* Part 1 of the proof, where $s(h) s(k) = s(hk)$ uses that $t$ is a homomorphism. The elements $n$ with $c_n = c_i$ are $i$ and $-i$, both of order $4$, so no homomorphism $t : C_2 \to Q_8$ has $c_{t(c)} = c_i$. The sheared element $(i^{-1}, c)$ still commutes with $\widehat{N}$, but its square is $(i^{-1} \cdot i\, i^{-1} i^{-1}, e) = (i^{-2}, e) = (-1, e)$: it generates a cyclic group of order $4$ that meets $\widehat{N}$ in $\lbrace (\pm 1, e) \rbrace$, not a complement. The sheared element and $\widehat{N}$ generate the whole group, since the sheared element projects onto $c$. Thus the group is a central product of $Q_8$ and $C_4$ in the sense of [[grp.products.central-product]]. When $Z(N)$ is trivial this cannot happen (part 3 of the theorem).

## Exercises

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each pair $(N, H)$ below, list the homomorphisms $H \to \operatorname{Aut}(N)$ by their multipliers, sort them into equivalence classes, and say how many groups $N \rtimes H$ there are up to isomorphism.

(a) $(C_7, C_3)$. (b) $(C_{13}, C_3)$. (c) $(C_9, C_3)$. (d) $(C_4, C_4)$.

<details>
<summary>Solution</summary>

In each case $N = \mathbb{Z}/n$ and $H = \mathbb{Z}/m$ are cyclic. An action is a multiplier $t$, a unit modulo $n$ with $t^m \equiv 1$ ([[grp.homs.aut-of-cyclic]], [[grp.homs.homs-from-cyclic]]). $\operatorname{Aut}(N)$ is abelian, so conjugation by $\alpha$ does nothing, and by part 3 of [[grp.products.count-semidirect-products]] two multipliers are equivalent exactly when they generate the same subgroup of $(\mathbb{Z}/n)^\times$.

(a) The cubes: $2^3 = 8 \equiv 1$ and $4^3 = 64 \equiv 1 \pmod 7$, while $3^3 \equiv 6$, $5^3 \equiv 6$, $6^3 \equiv 6$. Multipliers $1, 2, 4$. Classes $\lbrace 1 \rbrace$ and $\lbrace 2, 4 \rbrace$, since $4 = 2^2$. Two groups: $C_{21}$ and a non-abelian group of order $21$ ([[grp.products.eg-order-21]]).

(b) Modulo $13$: $3^3 = 27 \equiv 1$ and $9 = 3^2$. A cyclic group of order $12$ has exactly three elements of order dividing $3$, so the multipliers are $1, 3, 9$. Classes $\lbrace 1 \rbrace$, $\lbrace 3, 9 \rbrace$. Two groups: $C_{39}$ and a non-abelian group of order $39$.

(c) Modulo $9$ the units are $1, 2, 4, 5, 7, 8$, a group of order $6$; $4^3 = 64 \equiv 1$ and $4^2 = 16 \equiv 7$. Multipliers $1, 4, 7$. Classes $\lbrace 1 \rbrace$, $\lbrace 4, 7 \rbrace$. Two groups: $C_9 \times C_3$ and a non-abelian group of order $27$.

(d) The units modulo $4$ are $1, 3$, and $3^4 \equiv 1$. Multipliers $1, 3$, in two classes. Two groups: $C_4 \times C_4$ and the non-abelian $C_4 \rtimes_3 C_4$ ([[grp.products.eg-c4-by-c4]]).

In each case the two groups are different because one is abelian and the other is not ([[grp.products.semidirect-abelian-iff]]). In (c) and (d) the orders of $N$ and $H$ are not coprime, so the converse theorem is not available, and it is not needed.

**Techniques.** [[tech.classify-actions-up-to-equivalence]]; [[tech.change-the-generator]] identifies $t$ with $t^2$ in (a), (b), (c).

**Where else.** [[grp.products.nonabelian-group-of-order-pq]] treats (a) and (b) for all pairs of primes; [[grp.products.order-p-cubed-as-semidirect]] takes up the group in (c).

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** (a) Find all integers $t$ modulo $13$ with $t^4 \equiv 1$. (b) How many groups $C_{13} \rtimes C_4$ are there up to isomorphism? (c) Give an explicit isomorphism between two of the products $C_{13} \rtimes_t C_4$ with different multipliers.

<details>
<summary>Solution</summary>

(a) $5^2 = 25 \equiv -1 \pmod{13}$, so $5$ has order $4$, and its powers are $5, 12, 8, 1$. The unit group modulo $13$ is cyclic of order $12$ and so has exactly four elements of order dividing $4$. So $t \in \lbrace 1, 5, 8, 12 \rbrace$.

(b) The subgroups generated are $\lbrace 1 \rbrace$, $\lbrace 1, 12 \rbrace$, and $\lbrace 1, 5, 12, 8 \rbrace$ for both $5$ and $8$. By part 3 of [[grp.products.count-semidirect-products]] there are three equivalence classes of actions: $\lbrace 1 \rbrace$, $\lbrace 12 \rbrace$, $\lbrace 5, 8 \rbrace$. The orders $13$ and $4$ are coprime and $4$ is a prime power, so by part 2 there are exactly three groups. (By hand: for $t = 1$ the group is abelian; by [[grp.products.semidirect-centre]] the centre has order $2$ for $t = 12$, namely $\lbrace (0, 0), (0, 2) \rbrace$, and order $1$ for $t = 5$.)

(c) $5 \cdot 8 = 40 \equiv 1$, so $8 = 5^{-1}$. Take $\alpha = \mathrm{id}$ and $\beta(j) = -j$. With $\varphi$ of multiplier $5$ and $\psi$ of multiplier $8$, $\psi_{\beta(j)} = 8^{-j} = 5^{j} = \varphi_j$, which is $(\mathrm{E})$. So $(x, j) \mapsto (x, -j)$ is an isomorphism $C_{13} \rtimes_5 C_4 \to C_{13} \rtimes_8 C_4$, by part 1 of [[grp.products.semidirect-isomorphism-criterion]].

**Techniques.** [[tech.classify-actions-up-to-equivalence]], [[tech.change-the-generator]].

**Where else.** The same three-way split for $C_5 \rtimes C_4$ is [[grp.products.eg-c5-by-c4-actions]]; for $C_p \rtimes C_4$ in general see [[grp.classification.order-4p]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** For each pair of groups decide whether they are isomorphic. If they are, give an isomorphism; if not, give a property that tells them apart.

(a) $C_9 \rtimes_4 C_3$ and $C_9 \rtimes_7 C_3$.
(b) $C_{15} \rtimes_4 C_2$ and $C_{15} \rtimes_{11} C_2$.
(c) $C_{16} \rtimes_7 C_2$ and $C_{16} \rtimes_9 C_2$.
(d) $C_7 \rtimes_2 C_6$ and $C_7 \rtimes_4 C_6$.

<details>
<summary>Solution</summary>

(a) Isomorphic. $7 \equiv 4^2 \pmod 9$, so with $\psi$ of multiplier $7$ and $\varphi$ of multiplier $4$ we need $\beta(j) = kj$ with $7^k \equiv 4$; $7^2 = 49 \equiv 4$, so $k = 2$. The map $(x, j) \mapsto (x, 2j)$ is an isomorphism $C_9 \rtimes_4 C_3 \to C_9 \rtimes_7 C_3$.

(b) Not isomorphic. By [[grp.products.semidirect-centre]], with $N$ abelian and $t \ne 1$ of order $2$, the centre of $C_{15} \rtimes_t C_2$ is $\lbrace (x, 0) : tx = x \rbrace$, of order $\gcd(15, t - 1)$: that is $\gcd(15, 3) = 3$ for $t = 4$ and $\gcd(15, 10) = 5$ for $t = 11$. (The groups are $C_3 \times D_5$ and $C_5 \times S_3$.)

(c) Not isomorphic. $(x, 1)^2 = ((1 + t)x, 0)$. For $t = 7$ this is $8x$, which is $0$ modulo $16$ exactly for the $8$ even values of $x$. For $t = 9$ it is $10x$, which is $0$ modulo $16$ only for $x = 0, 8$. Each group has one more involution, $(8, 0)$, inside $\widehat{N}$. So the groups have $9$ and $3$ involutions.

(d) Isomorphic. Modulo $7$, $2$ and $4$ generate the same subgroup $\lbrace 1, 2, 4 \rbrace$. We need $k$ prime to $6$ with $4^k \equiv 2$; as $4$ has order $3$ and $4^2 \equiv 2$, any $k \equiv 2 \pmod 3$ works, and $k = 5$ is prime to $6$. The map $(x, j) \mapsto (x, 5j) = (x, -j)$ is an isomorphism $C_7 \rtimes_2 C_6 \to C_7 \rtimes_4 C_6$. Here $k = 2$ would not do: $j \mapsto 2j$ is not an automorphism of $\mathbb{Z}/6$. This is the lifting step of [[grp.products.semidirect-cyclic-acting-group]].

**Techniques.** [[tech.change-the-generator]] in (a) and (d); [[tech.distinguish-by-an-invariant]] in (b) and (c).

**Where else.** (b) is part of the witness of [[grp.products.false-multiplier-order-determines-group]]; counting involutions as in (c) is the method of [[grp.zoo.dn-involutions]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** How many homomorphisms $C_4 \to \operatorname{Aut}(C_{15})$ are there, and how many groups $C_{15} \rtimes C_4$ up to isomorphism? Give one invariant whose values tell all of these groups apart.

<details>
<summary>Solution</summary>

*Actions.* The units modulo $15$ are $1, 2, 4, 7, 8, 11, 13, 14$. Their squares are $1, 4, 1, 4, 4, 1, 4, 1$, and $4^2 = 16 \equiv 1$; so every unit $t$ has $t^4 \equiv 1$. There are $8$ homomorphisms, one for each unit.

*Orbits.* $\operatorname{Aut}(C_{15})$ is abelian, and the automorphisms of $\mathbb{Z}/4$ are $j \mapsto \pm j$; so the class of $t$ is $\lbrace t, t^{-1} \rbrace$. The inverses: $2 \cdot 8 = 16 \equiv 1$ and $7 \cdot 13 = 91 \equiv 1$, while $4, 11, 14$ are their own inverses. Orbits: $\lbrace 1 \rbrace$, $\lbrace 2, 8 \rbrace$, $\lbrace 4 \rbrace$, $\lbrace 7, 13 \rbrace$, $\lbrace 11 \rbrace$, $\lbrace 14 \rbrace$. Six orbits, so at most six groups, by part 1 of [[grp.products.count-semidirect-products]].

*The groups differ.* By [[grp.products.semidirect-centre]], $(x, j)$ is central exactly when $tx \equiv x \pmod{15}$ and $t^j \equiv 1$ (condition 1 holds as $H$ is abelian; condition 3 says $\varphi_j$ is the identity as $N$ is abelian). The first has $\gcd(15, t - 1)$ solutions $x$; the second has $4/d$ solutions $j$, where $d$ is the order of $t$. So the centre has order $\gcd(15, t - 1) \cdot 4/d$:

- $t = 1$: $15 \cdot 4 = 60$.
- $t = 2$ ($d = 4$): $1 \cdot 1 = 1$.
- $t = 4$ ($d = 2$): $3 \cdot 2 = 6$.
- $t = 7$ ($d = 4$): $3 \cdot 1 = 3$.
- $t = 11$ ($d = 2$): $5 \cdot 2 = 10$.
- $t = 14$ ($d = 2$): $1 \cdot 2 = 2$.

Six different orders, so six groups. (That there are six also follows from part 2 of [[grp.products.count-semidirect-products]], as $15$ and $4$ are coprime and $4$ is a prime power.)

**Techniques.** [[tech.classify-actions-up-to-equivalence]], [[tech.distinguish-by-an-invariant]].

**Where else.** The same count with the centre separates the groups of order $20$ in [[grp.products.eg-c5-by-c4-actions]]; the general formula for the centre of $C_n \rtimes C_m$ is part of [[grp.products.metacyclic-invariants]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.05 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 5.** Let $N = S_3$ and $H = \lbrace e, c \rbrace$ of order $2$, acting by $\varphi_c(n) = \tau n \tau^{-1}$ with $\tau = (1\,2)$, and let $G = N \rtimes_\varphi H$.

(a) Compute the order of $\bigl((1\,2\,3), c\bigr)$ in $G$ and in the direct product $S_3 \times C_2$.
(b) Find an isomorphism $\theta : G \to S_3 \times C_2$ and give $\theta(e, c)$, $\theta(\tau, c)$ and $\theta\bigl((1\,2\,3), c\bigr)$.
(c) Find the centre of $G$.

<details>
<summary>Solution</summary>

(a) In $G$: $\bigl((1\,2\,3), c\bigr)^2 = \bigl((1\,2\,3) \cdot \tau (1\,2\,3) \tau^{-1},\ e\bigr) = \bigl((1\,2\,3)(1\,3\,2), e\bigr) = (e, e)$, since conjugating $(1\,2\,3)$ by $(1\,2)$ gives $(2\,1\,3) = (1\,3\,2)$. So the order is $2$. In $S_3 \times C_2$ the order is $\operatorname{lcm}(3, 2) = 6$ ([[grp.products.order-in-product]]).

(b) $t(c) = \tau$ defines a homomorphism $t : H \to S_3$ with $\varphi_h = c_{t(h)}$. By [[grp.products.inner-action-gives-direct-product]], $\theta(n, h) = (n\, t(h), h)$ is an isomorphism. So $\theta(e, c) = (\tau, c)$, $\theta(\tau, c) = (\tau\tau, c) = (e, c)$, and $\theta\bigl((1\,2\,3), c\bigr) = \bigl((1\,2\,3)(1\,2), c\bigr) = \bigl((1\,3), c\bigr)$; permutations compose right to left, so $(1\,2\,3)(1\,2)$ sends $1 \mapsto 2 \mapsto 3$, $2 \mapsto 1 \mapsto 2$, $3 \mapsto 3 \mapsto 1$. The image $((1\,3), c)$ has order $2$, as it must by (a).

(c) The centre of $S_3 \times C_2$ is $Z(S_3) \times C_2 = \lbrace (e, e), (e, c) \rbrace$ ([[grp.products.centre-of-product]]). Its preimage under $\theta$ is $\lbrace (e, e), (\tau, c) \rbrace$, since $\theta(\tau, c) = (e, c)$. So $Z(G) = \lbrace (e, e), (\tau, c) \rbrace$. (Check with [[grp.products.semidirect-centre]]: $(n, h)$ is central when $\varphi_k(n) = n$ for all $k$, that is $n$ commutes with $\tau$, and $\varphi_h = c_{n^{-1}}$; for $h = c$ this says $c_\tau = c_{n^{-1}}$, so $n = \tau$ as $Z(S_3)$ is trivial.)

**Techniques.** [[tech.shear-the-complement]]; [[tech.transport-structure-along-an-isomorphism]] in (c).

**Where else.** [[grp.products.false-isomorphic-forces-equivalent-actions]]; the same group as $D_6$ in [[grp.products.eg-s3-times-c2-is-d6]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.06 form=order-lines marking=rule level=1 check=attacked -->
**Exercise 6.** Let $\varphi, \psi : H \to \operatorname{Aut}(N)$ be homomorphisms, $\alpha \in \operatorname{Aut}(N)$ and $\beta \in \operatorname{Aut}(H)$ with $\psi_{\beta(h)} \circ \alpha = \alpha \circ \varphi_h$ for all $h \in H$, and $\theta(n, h) = (\alpha(n), \beta(h))$. The lines below, in the right order, prove that $\theta$ is a homomorphism from $N \rtimes_\varphi H$ to $N \rtimes_\psi H$. Two lines do not belong. Give the order.

- A. Because $\alpha$ and $\beta$ are homomorphisms, this equals $\bigl(\alpha(n_1)\, \alpha(\varphi_{h_1}(n_2)),\ \beta(h_1)\beta(h_2)\bigr)$.
- B. By the hypothesis with $h = h_1$, evaluated at $n_2$, the first coordinate is $\alpha(n_1)\, \psi_{\beta(h_1)}(\alpha(n_2))$.
- C. Let $(n_1, h_1)$ and $(n_2, h_2)$ be elements of $N \rtimes_\varphi H$; their product there is $\bigl(n_1 \varphi_{h_1}(n_2),\ h_1 h_2\bigr)$.
- D. By the hypothesis with $h = h_2$, evaluated at $n_1$, the first coordinate is $\psi_{\beta(h_2)}(\alpha(n_1))\, \alpha(n_2)$.
- E. That is the product $\bigl(\alpha(n_1), \beta(h_1)\bigr)\bigl(\alpha(n_2), \beta(h_2)\bigr)$ computed in $N \rtimes_\psi H$, which is $\theta(n_1, h_1)\, \theta(n_2, h_2)$.
- F. Applying $\theta$ to it gives $\bigl(\alpha(n_1 \varphi_{h_1}(n_2)),\ \beta(h_1 h_2)\bigr)$.
- G. Since $\psi_{\beta(h_1)}$ is an automorphism, $\alpha(n_1)\, \psi_{\beta(h_1)}(\alpha(n_2)) = \psi_{\beta(h_1)}\bigl(\alpha(n_1)\alpha(n_2)\bigr)$.

<details>
<summary>Solution</summary>

**Answer.** C, F, A, B, E. Lines D and G do not belong.

C writes the product in the first group. F applies $\theta$. A splits both coordinates, using that $\alpha$ and $\beta$ respect products. B uses the hypothesis to replace $\alpha \circ \varphi_{h_1}$ by $\psi_{\beta(h_1)} \circ \alpha$. E recognises the product rule of the second group.

Line D applies the twist to the wrong factor: in a semidirect product the second element's $N$-coordinate is twisted by the first element's $H$-coordinate, never the reverse. Line G is false: $\psi_{\beta(h_1)}$ is applied to $\alpha(n_2)$ only, and an automorphism $\gamma$ satisfies $\gamma(a)\gamma(b) = \gamma(ab)$, not $a\, \gamma(b) = \gamma(ab)$.

**Techniques.** None from the registry. The proof is a direct computation with the two product rules, Proof A of [[grp.products.semidirect-isomorphism-criterion]].

**Where else.** The same computation with isomorphisms onto other groups proves [[grp.products.semidirect-relabel-factors]]; with $\beta$ the identity it is Exercise 10 of [[lesson.grp.classification.orders-4p-and-p-squared-q]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.07 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 7.** True or false? Here $N$ and $H$ are finite groups and $\varphi, \psi : H \to \operatorname{Aut}(N)$ are homomorphisms. Give a proof or a witness.

(a) If $\ker \varphi = \ker \psi$, then $N \rtimes_\varphi H \cong N \rtimes_\psi H$.
(b) If $H$ is cyclic and $\varphi(H) = \psi(H)$, then $N \rtimes_\varphi H \cong N \rtimes_\psi H$.
(c) If $\varphi(H) = \psi(H)$, then $N \rtimes_\varphi H \cong N \rtimes_\psi H$.
(d) If $N \rtimes_\varphi H \cong N \rtimes_\psi H$, then $|\ker \varphi| = |\ker \psi|$.
(e) If $N \rtimes_\varphi H \cong N \rtimes_\psi H$, $\gcd(|N|, |H|) = 1$ and $|H|$ is a power of a prime, then $|\ker \varphi| = |\ker \psi|$.

<details>
<summary>Solution</summary>

(a) **False.** $N = C_8$, $H = C_2$, multipliers $3$ and $5$: both actions are injective, so both kernels are trivial, but the groups have $5$ and $3$ involutions (Case 2 of the pair).

(b) **True.** Equal subgroups are conjugate, and $H$ is finite cyclic; this is part 2 of [[grp.products.semidirect-cyclic-acting-group]].

(c) **False.** $N = C_3$, $H = C_4 \times C_2$, with the action through the first factor and the action through the second: both images are all of $\operatorname{Aut}(C_3)$, and the groups have $3$ and $7$ involutions ([[grp.products.false-same-image-same-product]]).

(d) **False.** $N = S_3$, $H = C_2$ acting by conjugation by a transposition, against the trivial action: both products are $S_3 \times C_2$ (Exercise 5), and the kernels have orders $1$ and $2$.

(e) **True.** By parts 3 and 4 of [[grp.products.semidirect-isomorphism-converse]], $\varphi \sim \psi$, and then $\ker \psi = \beta(\ker \varphi)$ for an automorphism $\beta$ of $H$ ([[grp.products.equivalent-actions]]).

**Techniques.** [[tech.search-the-small-groups-first]] for the witnesses; [[tech.drop-a-hypothesis]]: (d) is (e) without coprimality, and (c) is (b) without "cyclic".

**Where else.** [[grp.classification.false-inequivalent-actions-differ]] gives a witness for (d) with $N = D_4$; [[grp.products.false-complements-conjugate]] is the failure behind it.

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.08 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 8.** Let $p$ and $q$ be primes with $p$ dividing $q - 1$.

(a) Show that there are exactly $p$ homomorphisms $C_p \to \operatorname{Aut}(C_q)$.
(b) Show that the $p - 1$ non-trivial ones give isomorphic groups $C_q \rtimes C_p$.
(c) For $q = 11$, $p = 5$: the multipliers $3$ and $4$ both have order $5$ modulo $11$. Write down an isomorphism $C_{11} \rtimes_3 C_5 \to C_{11} \rtimes_4 C_5$.

<details>
<summary>Solution</summary>

(a) $\operatorname{Aut}(C_q)$ is isomorphic to the unit group of $\mathbb{Z}/q$ ([[grp.homs.aut-of-cyclic]]), which is cyclic of order $q - 1$ ([[grp.homs.units-mod-p-cyclic]]). A homomorphism from $C_p$ is fixed by the image of a generator, which may be any element $\gamma$ with $\gamma^p = 1$ ([[grp.homs.homs-from-cyclic]]). In a cyclic group of order $q - 1$, with $p$ dividing $q - 1$, the solutions of $\gamma^p = 1$ form the unique subgroup of order $p$ ([[grp.foundations.subgroups-of-cyclic]]). So there are $p$ homomorphisms, one of them trivial.

(b) A non-trivial homomorphism sends the generator to an element of order $p$, so its image is the subgroup of order $p$ of $\operatorname{Aut}(C_q)$, the same for all of them. By part 2 of [[grp.products.semidirect-cyclic-acting-group]] ($C_p$ is finite cyclic) any two are equivalent and give isomorphic products. This is also parts 2 and 3 of [[grp.products.unique-nontrivial-action-of-prime]], since $\operatorname{Aut}(C_q)$ is cyclic.

(c) We need $k$ prime to $5$ with $4^k \equiv 3 \pmod{11}$. The powers of $4$ are $4, 5, 9, 3$, so $k = 4$. With $\varphi$ of multiplier $3$, $\psi$ of multiplier $4$, $\alpha = \mathrm{id}$ and $\beta(j) = 4j$: $\psi_{\beta(1)} = 4^4 = 3 = \varphi_1$. So $(x, j) \mapsto (x, 4j)$ is an isomorphism $C_{11} \rtimes_3 C_5 \to C_{11} \rtimes_4 C_5$.

**Techniques.** [[tech.change-the-generator]]; [[tech.classify-actions-up-to-equivalence]].

**Where else.** This is the uniqueness half of [[grp.products.nonabelian-group-of-order-pq]], where the group is built and studied; from the side of Sylow's theorems it is [[grp.sylow.order-pq]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.09 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 9.** How many groups of the form $(C_p \times C_p) \rtimes C_q$ are there, up to isomorphism, for

(a) $(p, q) = (2, 3)$; (b) $(p, q) = (5, 2)$; (c) $(p, q) = (7, 3)$; (d) $(p, q) = (2, 2)$?

In (c), describe the groups well enough to see that no two are isomorphic without appealing to the converse theorem.

<details>
<summary>Solution</summary>

$\operatorname{Aut}(C_p \times C_p) = GL_2(\mathbb{F}_p)$ ([[grp.products.aut-of-elementary-abelian]]), of order $(p^2 - 1)(p^2 - p)$. By part 1 of [[grp.products.unique-nontrivial-action-of-prime]] the non-trivial actions of $C_q$, up to equivalence, are the conjugacy classes of subgroups of order $q$ in $GL_2(\mathbb{F}_p)$; add one for the trivial action. In (a), (b), (c) the orders $p^2$ and $q$ are coprime and $q$ is prime, so by part 2 of [[grp.products.count-semidirect-products]] the number of groups equals the number of classes of actions.

(a) $|GL_2(\mathbb{F}_2)| = 3 \cdot 2 = 6$, so its Sylow $3$-subgroup has order $3$ and all subgroups of order $3$ are conjugate. One non-trivial class. **Two groups:** $C_2 \times C_2 \times C_3 \cong C_6 \times C_2$ and $A_4$ ([[grp.products.eg-a4-and-dic3]]).

(b) Let $A \in GL_2(\mathbb{F}_5)$ with $A^2 = I$. As in [[grp.products.eg-c3-squared-by-c2]], every vector $v$ is $\tfrac12(v + Av) + \tfrac12(v - Av)$, a sum of an eigenvector for $1$ and one for $-1$ (here $\tfrac12 = 3$), so $A$ is diagonalisable with eigenvalues $\pm 1$: $A$ is conjugate to $I$, $-I$ or $\operatorname{diag}(1, -1)$, and these have different eigenspace dimensions. Two classes of elements of order $2$. **Three groups:** $C_5 \times C_{10}$; the generalised dihedral group of $C_5 \times C_5$, with trivial centre; and $C_5 \times D_5$, with centre of order $5$.

(c) $3$ divides $7 - 1$, and $\omega = 2$ has order $3$ modulo $7$ ($2^3 = 8$); the cube roots of $1$ in $\mathbb{F}_7$ are $1, 2, 4$. Let $A$ have order $3$. Then $A^3 - I = (A - I)(A - 2I)(A - 4I) = 0$. The minimal polynomial of $A$ divides $(x - 1)(x - 2)(x - 4)$ and has degree at most $2$ (Cayley–Hamilton), so it is $x - \lambda$, and $A = \lambda I$, or $(x - \lambda)(x - \mu)$ with $\lambda \ne \mu$. In the second case $(A - \lambda I)(A - \mu I) = 0$ and neither factor is $0$, so neither is invertible: both $\lambda$ and $\mu$ are eigenvalues, and two eigenvectors for different eigenvalues form a basis. So $A$ is conjugate to $\operatorname{diag}(\lambda, \mu)$ with $\lambda, \mu \in \lbrace 1, 2, 4 \rbrace$, not both $1$. Conjugate matrices have the same eigenvalues with the same multiplicities, and $\operatorname{diag}(\lambda, \mu)$ is conjugate to $\operatorname{diag}(\mu, \lambda)$ by the swap of coordinates. So the classes of elements of order $3$ are given by the unordered pairs

$$\lbrace 1, 2 \rbrace,\ \lbrace 1, 4 \rbrace,\ \lbrace 2, 2 \rbrace,\ \lbrace 4, 4 \rbrace,\ \lbrace 2, 4 \rbrace .$$

A subgroup of order $3$ is $\lbrace I, A, A^2 \rbrace$, and squaring sends the pair $\lbrace \lambda, \mu \rbrace$ to $\lbrace \lambda^2, \mu^2 \rbrace$: it exchanges $\lbrace 1, 2 \rbrace$ with $\lbrace 1, 4 \rbrace$ and $\lbrace 2, 2 \rbrace$ with $\lbrace 4, 4 \rbrace$, and fixes $\lbrace 2, 4 \rbrace$. So there are three classes of subgroups of order $3$, generated by $\operatorname{diag}(1, 2)$, $2I$ and $\operatorname{diag}(2, 4)$. **Four groups.**

Telling them apart directly. Let $G_A = \mathbb{F}_7^2 \rtimes C_3$ with the generator acting as $A$. By [[grp.products.semidirect-centre]] the centre of $G_A$, for $A \ne I$, is the set of $(v, 0)$ with $Av = v$. And a subgroup of order $7$ of $G_A$ lies in $\widehat{N}$ (its elements satisfy $u^{49} = e$; part 2 of [[grp.products.semidirect-isomorphism-converse]]), so it is a line of $\mathbb{F}_7^2$, and it is normal in $G_A$ exactly when $A$ maps the line to itself, that is, when it is spanned by an eigenvector.

- $A = I$: abelian, $C_7 \times C_{21}$.
- $A = \operatorname{diag}(1, 2)$: centre of order $7$; the group is $C_7 \times (C_7 \rtimes_2 C_3)$.
- $A = 2I$: trivial centre; all $8$ subgroups of order $7$ are normal.
- $A = \operatorname{diag}(2, 4)$: trivial centre; exactly $2$ of the $8$ subgroups of order $7$ are normal, the two coordinate axes.

(d) $GL_2(\mathbb{F}_2)$ has order $6$ and is isomorphic to $S_3$ ([[grp.homs.aut-of-v4]]); its three elements of order $2$ are conjugate. Two classes of actions, so at most two groups. The orders $4$ and $2$ are not coprime, so the counting theorem gives only "at most"; but one group is abelian, $C_2^3$, and the other is not, $D_4$ ([[grp.products.eg-d4-from-two-normal-factors]]). **Two groups.**

**Techniques.** [[tech.classify-actions-up-to-equivalence]], [[tech.do-linear-algebra-over-fp]], [[tech.distinguish-by-an-invariant]].

**Where else.** The classes of $GL_2(\mathbb{F}_q)$ are listed in [[grp.linear.conjugacy-classes-of-gl2]]; the groups of order $p^2 q$ are assembled from counts like these in [[grp.classification.order-p-squared-q-scheme]]; Exercise 20 does (c) for all $p$ and $q$.

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.10 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 10.** Let $n \ge 1$. For an integer $a$ with $a^2 \equiv 1 \pmod n$ let $G_a = C_n \rtimes_a C_2$. Prove that if $G_a \cong G_b$ then $a \equiv b \pmod n$. So the groups $C_n \rtimes C_2$ correspond one to one to the solutions of $a^2 \equiv 1$ modulo $n$.

<details>
<summary>Solution</summary>

When $n$ is even the orders $n$ and $2$ are not coprime, so the converse theorem is not available; we use two invariants.

*The centre.* If $a \equiv 1$ then $G_a$ is abelian and its centre has order $2n$. If $a \not\equiv 1$, then by [[grp.products.semidirect-centre]] an element $(x, j)$ is central exactly when $ax \equiv x$ and multiplication by $a^j$ is the identity, that is $j = 0$. The congruence $(a - 1)x \equiv 0 \pmod n$ has $\gcd(n, a - 1)$ solutions. So

$$|Z(G_a)| = 2n \ \text{ if } a \equiv 1, \qquad |Z(G_a)| = \gcd(n, a - 1) \le n \ \text{ otherwise.}$$

For $a \equiv 1$ also $\gcd(n, a - 1) = n$. So $|Z(G_a)|$ determines whether $a \equiv 1$, and in all cases it determines $g_-(a) = \gcd(n, a - 1)$.

*The involutions.* $(x, 1)^2 = (x + ax, 0)$, so $(x, 1)$ is an involution exactly when $(a + 1)x \equiv 0 \pmod n$, which has $\gcd(n, a + 1)$ solutions. An element $(x, 0)$ is an involution exactly when $x = n/2$, which needs $n$ even. So the number of involutions of $G_a$ is $\gcd(n, a + 1) + \epsilon$, with $\epsilon = 1$ for even $n$ and $0$ for odd $n$. It determines $g_+(a) = \gcd(n, a + 1)$.

An isomorphism preserves the order of the centre and the number of involutions. So if $G_a \cong G_b$ then $g_-(a) = g_-(b)$ and $g_+(a) = g_+(b)$. It remains to prove:

*Claim.* If $a^2 \equiv b^2 \equiv 1 \pmod n$, $g_-(a) = g_-(b)$ and $g_+(a) = g_+(b)$, then $a \equiv b \pmod n$.

Let $r^e$ be the exact power of a prime $r$ dividing $n$. By [[grp.products.crt]] it is enough to show $a \equiv b \pmod{r^e}$ for each such $r$. Write $v(c)$ for the exponent of $r$ in an integer $c \ne 0$, with $v(0) = \infty$. The exponent of $r$ in $g_-(a)$ is $u = \min(e, v(a - 1))$ and in $g_+(a)$ it is $w = \min(e, v(a + 1))$; by hypothesis $b$ has the same $u$ and $w$. We show that $(u, w)$ determines $a$ modulo $r^e$. Since $r^e$ divides $a^2 - 1 = (a - 1)(a + 1)$, we have $v(a - 1) + v(a + 1) \ge e$.

*$r$ odd.* $r$ cannot divide both $a - 1$ and $a + 1$, as it would divide their difference $2$. So one of $v(a - 1)$, $v(a + 1)$ is $0$ and the other is at least $e$. Hence $(u, w) = (e, 0)$ and $a \equiv 1 \pmod{r^e}$, or $(u, w) = (0, e)$ and $a \equiv -1$.

*$r = 2$.* Then $a$ is odd, $a - 1$ and $a + 1$ are consecutive even numbers, and exactly one of them is divisible by $4$; so one of $v(a - 1)$, $v(a + 1)$ equals $1$. If $u = e$, then $a \equiv 1 \pmod{2^e}$. If $w = e$, then $a \equiv -1$. (For $e = 1$ both hold, and $1 \equiv -1$.) Otherwise $u = v(a - 1) < e$ and $w = v(a + 1) < e$, one of them is $1$, and their sum is at least $e$; so the other is at least $e - 1$, hence equal to $e - 1$, and $e - 1 \ge 2$ since it is the one that is not $1$. If $u = e - 1$: $a - 1$ is divisible by $2^{e-1}$ and not by $2^e$, so $a \equiv 1 + 2^{e-1} \pmod{2^e}$. If $w = e - 1$: $a \equiv -1 + 2^{e-1}$. In every case $(u, w)$ determines $a$ modulo $2^e$: the four possibilities $(e, \cdot)$, $(\cdot, e)$, $(e - 1, 1)$, $(1, e - 1)$ are told apart by $(u, w)$, the first two coinciding only when $e = 1$, where they give the same residue.

So $a \equiv b$ modulo every prime power exactly dividing $n$, and so modulo $n$. $\blacksquare$

**Techniques.** [[tech.distinguish-by-an-invariant]] (two invariants together); [[tech.argue-one-prime-at-a-time]]; [[tech.count-elements-by-order]].

**Where else.** The square roots of $1$ modulo $2^e$, of which there are four for $e \ge 3$, are in [[grp.zoo.units-mod-power-of-two]]; for $n = 8$ the statement is Exercise 11; for odd $n$ it also follows from [[grp.products.semidirect-isomorphism-converse]], because $\operatorname{Aut}(C_n)$ is abelian and $\operatorname{Aut}(C_2)$ trivial, so equivalent actions are equal.

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.11 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 11.** For each $t \in \lbrace 1, 3, 5, 7 \rbrace$ find the number of elements of order $2$ and of order $4$ in $C_8 \rtimes_t C_2$. Which pairs among the four groups do these numbers tell apart? Show that no two of the four groups are isomorphic.

<details>
<summary>Solution</summary>

In every case the elements $(x, 0)$ form a cyclic group of order $8$: one element of order $2$ (namely $x = 4$), two of order $4$ ($x = 2, 6$), four of order $8$. For the others, $(x, 1)^2 = ((1 + t)x, 0)$, so the order of $(x, 1)$ is twice the order of $(1 + t)x$ in $\mathbb{Z}/8$.

- $t = 1$: $(1 + t)x = 2x$, which is $0$ for $x = 0, 4$; is $4$, of order $2$, for $x = 2, 6$; and has order $4$ for odd $x$. So outside: $2$ of order $2$, $2$ of order $4$, $4$ of order $8$. Totals: **$3$ of order $2$, $4$ of order $4$.**
- $t = 3$: $4x$, which is $0$ for even $x$ and $4$ for odd $x$. Outside: $4$ of order $2$, $4$ of order $4$. Totals: **$5$ and $6$.**
- $t = 5$: $6x$, which is $0$ for $x = 0, 4$; is $4$ for $x = 2, 6$; and is $\pm 2$, of order $4$, for odd $x$. Outside: $2$, $2$, and $4$ of order $8$. Totals: **$3$ and $4$.**
- $t = 7$: $8x = 0$ always. Outside: $8$ of order $2$. Totals: **$9$ and $2$.**

The numbers tell every pair apart except $t = 1$ and $t = 5$, which have the same number of elements of every order ($1, 3, 4, 8$ of orders $1, 2, 4, 8$). Those two are told apart because $C_8 \rtimes_1 C_2 = C_8 \times C_2$ is abelian and $C_8 \rtimes_5 C_2$ is not ([[grp.products.semidirect-abelian-iff]]). So the four groups are pairwise non-isomorphic.

**Techniques.** [[tech.count-elements-by-order]], [[tech.distinguish-by-an-invariant]].

**Where else.** That the modular group of order $16$ has the element orders of an abelian group is recorded in [[grp.pgroups.modular-group-properties]]; pairs of groups with equal order statistics are collected in [[grp.zoo.smallest-equal-order-statistics]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.12 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 12.** Find, up to isomorphism, all groups of each form.

(a) $\mathbb{Z} \rtimes \mathbb{Z}$.
(b) $\mathbb{Z} \rtimes C_n$, for each $n \ge 1$.
(c) $\mathbb{Z}^2 \rtimes C_2$ where the generator of $C_2$ acts by one of the matrices $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$, $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $\begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix}$: show that these three groups are pairwise non-isomorphic.

<details>
<summary>Solution</summary>

$\operatorname{Aut}(\mathbb{Z}) = \lbrace \pm 1 \rbrace$ ([[grp.zoo.z-automorphisms]]).

(a) A homomorphism $\mathbb{Z} \to \lbrace \pm 1 \rbrace$ sends the generator to $1$ or $-1$. Two actions, so at most two groups: $\mathbb{Z} \times \mathbb{Z}$, abelian, and $\mathbb{Z} \rtimes_{-1} \mathbb{Z}$ with $(x, j)(y, k) = (x + (-1)^j y, j + k)$, not abelian ([[grp.products.semidirect-abelian-iff]]). **Two groups.**

(b) A homomorphism $C_n \to \lbrace \pm 1 \rbrace$ sends the generator to an element whose order divides $n$. If $n$ is odd, only $1$: **one group**, $\mathbb{Z} \times C_n$. If $n$ is even, $1$ or $-1$: **two groups**, $\mathbb{Z} \times C_n$ and the non-abelian $\mathbb{Z} \rtimes_{-1} C_n$. (For $n = 2$ the second is the infinite dihedral group, [[grp.zoo.infinite-dihedral]].)

(c) Let $A$ be one of the matrices and $G_A = \mathbb{Z}^2 \rtimes C_2$, with elements $(v, j)$, $v \in \mathbb{Z}^2$, $j \in \lbrace 0, 1 \rbrace$. We count the conjugacy classes of involutions, a number that isomorphic groups share.

*The involutions.* An element $(v, 0)$ with $v \ne 0$ has infinite order. And $(v, 1)^2 = (v + Av, 0)$. So the involutions are the $(v, 1)$ with $(I + A)v = 0$.

*Their conjugates.* For $m \in \mathbb{Z}^2$: $(m, 0)(v, 1)(m, 0)^{-1} = (m + v, 1)(-m, 0) = (m + v - Am, 1) = \bigl(v + (I - A)m,\ 1\bigr)$. And $(0, 1)(v, 1)(0, 1)^{-1} = (Av, 0)(0, 1) = (Av, 1)$, which for an involution is $(-v, 1) = (v - 2v, 1)$, and $2v = v - Av = (I - A)v$. Every element of $G_A$ is $(m, 0)$ or $(m, 0)(0, 1)$. So the conjugacy class of an involution $(v, 1)$ is $\lbrace (v + w, 1) : w \in (I - A)\mathbb{Z}^2 \rbrace$, and the number of classes of involutions is the index of $(I - A)\mathbb{Z}^2$ in $\ker(I + A)$. (The first is inside the second because $(I + A)(I - A) = I - A^2 = 0$.)

- $A = \operatorname{diag}(1, -1)$: $\ker(I + A) = \lbrace (0, y) \rbrace$ and $(I - A)\mathbb{Z}^2 = \lbrace (0, 2y) \rbrace$. Index $2$.
- $A$ the swap: $(I + A)(x, y) = (x + y, x + y)$, so $\ker(I + A) = \lbrace (x, -x) \rbrace$; and $(I - A)(x, y) = (x - y, y - x)$, which takes every value $(z, -z)$. Index $1$.
- $A = -I$: $\ker(I + A) = \mathbb{Z}^2$ and $(I - A)\mathbb{Z}^2 = 2\mathbb{Z}^2$. Index $4$.

The three groups have $2$, $1$ and $4$ conjugacy classes of involutions, so no two are isomorphic. (None is isomorphic to $\mathbb{Z}^2 \times C_2$ either, which is abelian.) $\blacksquare$

The first two matrices are conjugate over the rationals, both having eigenvalues $1$ and $-1$, but not by a matrix in $GL_2(\mathbb{Z})$: if they were, the two groups would be isomorphic by the criterion.

**Techniques.** [[tech.classify-actions-up-to-equivalence]] in (a) and (b); [[tech.distinguish-by-an-invariant]] in (c).

**Where else.** In (c) the involutions outside $\mathbb{Z}^2$ generate exactly the complements of $\mathbb{Z}^2$, and the count is the number of conjugacy classes of complements, the index of the principal crossed homomorphisms among all crossed homomorphisms in part 4 of [[grp.products.complements-and-crossed-homomorphisms]]; the infinite dihedral case is [[grp.products.eg-infinite-dihedral-complements]]. The group $\mathbb{Z} \rtimes_{-1} \mathbb{Z}$ of (a) is the fundamental group of the Klein bottle, [[grp.free.eg-z2-and-klein-bottle-group]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.13 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 13.** Find finite groups $N$ and $H$ and two **injective** homomorphisms $\varphi, \psi : H \to \operatorname{Aut}(N)$ that are not equivalent and yet give isomorphic groups $N \rtimes_\varphi H \cong N \rtimes_\psi H$; or show that there are none.

<details>
<summary>Solution</summary>

There are such examples. Take $N = S_4$ and $H = \lbrace e, c \rbrace$ of order $2$, with

$$\varphi_c = \text{conjugation by } \sigma = (1\,2), \qquad \psi_c = \text{conjugation by } \rho = (1\,2)(3\,4) .$$

*Both are injective homomorphisms.* $\sigma^2 = \rho^2 = e$, so $c \mapsto \sigma$ and $c \mapsto \rho$ are homomorphisms $H \to S_4$, and composing with $n \mapsto c_n$ gives $\varphi$ and $\psi$. Neither $\sigma$ nor $\rho$ is central, so $\varphi_c$ and $\psi_c$ are not the identity.

*Both products are $S_4 \times C_2$.* By part 1 of [[grp.products.inner-action-gives-direct-product]], applied with $t(c) = \sigma$ and with $t(c) = \rho$.

*They are not equivalent.* $\operatorname{Aut}(H)$ is trivial, so $\varphi \sim \psi$ would mean $c_\rho = \alpha\, c_\sigma\, \alpha^{-1}$ for some $\alpha \in \operatorname{Aut}(S_4)$. For any automorphism $\alpha$ and any $n$, $\alpha\, c_n\, \alpha^{-1} = c_{\alpha(n)}$, since $\alpha(n\, \alpha^{-1}(m)\, n^{-1}) = \alpha(n)\, m\, \alpha(n)^{-1}$. So $c_\rho = c_{\alpha(\sigma)}$, and as $Z(S_4)$ is trivial, $\rho = \alpha(\sigma)$. But an automorphism carries the centraliser of $\sigma$ onto the centraliser of $\alpha(\sigma)$, and these have different orders: the centraliser of $(1\,2)$ in $S_4$ is $\lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$, of order $4$, while that of $(1\,2)(3\,4)$ has order $8$ (the class of $(1\,2)$ has $6$ elements and that of $(1\,2)(3\,4)$ has $3$, and the centraliser has order $24$ divided by the size of the class).

Other answers: any $N$ with trivial centre that has two involutions not related by an automorphism, for instance $N = S_3 \times S_3$ with $(\tau, e)$ and $(\tau, \tau)$.

**Techniques.** [[tech.shear-the-complement]]; [[tech.distinguish-by-an-invariant]] for the two involutions; [[tech.search-the-small-groups-first]].

**Where else.** The witness of [[grp.products.false-isomorphic-forces-equivalent-actions]] has one of its two actions trivial; class sizes in $S_4$ are in [[grp.zoo.s4-cycle-types]]; centraliser orders as invariants under automorphisms are [[grp.homs.automorphisms-permute-classes]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.14 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 14.** The following argument claims to show that there is exactly one non-abelian group of the form $C_3 \rtimes (C_4 \times C_2)$. One step is wrong. Which, and what is the correct count?

1. Let $H = C_4 \times C_2$. A homomorphism $\varphi : H \to \operatorname{Aut}(C_3)$ gives a non-abelian product exactly when it is non-trivial.
2. $\operatorname{Aut}(C_3)$ has order $2$, so every non-trivial $\varphi$ is surjective, and any two non-trivial homomorphisms $\varphi$, $\psi$ have the same image.
3. Two homomorphisms from $H$ with the same image differ by an automorphism of $H$: there is $\beta \in \operatorname{Aut}(H)$ with $\psi \circ \beta = \varphi$.
4. So $\varphi \sim \psi$, with $\alpha$ the identity.
5. By the criterion, $C_3 \rtimes_\varphi H \cong C_3 \rtimes_\psi H$.

<details>
<summary>Solution</summary>

**Step 3 is wrong.** It is true for a finite cyclic $H$ (part 2 of [[grp.products.semidirect-cyclic-acting-group]]) and for injective homomorphisms, but not in general. If $\psi \circ \beta = \varphi$ then $\beta$ carries $\ker \varphi$ onto $\ker \psi$. Write $H = \langle u \rangle \times \langle v \rangle$ with $u$ of order $4$ and $v$ of order $2$. A non-trivial $\varphi$ has a kernel of index $2$, and $H$ has three subgroups of index $2$: $\langle u \rangle$ and $\langle uv \rangle$, cyclic of order $4$, and $\langle u^2, v \rangle$, a four-group. No automorphism carries a cyclic group of order $4$ onto a four-group.

Steps 1, 2, 4 and 5 are correct: step 1 is [[grp.products.semidirect-abelian-iff]], step 4 follows from step 3, and step 5 is the criterion.

**Correct count: two.** The actions with kernels $\langle u \rangle$ and $\langle uv \rangle$ are equivalent, by the automorphism $u \mapsto uv$, $v \mapsto v$ of $H$. They give $S_3 \times C_4$, with $7$ involutions. The action with kernel $\langle u^2, v \rangle$ gives the product of the dicyclic group of order $12$ with $C_2$, with $3$ involutions ([[grp.products.false-same-image-same-product]]).

**Techniques.** [[tech.classify-actions-up-to-equivalence]], applied correctly: the kernel, up to automorphisms of $H$, is an invariant of the equivalence class.

**Where else.** The same slip and its repair for the groups of order $12$, where $V_4$ acts on $C_3$ with three kernels that are all equivalent, is [[grp.classification.eg-three-kernels-one-group]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.15 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 15.** Let $p$ and $q$ be primes. Let $a(p, q)$ be the number of groups $C_p \rtimes C_{q^2}$ up to isomorphism, and $b(p, q)$ the number of groups $C_{p^2} \rtimes C_q$.

(a) Compute $a(p, q)$ for $(p, q) = (3, 2), (5, 2), (7, 2), (13, 2), (7, 3), (19, 3)$, and $b(p, q)$ for $(p, q) = (3, 2), (5, 3), (7, 3), (3, 3), (2, 2), (2, 3)$.
(b) Conjecture formulas for $a(p, q)$ and $b(p, q)$, and prove them.
(c) Which values do $a$ and $b$ take?

<details>
<summary>Solution</summary>

*The method.* $\operatorname{Aut}(C_p)$ is cyclic of order $p - 1$ ([[grp.homs.units-mod-p-cyclic]]). $\operatorname{Aut}(C_{p^2})$ is cyclic of order $p(p - 1)$ for odd $p$ ([[grp.homs.units-mod-odd-prime-power]]) and is $\lbrace 1, 3 \rbrace$, of order $2$, for $p = 2$. So in every case $\operatorname{Aut}(N)$ is cyclic, say of order $M$, and $H$ is cyclic of order $m = q^2$ or $q$. By part 3 of [[grp.products.count-semidirect-products]] the classes of actions correspond to the subgroups of $\operatorname{Aut}(N)$ of order dividing $m$ (in an abelian group each subgroup is its own conjugacy class), and a cyclic group of order $M$ has one subgroup for each divisor of $M$. So

$$\text{number of classes of actions} = \text{number of common divisors of } m \text{ and } M = \text{number of divisors of } \gcd(m, M) .$$

(a) For $a$: $\gcd(4, 2) = 2$, $\gcd(4, 4) = 4$, $\gcd(4, 6) = 2$, $\gcd(4, 12) = 4$, $\gcd(9, 6) = 3$, $\gcd(9, 18) = 9$, with $2, 3, 2, 3, 2, 3$ divisors. For $b$: $\gcd(2, 6) = 2$, $\gcd(3, 20) = 1$, $\gcd(3, 42) = 3$, $\gcd(3, 6) = 3$, $\gcd(2, 2) = 2$, $\gcd(3, 2) = 1$, with $2, 1, 2, 2, 2, 1$ divisors. These are the numbers of classes of actions; that they are also the numbers of groups is shown in (b).

(b) **Formulas.**

$$a(p, q) = \begin{cases} 3 & \text{if } q^2 \text{ divides } p - 1, \\ 2 & \text{if } q \text{ divides } p - 1 \text{ and } q^2 \text{ does not}, \\ 1 & \text{otherwise;} \end{cases} \qquad b(p, q) = \begin{cases} 2 & \text{if } q \text{ divides } p(p - 1), \\ 1 & \text{otherwise.} \end{cases}$$

*Proof for $a$.* The number of classes of actions is the number of divisors of $\gcd(q^2, p - 1)$, which is $1$, $q$ or $q^2$, with $1$, $2$, $3$ divisors. If $q \ne p$, the orders $p$ and $q^2$ are coprime and $q^2$ is a prime power, so by part 2 of the counting theorem different classes give different groups. If $q = p$ then $q$ does not divide $p - 1$ and there is one class.

*Proof for $b$.* The number of classes is the number of divisors of $\gcd(q, M)$, with $M = p(p - 1)$ for odd $p$ and $M = 2$ for $p = 2$; note that $2 = p(p - 1)$ for $p = 2$, so $M = p(p-1)$ in all cases. This is $2$ if $q$ divides $p(p - 1)$ and $1$ if not. When there are two classes, one is the trivial action, with abelian product, and the other is non-trivial, with non-abelian product ([[grp.products.semidirect-abelian-iff]]); so the two groups differ. This argument does not need coprimality, which fails for $q = p$.

(c) $a$ takes the values $1, 2, 3$ and $b$ the values $1, 2$. The value $4$ does not occur for either: the acting group is cyclic of order $q$ or $q^2$, which has at most three subgroups, and $\operatorname{Aut}(N)$ is cyclic. More classes appear only when $\operatorname{Aut}(N)$ is not cyclic, as for $N = C_p \times C_p$ (Exercises 9 and 20) or $N = C_8$.

*What else a reader might find.* For $q = p$, $b(p, p) = 2$: the non-abelian group $C_{p^2} \rtimes C_p$ exists for every prime, with multiplier $1 + p$ of order $p$ modulo $p^2$ (for $p = 2$, multiplier $3$ and the group $D_4$). For $C_p \rtimes C_{q^k}$ the same proof gives one more than the largest $i \le k$ with $q^i$ dividing $p - 1$. Among the three groups counted by $a(5, 2)$ are the Frobenius and the dicyclic group of order $20$.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.classify-actions-up-to-equivalence]].

**Where else.** These counts are two of the runs in [[grp.classification.order-p-squared-q-scheme]]; the groups are constructed in [[grp.products.metacyclic-construction]] and [[grp.products.order-p-cubed-as-semidirect]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.16 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 16.** Let $N$ be a finite group, $p$ a prime not dividing $|N|$, and $\varphi, \psi : C_p \to \operatorname{Aut}(N)$ homomorphisms. Write $G = N \rtimes_\varphi C_p$, $G' = N \rtimes_\psi C_p$, and $\widehat{H}$ for the copy of $C_p$ in each. The following proves that if $\theta : G \to G'$ is an isomorphism then $\varphi \sim \psi$. Supply the missing step 3, with its reason.

1. In $G$ and in $G'$, the subgroup $\widehat{N}$ is the set of elements $u$ with $u^{|N|} = e$; hence $\theta(\widehat{N}) = \widehat{N}$.
2. The subgroup $\theta(\widehat{H})$ of $G'$ has order $p$.
3. *(missing)*
4. Let $\theta'(u) = g\, \theta(u)\, g^{-1}$. Then $\theta'$ is an isomorphism $G \to G'$ with $\theta'(\widehat{N}) = \widehat{N}$, because $\widehat{N}$ is normal, and $\theta'(\widehat{H}) = \widehat{H}$.
5. So $\theta'(n, h) = (\alpha(n), \beta(h))$ for automorphisms $\alpha$ of $N$ and $\beta$ of $C_p$ with $\psi_{\beta(h)} = \alpha \varphi_h \alpha^{-1}$, by part 2 of the criterion.

<details>
<summary>Solution</summary>

**Step 3.** *There is $g \in G'$ with $g\, \theta(\widehat{H})\, g^{-1} = \widehat{H}$.* Reason: $|G'| = |N| \cdot p$ and $p$ does not divide $|N|$, so the subgroups of order $p$ of $G'$ are its Sylow $p$-subgroups. Both $\theta(\widehat{H})$ and $\widehat{H}$ have order $p$. Any two Sylow $p$-subgroups of a finite group are conjugate ([[grp.sylow.conjugacy]]).

Step 4 needs exactly this $g$, and nothing weaker will do: that $\theta(\widehat{H})$ and $\widehat{H}$ are isomorphic, or that both are complements of $\widehat{N}$, does not give an element conjugating one to the other.

**Techniques.** None from the registry. The step quotes the conjugacy of Sylow subgroups.

**Where else.** This is the proof of [[grp.products.semidirect-isomorphism-converse]] in the case $|H| = p$; the same step with a general complement is what [[grp.solvable.schur-zassenhaus-conjugacy]] supplies; it is used in this form in [[grp.classification.order-p-squared-q-scheme]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.17 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 17.** Let $\varphi : H \to \operatorname{Aut}(N)$ be a homomorphism, and let $\operatorname{Hol}(N) = N \rtimes \operatorname{Aut}(N)$ be the semidirect product in which $\operatorname{Aut}(N)$ acts on $N$ by the identity homomorphism $\operatorname{Aut}(N) \to \operatorname{Aut}(N)$.

(a) Show that $\Phi(n, h) = (n, \varphi_h)$ is a homomorphism $N \rtimes_\varphi H \to \operatorname{Hol}(N)$, and find its kernel and its image.
(b) Deduce that if $\varphi$ is injective, then $N \rtimes_\varphi H$ is isomorphic to a subgroup of $\operatorname{Hol}(N)$ containing $\widehat{N}$, and that two injective actions with the same image give isomorphic products.
(c) Is it true that if $N \rtimes_\varphi H$ is isomorphic to a subgroup of $\operatorname{Hol}(N)$ containing $\widehat{N}$, then $\varphi$ is injective?

<details>
<summary>Solution</summary>

(a) In $\operatorname{Hol}(N)$ the product is $(n_1, \gamma_1)(n_2, \gamma_2) = (n_1 \gamma_1(n_2), \gamma_1 \gamma_2)$. So

$$\Phi(n_1, h_1)\, \Phi(n_2, h_2) = (n_1, \varphi_{h_1})(n_2, \varphi_{h_2}) = \bigl(n_1 \varphi_{h_1}(n_2),\ \varphi_{h_1} \varphi_{h_2}\bigr) = \bigl(n_1 \varphi_{h_1}(n_2),\ \varphi_{h_1 h_2}\bigr) = \Phi\bigl((n_1, h_1)(n_2, h_2)\bigr) ,$$

using that $\varphi$ is a homomorphism. The kernel is the set of $(n, h)$ with $n = e$ and $\varphi_h = \mathrm{id}$: $\ker \Phi = \lbrace (e, h) : h \in \ker \varphi \rbrace$. The image is $\lbrace (n, \gamma) : n \in N,\ \gamma \in \varphi(H) \rbrace$, which is the semidirect product $N \rtimes \varphi(H)$ of $N$ by the subgroup $\varphi(H)$ of $\operatorname{Aut}(N)$ acting by inclusion; it contains $\widehat{N} = \lbrace (n, \mathrm{id}) \rbrace$.

(b) If $\varphi$ is injective then $\ker \Phi$ is trivial and $\Phi$ is an isomorphism onto $N \rtimes \varphi(H)$. That subgroup depends only on the image $\varphi(H)$. So if $\varphi$ and $\psi$ are injective with $\varphi(H) = \psi(H)$, both products are isomorphic to the same subgroup of $\operatorname{Hol}(N)$. (This agrees with the criterion: $\beta = \psi^{-1} \circ \varphi$ is an automorphism of $H$ with $\psi \circ \beta = \varphi$.)

(c) No. Let $N = S_3$, $H = C_2$ and $\varphi$ trivial, so that $N \rtimes_\varphi H = S_3 \times C_2$ and $\varphi$ is not injective. Let $\tau = (1\,2)$. The subgroup $S_3 \rtimes \lbrace \mathrm{id}, c_\tau \rbrace$ of $\operatorname{Hol}(S_3)$ contains $\widehat{N}$, and by (b) it is isomorphic to $S_3 \rtimes C_2$ with $C_2$ acting as conjugation by $\tau$, which is isomorphic to $S_3 \times C_2$ (Exercise 5). So $S_3 \times C_2$ is isomorphic to a subgroup of $\operatorname{Hol}(S_3)$ containing $\widehat{N}$, although the trivial action is not injective.

**Techniques.** None from the registry in (a) and (b): the map is checked against the two product rules. In (c), [[tech.shear-the-complement]], through Exercise 5.

**Where else.** [[grp.products.holomorph]] and [[grp.products.holomorph-as-normaliser]]: every group in which $N$ is normal with a complement acting faithfully sits inside the holomorph; for $N = C_8$ the three subgroups $C_8 \rtimes C_2$ of this kind are Exercise 17 of [[lesson.grp.products.holomorph]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.18 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 18.** Let $D_4 = \langle r, s \rangle$ with $r$ a rotation of order $4$ and $s$ a reflection, so that $s r s^{-1} = r^{-1}$, and let $C_2 = \lbrace e, c \rbrace$. Let $G_s = D_4 \rtimes C_2$ with $c$ acting as conjugation by $s$, and $G_r = D_4 \rtimes C_2$ with $c$ acting as conjugation by $r$.

(a) Check that both are actions, and count the involutions of $G_s$, $G_r$ and $D_4 \times C_2$.
(b) Which of $G_s$, $G_r$ is isomorphic to $D_4 \times C_2$? Both act by inner automorphisms; what is the difference?

<details>
<summary>Solution</summary>

(a) Conjugation by $s$ has square $c_{s^2} = \mathrm{id}$, and conjugation by $r$ has square $c_{r^2} = \mathrm{id}$ because $r^2$ is central in $D_4$. So $c \mapsto c_s$ and $c \mapsto c_r$ define homomorphisms $C_2 \to \operatorname{Aut}(D_4)$.

$D_4$ has $5$ involutions: $r^2$ and the four reflections $s r^i$. In $D_4 \times C_2$ the element $(n, h)$ has square $(n^2, e)$, so the involutions are the pairs with $n^2 = e$ other than the identity: $6 \cdot 2 - 1 = 11$.

In a product where $c$ acts as conjugation by $w$, $(n, c)^2 = (n\, w n w^{-1}, e)$, which is the identity exactly when $w n w^{-1} = n^{-1}$.

- $w = s$: for $n = r^i$, $s r^i s^{-1} = r^{-i}$, true for all four. For $n = s r^i$, a reflection, $n^{-1} = n$, and $s (s r^i) s^{-1} = r^i s = s r^{-i}$, which equals $s r^i$ exactly when $r^{2i} = e$, that is $i \in \lbrace 0, 2 \rbrace$. So $6$ involutions outside $\widehat{N}$, and $5 + 6 = 11$ in $G_s$.
- $w = r$: for $n = r^i$, $r r^i r^{-1} = r^i$, which is $r^{-i}$ exactly for $i \in \lbrace 0, 2 \rbrace$. For $n = s r^i$: $r (s r^i) r^{-1} = s r^{-1} r^i r^{-1} = s r^{i-2} \ne s r^i$. So $2$ involutions outside, and $5 + 2 = 7$ in $G_r$.

(b) $G_s \cong D_4 \times C_2$: $t(c) = s$ is a homomorphism $C_2 \to D_4$, since $s^2 = e$, and [[grp.products.inner-action-gives-direct-product]] gives the isomorphism $(n, h) \mapsto (n\, t(h), h)$. $G_r \not\cong D_4 \times C_2$, having $7$ involutions against $11$.

The difference: the elements $n$ with $c_n = c_r$ are $r$ and $r^3 = r \cdot r^2$ (the coset of $r$ modulo the centre $\lbrace e, r^2 \rbrace$), both of order $4$. So there is no homomorphism $t : C_2 \to D_4$ with $c_{t(c)} = c_r$, and the theorem does not apply. For $c_s$ the element $s$ of order $2$ is available.

**Techniques.** [[tech.shear-the-complement]] for $G_s$; [[tech.count-elements-by-order]] and [[tech.distinguish-by-an-invariant]] for $G_r$.

**Where else.** [[grp.products.false-inner-action-gives-direct-product]] is the same phenomenon in $Q_8$; $G_s$ against the trivial action is the witness of [[grp.classification.false-inequivalent-actions-differ]]; the inner automorphisms of $D_4$ are in [[grp.zoo.d4-automorphisms]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.19 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 19.** Let $G = N \rtimes_\varphi H$. Prove that the following are equivalent.

(i) $\widehat{N}$ has a complement in $G$ that is normal in $G$.
(ii) There is a homomorphism $t : H \to N$ with $\varphi_h = c_{t(h)}$ for all $h \in H$.

<details>
<summary>Solution</summary>

(ii) $\Rightarrow$ (i) is part 1 of [[grp.products.inner-action-gives-direct-product]]: $K = \lbrace (t(h)^{-1}, h) \rbrace$ is a normal complement.

(i) $\Rightarrow$ (ii). Let $K$ be a complement of $\widehat{N}$ that is normal in $G$. Then $\widehat{N}$ and $K$ are normal subgroups with trivial intersection, so every element of $K$ commutes with every element of $\widehat{N}$ ([[grp.products.normal-trivial-intersection-commute]]).

A complement contains exactly one element of each coset of $\widehat{N}$ ([[grp.products.complement]]), and the coset of $(e, h)$ is $\lbrace (n, h) : n \in N \rbrace$. So for each $h \in H$ there is exactly one $d(h) \in N$ with $(d(h), h) \in K$, and $K = \lbrace (d(h), h) : h \in H \rbrace$.

*$K$ commutes with $\widehat{N}$.* For $n \in N$: $(d(h), h)(n, e) = (d(h)\varphi_h(n), h)$ and $(n, e)(d(h), h) = (n\, d(h), h)$. These are equal, so $d(h)\, \varphi_h(n) = n\, d(h)$, that is

$$\varphi_h(n) = d(h)^{-1}\, n\, d(h) \qquad\text{for all } n \in N,\ h \in H .$$

Put $t(h) = d(h)^{-1}$. Then $\varphi_h = c_{t(h)}$.

*$t$ is a homomorphism.* $K$ is a subgroup, so $(d(h), h)(d(k), k) = (d(h)\, \varphi_h(d(k)), hk)$ lies in $K$, and by uniqueness of the element of $K$ with second coordinate $hk$,

$$d(hk) = d(h)\, \varphi_h(d(k)) = d(h)\, d(h)^{-1}\, d(k)\, d(h) = d(k)\, d(h) .$$

Taking inverses, $t(hk) = d(hk)^{-1} = d(h)^{-1} d(k)^{-1} = t(h)\, t(k)$. $\blacksquare$

So "$\widehat{N}$ is a direct factor of $G$" ([[grp.products.retraction-gives-direct-factor]]) is the same as "the action is conjugation by a homomorphism into $N$". This is stronger than "$G \cong N \times H$ by some isomorphism", which does not require the isomorphism to respect $\widehat{N}$.

**Techniques.** [[tech.trap-a-commutator-in-two-normal-subgroups]] (through the cited theorem); [[tech.shear-the-complement]], read backwards: every normal complement is a sheared copy of $\widehat{H}$.

**Where else.** The map $d$ is a crossed homomorphism, and $K = H_d$ in the notation of [[grp.products.complements-and-crossed-homomorphisms]]; the equivalence of direct factors, retractions and normal complements is [[grp.products.retraction-gives-direct-factor]]; a complete normal subgroup always satisfies (ii), which is [[grp.products.holomorph-of-complete-group]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-isomorphism-criterion.20 form=prove marking=judged level=4 check=attacked,script -->
**Exercise 20.** Let $p$ be a prime and $q$ an odd prime dividing $p - 1$.

(a) Show that every element of order $q$ in $GL_2(\mathbb{F}_p)$ is conjugate to a diagonal matrix.
(b) Show that $GL_2(\mathbb{F}_p)$ has exactly $(q + 3)/2$ conjugacy classes of subgroups of order $q$.
(c) Deduce that there are exactly $(q + 5)/2$ groups of the form $(C_p \times C_p) \rtimes C_q$ up to isomorphism.
(d) What is the answer in (c) for $q = 2$ and $p$ odd?

<details>
<summary>Solution</summary>

The unit group $\mathbb{F}_p^\times$ is cyclic of order $p - 1$ ([[grp.homs.units-mod-p-cyclic]]), and $q$ divides $p - 1$, so it has exactly $q$ elements $\lambda$ with $\lambda^q = 1$; they form the subgroup $\mu$ of order $q$. Fix a generator $\omega$ of $\mu$. Then $x^q - 1 = \prod_{\lambda \in \mu} (x - \lambda)$ over $\mathbb{F}_p$, since both sides are monic of degree $q$ with the same $q$ roots.

(a) Let $A^q = I$, $A \ne I$. The minimal polynomial of $A$ divides $x^q - 1$, so it is a product of different factors $x - \lambda$ with $\lambda \in \mu$, and it has degree at most $2$ by the Cayley–Hamilton theorem. If it is $x - \lambda$, then $A = \lambda I$ is diagonal. If it is $(x - \lambda)(x - \lambda')$ with $\lambda \ne \lambda'$, then $(A - \lambda I)(A - \lambda' I) = 0$ with neither factor $0$, so neither factor is invertible; so $\lambda$ and $\lambda'$ are eigenvalues, and an eigenvector for each gives a basis in which $A$ is $\operatorname{diag}(\lambda, \lambda')$.

(b) For $(i, j) \in \mathbb{F}_q^2$, not both zero, let $D(i, j)$ be the subgroup generated by $\operatorname{diag}(\omega^i, \omega^j)$; it has order $q$. By (a), every subgroup of order $q$ is conjugate to some $D(i, j)$.

*When $D(i, j) = D(i', j')$.* The elements of $D(i, j)$ are $\operatorname{diag}(\omega^{ki}, \omega^{kj})$, $k \in \mathbb{F}_q$. So $D(i, j) = D(i', j')$ exactly when $(i', j') = k(i, j)$ for some $k \ne 0$: when $(i, j)$ and $(i', j')$ span the same line through the origin of the plane $\mathbb{F}_q^2$. That plane has $(q^2 - 1)/(q - 1) = q + 1$ such lines; write $[i : j]$ for the line spanned by $(i, j)$.

*When $D(i, j)$ and $D(i', j')$ are conjugate.* The swap matrix conjugates $\operatorname{diag}(x, y)$ to $\operatorname{diag}(y, x)$, so $D(i, j)$ is conjugate to $D(j, i)$. Conversely, if $g D(i, j) g^{-1} = D(i', j')$, then $g \operatorname{diag}(\omega^i, \omega^j) g^{-1} = \operatorname{diag}(\omega^{ki'}, \omega^{kj'})$ for some $k \ne 0$. Conjugate matrices have the same characteristic polynomial, so the pairs $(\omega^i, \omega^j)$ and $(\omega^{ki'}, \omega^{kj'})$ agree up to order: $(i, j) = k(i', j')$ or $(i, j) = k(j', i')$. So $[i : j] = [i' : j']$ or $[i : j] = [j' : i']$.

So the classes of subgroups of order $q$ correspond to the orbits of the swap $\sigma : [i : j] \mapsto [j : i]$ on the $q + 1$ lines. A line is fixed by $\sigma$ when $(j, i) = k(i, j)$ for some $k$; then $i = kj = k^2 i$ and $j = k^2 j$, and as $i, j$ are not both zero, $k^2 = 1$, so $k = \pm 1$: the fixed lines are $[1 : 1]$ and $[1 : -1]$, which are different because $q$ is odd. The other $q - 1$ lines are paired. The number of orbits is

$$2 + \frac{q - 1}{2} = \frac{q + 3}{2} .$$

(c) $\operatorname{Aut}(C_p \times C_p) = GL_2(\mathbb{F}_p)$ ([[grp.products.aut-of-elementary-abelian]]). By part 1 of [[grp.products.unique-nontrivial-action-of-prime]] the non-trivial actions of $C_q$ form $(q + 3)/2$ equivalence classes; with the trivial action, $(q + 5)/2$ classes. Since $q$ divides $p - 1$, $q \ne p$; so $p^2$ and $q$ are coprime and $q$ is prime, and by part 2 of [[grp.products.count-semidirect-products]] the number of groups equals the number of classes: $(q + 5)/2$. For $q = 3$ this is $4$, as in Exercise 9(c).

(d) For $q = 2$ the argument of (a) and (b) goes through with $\omega = -1$, but now the plane $\mathbb{F}_2^2$ has $3$ lines, $[1:0]$, $[0:1]$, $[1:1]$, and the swap fixes only $[1 : 1]$ (the lines $[1:1]$ and $[1:-1]$ coincide). Two orbits, so two classes of subgroups of order $2$, generated by $-I$ and $\operatorname{diag}(1, -1)$, and **three** groups, as in [[grp.products.eg-c3-squared-by-c2]] and Exercise 9(b). The formula $(q + 5)/2$ does not apply.

$\blacksquare$

*Not asked.* If instead $q$ is an odd prime dividing $p + 1$, multiplication by the nonzero elements of $\mathbb{F}_{p^2}$ gives a cyclic subgroup of order $p^2-1$ in $GL_2(\mathbb{F}_p)$. Since $|GL_2(\mathbb{F}_p)|=(p^2-1)p(p-1)$ and $q$ divides neither $p$ nor $p-1$, this subgroup contains a Sylow $q$-subgroup of $GL_2(\mathbb{F}_p)$. By part 3 of [[grp.products.unique-nontrivial-action-of-prime]], there is one class of non-trivial actions, giving two groups including the direct product.

**Techniques.** [[tech.do-linear-algebra-over-fp]], [[tech.classify-actions-up-to-equivalence]]; counting orbits of a group of order $2$ through its fixed points.

**Where else.** [[grp.linear.conjugacy-classes-of-gl2]] lists the diagonalisable classes used here; the count for $q = 3$ enters [[grp.classification.order-p-squared-q-scheme]]; the example hunt for a non-abelian group of order $75$ in [[lesson.grp.products.order-pq-and-metacyclic]] uses a prime $q = 3$ dividing $p + 1 = 6$, the case not treated here.

</details>

## Techniques in this lesson

**[[tech.classify-actions-up-to-equivalence]]: to list the semidirect products of $N$ by $H$, list the homomorphisms $H \to \operatorname{Aut}(N)$ and identify those that differ by automorphisms of $N$ and of $H$.** This lesson supplies the theorem behind the move ([[grp.products.semidirect-isomorphism-criterion]]), the count it gives ([[grp.products.count-semidirect-products]]) and its limits: the list has no repeats when the converse applies, and may have repeats otherwise. Used in all the examples and in Exercises 1, 2, 4, 8, 9, 12, 14, 15 and 20. Where else: [[grp.classification.order-p-squared-q-scheme]]; [[grp.classification.order-12]]; [[grp.products.semidirect-products-of-order-12]].

**[[tech.change-the-generator]]: when a cyclic group acts through a generator $x$, replace $x$ by another generator $x^k$; the multiplier becomes its $k$-th power and the group is unchanged.** Used in Case 1 of the pair, in the proof of [[grp.products.semidirect-cyclic-acting-group]] (where the exponent has to be lifted to one prime to $|H|$), in [[grp.products.eg-c5-by-c4-actions]] and in Exercises 1, 2, 3 and 8. It is not available when the acting group is infinite cyclic and the exponent needed is not $\pm 1$ ([[grp.products.false-conjugate-images-infinite-cyclic]]). Where else: [[grp.products.nonabelian-group-of-order-pq.proof-uniqueness-by-changing-the-generator]]; [[grp.classification.twist-up-to-generator-change]]; [[grp.homs.aut-of-cyclic]].

**[[tech.shear-the-complement]]: replace the complement $\lbrace (e, h) \rbrace$ by $\lbrace (d(h), h) \rbrace$ for a suitable map $d : H \to N$; with $d = t^{-1}$ for a homomorphism $t$ inducing the action, the new complement commutes with $N$.** Used in Proof A of [[grp.products.inner-action-gives-direct-product]], in [[grp.products.false-isomorphic-forces-equivalent-actions]], and in Exercises 5, 13, 17(c), 18 and 19. Where else: [[grp.products.complements-and-crossed-homomorphisms]], where every complement is a sheared copy of one; [[grp.products.holomorph-of-complete-group]]; [[grp.products.retraction-gives-direct-factor]].

**[[tech.distinguish-by-an-invariant]]: prove two groups are not isomorphic by computing something every isomorphism preserves.** The invariants used here: the number of involutions (the pair, [[grp.products.false-same-image-same-product]], [[grp.products.false-inner-action-gives-direct-product]], Exercises 3, 10, 11, 18); the order of the centre (Exercises 3, 4, 10, and the examples); being abelian; the number of normal subgroups of a given order (Exercise 9); the number of conjugacy classes of involutions (Exercise 12); the order of a centraliser, for elements of a group under its automorphisms (Exercise 13). Exercise 11 shows one invariant failing: the numbers of elements of each order do not tell $C_8 \times C_2$ from $C_8 \rtimes_5 C_2$. Where else: [[grp.homs.isomorphism-invariants]]; [[grp.classification.order-12-five-distinct]]; [[grp.products.semidirect-products-of-order-12.proof-distinguish-by-element-orders]].

**[[tech.transport-structure-along-an-isomorphism]]: carry a multiplication, or a statement, along a bijection instead of proving it again.** Used in Proof B of the criterion (each relabelling carries the product rule along a bijection of $N \times H$), in the proof of the converse (an isomorphism carries the solutions of $u^{|N|} = e$ to the solutions, and complements to complements), and in Exercise 5(c). Where else: [[grp.products.semidirect-relabel-factors]]; [[grp.products.normaliser-of-regular-subgroup]]; [[grp.cosets.conjugation-preserves-structure]].

**[[tech.pin-down-a-map-by-generator-images]]: a homomorphism is fixed by the images of generators.** Used whenever actions of a cyclic group are listed by multipliers, and in the proof of [[grp.products.semidirect-cyclic-acting-group]] ("two homomorphisms that agree at $x$ agree on $H$"). The witness of [[grp.products.false-same-image-same-product]] is what changes with two generators. Where else: [[grp.homs.homs-from-cyclic]]; [[grp.homs.aut-of-cyclic]].

**[[tech.define-on-generators-and-check-relations]]: define a homomorphism out of a semidirect product on the two factors and check the one conjugation relation.** Used in Proof B of [[grp.products.inner-action-gives-direct-product]]. Where else: [[grp.products.semidirect-universal-property]]; Exercise 10 of [[lesson.grp.products.semidirect-product]].

**[[tech.recognise-a-product-from-inside]]: two normal subgroups that meet in the identity and generate give a direct product.** Used in Proof A of [[grp.products.inner-action-gives-direct-product]]. Where else: [[grp.products.internal-direct-product]]; [[grp.products.internal-semidirect-product]].

**[[tech.show-normal-by-uniqueness]]: a subgroup that is the only one with a property preserved by isomorphisms is carried to its counterpart by every isomorphism.** Used in part 2 of [[grp.products.semidirect-isomorphism-converse]] ($\widehat{N}$ is the set of solutions of $u^{|N|} = e$), in [[grp.products.false-conjugate-images-infinite-cyclic]] ($\widehat{N}$ is the set of elements of finite order). Where else: [[grp.cosets.normal-coprime-index-unique]]; [[grp.homs.normal-hall-characteristic]].

**[[tech.count-elements-by-order]]: sort the elements by their order.** Used in the pair and in Exercises 10, 11 and 18, each time through the formula for $(x, 1)^2$. Where else: [[grp.products.order-in-product]]; [[grp.zoo.dn-involutions]].

**[[tech.do-linear-algebra-over-fp]]: treat $C_p \times C_p$ as a plane over $\mathbb{F}_p$, and its automorphisms as matrices.** Used in [[grp.products.eg-c3-squared-by-c2]] and Exercises 9 and 20, where classes of actions become classes of diagonalisable matrices. Where else: [[grp.products.aut-of-elementary-abelian]]; [[grp.products.holomorph-of-elementary-abelian]].

**[[tech.argue-one-prime-at-a-time]]: split $\mathbb{Z}/n$ into its parts of prime-power order, prove the statement for each, and reassemble.** Used in the claim of Exercise 10, where a congruence modulo $n$ is proved modulo each prime power and reassembled by the Chinese remainder theorem. (The lemma on lifting units also runs through the primes dividing $m$, but it does not split a group.) Where else: [[grp.products.crt]]; [[grp.zoo.units-mod-n-product-decomposition]].

**[[tech.trap-a-commutator-in-two-normal-subgroups]]: normal subgroups with trivial intersection commute elementwise.** Used in Exercise 19. Where else: [[grp.products.normal-trivial-intersection-commute]].

**[[tech.search-the-small-groups-first]], [[tech.drop-a-hypothesis]] and [[tech.tabulate-and-guess]].** The five false statements each drop or weaken one hypothesis of a theorem of this lesson, and their witnesses are among the first groups one would try: $S_3$, $C_8$, $Q_8$, $C_4 \times C_2$ acting on $C_3$. Used in Exercises 7, 13 and 15. Where else: [[grp.zoo.counterexamples]].

## Connections

*Inside the cluster.* The criterion is the case of equal factors of the relabelling theorem [[grp.products.semidirect-relabel-factors]], and its part 2 is the external form of the statement that a semidirect decomposition determines its action ([[grp.products.internal-semidirect-product]], part 3). The theorem on inner actions answers a question left open by [[grp.products.semidirect-direct-iff-trivial-action]]: the given complement is normal only for the trivial action, but another complement may be normal; Exercise 19 says exactly when, in the language of [[grp.products.retraction-gives-direct-factor]] and [[grp.products.complements-and-crossed-homomorphisms]]. The converse depends on conjugacy of complements, which fails in general ([[grp.products.false-complements-conjugate]]). Every product with an injective action lies in the holomorph (Exercise 17, [[grp.products.holomorph]]).

*What the results use.* The automorphism groups of cyclic groups ([[grp.homs.aut-of-cyclic]], [[grp.homs.units-mod-p-cyclic]]), of $C_p \times C_p$ ([[grp.products.aut-of-elementary-abelian]]) and of $V_4$ and $S_3$. Sylow's theorems for the conjugacy of complements when $H$ is a $p$-group ([[grp.sylow.conjugacy]]); for coprime orders in general the conjugacy is [[grp.solvable.schur-zassenhaus-conjugacy]], quoted and not used.

*What uses them.* The next lesson builds the groups of order $pq$ and the groups $C_n \rtimes C_m$ and uses [[grp.products.semidirect-cyclic-acting-group]] and [[grp.products.unique-nontrivial-action-of-prime]] for uniqueness ([[grp.products.nonabelian-group-of-order-pq]], [[grp.products.metacyclic-construction]], [[grp.products.semidirect-products-of-order-12]]). The classification lessons use the criterion and its converse to list each group once ([[grp.classification.order-p-squared-q-scheme]], [[grp.classification.order-12]], [[grp.classification.twist-up-to-generator-change]]). In the theory of extensions, equivalent actions are the split case of the classification of extensions with a given kernel and quotient ([[grp.extensions.schur-zassenhaus-abelian-kernel]] gives the conjugacy of complements for an abelian kernel).

*Overlap.* Part 2 of [[grp.classification.order-p-squared-q-scheme]] is parts 3 and 4 of the converse here, for $N$ and $H$ of prime-power orders; [[grp.classification.false-inequivalent-actions-differ]] is the false statement [[grp.products.false-isomorphic-forces-equivalent-actions]] with the witness $D_4$ in place of $S_3$. The three groups $C_8 \rtimes C_2$ serve as witness here and in [[grp.products.false-multiplier-order-determines-group]].

*Easily confused.* Equivalent actions give isomorphic groups; isomorphic groups need not come from equivalent actions. Conjugate images suffice for a finite cyclic acting group; isomorphic images do not, equal images do not for a non-cyclic or an infinite cyclic acting group, and equal kernels do not. An action by inner automorphisms gives the direct product only when it is conjugation by the values of a homomorphism. The count of [[grp.products.count-semidirect-products]] is of groups $N \rtimes H$ for one pair $(N, H)$; the same group may arise from another pair ([[grp.products.eg-d4-from-two-normal-factors]]).

## Check record

**Mathematical audit, 10 December 2026.** Re-derived the action equivalence criteria, checked the examples, counterexamples and exercises, and ran the existing Python check and the independent SageMath check. The writer's own doubts are in `notes/12-semidirect-isomorphism-criterion.writer.md`.

**Script.** `checks/semidirect_isomorphism_criterion.py` (plain Python, standard library only; a few seconds) builds finite groups as sets with a multiplication function, forms semidirect products from an action function, and asserts the following. A unit marked `script` has its concrete claims asserted; where the unit also makes a general claim, the script tests instances only, and these are listed.

- The pair: $(x, j) \mapsto (x, -j)$ is an isomorphism $C_7 \rtimes_2 C_3 \to C_7 \rtimes_4 C_3$ and the identity map is not a homomorphism; the numbers of involutions $5, 3, 9$ and the full lists of element orders of $C_8 \rtimes_t C_2$.
- [[grp.products.semidirect-isomorphism-criterion]] and [[grp.products.equivalent-actions]] (general; instances only): on $N = \mathbb{F}_3^2$ with $H$ a copy of $S_3$ in $GL_2(\mathbb{F}_3)$, for $12$ pairs $(\alpha, \beta)$ the map $(\alpha, \beta)$ is an isomorphism onto the product for $(\alpha, \beta) \cdot \varphi$, and the maps with $\beta^{-1}$ or $\alpha^{-1}$ in the wrong place fail in $8$ and $9$ of the $12$ cases; for $C_7 \rtimes_2 C_3 \to C_7 \rtimes_4 C_3$, the factor-preserving homomorphisms are exactly the six pairs with $\beta$ the inversion.
- [[grp.products.semidirect-cyclic-acting-group]] (general; instances only): the lemma on lifting units for all $d$ dividing $m \le 120$, with the recipe of the proof; for cyclic $N$ of order at most $30$ and $H$ of order at most $12$, equal images if and only if one orbit, and the explicit isomorphism when the order is at most $60$; for $\operatorname{Aut}(N) = GL_2(\mathbb{F}_3)$ and $m = 2, 3, 4, 6, 8$, the number of orbits on homomorphisms equals the number of classes of cyclic subgroups of order dividing $m$ ($3, 2, 4, 5, 5$). Part 3 (infinite cyclic) is not tested.
- [[grp.products.unique-nontrivial-action-of-prime]] (general; instances only): one class of subgroups of order $3$ and of order $2$ in $GL_2(\mathbb{F}_2)$; one non-trivial orbit for eight cyclic pairs.
- [[grp.products.inner-action-gives-direct-product]] (general; instances only): the map $(n, h) \mapsto (n\, t(h), h)$ is an isomorphism for $S_3 \rtimes C_2$, $S_4 \rtimes S_3$, $S_3 \rtimes S_3$ and $Q_8 \rtimes Q_8$; the complement $K$ commutes with $\widehat{N}$ in the first.
- [[grp.products.semidirect-isomorphism-converse]] (general; instances only): in $32$ products of coprime orders $\widehat{N}$ is the set of solutions of $u^{|N|} = e$, and in two products of non-coprime orders it is not. Parts 1, 3 and 4 are not tested as such.
- [[grp.products.count-semidirect-products]] (general; instances only): for $14$ cyclic pairs the number of orbits equals the number of groups told apart by element orders and the order of the centre.
- The five examples: every count, order of a centre, list of element orders and explicit isomorphism stated. In [[grp.products.eg-group-acting-on-itself-by-conjugation]] only the isomorphism $(n, h) \mapsto (nh, h)$ for $S_3$ and $Q_8$ is asserted; the identification with the holomorph is not.
- [[grp.products.false-isomorphic-forces-equivalent-actions]]: the isomorphism, and that each pair of cyclic groups with $|N||H| \le 11$ gives at most one abelian and one non-abelian product. [[grp.products.false-same-image-same-product]]: $3$ and $7$ involutions, the two kernels, and the equivalence of the third action. [[grp.products.false-isomorphic-images-same-product]]: $5, 3, 9$. [[grp.products.false-inner-action-gives-direct-product]]: $7$ and $3$ involutions, and the square of the sheared element. The minimality arguments in the first three are in the text; the script supports only the part named.
- [[grp.products.false-conjugate-images-infinite-cyclic]] has no `script` mark: the groups are infinite, and the script checks only the arithmetic modulo $11$.
- Exercises 1 to 5, 7 to 15 and 17 to 20: the stated answers (the counts, orders of centres, numbers of involutions and explicit isomorphisms); intermediate arithmetic, such as the lists of cubes modulo $7$ or of squares modulo $15$, is not asserted line by line. For general statements the instances are: Exercise 8, twelve pairs of primes; Exercise 10, all $n \le 64$ by the formulas and all $n \le 26$ by building the groups; Exercise 12(c), the three indices computed on a box of the lattice $\mathbb{Z}^2$ (parts (a), (b) are not tested); Exercise 15, thirteen and eleven pairs of primes; Exercise 17, the embedding of $C_7 \rtimes_2 C_3$ in the affine maps of $\mathbb{Z}/7$ only; Exercise 19, six products; Exercise 20, the count $(q + 3)/2$ for $(p, q) = (7, 3), (13, 3), (11, 5)$ and the cases $q = 2$, $q$ dividing $p + 1$ and $q = p$ on small primes.
- Exercises 6 and 16 and all proof units have no `script` mark.

**Objections resolved.** Corrected the scope of the orbit count, the same-image criterion and the roots-of-unity count. Added the generating argument for the central product and supplied the Sylow calculation for the case in which the acting prime divides one more than the field size.

**Departures from the plan.**

- The letters: the plan writes $a \in \operatorname{Aut}(H)$, $b \in \operatorname{Aut}(N)$ and $f, f'$; the lesson writes $\alpha \in \operatorname{Aut}(N)$, $\beta \in \operatorname{Aut}(H)$ and $\varphi, \psi$, as in [[grp.products.semidirect-relabel-factors]].
- [[grp.products.semidirect-cyclic-acting-group]]: the plan's statement, for any cyclic $H$, is false for $H$ infinite cyclic. The lesson states it for finite cyclic $H$, adds what is true for $\mathbb{Z}$ (part 3) and the false statement [[grp.products.false-conjugate-images-infinite-cyclic]]. It also states the converse direction (part 1), so that the theorem is an equivalence.
- [[grp.products.semidirect-isomorphism-criterion]]: part 2 is added (the isomorphisms that respect both factors are exactly the pairs $(\alpha, \beta)$).
- [[grp.products.semidirect-isomorphism-converse]]: a general part 1 without coprimality is added; the conjugacy of complements is proved for $|H|$ a prime power and otherwise quoted.
- [[grp.products.inner-action-gives-direct-product]]: part 3 (trivial centre) and the false statement [[grp.products.false-inner-action-gives-direct-product]] are added. The plan's two ideas for its proof are written as two proofs and are said to be one idea.
- [[grp.products.unique-nontrivial-action-of-prime]]: part 1 (classes of actions are classes of subgroups of order $p$) and the case of cyclic Sylow subgroups are added.
- [[grp.products.count-semidirect-products]]: part 3 (cyclic $H$) is added.
- Units added: [[grp.products.equivalent-actions]], [[grp.products.eg-d4-from-two-normal-factors]], [[grp.products.eg-group-acting-on-itself-by-conjugation]], the two false statements named above, and one proof each for the theorems on an acting group of prime order and on counting.
- The plan's theme "show the three groups $C_8 \rtimes C_2$ are pairwise non-isomorphic and none is $C_8 \times C_2$, by counting elements of order 2 and 4" cannot be done as worded: $C_8 \rtimes_5 C_2$ and $C_8 \times C_2$ have the same number of elements of every order. Exercise 11 says so and uses commutativity for that pair.
- The plan's explore theme asks when the number of groups $C_p \rtimes C_{q^2}$ or $C_{p^2} \rtimes C_q$ "is 2, 3 or 4". The value $4$ does not occur; Exercise 15 proves the values are $1, 2, 3$ and $1, 2$.
- The theme listing actions for nine pairs $(N, H)$ is split between the examples and Exercises 1, 2 and 4; $(C_{15}, C_4)$ and $(C_{13}, C_4)$ are added. The theme on $C_p^2 \rtimes C_q$ uses $(p, q) = (2, 3), (5, 2), (7, 3), (2, 2)$, with $(3, 2)$ as an example, and Exercise 20 (level 4) proves the general count. The theme "prove the criterion" is the order-lines Exercise 6; "prove the cyclic theorem and show where cyclic is used" is the proof unit together with Exercises 3(d), 7 and 14.
- The theme "prove the converse for $H$ of prime order" is the fill-step Exercise 16. Exercises 18, 19 and 20 are not among the plan's themes (Exercise 20 generalises one).
- The plan's connection from the converse to `grp.solvable.schur-zassenhaus` is replaced by connections to [[grp.solvable.schur-zassenhaus-conjugacy]], the unit that states the conjugacy, and to [[grp.sylow.conjugacy]], which is what the proof uses.
- The plan's `assumes` entries `grp.homs.characteristic-subgroup` and `grp.foundations.cyclic-by-counting` are not used and are not in the front matter.
- [[tech.change-the-generator]] and [[tech.shear-the-complement]] are in the plan but not in the registry; they are proposed in `proposals.yaml`.
