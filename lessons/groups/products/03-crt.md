---
id: lesson.grp.products.crt
title: The Chinese remainder theorem for cyclic groups
cluster: grp.products
state: draft
assumes:
  - id: grp.products.direct-product
    reason: Every statement is about a direct product of groups, with the componentwise operation.
  - id: grp.products.order-in-product
    reason: Proof A of Theorem 1, Proof A of Theorem 4, part 1 of the proof of Theorem 7, the Remark after Proof A of Theorem 1, the examples of four factors and of Z/4 x Z/6, the false statements that drop the coprimality from Theorems 1 and 4, and the solutions of Exercises 2, 7, 8, 10, 18 and 19 compute the order of an element of a product as the least common multiple of the orders of its entries.
  - id: grp.products.product-abelian-iff
    reason: Proof B of Theorem 4 uses part 2 of that proposition, that the factors of a cyclic direct product are cyclic.
  - id: grp.products.product-commutative-associative
    reason: Proof B of Theorem 4, the proof of Theorem 7 and the solutions of Exercises 3 and 13 regroup and reorder the factors of a product up to isomorphism.
  - id: grp.products.internal-product-of-many
    reason: Theorem 5 says that a cyclic group is the internal direct product of several of its subgroups, in the sense of that theorem.
  - id: grp.foundations.cyclic-classification
    reason: Proof B of Theorem 4, the last paragraph of Proof A of Theorem 4, the solutions of Exercises 6 and 9 and the notation C_n use that a cyclic group of order n is isomorphic to Z/n, and an infinite one to Z.
  - id: grp.foundations.order-of-element
    reason: Proof A of Theorem 1, part 1 of the proof of Theorem 9 and the solution of Exercise 13 use that a power or multiple of an element is the identity exactly when the order of the element divides the exponent.
  - id: grp.foundations.order-of-power
    reason: The proof of Theorem 5 and the solution of Exercise 8 use |g^k| = n / gcd(n, k) when |g| = n.
  - id: grp.foundations.subgroups-of-cyclic
    reason: Proof A of Theorem 4 and the solution of Exercise 9 use that a subgroup of a cyclic group is cyclic; the solutions of Exercises 9 and 16 use that a cyclic group of order n has exactly one subgroup of each order dividing n (in Exercise 9, that a subgroup of prime order p exists in each of two factors).
  - id: grp.foundations.elements-of-order-d-in-cyclic
    reason: Proof D of Theorem 1 uses that a cyclic group has at most p - 1 elements of prime order p, and the solution of Exercise 15(b) that it has at most one element of order 2.
  - id: grp.foundations.generators-of-cyclic
    reason: Proof A of Theorem 6 uses that a residue coprime to q generates Z/q; the solutions of Exercises 8 and 12 count the generators of a cyclic group of order n as phi(n).
  - id: grp.foundations.lattice-of-z
    reason: Bezout's identity mZ + nZ = gcd(m, n) Z is used in Proof C of Theorem 1, the proof of Theorem 5, the proof of Theorem 9 and the solution of Exercise 11; mZ cap nZ = lcm(m, n) Z is used in Proof B of Theorem 1, the proof of Lemma 3 (extended there to several integers by induction) and the solutions of Exercises 4(c), 11 and 20.
  - id: grp.foundations.order-divides-group-order
    reason: Proof A of Theorem 4, the proof of Theorem 9, the false statement that U(n) is always cyclic and the solutions of Exercises 7 and 13 use that the order of an element of a finite group divides the order of the group.
  - id: grp.foundations.units-mod-n
    reason: Theorem 8 is about the unit groups modulo n, and Euler's phi is defined as their order.
  - id: grp.cosets.fermat-euler
    reason: Proof B of Theorem 2 uses that z^phi(m) = 1 mod m when gcd(z, m) = 1.
  - id: grp.homs.homomorphism
    reason: The maps of Theorems 1 and 2 are homomorphisms, and kernels are used in Proof B of Theorem 1.
  - id: grp.homs.first-isomorphism
    reason: Proof B of Theorem 1 identifies the image of Z in Z/m x Z/n with Z modulo the kernel.
  - id: grp.homs.automorphism-group
    reason: Theorem 9 and the solution of Exercise 17 are about the automorphism group of a product.
  - id: grp.homs.aut-of-cyclic
    reason: The last part of Theorem 8 and the solution of Exercise 17 identify Aut(C_n) with the unit group modulo n.
  - id: grp.foundations.isomorphism-preserves-order
    reason: The solutions of Exercises 3 and 6 tell groups apart by the orders of their elements.
  - id: grp.actions.cauchy
    reason: The solution of Exercise 19 uses that a finite group whose order is divisible by a prime p has an element of order p.
  - id: grp.zoo.s3
    reason: The solution of Exercise 16 uses the list of the six subgroups of S_3.
techniques: [tech.compute-order-as-lcm, tech.identify-a-quotient-by-a-surjection, tech.compare-sizes-to-force-equality, tech.bezout-on-exponents, tech.count-elements-by-order, tech.map-into-a-product-by-components, tech.argue-one-prime-at-a-time, tech.squeeze-by-coprime-divisibility, tech.distinguish-by-an-invariant, tech.count-two-ways, tech.pin-down-a-map-by-generator-images, tech.fibres-are-cosets]
connections:
  - from: grp.products.crt
    rel: same-idea-as
    to: grp.foundations.commuting-coprime-orders
    reason: In Z/m x Z/n the generator (1, 1) is the sum of the commuting elements (1, 0) and (0, 1), of coprime orders m and n, and its order mn is what that theorem gives.
  - from: grp.products.crt
    rel: uses
    to: grp.products.order-in-product
    reason: Proof A decides whether Z/m x Z/n is cyclic from the order lcm(m, n) of (1, 1), which is given by that theorem.
  - from: grp.products.crt-congruences
    rel: generalises
    to: grp.products.crt
    reason: Theorem 2 is the statement of Theorem 1 for r pairwise coprime moduli; for r = 2 it is the implication (1) implies (2) of Theorem 1(b), since Theorem 2 assumes the moduli coprime.
  - from: grp.products.product-of-cyclics-cyclic-iff
    rel: generalises
    to: grp.products.crt
    reason: Theorem 4 with two factors Z/m and Z/n is the equivalence of statements 1 and 3 of Theorem 1(b).
  - from: grp.products.cyclic-coprime-splitting
    rel: generalises
    to: grp.foundations.coprime-factorisation
    reason: The case n = 2 of Theorem 5 splits an element of order d_1 d_2, with d_1 and d_2 coprime, into commuting powers of orders d_1 and d_2.
  - from: grp.products.crt-prime-powers
    rel: specialises
    to: grp.abelian.primary-decomposition
    reason: Theorem 6 is the primary decomposition of the finite abelian group Z/n; its p-primary part is the subgroup of order p^a.
  - from: grp.products.crt-units
    rel: uses
    to: grp.homs.aut-of-cyclic
    reason: With Aut(Z/n) identified with the unit group modulo n, Theorem 8 gives Aut(C_mn) isomorphic to Aut(C_m) x Aut(C_n) for coprime m and n.
  - from: grp.products.crt-units
    rel: illuminates
    to: grp.foundations.totient-multiplicative
    reason: Counting the two sides of the isomorphism of Theorem 8 gives phi(mn) = phi(m) phi(n) for coprime m and n.
  - from: grp.products.aut-of-coprime-product
    rel: specialises
    to: grp.products.goursat
    reason: In Goursat's description of a subgroup by an isomorphism A/A_0 -> B/B_0, the order of A/A_0 divides |G| and that of B/B_0 divides |H|; when these are coprime both quotients are trivial and the subgroup is A x B, which is part 2 of Theorem 9.
  - from: grp.products.aut-of-coprime-product
    rel: specialises
    to: grp.products.aut-of-product-factorwise
    reason: That theorem identifies Aut(G) x Aut(H) with the automorphisms preserving G x 1 and 1 x H; part 1 of Theorem 9 shows that every automorphism does so when the orders are coprime.
checks:
  scripts: [checks/crt.py]
  attack: {date: 2026-12-05, objections: 22, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 16 changed units, the units with an error or gap in round 1, and the front matter"}
---

# The Chinese remainder theorem for cyclic groups

Throughout, for an integer $n \ge 1$, $\mathbb{Z}/n$ is the group of residues modulo $n$ under addition, and $x \bmod n$ is the residue of an integer $x$. It is cyclic of order $n$, generated by $1$, and every cyclic group of order $n$ is isomorphic to it ([[grp.foundations.cyclic-classification]]); $C_n$ stands for a cyclic group of order $n$ written multiplicatively. For positive integers $m, n$, $\gcd(m, n) \cdot \operatorname{lcm}(m, n) = mn$. *Bezout's identity*: there are integers $u, v$ with $um + vn = \gcd(m, n)$; this is the statement $m\mathbb{Z} + n\mathbb{Z} = \gcd(m, n)\mathbb{Z}$ of [[grp.foundations.lattice-of-z]], which also gives $m\mathbb{Z} \cap n\mathbb{Z} = \operatorname{lcm}(m, n)\mathbb{Z}$. Integers $m_1, \dots, m_r$ are *pairwise coprime* if $\gcd(m_i, m_j) = 1$ whenever $i \ne j$. Two facts of arithmetic are used often, both consequences of Euclid's lemma (a prime dividing a product divides a factor):

- (E1) if $c$ is coprime to each of $b_1, \dots, b_k$, then $c$ is coprime to $b_1 \cdots b_k$;
- (E2) if pairwise coprime integers $m_1, \dots, m_r$ all divide $z$, then $m_1 \cdots m_r$ divides $z$.

For (E1): a prime dividing $c$ and the product would divide some $b_j$. For (E2), induct on $r$: if $P = m_1 \cdots m_{r-1}$ divides $z$, write $z = Py$; then $m_r$ divides $Py$ and is coprime to $P$ by (E1), so $m_r$ divides $y$: by Bezout $1 = uP + v m_r$ for some integers $u, v$, so $y = u(Py) + v m_r y = uz + v m_r y$, and $m_r$ divides both terms. Hence $P m_r$ divides $z$.

## Two cases first

<!-- unit: kind=pair id=grp.products.pair-z6-and-z8 check=attacked,script -->
**Reducing a residue twice.**

*Case 1: from $\mathbb{Z}/6$ to $\mathbb{Z}/2 \times \mathbb{Z}/3$.* Send each residue $x$ modulo $6$ to the pair $(x \bmod 2,\ x \bmod 3)$. This makes sense because $2$ and $3$ divide $6$: integers congruent modulo $6$ are congruent modulo $2$ and modulo $3$.

| $x$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| $(x \bmod 2,\ x \bmod 3)$ | $(0,0)$ | $(1,1)$ | $(0,2)$ | $(1,0)$ | $(0,1)$ | $(1,2)$ |

All six pairs appear, each once.

*Case 2: from $\mathbb{Z}/8$ to $\mathbb{Z}/2 \times \mathbb{Z}/4$.* Send $x$ to $(x \bmod 2,\ x \bmod 4)$, again well defined because $2$ and $4$ divide $8$.

| $x$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| $(x \bmod 2,\ x \bmod 4)$ | $(0,0)$ | $(1,1)$ | $(0,2)$ | $(1,3)$ | $(0,0)$ | $(1,1)$ | $(0,2)$ | $(1,3)$ |

Only four of the eight pairs appear, each twice. The pairs $(0,1)$, $(1,0)$, $(0,3)$ and $(1,2)$ never appear.

**Prompt.** Both maps add residues entry by entry, so both are homomorphisms between groups of the same order. Why does the first hit every pair and the second only half of them? At which $x$ does the second table start to repeat, and what is special about that number? Which pairs does the second map miss?

<details>
<summary>What the two cases share, and where they part</summary>

In both cases the table repeats as soon as $x$ is a multiple of both moduli: the map sends $x$ to $(0, 0)$ exactly when $x$ is divisible by both, that is by their least common multiple. In Case 1 that is $\operatorname{lcm}(2, 3) = 6$, so the six residues have six different images and the map is a bijection. In Case 2 it is $\operatorname{lcm}(2, 4) = 4$, which is less than $8$: the residue $4$ goes to $(0,0)$, the table repeats with period $4$, and only $4$ pairs are reached.

The pairs that are missed in Case 2 are those whose entries have different parity. A residue $x$ and its reductions $x \bmod 2$ and $x \bmod 4$ all have the parity of $x$, so a pair that is hit has entries congruent modulo $2 = \gcd(2, 4)$. In Case 1 the gcd is $1$ and this condition says nothing.

So the whole difference is the gcd: when it is $1$ the least common multiple is the product, and the map is an isomorphism. That is the Chinese remainder theorem.

</details>

## Statements

<!-- unit: kind=theorem id=grp.products.crt check=attacked -->
**Theorem 1 (Chinese remainder theorem for two cyclic groups).** Let $m, n \ge 1$.

(a) The rule $\theta(x \bmod mn) = (x \bmod m,\ x \bmod n)$ is a well-defined homomorphism $\theta : \mathbb{Z}/mn \to \mathbb{Z}/m \times \mathbb{Z}/n$.

(b) The following are equivalent:
  1. $\gcd(m, n) = 1$;
  2. $\theta$ is an isomorphism;
  3. $\mathbb{Z}/m \times \mathbb{Z}/n$ is cyclic.

So $C_m \times C_n \cong C_{mn}$ exactly when $m$ and $n$ are coprime. In the language of congruences, (1) implies (2) says: if $\gcd(m, n) = 1$, then for all integers $a$ and $b$ there is an integer $x$ with $x \equiv a \pmod m$ and $x \equiv b \pmod n$, and the solutions form a single residue class modulo $mn$.

<!-- unit: kind=theorem id=grp.products.crt-congruences check=attacked -->
**Theorem 2 (Chinese remainder theorem for $r$ moduli).** Let $r \ge 1$, let $m_1, \dots, m_r \ge 1$ be pairwise coprime, and let $M = m_1 m_2 \cdots m_r$.

(a) The rule $\Theta(x \bmod M) = (x \bmod m_1, \dots, x \bmod m_r)$ is an isomorphism $\Theta : \mathbb{Z}/M \to \mathbb{Z}/m_1 \times \cdots \times \mathbb{Z}/m_r$.

(b) Equivalently: for all integers $a_1, \dots, a_r$ the system $x \equiv a_i \pmod{m_i}$ ($i = 1, \dots, r$) has a solution, and its solutions form a single residue class modulo $M$.

Statement (b) is (a) read through the definitions: $\Theta$ is well defined and a homomorphism because each $m_i$ divides $M$; its surjectivity is the existence of a solution; its injectivity says that two solutions are congruent modulo $M$; and any integer congruent modulo $M$ to a solution is again a solution, because each $m_i$ divides $M$.

<!-- unit: kind=theorem id=grp.products.lcm-equals-product check=attacked -->
**Lemma 3 (when the lcm is the product).** Let $n_1, \dots, n_m \ge 1$. Then $\operatorname{lcm}(n_1, \dots, n_m) = n_1 n_2 \cdots n_m$ if and only if $n_1, \dots, n_m$ are pairwise coprime.

<!-- unit: kind=theorem id=grp.products.product-of-cyclics-cyclic-iff check=attacked -->
**Theorem 4 (when a finite product is cyclic).** Let $m \ge 1$ and let $G_1, \dots, G_m$ be finite groups. Then $G_1 \times \cdots \times G_m$ is cyclic if and only if every $G_i$ is cyclic and the orders $|G_1|, \dots, |G_m|$ are pairwise coprime. In particular $C_{n_1} \times \cdots \times C_{n_m}$ is cyclic exactly when $n_1, \dots, n_m$ are pairwise coprime, and then it is isomorphic to $C_{n_1 \cdots n_m}$.

The hypothesis that the $G_i$ are finite is needed: Exercise 6 settles what happens when a factor is infinite.

<!-- unit: kind=theorem id=grp.products.cyclic-coprime-splitting check=attacked -->
**Theorem 5 (splitting a cyclic group along coprime factors of its order).** Let $a$ be an element of a group, of finite order $d = d_1 d_2 \cdots d_n$, where $n \ge 1$ and $d_1, \dots, d_n \ge 1$ are pairwise coprime. Put $e_i = d / d_i$ and $a_i = a^{e_i}$. Then:

1. $a_i$ has order $d_i$;
2. every element of $\langle a \rangle$ is a product $x_1 x_2 \cdots x_n$ with $x_i \in \langle a_i \rangle$, so $\langle a \rangle = \langle a_1 \rangle \langle a_2 \rangle \cdots \langle a_n \rangle$ as a set of products;
3. the multiplication map $\mu : \langle a_1 \rangle \times \cdots \times \langle a_n \rangle \to \langle a \rangle$, $\mu(x_1, \dots, x_n) = x_1 \cdots x_n$, is an isomorphism. So $\langle a \rangle$ is the internal direct product of $\langle a_1 \rangle, \dots, \langle a_n \rangle$ ([[grp.products.internal-product-of-many]]), and $C_d \cong C_{d_1} \times \cdots \times C_{d_n}$.

<!-- unit: kind=theorem id=grp.products.crt-prime-powers check=attacked -->
**Theorem 6 (a cyclic group is the product of its prime-power parts).** Let $n \ge 2$ and $n = p_1^{a_1} \cdots p_r^{a_r}$ with $p_1, \dots, p_r$ distinct primes and each $a_i \ge 1$. Then $x \bmod n \mapsto (x \bmod p_1^{a_1}, \dots, x \bmod p_r^{a_r})$ is an isomorphism

$$\mathbb{Z}/n \cong \mathbb{Z}/p_1^{a_1} \times \cdots \times \mathbb{Z}/p_r^{a_r} .$$

Inside $\mathbb{Z}/n$, the factor $\mathbb{Z}/p_i^{a_i}$ corresponds to the subgroup generated by $n / p_i^{a_i}$, and $\mathbb{Z}/n$ is the internal direct sum of these $r$ subgroups.

<!-- unit: kind=theorem id=grp.products.crt-general-gcd check=attacked -->
**Theorem 7 (any two moduli).** Let $m, n \ge 1$, $g = \gcd(m, n)$ and $l = \operatorname{lcm}(m, n)$.

1. The image of the homomorphism $\pi : \mathbb{Z} \to \mathbb{Z}/m \times \mathbb{Z}/n$, $\pi(k) = (k \bmod m,\ k \bmod n)$, is the set $D = \lbrace (a, b) : a \equiv b \pmod g \rbrace$, a cyclic subgroup of order $l$ generated by $(1, 1)$. (The condition makes sense because $g$ divides $m$ and $n$.)
2. $\mathbb{Z}/m \times \mathbb{Z}/n \cong \mathbb{Z}/g \times \mathbb{Z}/l$.

<!-- unit: kind=theorem id=grp.products.crt-units check=attacked -->
**Theorem 8 (unit groups).** Let $m, n \ge 1$ be coprime, and write $U(k)$ for the group of units modulo $k$ under multiplication ([[grp.foundations.units-mod-n]]). Then $x \mapsto (x \bmod m,\ x \bmod n)$ is an isomorphism

$$U(mn) \cong U(m) \times U(n) .$$

Consequently $\varphi(mn) = \varphi(m)\varphi(n)$, where $\varphi(k) = |U(k)|$ ([[grp.foundations.totient-multiplicative]]); and since $\operatorname{Aut}(C_k) \cong U(k)$ ([[grp.homs.aut-of-cyclic]]), $\operatorname{Aut}(C_{mn}) \cong \operatorname{Aut}(C_m) \times \operatorname{Aut}(C_n)$.

<!-- unit: kind=theorem id=grp.products.aut-of-coprime-product check=attacked -->
**Theorem 9 (products of groups of coprime orders).** Let $G$ and $H$ be finite groups with $\gcd(|G|, |H|) = 1$. Write $G_1 = G \times 1$ and $H_1 = 1 \times H$ for the copies of the factors in $G \times H$.

1. $G_1$ is the set of $x \in G \times H$ with $x^{|G|} = e$, and $H_1$ is the set of $x$ with $x^{|H|} = e$. So every automorphism of $G \times H$ maps $G_1$ onto $G_1$ and $H_1$ onto $H_1$.
2. Every subgroup $L$ of $G \times H$ is $A \times B$ for one subgroup $A \le G$ and one subgroup $B \le H$, namely the images of $L$ under the two projections.
3. Every automorphism of $G \times H$ has the form $(g, h) \mapsto (\alpha(g), \beta(h))$ with $\alpha \in \operatorname{Aut}(G)$ and $\beta \in \operatorname{Aut}(H)$, and $(\alpha, \beta) \mapsto \big((g, h) \mapsto (\alpha(g), \beta(h))\big)$ is an isomorphism $\operatorname{Aut}(G) \times \operatorname{Aut}(H) \to \operatorname{Aut}(G \times H)$.

The coprimality is needed for all three parts: see [[grp.products.false-aut-of-product]] and Exercise 19.

## Proofs

<!-- unit: kind=proof id=grp.products.crt.proof-order-of-one-one of=grp.products.crt check=attacked -->
**Proof A of Theorem 1: the order of $(1, 1)$.**

*Idea.* $\theta$ is "take multiples of $(1, 1)$", and $(1, 1)$ has order $\operatorname{lcm}(m, n)$, which is $mn$ exactly when the gcd is $1$. Conversely every element is killed by the lcm, so nothing can have order $mn$ unless the lcm is $mn$.

*Part (a).* If $x \equiv x' \pmod{mn}$ then $mn$ divides $x - x'$, so $m$ and $n$ divide it, and $x \equiv x' \pmod m$, $x \equiv x' \pmod n$. So $\theta$ is well defined. The residue of a sum is the sum of the residues, in each entry, so $\theta$ is a homomorphism. Note that $\theta(x \bmod mn) = x \cdot (1, 1)$, the sum of $x$ copies of $(1, 1)$ when $x \ge 0$.

*(1) implies (2).* In $\mathbb{Z}/m$ the element $1$ has order $m$, and in $\mathbb{Z}/n$ order $n$. By [[grp.products.order-in-product]] the element $(1, 1)$ has order $\operatorname{lcm}(m, n) = mn / \gcd(m, n) = mn$. So the multiples of $(1, 1)$ form a subgroup of order $mn$, which is the whole of $\mathbb{Z}/m \times \mathbb{Z}/n$. These multiples are the values of $\theta$, so $\theta$ is surjective. A surjective map between two finite sets with $mn$ elements each is injective, so $\theta$ is an isomorphism.

*(2) implies (3).* $\mathbb{Z}/mn$ is cyclic, generated by $1$, and an isomorphism carries a generator to a generator: every element is $\theta(x) = x\,\theta(1)$.

*(3) implies (1).* Let $l = \operatorname{lcm}(m, n)$. For every element, $l \cdot (a, b) = (la \bmod m,\ lb \bmod n) = (0, 0)$, because $m$ and $n$ divide $l$. So the order of every element divides $l$ ([[grp.foundations.order-of-element]]). If the group is cyclic it has an element of order $mn$, its own order; so $mn$ divides $l$. Also $l$ divides $mn$, since $mn$ is a common multiple of $m$ and $n$. Hence $l = mn$ and $\gcd(m, n) = mn / l = 1$. $\blacksquare$

*Remark.* The test used in the last step is the general one: a finite group is cyclic exactly when it has an element whose order equals the order of the group. For a product $\mathbb{Z}/n_1 \times \cdots \times \mathbb{Z}/n_k$ the largest order of an element is $\operatorname{lcm}(n_1, \dots, n_k)$: the element $(1, \dots, 1)$ has that order ([[grp.products.order-in-product]]), and that lcm times any element is $0$, because every $n_i$ divides it. So the question "is it cyclic?" becomes "is the lcm of the orders equal to their product?". Lemma 3 answers that.

*Uses.* [[grp.products.order-in-product]], [[grp.foundations.order-of-element]].
*Packaging.* A cycle of implications, (1) ⇒ (2) ⇒ (3) ⇒ (1); the last is direct.

<!-- unit: kind=proof id=grp.products.crt.proof-kernel-and-counting of=grp.products.crt check=attacked -->
**Proof B of the equivalence of (1) and (2): the kernel.**

*Idea.* The kernel of reduction $\mathbb{Z} \to \mathbb{Z}/m \times \mathbb{Z}/n$ is $\operatorname{lcm}(m, n)\mathbb{Z}$, so its image has $\operatorname{lcm}(m, n)$ elements; that is all of the product exactly when the lcm is $mn$.

Part (a) is proved at the start of Proof A. Let $\pi : \mathbb{Z} \to \mathbb{Z}/m \times \mathbb{Z}/n$, $\pi(k) = (k \bmod m,\ k \bmod n)$. It is a homomorphism, for the same reason as $\theta$. Its kernel is the set of integers divisible by both $m$ and $n$, which is $m\mathbb{Z} \cap n\mathbb{Z} = l\mathbb{Z}$ with $l = \operatorname{lcm}(m, n)$ ([[grp.foundations.lattice-of-z]]). By the first isomorphism theorem ([[grp.homs.first-isomorphism]]) the image $\pi(\mathbb{Z})$ is isomorphic to $\mathbb{Z}/l$, so it has exactly $l$ elements. Since $\pi(k) = \theta(k \bmod mn)$, the image of $\theta$ is the image of $\pi$.

So $\theta$ is surjective exactly when $l = mn$, that is when $\gcd(m, n) = mn / l = 1$. Both groups have $mn$ elements, so $\theta$ is bijective exactly when it is surjective. Hence (1) and (2) are equivalent. $\blacksquare$

*Uses.* [[grp.foundations.lattice-of-z]], [[grp.homs.first-isomorphism]], [[grp.homs.homomorphism]].
*Packaging.* Direct; both directions at once.

<!-- unit: kind=proof id=grp.products.crt.proof-bezout-idempotents of=grp.products.crt check=attacked -->
**Proof C of (1) implies (2): an explicit inverse.**

*Idea.* From $um + vn = 1$, the integer $vn$ is $1$ modulo $m$ and $0$ modulo $n$, and $um$ is the other way round. These two integers let one build a residue with any prescribed pair of reductions.

Let $\gcd(m, n) = 1$ and choose integers $u, v$ with $um + vn = 1$ (Bezout). Put $\varepsilon_1 = vn$ and $\varepsilon_2 = um$. Then $\varepsilon_1 = 1 - um \equiv 1 \pmod m$ and $\varepsilon_1 \equiv 0 \pmod n$; likewise $\varepsilon_2 \equiv 0 \pmod m$ and $\varepsilon_2 = 1 - vn \equiv 1 \pmod n$.

Define $\psi : \mathbb{Z}/m \times \mathbb{Z}/n \to \mathbb{Z}/mn$ by $\psi(a \bmod m,\ b \bmod n) = (a \varepsilon_1 + b \varepsilon_2) \bmod mn$. It is well defined: replacing $a$ by $a + m$ adds $m \varepsilon_1 = mvn$, a multiple of $mn$, and replacing $b$ by $b + n$ adds $n \varepsilon_2 = num$, also a multiple of $mn$.

Then $\theta(\psi(a, b)) = (a \varepsilon_1 + b \varepsilon_2 \bmod m,\ a \varepsilon_1 + b \varepsilon_2 \bmod n) = (a \bmod m,\ b \bmod n)$ by the congruences for $\varepsilon_1, \varepsilon_2$. And $\psi(\theta(x)) = x \varepsilon_1 + x \varepsilon_2 = x(vn + um) = x$ modulo $mn$. So $\psi$ is a two-sided inverse of $\theta$, and the homomorphism $\theta$ is an isomorphism. $\blacksquare$

*Uses.* [[grp.foundations.lattice-of-z]] (Bezout's identity) and part (a).
*Packaging.* Direct: an explicit inverse.

<!-- unit: kind=proof id=grp.products.crt.proof-count-elements-of-order-p of=grp.products.crt check=attacked -->
**Proof D of (3) implies (1): too many elements of order $p$.**

*Idea.* A prime dividing both $m$ and $n$ gives a copy of $C_p \times C_p$ inside the product, with $p^2 - 1$ elements of order $p$, while a cyclic group has at most $p - 1$.

Suppose $\gcd(m, n) > 1$ and let $p$ be a prime dividing both. In $\mathbb{Z}/m$, $px = 0$ means $m \mid px$, that is $(m/p) \mid x$; so exactly $p$ residues satisfy $px = 0$, namely the multiples of $m/p$. The same holds in $\mathbb{Z}/n$. In the product, $p(a, b) = (0, 0)$ exactly when $pa = 0$ and $pb = 0$, so exactly $p^2$ elements satisfy it. Each of them other than $(0, 0)$ has order dividing the prime $p$ and not $1$, so of order $p$. The product therefore has $p^2 - 1$ elements of order $p$.

A cyclic group of order $mn$ has exactly $\varphi(p) = p - 1$ elements of order $p$ ([[grp.foundations.elements-of-order-d-in-cyclic]]). Since $p \ge 2$, $p^2 - 1 > p - 1$, so $\mathbb{Z}/m \times \mathbb{Z}/n$ is not cyclic. $\blacksquare$

*Uses.* [[grp.foundations.elements-of-order-d-in-cyclic]].
*Packaging.* Contrapositive: not (1) implies not (3).

**Comparing the four proofs.** Proofs A and B rest on one fact in two forms: the order of $\theta(1) = (1, 1)$ is the index of the kernel of $\pi$, and both say it is $\operatorname{lcm}(m, n)$. A reads it as an order and gets all three equivalences; B reads it as a kernel and, through the first isomorphism theorem, also gives the size of the image when the gcd is not $1$, which is where Theorem 7 starts. Proof C is a different idea: it uses Bezout to write down the inverse map, so it is the proof that computes (see [[grp.products.eg-solve-by-idempotents]]), and it works verbatim for any commutative ring $R$ with ideals $I, J$ such that $I + J = R$, with $R/(I \cap J)$ in place of $\mathbb{Z}/mn$. Proof D is a different idea again, and only for the converse: it shows the obstruction is local, a single prime $p$ dividing both moduli and the subgroup $C_p \times C_p$ it creates. That form generalises to Exercise 9 and to Exercise 19.

<!-- unit: kind=proof id=grp.products.crt-congruences.proof-induction-on-moduli of=grp.products.crt-congruences check=attacked -->
**Proof A of Theorem 2: induction on the number of moduli.**

*Idea.* Solve the first $r - 1$ congruences together, which leaves one congruence modulo their product, and combine it with the last by Theorem 1.

We prove (b), which is equivalent to (a) as explained under the statement. Induct on $r$. For $r = 1$ the system is $x \equiv a_1 \pmod{m_1}$, and its solutions are the class of $a_1$.

Let $r \ge 2$ and suppose the statement holds for $r - 1$ moduli. Put $M' = m_1 \cdots m_{r-1}$. By the induction hypothesis there is an integer $x'$ such that the solutions of the first $r - 1$ congruences are exactly the integers $x \equiv x' \pmod{M'}$. So the full system is equivalent to the pair $x \equiv x' \pmod{M'}$, $x \equiv a_r \pmod{m_r}$. Now $m_r$ is coprime to each of $m_1, \dots, m_{r-1}$, hence to $M'$ by (E1). By Theorem 1 ((1) implies (2), with $M'$ and $m_r$), the pair has a solution, and its solutions form a single class modulo $M' m_r = M$. $\blacksquare$

*Uses.* [[grp.products.crt]], (E1).
*Packaging.* Induction on $r$.

<!-- unit: kind=proof id=grp.products.crt-congruences.proof-euler-idempotents of=grp.products.crt-congruences check=attacked -->
**Proof B of Theorem 2: Euler's theorem builds the solution.**

*Idea.* For each $i$, a power of $M / m_i$ is $1$ modulo $m_i$ and $0$ modulo every other $m_j$. A combination of these powers with coefficients $a_i$ solves the system.

*Existence.* For each $i$ let $z_i = M / m_i$, the product of the $m_j$ with $j \ne i$. Each such $m_j$ is coprime to $m_i$, so $z_i$ is coprime to $m_i$ by (E1). By Euler's theorem ([[grp.cosets.fermat-euler]]), $y_i = z_i^{\varphi(m_i)}$ satisfies $y_i \equiv 1 \pmod{m_i}$. (When $m_i = 1$ every integer is $\equiv 1 \pmod 1$.) For $j \ne i$, $m_j$ divides $z_i$, and $\varphi(m_i) \ge 1$, so $m_j$ divides $y_i$: $y_i \equiv 0 \pmod{m_j}$. Put

$$x = a_1 y_1 + a_2 y_2 + \cdots + a_r y_r .$$

Modulo $m_i$ every term but the $i$-th is $0$ and the $i$-th is $a_i \cdot 1$, so $x \equiv a_i \pmod{m_i}$ for every $i$.

*Uniqueness.* If $x$ and $x'$ are both solutions, then each $m_i$ divides $x - x'$; the $m_i$ are pairwise coprime, so $M$ divides $x - x'$ by (E2). Conversely every integer congruent to $x$ modulo $M$ is a solution, since each $m_i$ divides $M$. $\blacksquare$

*Uses.* [[grp.cosets.fermat-euler]], (E1), (E2).
*Packaging.* Direct: an explicit solution, then uniqueness.

**Comparing the two proofs.** Proof A reduces to two moduli and inherits whichever proof of Theorem 1 is used; it shows that nothing new happens with more moduli. Proof B never mentions two moduli. Its numbers $y_i$ are idempotents: $y_i \equiv 1$ modulo $m_i$ and $\equiv 0$ modulo the rest, exactly like $\varepsilon_1, \varepsilon_2$ in Proof C of Theorem 1, but found by Euler's theorem in place of Bezout's identity. Bezout needs an inverse found by Euclid's algorithm for each modulus; Euler needs no inverse, only $\varphi(m_i)$, which in general means factorising $m_i$, and it pays with large exponents. Proof B also shows how the solution depends on the right-hand sides: linearly, $x = \sum a_i y_i$.

<!-- unit: kind=proof id=grp.products.lcm-equals-product.proof-remove-a-shared-prime of=grp.products.lcm-equals-product check=attacked -->
**Proof of Lemma 3.**

*Idea.* If no prime is shared, the lcm of a product of coprime blocks is the product. If a prime $p$ is shared by two of the numbers, dividing the product by $p$ still leaves a common multiple.

*Common multiples.* For any $k \ge 1$ and positive integers $c_1, \dots, c_k$, the common multiples of $c_1, \dots, c_k$ are exactly the multiples of $\operatorname{lcm}(c_1, \dots, c_k)$. Induct on $k$; for $k = 1$ both sets are $c_1\mathbb{Z}$. For $k \ge 2$, with $L' = \operatorname{lcm}(c_1, \dots, c_{k-1})$, the induction hypothesis and $L'\mathbb{Z} \cap c_k\mathbb{Z} = \operatorname{lcm}(L', c_k)\mathbb{Z}$ ([[grp.foundations.lattice-of-z]]) give
$c_1\mathbb{Z} \cap \cdots \cap c_k\mathbb{Z} = L'\mathbb{Z} \cap c_k\mathbb{Z} = \operatorname{lcm}(L', c_k)\mathbb{Z}$. The least positive element of the left side is $\operatorname{lcm}(c_1, \dots, c_k)$ by definition, and of the right side $\operatorname{lcm}(L', c_k)$; so these are equal, and the left side is the set of multiples of $\operatorname{lcm}(c_1, \dots, c_k)$.

*If.* Induct on $m$; for $m = 1$, $\operatorname{lcm}(n_1) = n_1$ is the product. For $m \ge 2$ let $L = \operatorname{lcm}(n_1, \dots, n_{m-1})$. The paragraph above, with $k = m$, shows $\operatorname{lcm}(n_1, \dots, n_m) = \operatorname{lcm}(L, n_m)$. By induction $L = n_1 \cdots n_{m-1}$, which is coprime to $n_m$ by (E1). Hence $\operatorname{lcm}(L, n_m) = L n_m / \gcd(L, n_m) = n_1 \cdots n_m$, using $\gcd \cdot \operatorname{lcm} = $ product from the introduction.

*Only if.* Suppose a prime $p$ divides $n_i$ and $n_j$ with $i \ne j$, and let $N = (n_1 \cdots n_m)/p$, an integer. For every $k$, $N$ is a multiple of $n_k$: if $k \ne i$, then $N = n_k \cdot \big(\prod_{l \ne k} n_l\big) / p$, and the bracket is divisible by $p$ because it contains the factor $n_i$; if $k = i$, the same holds with the factor $n_j$. So $N$ is a common multiple smaller than the product, and $\operatorname{lcm}(n_1, \dots, n_m) \le N < n_1 \cdots n_m$. $\blacksquare$

*Uses.* [[grp.foundations.lattice-of-z]], (E1), and $\gcd(m, n) \operatorname{lcm}(m, n) = mn$ from the introduction.
*Packaging.* Induction (on the number of integers) for the description of common multiples and for one direction; contrapositive for the other.

<!-- unit: kind=proof id=grp.products.product-of-cyclics-cyclic-iff.proof-orders-of-elements of=grp.products.product-of-cyclics-cyclic-iff check=attacked -->
**Proof A of Theorem 4: orders of elements.**

*Idea.* Each factor sits inside the product as a subgroup, so it inherits cyclicity. The order of an element of the product is an lcm of divisors of the $|G_i|$, so it reaches the product of the $|G_i|$ only when Lemma 3 allows it.

Let $G = G_1 \times \cdots \times G_m$ and $n_i = |G_i|$, so $|G| = n_1 \cdots n_m$.

*Only if.* Suppose $G$ is cyclic. For each $i$, the set of elements of $G$ whose entries other than the $i$-th are all $e$ is a subgroup isomorphic to $G_i$, by $g \mapsto (e, \dots, g, \dots, e)$. A subgroup of a cyclic group is cyclic ([[grp.foundations.subgroups-of-cyclic]]), so $G_i$ is cyclic. Next, an element $(g_1, \dots, g_m)$ has order $\operatorname{lcm}(|g_1|, \dots, |g_m|)$ ([[grp.products.order-in-product]], part 3), and $|g_i|$ divides $n_i$ ([[grp.foundations.order-divides-group-order]]); so $\operatorname{lcm}(n_1, \dots, n_m)$ is a common multiple of the $|g_i|$, and the order of every element is at most $\operatorname{lcm}(n_1, \dots, n_m)$. A generator of $G$ has order $n_1 \cdots n_m$, so $n_1 \cdots n_m \le \operatorname{lcm}(n_1, \dots, n_m)$. The lcm is at most the product, since the product is a common multiple of the $n_i$, so they are equal, and by Lemma 3 the $n_i$ are pairwise coprime.

*If.* Let $c_i$ generate $G_i$, so $|c_i| = n_i$. The element $(c_1, \dots, c_m)$ has order $\operatorname{lcm}(n_1, \dots, n_m) = n_1 \cdots n_m = |G|$, by part 3 of [[grp.products.order-in-product]] and Lemma 3. So it generates $G$.

The last sentence of the theorem follows: a cyclic group of order $n_1 \cdots n_m$ is isomorphic to $C_{n_1 \cdots n_m}$ ([[grp.foundations.cyclic-classification]]). $\blacksquare$

*Uses.* [[grp.foundations.subgroups-of-cyclic]], [[grp.products.order-in-product]], [[grp.foundations.order-divides-group-order]], [[grp.products.lcm-equals-product]], [[grp.foundations.cyclic-classification]].
*Packaging.* Direct, both directions.

<!-- unit: kind=proof id=grp.products.product-of-cyclics-cyclic-iff.proof-induction-from-two-factors of=grp.products.product-of-cyclics-cyclic-iff check=attacked -->
**Proof B of Theorem 4: induction from two factors.**

*Idea.* Group the first $m - 1$ factors together; the product is then a product of two groups, and Theorem 1 decides whether it is cyclic.

Induct on $m$; for $m = 1$ there is nothing to prove. Let $m \ge 2$, $P = G_1 \times \cdots \times G_{m-1}$, $N = |P| = n_1 \cdots n_{m-1}$, and $n_m = |G_m|$. Regrouping the factors gives $G \cong P \times G_m$ ([[grp.products.product-commutative-associative]]).

*Only if.* If $P \times G_m$ is cyclic, then $P$ and $G_m$ are cyclic by part 2 of [[grp.products.product-abelian-iff]], so $P \cong \mathbb{Z}/N$ and $G_m \cong \mathbb{Z}/n_m$, and $\mathbb{Z}/N \times \mathbb{Z}/n_m$ is cyclic. By Theorem 1, (3) implies (1), $\gcd(N, n_m) = 1$, so $\gcd(n_i, n_m) = 1$ for every $i < m$, since $n_i$ divides $N$. By the induction hypothesis applied to the cyclic group $P$, the groups $G_1, \dots, G_{m-1}$ are cyclic with pairwise coprime orders.

*If.* By the induction hypothesis $P$ is cyclic of order $N$. Each $n_i$ with $i < m$ is coprime to $n_m$, so $N$ is coprime to $n_m$ by (E1). Then $P \times G_m \cong \mathbb{Z}/N \times \mathbb{Z}/n_m$, which is cyclic by Theorem 1, (1) implies (3). $\blacksquare$

*Uses.* [[grp.products.crt]], [[grp.products.product-abelian-iff]], [[grp.products.product-commutative-associative]], [[grp.foundations.cyclic-classification]], (E1).
*Packaging.* Induction on the number of factors.

**Comparing the two proofs.** Proof A works with all the factors at once and turns the question into arithmetic (Lemma 3); it also shows which elements generate (Exercise 7). Proof B uses nothing about orders of elements beyond what is inside Theorem 1, and with Proof D of Theorem 1 it gives a proof of the "only if" direction by counting elements of order $p$. Both proofs need the step "the factors of a cyclic product are cyclic": A proves it on the spot by viewing each factor as a subgroup, and B quotes [[grp.products.product-abelian-iff]]. A third route to the same step views each factor as the image of the product under a projection, since an image of a cyclic group is cyclic.

<!-- unit: kind=proof id=grp.products.cyclic-coprime-splitting.proof-bezout-map of=grp.products.cyclic-coprime-splitting check=attacked -->
**Proof of Theorem 5: a map built from Bezout coefficients.**

*Idea.* The integers $e_1, \dots, e_n$ have no common prime factor, so $1 = \sum k_i e_i$ for some integers $k_i$. Then $a = \prod a_i^{k_i}$, which shows how to split any power of $a$ into components, and gives a homomorphism with trivial kernel between groups of the same order.

*Step 1: $\gcd(e_1, \dots, e_n) = 1$.* Suppose a prime $p$ divides every $e_i$. Then $p$ divides $e_1$, which divides $d = d_1 \cdots d_n$, so $p$ divides some $d_j$, by Euclid's lemma. The $d_i$ are pairwise coprime, so $p$ divides no $d_i$ with $i \ne j$, and then $p$ does not divide their product $e_j = \prod_{i \ne j} d_i$, again by Euclid's lemma. This contradicts the choice of $p$. (Exercise 5 asks for this fact and its converse.) By Bezout's identity for several integers, which follows from the case of two by induction ([[grp.foundations.lattice-of-z]]), there are integers $k_1, \dots, k_n$ with

$$k_1 e_1 + k_2 e_2 + \cdots + k_n e_n = 1 .$$

*Step 2: orders.* Since $e_i$ divides $d$, $\gcd(d, e_i) = e_i$, and by [[grp.foundations.order-of-power]], $|a_i| = |a^{e_i}| = d / e_i = d_i$. So $\langle a_i \rangle$ has $d_i$ elements, and the product $Q = \langle a_1 \rangle \times \cdots \times \langle a_n \rangle$ has $d_1 \cdots d_n = d$ elements, as many as $\langle a \rangle$.

*Step 3: a homomorphism with trivial kernel.* Define $\phi : \langle a \rangle \to Q$ by

$$\phi(a^j) = \big(a_1^{j k_1},\ a_2^{j k_2},\ \dots,\ a_n^{j k_n}\big) .$$

It is well defined: if $a^j = a^{j'}$ then $d$ divides $j - j'$, so $a_i^{(j - j')k_i} = a^{(j - j') e_i k_i} = e$. It is a homomorphism because the exponents add: $\phi(a^j a^{j'}) = \phi(a^{j + j'})$, and in each entry $a_i^{(j + j')k_i} = a_i^{j k_i} a_i^{j' k_i}$. If $\phi(a^j) = (e, \dots, e)$, multiply the entries together (they all lie in the abelian group $\langle a \rangle$):

$$e = \prod_{i=1}^{n} a^{e_i k_i j} = a^{j(k_1 e_1 + \cdots + k_n e_n)} = a^j .$$

So the kernel is trivial and $\phi$ is injective. Both groups have $d$ elements, so $\phi$ is bijective.

*Step 4: the multiplication map is the inverse.* The map $\mu$ of part 3 is a homomorphism, because the $\langle a_i \rangle$ lie in the abelian group $\langle a \rangle$, so the factors of a product can be reordered. For every $j$, $\mu(\phi(a^j)) = \prod_i a^{e_i k_i j} = a^j$, by the display above. So $\mu \circ \phi$ is the identity; since $\phi$ is a bijection, $\mu = \phi^{-1}$ is an isomorphism. This is part 3, and part 2 is the surjectivity of $\mu$. The last claim follows because $\langle a \rangle \cong C_d$ and $\langle a_i \rangle \cong C_{d_i}$. $\blacksquare$

*Uses.* [[grp.foundations.lattice-of-z]], [[grp.foundations.order-of-power]], [[grp.products.internal-product-of-many]] (for the name only).
*Packaging.* Direct: an injective homomorphism between groups of equal order, and then its inverse.

*Remark.* For $n = 2$ this is [[grp.foundations.coprime-factorisation]]: with $k_1 e_1 + k_2 e_2 = 1$, $a = a_1^{k_1} a_2^{k_2}$ splits $a$ into commuting powers of coprime orders $d_1$ and $d_2$. Another route is induction on $n$ from that case; the map above does all the factors at once.

<!-- unit: kind=proof id=grp.products.crt-prime-powers.proof-from-r-moduli of=grp.products.crt-prime-powers check=attacked -->
**Proof A of Theorem 6: the case of prime powers in Theorem 2.**

*Idea.* Distinct prime powers are pairwise coprime.

For $i \ne j$, a prime dividing $p_i^{a_i}$ is $p_i$, which does not divide $p_j^{a_j}$; so $p_1^{a_1}, \dots, p_r^{a_r}$ are pairwise coprime, and their product is $n$. Theorem 2(a) with $m_i = p_i^{a_i}$ gives the isomorphism. Under it, the residue $n / p_i^{a_i}$ has $i$-th entry coprime to $p_i^{a_i}$ (it is a product of the other prime powers, so (E1) applies) and all other entries $0$. A residue coprime to $q$ generates $\mathbb{Z}/q$ ([[grp.foundations.generators-of-cyclic]]), so the multiples of that $i$-th entry are all of $\mathbb{Z}/p_i^{a_i}$, while the other entries of every multiple stay $0$. So the multiples of $n / p_i^{a_i}$ correspond to the elements of $0 \times \cdots \times \mathbb{Z}/p_i^{a_i} \times \cdots \times 0$, and $\mathbb{Z}/n$ is the internal direct sum of the subgroups $\langle n / p_i^{a_i} \rangle$ because the product is the internal direct sum of the copies of its factors. $\blacksquare$

*Uses.* [[grp.products.crt-congruences]], [[grp.foundations.generators-of-cyclic]], (E1).
*Packaging.* Direct: a special case.

<!-- unit: kind=proof id=grp.products.crt-prime-powers.proof-split-inside of=grp.products.crt-prime-powers check=attacked -->
**Proof B of Theorem 6: split the generator.**

*Idea.* Apply Theorem 5 to the generator $1$ of $\mathbb{Z}/n$ with $d_i = p_i^{a_i}$, then identify each factor with $\mathbb{Z}/d_i$ by reducing modulo $d_i$; the reduction map of the statement is the composite.

Let $d_i = p_i^{a_i}$ and $e_i = n / d_i$. For $i \ne j$ a prime dividing $d_i$ is $p_i$, which does not divide $d_j$, so the $d_i$ are pairwise coprime; and $e_i$ is coprime to $d_i$ by (E1), being a product of the $d_j$ with $j \ne i$. The element $1$ of $\mathbb{Z}/n$ has order $n = d_1 \cdots d_r$. By Theorem 5 (in additive notation), with $a = 1$ and $a_i = e_i$, the subgroup $\langle e_i \rangle$ has $d_i$ elements, and the addition map $\mu : \langle e_1 \rangle \times \cdots \times \langle e_r \rangle \to \mathbb{Z}/n$, $\mu(x_1, \dots, x_r) = x_1 + \cdots + x_r$, is an isomorphism. So $\mathbb{Z}/n$ is the internal direct sum of the $\langle e_i \rangle$.

Since $d_i$ divides $n$, reduction modulo $d_i$ is a well-defined homomorphism $\mathbb{Z}/n \to \mathbb{Z}/d_i$. Let $\beta_i : \langle e_i \rangle \to \mathbb{Z}/d_i$ be its restriction. It is injective: if $k e_i \equiv 0 \pmod{d_i}$, then $d_i$ divides $k$, because $d_i$ is coprime to $e_i$ (Euclid's lemma in the Bezout form used for (E2)); so $n = d_i e_i$ divides $k e_i$, and $k e_i = 0$ in $\mathbb{Z}/n$. An injective map between two sets of $d_i$ elements is bijective, so $\beta_i$ is an isomorphism.

Now let $\rho : \mathbb{Z}/n \to \mathbb{Z}/d_1 \times \cdots \times \mathbb{Z}/d_r$ be the reduction map of the statement, and let $x \in \mathbb{Z}/n$, written as $x = x_1 + \cdots + x_r$ with $x_j \in \langle e_j \rangle$, that is $(x_1, \dots, x_r) = \mu^{-1}(x)$. For $j \ne i$, $d_i$ divides $e_j$, so $x_j \equiv 0 \pmod{d_i}$; hence $x \bmod d_i = x_i \bmod d_i = \beta_i(x_i)$. So $\rho = (\beta_1 \times \cdots \times \beta_r) \circ \mu^{-1}$, a composite of isomorphisms, and $\rho$ is an isomorphism. The same computation shows that $\rho$ maps $\langle e_i \rangle$ onto $0 \times \cdots \times \mathbb{Z}/d_i \times \cdots \times 0$, which is the last sentence of the theorem. $\blacksquare$

*Uses.* [[grp.products.cyclic-coprime-splitting]], (E1), and the Bezout form of Euclid's lemma from the proof of (E2).
*Packaging.* Direct: an isomorphism built inside, then compared with the reduction map.

The two proofs differ as the external and internal views of [[lesson.grp.products.internal-direct-product]] do: A maps $\mathbb{Z}/n$ out to a product and reads off the subgroups afterwards; B finds the factors as subgroups first and recovers the reduction map as the inverse of addition, corrected factor by factor by the isomorphisms $\beta_i$. Without the $\beta_i$, Proof B would give only some isomorphism between the two sides, not the one in the statement: for $n = 6$, identifying $\langle 3 \rangle$ with $\mathbb{Z}/2$ and $\langle 2 \rangle$ with $\mathbb{Z}/3$ by $3 \mapsto 1$ and $2 \mapsto 1$ gives $(s, t) \mapsto 3s + 2t$, whose reduction is $(s, 2t)$, not $(s, t)$.

<!-- unit: kind=proof id=grp.products.crt-general-gcd.proof-count-then-regroup of=grp.products.crt-general-gcd check=attacked -->
**Proof of Theorem 7: count the image, then regroup the primes.**

*Idea.* The image of $\pi$ lies in $D$, and both have $l$ elements. For the isomorphism, split $m$ and $n$ prime by prime into the part where each has the larger power and the part where it has the smaller, and recombine by Theorem 1.

*Part 1.* The image of $\pi$ is the set of multiples of $\pi(1) = (1, 1)$, a cyclic subgroup; by [[grp.products.order-in-product]] its order is $\operatorname{lcm}(m, n) = l$. Every value $\pi(k) = (k \bmod m, k \bmod n)$ has both entries congruent to $k$ modulo $g$, so lies in $D$. Count $D$: for each of the $m$ residues $a$ modulo $m$, the residues $b$ modulo $n$ with $b \equiv a \pmod g$ form one class modulo $g$, which contains $n / g$ residues modulo $n$. So $|D| = m \cdot n/g = l$. The image is contained in $D$ and has the same number of elements, so it equals $D$.

*Part 2.* For each prime $p$ let $p^{\alpha_p}$ and $p^{\beta_p}$ be the exact powers of $p$ dividing $m$ and $n$ ($\alpha_p, \beta_p \ge 0$). Let $S$ be the set of primes with $\alpha_p \ge \beta_p$ and $T$ the set of primes with $\alpha_p < \beta_p$, and put

$$m' = \prod_{p \in S} p^{\alpha_p}, \quad m'' = \prod_{p \in T} p^{\alpha_p}, \quad n' = \prod_{p \in T} p^{\beta_p}, \quad n'' = \prod_{p \in S} p^{\beta_p}$$

(finite products, since only finitely many exponents are non-zero). Then $m = m' m''$ and $n = n' n''$. The numbers in each of the pairs $(m', m'')$, $(n', n'')$, $(m', n')$ and $(m'', n'')$ involve disjoint sets of primes, so each pair is coprime. Moreover $m' n' = \prod_p p^{\max(\alpha_p, \beta_p)} = l$ and $m'' n'' = \prod_p p^{\min(\alpha_p, \beta_p)} = g$. By Theorem 1 applied four times, and by regrouping factors ([[grp.products.product-commutative-associative]]),

$$\mathbb{Z}/m \times \mathbb{Z}/n \cong (\mathbb{Z}/m' \times \mathbb{Z}/m'') \times (\mathbb{Z}/n' \times \mathbb{Z}/n'') \cong (\mathbb{Z}/m' \times \mathbb{Z}/n') \times (\mathbb{Z}/m'' \times \mathbb{Z}/n'') \cong \mathbb{Z}/l \times \mathbb{Z}/g . \qquad \blacksquare$$

*Uses.* [[grp.products.order-in-product]], [[grp.products.crt]], [[grp.products.product-commutative-associative]].
*Packaging.* Direct; Part 1 compares sizes, Part 2 regroups.

<!-- unit: kind=proof id=grp.products.crt-units.proof-ring-isomorphism of=grp.products.crt-units check=attacked -->
**Proof of Theorem 8: the map also respects multiplication.**

*Idea.* The isomorphism $\theta$ of Theorem 1 respects products of residues and sends $1$ to $(1, 1)$, so it sends invertible residues to invertible pairs and back.

Let $\theta : \mathbb{Z}/mn \to \mathbb{Z}/m \times \mathbb{Z}/n$ be the bijection of Theorem 1, which applies because $\gcd(m, n) = 1$. Multiply pairs entry by entry. Reducing a product modulo $m$ gives the product of the reductions, and likewise modulo $n$, so $\theta(xy) = \theta(x)\theta(y)$; also $\theta(1) = (1, 1)$.

If $x$ is a unit modulo $mn$, with $xy \equiv 1$, then $\theta(x)\theta(y) = (1, 1)$, so $x \bmod m$ and $x \bmod n$ are units: $\theta(U(mn)) \subseteq U(m) \times U(n)$. Conversely, if $\theta(x) = (a, b)$ with $a$ and $b$ units, with inverses $a'$ and $b'$, let $y = \theta^{-1}(a', b')$; then $\theta(xy) = (aa', bb') = (1, 1) = \theta(1)$, and $\theta$ is injective, so $xy = 1$ and $x$ is a unit. So $\theta$ restricts to a bijection $U(mn) \to U(m) \times U(n)$ that respects multiplication: a group isomorphism.

Counting the two sides gives $\varphi(mn) = \varphi(m)\varphi(n)$. Composing with $\operatorname{Aut}(C_k) \cong U(k)$ for $k = mn, m, n$ ([[grp.homs.aut-of-cyclic]]) gives the statement about automorphisms. $\blacksquare$

*Uses.* [[grp.products.crt]], [[grp.foundations.units-mod-n]], [[grp.homs.aut-of-cyclic]].
*Packaging.* Direct.

A residue $x$ is a unit modulo $k$ exactly when $\gcd(x, k) = 1$ ([[grp.foundations.units-mod-n]]); with that fact the equality $\theta(U(mn)) = U(m) \times U(n)$ can also be read off from "$\gcd(x, mn) = 1$ if and only if $\gcd(x, m) = 1$ and $\gcd(x, n) = 1$". That is the same proof with the ring structure hidden.

<!-- unit: kind=proof id=grp.products.aut-of-coprime-product.proof-torsion-parts-are-characteristic of=grp.products.aut-of-coprime-product check=attacked -->
**Proof of Theorem 9: each factor is the set of elements killed by its order.**

*Idea.* With $a = |G|$ and $b = |H|$ coprime, raising $(g, h)$ to the power $a$ kills the first entry and leaves the second recognisable; so $G \times 1$ is defined by an equation that automorphisms and subgroups respect. Bezout then pulls the entries of an element apart inside any subgroup.

Write $a = |G|$ and $b = |H|$, and choose integers $u, v$ with $ua + vb = 1$ (Bezout).

*Part 1.* For $(g, h) \in G \times H$, $(g, h)^a = (g^a, h^a) = (e, h^a)$, since $g^a = e$ ([[grp.foundations.order-divides-group-order]]). And $h^a = e$ exactly when $|h|$ divides $a$ ([[grp.foundations.order-of-element]]); since $|h|$ also divides $b$, which is coprime to $a$, this happens exactly when $|h| = 1$, that is $h = e$. So $(g, h)^a = e$ if and only if $(g, h) \in G_1$. The same argument with the roles exchanged describes $H_1$. An automorphism $\sigma$ satisfies $\sigma(x)^a = \sigma(x^a)$, so $x^a = e$ if and only if $\sigma(x)^a = e$; hence $\sigma(G_1) = G_1$, and likewise $\sigma(H_1) = H_1$.

*Part 2.* Let $L \le G \times H$ and let $A$ and $B$ be its images under the two projections; they are subgroups, and $L \subseteq A \times B$. Take $(g, h) \in L$. Then $g^{vb} = g^{1 - ua} = g$ and $h^{vb} = e$, so $(g, h)^{vb} = (g, e)$, which therefore lies in $L$. Likewise $(g, h)^{ua} = (e, h) \in L$. Now let $(g, h) \in A \times B$: there are $(g, h') \in L$ and $(g', h) \in L$, so $(g, e)$ and $(e, h)$ lie in $L$, and so does their product $(g, h)$. Hence $L = A \times B$. Any subgroup of the form $A' \times B'$ has projections $A'$ and $B'$, so $A$ and $B$ are the only possible choices.

*Part 3.* For $\alpha \in \operatorname{Aut}(G)$ and $\beta \in \operatorname{Aut}(H)$, the map $\alpha \times \beta : (g, h) \mapsto (\alpha(g), \beta(h))$ is an automorphism of $G \times H$, with inverse $\alpha^{-1} \times \beta^{-1}$, and $(\alpha \times \beta)(\alpha' \times \beta') = \alpha\alpha' \times \beta\beta'$. So $(\alpha, \beta) \mapsto \alpha \times \beta$ is a homomorphism $\operatorname{Aut}(G) \times \operatorname{Aut}(H) \to \operatorname{Aut}(G \times H)$; it is injective, since $\alpha \times \beta$ determines $\alpha$ and $\beta$ by its values on $G_1$ and $H_1$. For surjectivity let $\sigma \in \operatorname{Aut}(G \times H)$. By part 1, $\sigma(g, e) = (\alpha(g), e)$ and $\sigma(e, h) = (e, \beta(h))$ for maps $\alpha : G \to G$ and $\beta : H \to H$, which are automorphisms because $\sigma$ restricts to automorphisms of $G_1 \cong G$ and $H_1 \cong H$. Then $\sigma(g, h) = \sigma(g, e)\sigma(e, h) = (\alpha(g), \beta(h))$, so $\sigma = \alpha \times \beta$. $\blacksquare$

*Uses.* [[grp.foundations.order-divides-group-order]], [[grp.foundations.order-of-element]], [[grp.foundations.lattice-of-z]], [[grp.homs.automorphism-group]].
*Packaging.* Direct, in three parts.

The step "$|h|$ divides $a$ and $b$, so $|h| = 1$" in part 1, and the Bezout step in part 2, are the two coprimality moves of this lesson; part 1 alone, applied to the abelian group $\mathbb{Z}/m \times \mathbb{Z}/n$ with $\gcd(m, n) = 1$, is the reason $\mathbb{Z}/m \times 0$ is the set of elements killed by $m$. Without $\gcd(m, n) = 1$ this fails: in $\mathbb{Z}/2 \times \mathbb{Z}/2$ every element is killed by $2$ ([[grp.products.false-aut-of-product]]).

## Examples and false neighbours

<!-- unit: kind=example id=grp.products.eg-solve-by-idempotents check=attacked,script -->
**Example (solving a system with idempotents).** Solve $x \equiv 2 \pmod 3$, $x \equiv 3 \pmod 5$, $x \equiv 2 \pmod 7$. The moduli are pairwise coprime and $M = 105$. Find, for each modulus, a multiple of the other two that is $1$ modulo it:

- a multiple of $35$ that is $1 \bmod 3$: $35 \equiv 2$, $70 \equiv 1$; take $70$;
- a multiple of $21$ that is $1 \bmod 5$: $21 \equiv 1$; take $21$;
- a multiple of $15$ that is $1 \bmod 7$: $15 \equiv 1$; take $15$.

So $70$, $21$ and $15$ reduce to $(1, 0, 0)$, $(0, 1, 0)$ and $(0, 0, 1)$ in $\mathbb{Z}/3 \times \mathbb{Z}/5 \times \mathbb{Z}/7$, and $x = 2 \cdot 70 + 3 \cdot 21 + 2 \cdot 15 = 233 \equiv 23 \pmod{105}$. Check: $23 = 7 \cdot 3 + 2 = 4 \cdot 5 + 3 = 3 \cdot 7 + 2$. By Theorem 2 the solutions are exactly the integers $\equiv 23 \pmod{105}$.

<!-- unit: kind=example id=grp.products.eg-euler-idempotents check=attacked,script -->
**Example (the same idempotents from Euler's theorem).** Proof B of Theorem 2 produces $y_i = (M/m_i)^{\varphi(m_i)}$ modulo $105$: $35^{2} = 1225 \equiv 70$, $21^{4} \equiv 21$ (already $21^2 = 441 \equiv 21$) and $15^{6} \equiv 15$ (already $15^2 = 225 \equiv 15$). These are the numbers found by hand above. They have to be: the residue modulo $105$ that is $1$ modulo $m_i$ and $0$ modulo the others is unique, by Theorem 2.

<!-- unit: kind=example id=grp.products.eg-four-factors check=attacked,script -->
**Example (four factors: one cyclic, one not).** $G = \mathbb{Z}/2 \times \mathbb{Z}/9 \times \mathbb{Z}/13 \times \mathbb{Z}/35$ has order $2 \cdot 9 \cdot 13 \cdot 35 = 8190$. The orders $2$, $9 = 3^2$, $13$ and $35 = 5 \cdot 7$ involve the disjoint sets of primes $\lbrace 2 \rbrace$, $\lbrace 3 \rbrace$, $\lbrace 13 \rbrace$, $\lbrace 5, 7 \rbrace$, so they are pairwise coprime, and by Theorem 4 $G$ is cyclic of order $8190$. A generator is $(1, 1, 1, 1)$, whose order is $\operatorname{lcm}(2, 9, 13, 35) = 8190$.

Change $13$ to $14$: $G' = \mathbb{Z}/2 \times \mathbb{Z}/9 \times \mathbb{Z}/14 \times \mathbb{Z}/35$ has order $8820$. Now $\gcd(2, 14) = 2$ (and $\gcd(14, 35) = 7$), so $G'$ is not cyclic. In terms of element orders: every element has order dividing $\operatorname{lcm}(2, 9, 14, 35) = 630$, far below $8820$. One shared prime is enough to break cyclicity, whatever the other factors do.

<!-- unit: kind=example id=grp.products.eg-z4-times-z6 check=attacked,script -->
**Example ($\mathbb{Z}/4 \times \mathbb{Z}/6 \cong \mathbb{Z}/2 \times \mathbb{Z}/12$, with generators).** Here $g = 2$ and $l = 12$, so Theorem 7 predicts the isomorphism. To see it from inside, let $u = (0, 3)$ and $v = (1, 2)$ in $\mathbb{Z}/4 \times \mathbb{Z}/6$. Then $u$ has order $\operatorname{lcm}(1, 2) = 2$ and $v$ has order $\operatorname{lcm}(4, 3) = 12$ ([[grp.products.order-in-product]]). The multiples $kv = (k \bmod 4,\ 2k \bmod 6)$ all have even second entry, so $u \notin \langle v \rangle$ and $\langle u \rangle \cap \langle v \rangle = \lbrace 0 \rbrace$. The rule $(s, t) \mapsto su + tv$ is a homomorphism $\mathbb{Z}/2 \times \mathbb{Z}/12 \to \mathbb{Z}/4 \times \mathbb{Z}/6$, well defined because $u$ and $v$ have orders $2$ and $12$. Its kernel is trivial: if $su + tv = 0$, then $su = -tv$ lies in $\langle u \rangle \cap \langle v \rangle = \lbrace 0 \rbrace$, so $su = 0$ and $tv = 0$, which forces $s = 0$ in $\mathbb{Z}/2$ and $t = 0$ in $\mathbb{Z}/12$. So $\langle u \rangle + \langle v \rangle$, its image, has $2 \cdot 12 = 24$ elements: it is the whole group, which is the internal direct sum of $\langle u \rangle \cong \mathbb{Z}/2$ and $\langle v \rangle \cong \mathbb{Z}/12$. The isomorphism is $(s, t) \mapsto su + tv$. The proof of Theorem 7 builds the same thing: $4 = 4 \cdot 1$ and $6 = 2 \cdot 3$, so $m' = 4$, $m'' = 1$, $n' = 3$, $n'' = 2$, and $\mathbb{Z}/4 \times \mathbb{Z}/6 \cong (\mathbb{Z}/4 \times \mathbb{Z}/3) \times \mathbb{Z}/2$.

<!-- unit: kind=example id=grp.products.eg-units-15-and-21 check=attacked,script -->
**Example (unit groups modulo $15$ and $21$).** By Theorem 8, $U(15) \cong U(3) \times U(5)$ and $U(21) \cong U(3) \times U(7)$. Here $U(3) = \lbrace 1, 2 \rbrace \cong C_2$; $U(5) \cong C_4$, generated by $2$ (powers $2, 4, 3, 1$); and $U(7) \cong C_6$, generated by $3$ (powers $3, 2, 6, 4, 5, 1$). So $U(15) \cong C_2 \times C_4$, as found by hand in [[grp.products.eg-units-mod-8-and-15]], and $U(21) \cong C_2 \times C_6$. Neither is cyclic, by Theorem 4: $\gcd(2, 4) = \gcd(2, 6) = 2$. Indeed the largest order of a unit is $4$ modulo $15$ and $6$ modulo $21$, below $\varphi(15) = 8$ and $\varphi(21) = 12$.

<!-- unit: kind=example id=grp.products.eg-subgroups-of-c2-c3-and-c2-c2 check=attacked,script -->
**Example (subgroups of $C_2 \times C_3$ and of $C_2 \times C_2$).** In $\mathbb{Z}/2 \times \mathbb{Z}/3$ the orders are coprime, and Theorem 9 says every subgroup is $A \times B$: with $A \in \lbrace 0, \mathbb{Z}/2 \rbrace$ and $B \in \lbrace 0, \mathbb{Z}/3 \rbrace$ there are exactly four, of orders $1, 2, 3, 6$. In $\mathbb{Z}/2 \times \mathbb{Z}/2$ there are five subgroups: the trivial one, the whole group, and three of order $2$, generated by $(1, 0)$, $(0, 1)$ and $(1, 1)$. The last, the diagonal $\lbrace (0,0), (1,1) \rbrace$, is not a product: its projections are both $\mathbb{Z}/2$, and $\mathbb{Z}/2 \times \mathbb{Z}/2$ is larger ([[grp.products.false-subgroups-are-products]]).

<!-- unit: kind=example id=grp.products.eg-non-coprime-system check=attacked,script -->
**Non-example (moduli that are not coprime).** The system $x \equiv 1 \pmod 4$, $x \equiv 2 \pmod 6$ has no solution: the first congruence makes $x$ odd and the second makes it even. This is Theorem 7, part 1: $(1 \bmod 4,\ 2 \bmod 6)$ is not in the image, because $1 \not\equiv 2 \pmod{\gcd(4, 6)}$. The system $x \equiv 1 \pmod 4$, $x \equiv 3 \pmod 6$ passes that test ($1 \equiv 3 \pmod 2$), and its solutions are the integers $x \equiv 9 \pmod{12}$: one class modulo $\operatorname{lcm}(4, 6) = 12$, not modulo $24$. Exercise 11 proves this pattern in general.

<!-- unit: kind=false-statement id=grp.products.false-crt-without-coprime check=attacked,script -->
**False: "$\mathbb{Z}/m \times \mathbb{Z}/n \cong \mathbb{Z}/mn$ for all $m, n \ge 1$."** (Theorem 1 with the hypothesis $\gcd(m, n) = 1$ dropped.)

*Why it is tempting.* The two groups have the same order, both are abelian and generated by one or two "obvious" elements, and the map $\theta$ of Theorem 1 is a well-defined homomorphism for every $m, n$.

*Witness.* $m = n = 2$: $\mathbb{Z}/2 \times \mathbb{Z}/2$ has no element of order $4$ (every element added to itself gives $0$), while $1 \in \mathbb{Z}/4$ has order $4$. It is the smallest witness: a witness needs $\gcd(m, n) > 1$, hence $m, n \ge 2$ and $mn \ge 4$, and $(2, 2)$ is the only pair with $mn = 4$ and $\gcd(m, n) > 1$.

*Where the argument fails.* $\theta$ is a homomorphism between groups of equal order, but its kernel is $l\mathbb{Z}/mn\mathbb{Z}$ with $l = \operatorname{lcm}(m, n)$, which has $mn/l = \gcd(m, n)$ elements (Proof B). Here $\theta(2) = (0, 0)$. Equivalently, in Proof A, $(1, 1)$ has order $\operatorname{lcm}(2, 2) = 2$, not $4$.

<!-- unit: kind=false-statement id=grp.products.false-pairwise-versus-jointly-coprime check=attacked,script -->
**False: "$C_a \times C_b \times C_c$ is cyclic whenever $\gcd(a, b, c) = 1$."** (Theorem 4 with "pairwise coprime" weakened to "coprime as a set".)

*Why it is tempting.* For two factors "coprime" has one meaning, and Theorem 1 needs only $\gcd(m, n) = 1$; it is natural to read the condition for three as $\gcd(a, b, c) = 1$.

*Witness.* $a = b = 2$, $c = 3$: $\gcd(2, 2, 3) = 1$, but $C_2 \times C_2 \times C_3 \cong C_2 \times C_6$ (Theorem 1 on the last two factors) is not cyclic, since its elements have order dividing $\operatorname{lcm}(2, 2, 3) = 6 < 12$. It contains $C_2 \times C_2$, which is already not cyclic.

*Where the argument fails.* Lemma 3: the lcm equals the product only when every two of the numbers are coprime. A prime shared by two factors makes the lcm smaller than the product, whatever the third factor is; $\gcd(a, b, c) = 1$ only says that no prime divides all three.

<!-- unit: kind=false-statement id=grp.products.false-aut-of-product check=attacked,script -->
**False: "$\operatorname{Aut}(G \times H) \cong \operatorname{Aut}(G) \times \operatorname{Aut}(H)$ for all finite $G, H$."** (Theorem 9 with the coprimality dropped.)

*Why it is tempting.* Every pair $(\alpha, \beta)$ gives the automorphism $\alpha \times \beta$, and for coprime orders these are all of them.

*Witness.* $G = H = C_2$. $\operatorname{Aut}(C_2)$ is trivial, so $\operatorname{Aut}(C_2) \times \operatorname{Aut}(C_2)$ has one element. But $C_2 \times C_2$ has six automorphisms: writing it as $\mathbb{Z}/2 \times \mathbb{Z}/2$, any two distinct non-zero elements $x, y$ generate it and satisfy the same relations as $(1, 0), (0, 1)$, so $(s, t) \mapsto sx + ty$ is an automorphism for each of the $3 \cdot 2 = 6$ ordered choices of $(x, y)$. There are no others: every element is $s(1, 0) + t(0, 1)$, so an automorphism is determined by the images of $(1, 0)$ and $(0, 1)$, and these must be non-zero (only $0$ maps to $0$) and distinct (an automorphism is injective), which allows at most $3 \cdot 2 = 6$ choices. They permute the three non-zero elements in all $3! = 6$ ways, and $\operatorname{Aut}(C_2 \times C_2) \cong S_3$. The swap $(s, t) \mapsto (t, s)$ is one that is not of the form $\alpha \times \beta$.

*Where the argument fails.* Part 1 of Theorem 9: $G \times 1$ is no longer the set of elements killed by $|G| = 2$, since every element of $C_2 \times C_2$ is killed by $2$. So automorphisms need not preserve $G \times 1$, and the swap moves it to $1 \times H$.

<!-- unit: kind=false-statement id=grp.products.false-units-cyclic check=attacked,script -->
**False: "the unit group $U(n)$ is cyclic for every $n$."**

*Why it is tempting.* $U(p)$ is cyclic for every prime $p$ ([[grp.zoo.units-mod-n]]), and so are $U(n)$ for $n = 1, \dots, 7$ (orders $1, 1, 2, 2, 4, 2, 6$, with generators $1, 1, 2, 3, 2, 5, 3$).

*Witness.* $n = 8$: the units $1, 3, 5, 7$ all square to $1$ modulo $8$, so $U(8)$ has no element of order $4$ and is $C_2 \times C_2$ ([[grp.products.eg-units-mod-8-and-15]]). By the list above, $8$ is the smallest witness. Theorem 8 gives infinitely many more: if $n = m_1 m_2$ with $m_1, m_2 \ge 3$ coprime, then $U(n) \cong U(m_1) \times U(m_2)$, and both factors have even order (each contains $-1 \ne 1$, of order $2$, so $2$ divides its order by Lagrange's theorem), so $U(n)$ is not cyclic by Theorem 4. Examples: $n = 12, 15, 20, 21, 24, 28, \dots$

*Where the argument fails.* For a prime $p$, $\mathbb{Z}/p$ is a field, and a polynomial of degree $d$ has at most $d$ roots in a field; that is what makes $U(p)$ cyclic. $\mathbb{Z}/8$ is not a field, and $x^2 = 1$ has four roots there. Exercise 15 counts these roots for every $n$.

<!-- unit: kind=false-statement id=grp.products.false-splitting-without-coprime check=attacked,script -->
**False: "if $|a| = d_1 d_2$, then $\langle a \rangle$ is the internal direct product of $\langle a^{d_2} \rangle$ and $\langle a^{d_1} \rangle$."** (Theorem 5 with the coprimality of the $d_i$ dropped.)

*Why it is tempting.* The elements $a^{d_2}$ and $a^{d_1}$ commute, and the orders "should" multiply to $d_1 d_2$.

*Witness.* $d = 4$, $d_1 = d_2 = 2$, in $\mathbb{Z}/4$ with $a = 1$. Then $e_1 = e_2 = 2$ and $a_1 = a_2 = 2$, so both subgroups are $\lbrace 0, 2 \rbrace$, and their sum is $\lbrace 0, 2 \rbrace$, not $\mathbb{Z}/4$. No choice of subgroups would do: $\mathbb{Z}/4 \cong C_4$ is not isomorphic to $C_2 \times C_2$ ([[grp.products.false-crt-without-coprime]]).

*Where the argument fails.* Step 1 of the proof: $\gcd(e_1, e_2) = 2$, so there are no integers $k_1, k_2$ with $k_1 e_1 + k_2 e_2 = 1$, and $a$ cannot be written as a product of powers of $a_1$ and $a_2$. Step 2 survives: each $a_i$ still has order $2$, and $\langle a_1 \rangle \times \langle a_2 \rangle$ still has $4 = d$ elements. Step 3 does not: the map $\phi$ cannot be defined without the $k_i$, and the multiplication map $\mu$ is not injective, since $\mu(2, 2) = 2 + 2 = 0 = \mu(0, 0)$.

<!-- unit: kind=false-statement id=grp.products.false-units-product-without-coprime check=attacked,script -->
**False: "$U(mn) \cong U(m) \times U(n)$ for all $m, n \ge 1$."** (Theorem 8 with $\gcd(m, n) = 1$ dropped.)

*Why it is tempting.* Reduction modulo $m$ and modulo $n$ sends units to units for every $m$ and $n$, and respects multiplication.

*Witness.* $m = n = 2$: $U(4) = \lbrace 1, 3 \rbrace$ has two elements and $U(2) \times U(2)$ has one. Counting, $\varphi(4) = 2 \ne 1 = \varphi(2)^2$ ([[grp.foundations.false-totient-multiplicative-always]]).

*Where the argument fails.* The proof restricts the bijection $\theta$ of Theorem 1, and $\theta : \mathbb{Z}/4 \to \mathbb{Z}/2 \times \mathbb{Z}/2$ is not a bijection: here $1$ and $3$ both go to $(1, 1)$.

## Exercises

<!-- unit: kind=exercise id=x.grp.products.crt.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** (a) For each of the moduli $4$, $9$, $5$, find the residue modulo $180$ that is $1$ modulo that modulus and $0$ modulo the other two. Then find all integers $x$ with $x \equiv 1 \pmod 4$, $x \equiv 2 \pmod 9$, $x \equiv 3 \pmod 5$.
(b) Find all integers $x$ with $x \equiv 3 \pmod{10}$ and $x \equiv 8 \pmod{15}$.
(c) Find all integers $x$ with $x \equiv 3 \pmod{10}$ and $x \equiv 4 \pmod{15}$.

<details>
<summary>Solution</summary>

**Answer.** (a) $45$, $100$, $36$; the solutions are $x \equiv 173 \pmod{180}$. (b) $x \equiv 23 \pmod{30}$. (c) None.

(a) The residue for $4$ is a multiple of $45$ that is $1$ modulo $4$: $45 = 44 + 1$, so $45$. For $9$: a multiple of $20$ that is $1$ modulo $9$; the multiples $20, 40, 60, 80, 100$ are $2, 4, 6, 8, 1$ modulo $9$, so $100$. For $5$: a multiple of $36$ that is $1$ modulo $5$; $36 \equiv 1$, so $36$. Then $x = 1 \cdot 45 + 2 \cdot 100 + 3 \cdot 36 = 353 \equiv 173 \pmod{180}$. Check: $173 = 43 \cdot 4 + 1 = 19 \cdot 9 + 2 = 34 \cdot 5 + 3$. The moduli are pairwise coprime, so by [[grp.products.crt-congruences]] the solutions are exactly the integers $\equiv 173 \pmod{180}$.

(b) The moduli share the prime $5$. Split each congruence into prime-power parts, by [[grp.products.crt]]: $x \equiv 3 \pmod{10}$ means $x \equiv 1 \pmod 2$ and $x \equiv 3 \pmod 5$; $x \equiv 8 \pmod{15}$ means $x \equiv 2 \pmod 3$ and $x \equiv 3 \pmod 5$. The two conditions modulo $5$ agree, so the system is $x \equiv 1 \pmod 2$, $x \equiv 2 \pmod 3$, $x \equiv 3 \pmod 5$, whose solutions are one class modulo $30$. Testing $3, 13, 23$ (the integers below $30$ that are $3$ modulo $10$): $23 \equiv 2 \pmod 3$. So $x \equiv 23 \pmod{30}$.

(c) The first congruence gives $x \equiv 3 \pmod 5$ and the second $x \equiv 4 \pmod 5$. No integer satisfies both.

**Techniques.** [[tech.argue-one-prime-at-a-time]] in (b) and (c): each congruence is split into its prime-power parts, the parts for each prime are compared, and the system is reassembled. Part (a) builds the idempotents of Proof C of [[grp.products.crt]], a move this registry does not yet record.

**Where else.** [[grp.products.eg-solve-by-idempotents]]; Exercise 11, which proves the pattern of (b) and (c) in general; [[grp.abelian.primary-decomposition]].

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Which of the following groups are cyclic? For each one that is, give a generator; for each one that is not, give the largest order of an element.
$\mathbb{Z}/2 \times \mathbb{Z}/9$, $\quad \mathbb{Z}/3 \times \mathbb{Z}/9$, $\quad \mathbb{Z}/4 \times \mathbb{Z}/15$, $\quad \mathbb{Z}/6 \times \mathbb{Z}/10$, $\quad \mathbb{Z}/2 \times \mathbb{Z}/3 \times \mathbb{Z}/5$.

<details>
<summary>Solution</summary>

**Answer.** Cyclic: $\mathbb{Z}/2 \times \mathbb{Z}/9$ (generator $(1, 1)$, order $18$), $\mathbb{Z}/4 \times \mathbb{Z}/15$ (generator $(1, 1)$, order $60$), $\mathbb{Z}/2 \times \mathbb{Z}/3 \times \mathbb{Z}/5$ (generator $(1, 1, 1)$, order $30$). Not cyclic: $\mathbb{Z}/3 \times \mathbb{Z}/9$ (largest order $9$) and $\mathbb{Z}/6 \times \mathbb{Z}/10$ (largest order $30$).

The orders $2, 9$, the orders $4, 15$ and the orders $2, 3, 5$ are pairwise coprime, so these products are cyclic by [[grp.products.product-of-cyclics-cyclic-iff]], and the element with every entry $1$ has order equal to the lcm of the orders, which is their product ([[grp.products.order-in-product]]). In $\mathbb{Z}/3 \times \mathbb{Z}/9$ and $\mathbb{Z}/6 \times \mathbb{Z}/10$ the orders share the primes $3$ and $2$. Every element has order dividing the lcm of the factors' orders, $9$ and $30$ respectively, and $(1, 1)$ attains it; these are less than $27$ and $60$.

**Techniques.** [[tech.compute-order-as-lcm]].

**Where else.** [[grp.products.eg-four-factors]]; Exercise 7; [[grp.permutations.order-from-cycle-type]].

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** Sort the following groups into isomorphism classes: $C_6 \times C_4$, $C_{12} \times C_2$, $C_{24}$, $C_3 \times C_8$, $C_2 \times C_2 \times C_6$.

<details>
<summary>Solution</summary>

**Answer.** Three classes: $\lbrace C_6 \times C_4,\ C_{12} \times C_2 \rbrace$, $\lbrace C_{24},\ C_3 \times C_8 \rbrace$, $\lbrace C_2 \times C_2 \times C_6 \rbrace$.

*Isomorphisms.* $C_3 \times C_8 \cong C_{24}$ by [[grp.products.crt]], as $\gcd(3, 8) = 1$. Next, $C_6 \cong C_2 \times C_3$ and $C_3 \times C_4 \cong C_{12}$, again by [[grp.products.crt]], so after regrouping and reordering factors ([[grp.products.product-commutative-associative]])

$$C_6 \times C_4 \cong C_2 \times C_3 \times C_4 \cong C_2 \times C_{12} \cong C_{12} \times C_2 .$$

(This is also [[grp.products.crt-general-gcd]] with $\gcd(6, 4) = 2$, $\operatorname{lcm}(6, 4) = 12$.)

*Non-isomorphisms.* An isomorphism preserves the number of elements of each order ([[grp.foundations.isomorphism-preserves-order]]). Count elements of order $2$. In $C_{24}$ there is one. In $C_2 \times C_{12}$ the elements with square $e$ are the pairs whose entries have order dividing $2$: $2 \times 2 = 4$ of them, so $3$ of order $2$. In $C_2 \times C_2 \times C_6$ the same count gives $2 \times 2 \times 2 - 1 = 7$. So the three classes are distinct.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** [[grp.products.eg-abelian-groups-of-order-8]]; [[grp.abelian.finite-structure]], where these classes are the invariant factor forms $C_{24}$, $C_2 \times C_{12}$ and $C_2 \times C_2 \times C_6$.

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.04 form=true-false marking=rule level=2 check=attacked -->
**Exercise 4.** Let $k \ge 1$, let $m_1, \dots, m_k > 1$ be integers, let $M = m_1 \cdots m_k$, and let $f_1, \dots, f_k$ be integers. Consider the system $x \equiv f_i \pmod{m_i}$ for $i = 1, \dots, k$. True or false? Give a proof or a witness for each.

(a) If $m_1, \dots, m_k$ are pairwise coprime, the system has exactly one solution modulo $M$. (Prove this by studying the map $\mathbb{Z}/M \to \mathbb{Z}/m_1 \times \cdots \times \mathbb{Z}/m_k$ that reduces a residue modulo each $m_i$.)
(b) Without the coprimality, the system has exactly one solution modulo $M$.
(c) Without the coprimality, the system has at most one solution modulo $\operatorname{lcm}(m_1, \dots, m_k)$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) Let $\Theta(x \bmod M) = (x \bmod m_1, \dots, x \bmod m_k)$. It is well defined because each $m_i$ divides $M$, so integers congruent modulo $M$ are congruent modulo each $m_i$; and it is a homomorphism because reduction respects sums in each entry. Its kernel consists of the residues $x \bmod M$ with $m_i \mid x$ for every $i$. The $m_i$ are pairwise coprime, so then $M \mid x$ by (E2) of the introduction, and $x \bmod M = 0$. So the kernel is trivial and $\Theta$ is injective. Both groups have $M$ elements, so $\Theta$ is a bijection. The residues modulo $M$ solving the system are those in $\Theta^{-1}(f_1 \bmod m_1, \dots, f_k \bmod m_k)$, and there is exactly one. The hypothesis $m_i > 1$ is not needed: a modulus $1$ imposes no condition and contributes a trivial factor.

(b) Two witnesses, one for each way it fails. With $m_1 = 2$, $m_2 = 4$ and $f_1 = 0$, $f_2 = 1$ there is no solution: $x \equiv 1 \pmod 4$ makes $x$ odd. With $f_1 = f_2 = 1$ the solutions modulo $M = 8$ are $1$ and $5$, two of them.

(c) If $x$ and $x'$ are solutions, every $m_i$ divides $x - x'$, so $\operatorname{lcm}(m_1, \dots, m_k)$ divides $x - x'$, because the common multiples of the $m_i$ are exactly the multiples of their lcm (shown in the proof of [[grp.products.lcm-equals-product]] from [[grp.foundations.lattice-of-z]]). So all solutions lie in one class modulo the lcm. Whether there is a solution at all depends on the $f_i$, as (b) shows; for two moduli the condition is in Exercise 11.

**Techniques.** [[tech.map-into-a-product-by-components]] and [[tech.compare-sizes-to-force-equality]] in (a): a map into a product built from one reduction per factor, with kernel the intersection $m_1\mathbb{Z} \cap \cdots \cap m_k\mathbb{Z}$, shown injective and then bijective by counting.

**Where else.** [[grp.products.crt-congruences]]; [[grp.products.crt.proof-kernel-and-counting]]; [[grp.cosets.poincare]], where the same map embeds $G/(H \cap K)$ in a product.

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.05 form=prove marking=judged level=1 check=attacked -->
**Exercise 5.** Let $n \ge 2$, let $d_1, \dots, d_n \ge 1$, and let $d = d_1 d_2 \cdots d_n$.
(a) Prove that if $d_1, \dots, d_n$ are pairwise coprime, then $\gcd(d/d_1, d/d_2, \dots, d/d_n) = 1$.
(b) Prove the converse.

<details>
<summary>Solution</summary>

(a) Suppose a prime $p$ divides every $d/d_i$. Then $p$ divides $d/d_1$, which divides $d$, so by Euclid's lemma $p$ divides some $d_j$. Since the $d_i$ are pairwise coprime, $p$ divides no $d_i$ with $i \ne j$. Then $d/d_j = \prod_{i \ne j} d_i$ is a product of integers not divisible by $p$, so it is not divisible by $p$, by Euclid's lemma. This contradicts the choice of $p$. So no prime divides all the $d/d_i$, and their gcd is $1$.

(b) Suppose the $d_i$ are not pairwise coprime: a prime $p$ divides $d_i$ and $d_j$ for some $i \ne j$. For each $k$, the number $d/d_k = \prod_{l \ne k} d_l$ has $d_i$ among its factors if $k \ne i$, and $d_j$ if $k = i$. Either way $p$ divides $d/d_k$. So $p$ divides $\gcd(d/d_1, \dots, d/d_n)$, which is then not $1$. $\blacksquare$

**Techniques.** None from the registry. Both parts follow one prime through a product with Euclid's lemma.

**Where else.** Step 1 of [[grp.products.cyclic-coprime-splitting.proof-bezout-map]], which needs (a) to write $1 = \sum k_i\, d/d_i$; [[grp.products.lcm-equals-product]], whose "only if" half is the same argument.

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.06 form=true-false marking=rule level=2 check=attacked -->
**Exercise 6.** Let $m \ge 2$ and $G = G_1 \times \cdots \times G_m$, where every $G_i$ is cyclic and at least one $G_i$ is infinite. True or false: $G$ is not cyclic.

<details>
<summary>Solution</summary>

**Answer.** False. $G$ is cyclic exactly when one factor is infinite and every other factor is trivial; for instance $\mathbb{Z} \times \lbrace 0 \rbrace \cong \mathbb{Z}$.

*If.* Say $G_1$ is infinite and $G_2, \dots, G_m$ are trivial. The projection onto the first entry is a homomorphism, injective because the other entries are always $e$, and surjective; so $G \cong G_1$, which is cyclic.

*Only if.* Suppose $G$ is cyclic and $G_i$ is infinite. Then $G$ is infinite, so $G \cong \mathbb{Z}$ ([[grp.foundations.cyclic-classification]]), and in $\mathbb{Z}$ every element other than $0$ has infinite order. Let $j \ne i$.

- If $G_j$ is finite and non-trivial, pick $h \ne e$ in $G_j$. The element of $G$ with $j$-th entry $h$ and all other entries $e$ has finite order greater than $1$, which is impossible in a group isomorphic to $\mathbb{Z}$ ([[grp.foundations.isomorphism-preserves-order]]).
- If $G_j$ is infinite, then $G_i \cong G_j \cong \mathbb{Z}$, and the projection onto the $i$-th and $j$-th entries maps $G$ onto a group isomorphic to $\mathbb{Z} \times \mathbb{Z}$. An image of a cyclic group is cyclic (it is generated by the image of a generator). But $\mathbb{Z} \times \mathbb{Z}$ maps onto $\mathbb{Z}/2 \times \mathbb{Z}/2$ by reducing both entries modulo $2$, and that group is not cyclic. So $\mathbb{Z} \times \mathbb{Z}$ is not cyclic, a contradiction.

So every $G_j$ with $j \ne i$ is trivial. The degenerate case matters: trivial factors change nothing, and a statement such as "a product of $m \ge 2$ cyclic groups with an infinite factor is never cyclic" is true only if the factors are required to be non-trivial.

**Techniques.** None from the registry. The solution uses that $\mathbb{Z}$ has no non-zero element of finite order and that an image of a cyclic group is cyclic.

**Where else.** [[grp.products.eg-integers-indecomposable]], which shows that $\mathbb{Z}$ is not a direct sum of two non-zero subgroups; [[grp.products.product-abelian-iff]]; [[grp.zoo.z]].

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.07 form=prove marking=judged level=2 check=attacked -->
**Exercise 7.** Let $G_1, \dots, G_m$ be finite cyclic groups with $|G_i| = n_i$, and let $a = (a_1, \dots, a_m) \in G_1 \times \cdots \times G_m$. Prove that

$$\operatorname{lcm}(|a_1|, \dots, |a_m|) = n_1 n_2 \cdots n_m$$

if and only if $|a_i| = n_i$ for every $i$ and $n_1, \dots, n_m$ are pairwise coprime. Deduce exactly which elements generate $G_1 \times \cdots \times G_m$.

<details>
<summary>Solution</summary>

Write $o_i = |a_i|$. Each $o_i$ divides $n_i$ ([[grp.foundations.order-divides-group-order]]). The lcm of several positive integers divides their product, and the lcm of $o_1, \dots, o_m$ divides $\operatorname{lcm}(n_1, \dots, n_m)$, since each $o_i$ divides $n_i$. So

$$\operatorname{lcm}(o_1, \dots, o_m) \le \operatorname{lcm}(n_1, \dots, n_m) \le n_1 \cdots n_m \quad\text{and}\quad \operatorname{lcm}(o_1, \dots, o_m) \le o_1 \cdots o_m \le n_1 \cdots n_m .$$

*Only if.* If $\operatorname{lcm}(o_1, \dots, o_m) = n_1 \cdots n_m$, every inequality in both chains is an equality. From the first chain, $\operatorname{lcm}(n_1, \dots, n_m) = n_1 \cdots n_m$, so the $n_i$ are pairwise coprime by [[grp.products.lcm-equals-product]]. From the second, $o_1 \cdots o_m = n_1 \cdots n_m$ with $o_i \le n_i$ for each $i$, which forces $o_i = n_i$ for every $i$.

*If.* If $o_i = n_i$ for all $i$ and the $n_i$ are pairwise coprime, then $\operatorname{lcm}(o_1, \dots, o_m) = \operatorname{lcm}(n_1, \dots, n_m) = n_1 \cdots n_m$ by [[grp.products.lcm-equals-product]].

*Generators.* By [[grp.products.order-in-product]], $|a| = \operatorname{lcm}(o_1, \dots, o_m)$, and $a$ generates the product exactly when $|a| = n_1 \cdots n_m$. So $a$ generates exactly when every $a_i$ generates $G_i$ and the $n_i$ are pairwise coprime. In particular, when the $n_i$ are not pairwise coprime no element generates, which is the "only if" half of [[grp.products.product-of-cyclics-cyclic-iff]] again. $\blacksquare$

**Techniques.** [[tech.compute-order-as-lcm]].

**Where else.** [[grp.products.product-of-cyclics-cyclic-iff.proof-orders-of-elements]]; Exercise 8(b); [[grp.foundations.generators-of-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** Let $C_n = \langle x \rangle$ and $C_m = \langle y \rangle$ be cyclic groups of orders $n, m \ge 1$, written multiplicatively.
(a) Prove that $C_n \times C_m$ is cyclic if and only if $\gcd(n, m) = 1$.
(b) Suppose $\gcd(n, m) = 1$. Prove that $(x^a, y^b)$ generates $C_n \times C_m$ if and only if $\gcd(a, n) = \gcd(b, m) = 1$, and deduce that $\varphi(nm) = \varphi(n)\varphi(m)$.

<details>
<summary>Solution</summary>

(a) *If.* The element $(x, y)$ has order $\operatorname{lcm}(n, m)$ by [[grp.products.order-in-product]], and $\operatorname{lcm}(n, m) = nm / \gcd(n, m) = nm$, the order of the group. So $(x, y)$ generates.

*Only if.* Let $l = \operatorname{lcm}(n, m)$. For any element, $(x^i, y^j)^l = ((x^n)^{il/n}, (y^m)^{jl/m}) = (e, e)$, since $n$ and $m$ divide $l$. So every element has order at most $l$. If the group is cyclic, some element has order $nm$, so $nm \le l = nm/\gcd(n, m)$, which forces $\gcd(n, m) = 1$.

(b) By [[grp.foundations.order-of-power]], $|x^a| = n / \gcd(a, n)$ and $|y^b| = m / \gcd(b, m)$. These divide $n$ and $m$, which are coprime, so they are coprime, and their lcm is their product. So

$$|(x^a, y^b)| = \frac{n}{\gcd(a, n)} \cdot \frac{m}{\gcd(b, m)} ,$$

which equals $nm$ exactly when both gcds are $1$. That proves the criterion.

Now count generators. $C_n \times C_m$ is cyclic of order $nm$, so it has $\varphi(nm)$ generators ([[grp.foundations.generators-of-cyclic]]). Its elements are the pairs $(x^a, y^b)$ with $0 \le a < n$ and $0 \le b < m$, each exactly once, and by the criterion the generators among them are those with $\gcd(a, n) = 1$ and $\gcd(b, m) = 1$: there are $\varphi(n)\varphi(m)$ of them. So $\varphi(nm) = \varphi(n)\varphi(m)$. $\blacksquare$

**Techniques.** [[tech.compute-order-as-lcm]] in both parts; [[tech.count-two-ways]] in (b), where the generators of one cyclic group of order $nm$ are counted once as $\varphi(nm)$ and once as pairs.

**Where else.** [[grp.products.crt-units]], which reaches $\varphi(nm) = \varphi(n)\varphi(m)$ through units instead of generators; [[grp.foundations.totient-multiplicative]]; Exercise 12.

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.09 form=prove marking=judged level=3 check=attacked -->
**Exercise 9.** Let $G_1, \dots, G_m$ be finite groups. Prove again that $G_1 \times \cdots \times G_m$ is cyclic if and only if every $G_i$ is cyclic and the orders $|G_i|$ are pairwise coprime, this time without computing the order of any element of the product.

<details>
<summary>Solution</summary>

Let $G = G_1 \times \cdots \times G_m$ and $n_i = |G_i|$. For each $i$ let $\iota_i : G_i \to G$ put $g$ in the $i$-th entry and $e$ in the others; it is an injective homomorphism.

*Only if.* Suppose $G$ is cyclic. Each $\iota_i(G_i)$ is a subgroup of $G$, so it is cyclic ([[grp.foundations.subgroups-of-cyclic]]), and so is $G_i \cong \iota_i(G_i)$. Suppose a prime $p$ divides $n_i$ and $n_j$ with $i \ne j$. The cyclic groups $G_i$ and $G_j$ each have a subgroup of order $p$ ([[grp.foundations.subgroups-of-cyclic]]), say $P_i$ and $P_j$. Then $\iota_i(P_i)$ and $\iota_j(P_j)$ are subgroups of $G$ of order $p$, and they are different: an element lying in both has all entries $e$ except possibly the $i$-th and also except possibly the $j$-th, so it is the identity. But a cyclic group has exactly one subgroup of each order dividing its order ([[grp.foundations.subgroups-of-cyclic]]). This contradiction shows the $n_i$ are pairwise coprime.

*If.* Each $G_i$ is cyclic of order $n_i$, so $G_i \cong \mathbb{Z}/n_i$ ([[grp.foundations.cyclic-classification]]) and $G \cong \mathbb{Z}/n_1 \times \cdots \times \mathbb{Z}/n_m$. The $n_i$ are pairwise coprime, so by [[grp.products.crt-congruences]] the reduction map $\mathbb{Z}/(n_1 \cdots n_m) \to \mathbb{Z}/n_1 \times \cdots \times \mathbb{Z}/n_m$ is an isomorphism, and $G$ is isomorphic to a cyclic group. $\blacksquare$

Of the proofs of [[grp.products.crt-congruences]], Proof B computes no order of an element of a product, so with it the route avoids orders of elements of the product throughout. (Proof A reduces to [[grp.products.crt]]; of the proofs of that theorem, Proof C computes no such order, but Proof B does in another form, since it finds the size of $\langle (1, 1) \rangle$, which is the order of $(1, 1)$.)

**Techniques.** None from the registry. The "only if" part uses the uniqueness of subgroups of a given order in a cyclic group; the "if" part applies the Chinese remainder theorem for several moduli.

**Where else.** [[grp.products.crt.proof-count-elements-of-order-p]], which counts elements of order $p$ where this counts subgroups of order $p$; [[grp.foundations.cyclic-iff-unique-subgroups]]; Exercise 19.

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.10 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 10.** The following argument claims that $\mathbb{Z}/2 \times \mathbb{Z}/4 \cong \mathbb{Z}/8$. Exactly one step is wrong. Which, and why?

1. Define $\theta : \mathbb{Z}/8 \to \mathbb{Z}/2 \times \mathbb{Z}/4$ by $\theta(x \bmod 8) = (x \bmod 2,\ x \bmod 4)$. It is well defined, because $2$ and $4$ divide $8$.
2. $\theta$ is a homomorphism, because the residue of a sum is the sum of the residues in each entry.
3. If $\theta(x \bmod 8) = (0, 0)$, then $2$ divides $x$ and $4$ divides $x$, so $8$ divides $x$. Hence the kernel of $\theta$ is trivial.
4. A homomorphism with trivial kernel is injective, so $\theta$ is injective.
5. Both groups have $8$ elements, so the injective map $\theta$ is a bijection, and hence an isomorphism.

<details>
<summary>Solution</summary>

**Answer.** Step 3 is wrong.

From "$2 \mid x$ and $4 \mid x$" one gets only that $\operatorname{lcm}(2, 4) = 4$ divides $x$, not $8$. The product of two divisors of $x$ divides $x$ when the divisors are coprime, and $2$ and $4$ are not. Concretely $\theta(4) = (0, 0)$, and the kernel is $\lbrace 0, 4 \rbrace$. Steps 1, 2, 4 and 5 are correct as reasoning; step 5 is never reached with a true premise. The conclusion is false: $1 \in \mathbb{Z}/8$ has order $8$, while every element of $\mathbb{Z}/2 \times \mathbb{Z}/4$ has order dividing $\operatorname{lcm}(2, 4) = 4$.

**Techniques.** None from the registry. The flaw is the confusion of "divisible by each" with "divisible by the product", which is (E2) used without its hypothesis.

**Where else.** [[grp.products.false-crt-without-coprime]]; [[grp.products.crt.proof-kernel-and-counting]], where the kernel is computed correctly as $\operatorname{lcm}(m, n)\mathbb{Z}$; Exercise 20.

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.11 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 11.** Let $m, n \ge 1$, $g = \gcd(m, n)$, $l = \operatorname{lcm}(m, n)$, and let $a, b$ be integers. The claim is: *the system $x \equiv a \pmod m$, $x \equiv b \pmod n$ has a solution if and only if $a \equiv b \pmod g$, and then its solutions form exactly one residue class modulo $l$.* The lines below, put in order, prove it: first the "only if" direction, then the "if" direction, then the description of the solutions. Two lines do not belong. Give the order of the lines that do, and name the two that do not.

- (A) Suppose first that $x_0$ is a solution. Since $g$ divides $m$ and $n$, $x_0 \equiv a \pmod g$ and $x_0 \equiv b \pmod g$, so $a \equiv b \pmod g$.
- (B) Conversely, suppose $a \equiv b \pmod g$, say $a - b = tg$ with $t$ an integer, and choose integers $u, v$ with $um + vn = g$.
- (C) Put $x_0 = a - tum$. Then $x_0 \equiv a \pmod m$, and $x_0 = a - t(g - vn) = b + tvn$, so $x_0 \equiv b \pmod n$.
- (D) Now let $x_0$ be any one solution. An integer $x$ is a solution exactly when both $m$ and $n$ divide $x - x_0$.
- (E) So, by the line before, $x$ is a solution exactly when $x - x_0$ lies in $m\mathbb{Z} \cap n\mathbb{Z} = l\mathbb{Z}$.
- (F) Hence the solutions are exactly the integers congruent to $x_0$ modulo $l$.
- (X) So, by the line before, $x$ is a solution exactly when $x - x_0$ lies in $m\mathbb{Z} \cap n\mathbb{Z} = mn\mathbb{Z}$.
- (Y) Since $\gcd(m, n) = 1$, choose integers $u, v$ with $um + vn = 1$.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D, E, F. Lines X and Y do not belong.

Line A proves the "only if" direction. Lines B and C build a solution from Bezout's identity $um + vn = g$ ([[grp.foundations.lattice-of-z]]); C uses $um = g - vn$. Line D reduces "being a solution" to two divisibilities, using that $x \equiv a$ and $x_0 \equiv a$ modulo $m$ give $m \mid x - x_0$, and conversely. Line E rewrites D with $m\mathbb{Z} \cap n\mathbb{Z} = l\mathbb{Z}$ ([[grp.foundations.lattice-of-z]]) and so must follow it; F restates E as a residue class. The order is forced: A is the first part; B opens with "Conversely" and C uses the $t, u, v$ of B; D, E and F form the last part, each line using the one before.

Line X is false unless $\gcd(m, n) = 1$: $m\mathbb{Z} \cap n\mathbb{Z}$ is $l\mathbb{Z}$, and for $m = 2$, $n = 4$ it contains $4$, which is not in $8\mathbb{Z}$ (Exercise 10). Line Y assumes a hypothesis the claim does not make; in the coprime case it is the start of Proof C of [[grp.products.crt]].

**Techniques.** None from the registry. The existence half writes a solution from Bezout coefficients; the uniqueness half is a statement about common multiples.

**Where else.** [[grp.products.crt-general-gcd]], which says the same thing as "the image of $\mathbb{Z}$ is the set of pairs congruent modulo $g$"; [[grp.products.eg-non-coprime-system]]; Exercise 1(b) and (c).

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.12 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 12.** (a) Write $\mathbb{Z}/360$ as a direct product of cyclic groups of prime-power order, giving the isomorphism, and find the three residues modulo $360$ that correspond to the elements with one entry $1$ and the others $0$.
(b) Count the generators of $\mathbb{Z}/360$ in two ways: directly, and through the product in (a).

<details>
<summary>Solution</summary>

**Answer.** (a) $\mathbb{Z}/360 \cong \mathbb{Z}/8 \times \mathbb{Z}/9 \times \mathbb{Z}/5$ by $x \mapsto (x \bmod 8, x \bmod 9, x \bmod 5)$; the three residues are $225$, $280$, $216$. (b) $96$ both ways.

(a) $360 = 2^3 \cdot 3^2 \cdot 5$, so [[grp.products.crt-prime-powers]] gives the isomorphism. The residue for $\mathbb{Z}/8$ is a multiple of $45$ that is $1$ modulo $8$: $45 \equiv 5 \pmod 8$ and $5 \cdot 5 = 25 \equiv 1$, so $5 \cdot 45 = 225$. For $\mathbb{Z}/9$: a multiple of $40$, $40 \equiv 4 \pmod 9$ and $4 \cdot 7 = 28 \equiv 1$, so $7 \cdot 40 = 280$. For $\mathbb{Z}/5$: a multiple of $72$, $72 \equiv 2 \pmod 5$ and $2 \cdot 3 = 6 \equiv 1$, so $3 \cdot 72 = 216$. As a check, $225 + 280 + 216 = 721 \equiv 1 \pmod{360}$, which is the residue corresponding to $(1, 1, 1)$, as it must be.

(b) *Directly.* The generators of $\mathbb{Z}/360$ are the residues coprime to $360$ ([[grp.foundations.generators-of-cyclic]]), and $\varphi(360) = 360 \cdot \tfrac12 \cdot \tfrac23 \cdot \tfrac45 = 96$.
*Through the product.* An isomorphism carries generators to generators. By Exercise 7, $(a, b, c)$ generates $\mathbb{Z}/8 \times \mathbb{Z}/9 \times \mathbb{Z}/5$ exactly when each entry generates its factor: $\varphi(8) \cdot \varphi(9) \cdot \varphi(5) = 4 \cdot 6 \cdot 4 = 96$ choices.

**Techniques.** [[tech.argue-one-prime-at-a-time]] in (a); [[tech.count-two-ways]] in (b).

**Where else.** [[grp.foundations.totient-multiplicative]]; Exercise 8(b); [[grp.abelian.primary-decomposition]].

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.13 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 13.** Write each of the unit groups $U(21)$, $U(35)$, $U(45)$, $U(50)$, $U(60)$ as a direct product of non-trivial cyclic groups of prime-power order, and say which of them are cyclic.

<details>
<summary>Solution</summary>

**Answer.** $U(21) \cong C_2 \times C_2 \times C_3$; $U(35) \cong C_2 \times C_4 \times C_3$; $U(45) \cong C_2 \times C_4 \times C_3$; $U(50) \cong C_4 \times C_5$; $U(60) \cong C_2 \times C_2 \times C_4$. Only $U(50)$ is cyclic.

*Marking rule.* For each group, the list of orders of the factors must agree with the one given, in any order. (Other products of cyclic groups are also isomorphic to these, such as $C_2 \times C_6$ for $U(21)$ and $C_4 \times C_6 \cong C_2 \times C_{12}$ for $U(35)$ ([[grp.products.crt-general-gcd]]); the statement asks for the prime-power form so that the answer is a fixed list.)

By [[grp.products.crt-units]], applied to coprime factorisations:

- $U(21) \cong U(3) \times U(7)$;
- $U(35) \cong U(5) \times U(7)$;
- $U(45) \cong U(9) \times U(5)$;
- $U(50) \cong U(2) \times U(25)$;
- $U(60) \cong U(4) \times U(3) \times U(5)$ (Theorem 8 twice: $60 = 4 \cdot 15$ and $15 = 3 \cdot 5$).

The small unit groups: $U(2)$ is trivial; $U(3) = \lbrace 1, 2 \rbrace$ and $U(4) = \lbrace 1, 3 \rbrace$ are $C_2$; $U(5) = \langle 2 \rangle \cong C_4$; $U(7) = \langle 3 \rangle \cong C_6$, the powers of $3$ being $3, 2, 6, 4, 5, 1$; $U(9) = \langle 2 \rangle \cong C_6$, the powers of $2$ being $2, 4, 8, 7, 5, 1$; and $U(25)$, of order $\varphi(25) = 20$, is generated by $2$: the order of $2$ divides $20$ ([[grp.foundations.order-divides-group-order]]), and $2^4 = 16 \not\equiv 1$ and $2^{10} = 1024 \equiv 24 \equiv -1 \not\equiv 1 \pmod{25}$, so it divides neither $4$ nor $10$ ([[grp.foundations.order-of-element]]), and the only divisor of $20$ with that property is $20$.

So $U(21) \cong C_2 \times C_6$, $U(35) \cong C_4 \times C_6$, $U(45) \cong C_6 \times C_4$, $U(50) \cong C_{20}$ and $U(60) \cong C_2 \times C_2 \times C_4$. Splitting $C_6 \cong C_2 \times C_3$ and $C_{20} \cong C_4 \times C_5$ by [[grp.products.crt]] (or [[grp.products.crt-prime-powers]]), and reordering factors ([[grp.products.product-commutative-associative]]), gives the prime-power forms of the answer. By [[grp.products.product-of-cyclics-cyclic-iff]], each product with two factors of even order is not cyclic, while $C_4 \times C_5$ is cyclic since $\gcd(4, 5) = 1$.

**Techniques.** [[tech.argue-one-prime-at-a-time]]: each unit group is split along the prime powers of $n$, each part is found on its own, and the parts are reassembled.

**Where else.** [[grp.products.eg-units-15-and-21]]; [[grp.products.false-units-cyclic]]; [[grp.zoo.units-mod-n]], where the cyclic cases are found for every $n$.

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** Let $m, n \ge 1$ and $g = \gcd(m, n)$. Prove that the set of homomorphisms $\mathbb{Z}/m \to \mathbb{Z}/n$, added pointwise, is a cyclic group of order $g$. For which $m, n$ is the zero map the only homomorphism?

<details>
<summary>Solution</summary>

A homomorphism $f : \mathbb{Z}/m \to \mathbb{Z}/n$ is determined by $y = f(1)$, because $f(x) = x\,f(1)$ for every residue $x$. The element $y$ must satisfy $my = f(m \cdot 1) = f(0) = 0$ in $\mathbb{Z}/n$. Conversely, for any $y \in \mathbb{Z}/n$ with $my = 0$, the rule $f_y(x \bmod m) = xy$ is well defined (changing $x$ by a multiple of $m$ changes $xy$ by a multiple of $my = 0$) and is a homomorphism. So $f \mapsto f(1)$ is a bijection from the set of homomorphisms onto $Y = \lbrace y \in \mathbb{Z}/n : my = 0 \rbrace$, and it respects pointwise addition, $(f + f')(1) = f(1) + f'(1)$. So the homomorphisms form a group isomorphic to $Y$.

Now find $Y$. Write $m = g m'$ and $n = g n'$ with $\gcd(m', n') = 1$. For an integer $y$, $n \mid my$ means $g n' \mid g m' y$, that is $n' \mid m' y$, that is $n' \mid y$ (Euclid's lemma, as $\gcd(m', n') = 1$). So $Y$ is the set of multiples of $n' = n/g$ in $\mathbb{Z}/n$: the subgroup generated by $n/g$, which is cyclic of order $g$.

So the homomorphisms $\mathbb{Z}/m \to \mathbb{Z}/n$ form a cyclic group of order $\gcd(m, n)$, generated by $x \mapsto x \cdot (n/g)$. The zero map is the only one exactly when $\gcd(m, n) = 1$. $\blacksquare$

**Techniques.** [[tech.pin-down-a-map-by-generator-images]].

**Where else.** [[grp.homs.aut-of-cyclic]], the case $m = n$ restricted to bijections; Exercise 18; [[grp.products.homs-out-of-product]], which with this exercise counts the homomorphisms out of $\mathbb{Z}/m \times \mathbb{Z}/n$.

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** (a) For $n \ge 1$, find the number of residues $x$ modulo $n$ with $x^2 \equiv 1 \pmod n$, in terms of the factorisation of $n$, and show that it is always a power of $2$.
(b) Deduce that $U(n)$ is not cyclic when $n$ is divisible by $8$, or by two distinct odd primes, or by $4$ and an odd prime.

<details>
<summary>Solution</summary>

**Answer.** (a) Write $n = 2^a p_1^{a_1} \cdots p_r^{a_r}$ with $p_1, \dots, p_r$ distinct odd primes, $a \ge 0$ and each $a_i \ge 1$. The number is $c \cdot 2^r$, where $c = 1$ if $a \le 1$, $c = 2$ if $a = 2$, and $c = 4$ if $a \ge 3$.

(a) For $n = 1$ there is one residue, $0$, and it is a root, as the formula $c \cdot 2^0 = 1$ says; let $n \ge 2$.

*Reduce to prime powers.* Let $q_1, \dots, q_s$ be the prime powers exactly dividing $n$. By [[grp.products.crt-congruences]], $x \mapsto (x \bmod q_1, \dots, x \bmod q_s)$ is a bijection from residues modulo $n$ to tuples of residues. Since $n$ divides $x^2 - 1$ exactly when every $q_j$ does (by (E2) of the introduction), $x$ is a root modulo $n$ exactly when each $x \bmod q_j$ is a root modulo $q_j$. So the number of roots modulo $n$ is the product of the numbers of roots modulo the $q_j$.

*Odd prime power $p^k$.* If $x^2 \equiv 1$ then $p^k \mid (x - 1)(x + 1)$. The prime $p$ cannot divide both factors, since it would divide their difference $2$. If $p$ does not divide $x + 1$, then $x + 1$ is coprime to $p^k$, so $p^k$ divides $x - 1$, by the Bezout argument in the proof of (E2) of the introduction; likewise, if $p$ does not divide $x - 1$, then $p^k$ divides $x + 1$. So $x \equiv 1$ or $x \equiv -1$. These are different residues since $p^k > 2$, and both are roots. Two roots.

*Powers of $2$.* Modulo $2$: one root, $1$. Modulo $4$: two roots, $1$ and $3$. Modulo $2^k$ with $k \ge 3$: a root $x$ is odd, so $x - 1$ and $x + 1$ are even and differ by $2$; one of them is $\equiv 2 \pmod 4$, divisible by $2$ only once, so the other is divisible by $2^{k-1}$. Hence $x \equiv \pm 1 \pmod{2^{k-1}}$, so $x$ is one of $1$, $1 + 2^{k-1}$, $-1$, $-1 + 2^{k-1}$ modulo $2^k$. These four are distinct, since $2^{k-1} \ge 4$, and all are roots: $(\pm 1 + 2^{k-1})^2 = 1 \pm 2^k + 2^{2k-2} \equiv 1 \pmod{2^k}$, because $2k - 2 \ge k$. Four roots.

Multiplying gives $c \cdot 2^r$, a power of $2$.

(b) Every root of $x^2 \equiv 1$ is a unit, its own inverse, so the roots are the elements of $U(n)$ with $x^2 = 1$. In each of the three cases the count in (a) is at least $4$: $c = 4$; or $r \ge 2$; or $c \ge 2$ and $r \ge 1$. A cyclic group has at most $2$ elements with $x^2 = e$: the elements with $x^2 = e$ are those of order $1$ or $2$, and a cyclic group has at most one element of order $1$ and at most $\varphi(2) = 1$ of order $2$ ([[grp.foundations.elements-of-order-d-in-cyclic]]). So $U(n)$ is not cyclic. $\blacksquare$

The remaining $n$ are $1, 2, 4, p^k$ and $2p^k$ with $p$ an odd prime, and for these $U(n)$ is cyclic ([[grp.zoo.units-mod-n]]); that direction needs more than counting square roots of $1$.

**Techniques.** [[tech.argue-one-prime-at-a-time]] in (a); [[tech.count-elements-by-order]] in (b), where the number of solutions of $x^2 = e$ rules out a cyclic group.

**Where else.** [[grp.products.crt.proof-count-elements-of-order-p]]; [[grp.products.false-units-cyclic]]; [[grp.foundations.cyclic-by-counting]].

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.16 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 16.** How many subgroups do $C_4 \times C_9$ and $S_3 \times C_5$ have? In each group, is every subgroup of the form $A \times B$?

<details>
<summary>Solution</summary>

**Answer.** $9$ and $12$. Yes, in both.

In both cases the orders of the factors are coprime ($4$ and $9$; $6$ and $5$), so by [[grp.products.aut-of-coprime-product]] every subgroup is $A \times B$ for exactly one pair $(A, B)$ of subgroups of the factors, and every such pair gives a subgroup. So the number of subgroups is the product of the numbers for the factors.

$C_4$ has $3$ subgroups and $C_9$ has $3$, one for each divisor of the order ([[grp.foundations.subgroups-of-cyclic]]): $3 \cdot 3 = 9$. As a check, $C_4 \times C_9 \cong C_{36}$, and $36$ has $9$ divisors.

$S_3$ has $6$ subgroups: the trivial one, the three of order $2$ generated by the transpositions, $A_3$, and $S_3$ itself ([[grp.zoo.s3]]). $C_5$ has $2$. So $6 \cdot 2 = 12$.

**Techniques.** None from the registry. The count applies part 2 of [[grp.products.aut-of-coprime-product]] and multiplies.

**Where else.** [[grp.products.eg-subgroups-of-c2-c3-and-c2-c2]]; [[grp.products.goursat]], which counts the subgroups of a product when the orders are not coprime; Exercise 19.

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.17 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 17.** Find the order and the isomorphism type of each automorphism group: $\operatorname{Aut}(C_{15})$, $\operatorname{Aut}(C_2 \times C_3 \times C_5)$, $\operatorname{Aut}(C_4)$, $\operatorname{Aut}(C_2 \times C_2)$.

<details>
<summary>Solution</summary>

**Answer.** $\operatorname{Aut}(C_{15}) \cong C_2 \times C_4$ (order $8$); $\operatorname{Aut}(C_2 \times C_3 \times C_5) \cong C_2 \times C_4$ (order $8$); $\operatorname{Aut}(C_4) \cong C_2$ (order $2$); $\operatorname{Aut}(C_2 \times C_2) \cong S_3$ (order $6$).

$\operatorname{Aut}(C_n) \cong U(n)$ ([[grp.homs.aut-of-cyclic]]). So $\operatorname{Aut}(C_{15}) \cong U(15) \cong C_2 \times C_4$ ([[grp.products.eg-units-15-and-21]]), and $\operatorname{Aut}(C_4) \cong U(4) = \lbrace 1, 3 \rbrace \cong C_2$.

$C_2 \times C_3 \times C_5$ is the product of $C_2$ and $C_3 \times C_5$, of coprime orders $2$ and $15$, so by [[grp.products.aut-of-coprime-product]] its automorphism group is $\operatorname{Aut}(C_2) \times \operatorname{Aut}(C_3 \times C_5)$, and applying the theorem again to $C_3 \times C_5$ gives $\operatorname{Aut}(C_2) \times \operatorname{Aut}(C_3) \times \operatorname{Aut}(C_5) \cong 1 \times C_2 \times C_4$. As a check, $C_2 \times C_3 \times C_5 \cong C_{30}$ and $U(30) \cong U(2) \times U(3) \times U(5)$ by [[grp.products.crt-units]], which is the same answer.

$C_2 \times C_2$: by [[grp.products.false-aut-of-product]] it has exactly six automorphisms, at least six by the construction there and at most six because an automorphism is determined by the images of $(1, 0)$ and $(0, 1)$, two distinct elements of order $2$. Each automorphism permutes the three elements of order $2$, and two automorphisms inducing the same permutation agree on $(1, 0)$ and $(0, 1)$, so are equal. So the six automorphisms give six different permutations of a set of three, that is all of them, and composition of automorphisms is composition of permutations; so $\operatorname{Aut}(C_2 \times C_2) \cong S_3$.

So the two groups of order $4$ have automorphism groups of different orders, $2$ and $6$, while the cyclic group $C_{30}$ and the product $C_2 \times C_3 \times C_5$, which are isomorphic, have the same automorphism group, computed in two ways.

**Techniques.** None from the registry. The solution applies [[grp.homs.aut-of-cyclic]] and [[grp.products.aut-of-coprime-product]] and checks one against the other.

**Where else.** [[grp.products.aut-of-elementary-abelian]], where $\operatorname{Aut}(C_2 \times C_2) \cong GL_2(\mathbb{F}_2)$; [[grp.products.aut-of-product-factorwise]]; [[grp.products.holomorph-of-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.18 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 18.** Find a surjective homomorphism from $\mathbb{Z}/12 \times \mathbb{Z}/18$ onto $\mathbb{Z}/36$, or show that none exists. Do the same for $\mathbb{Z}/24$ in place of $\mathbb{Z}/36$.

<details>
<summary>Solution</summary>

**Answer.** Onto $\mathbb{Z}/36$: $f(a, b) = 3a + 2b \bmod 36$. Onto $\mathbb{Z}/24$: none.

*Onto $\mathbb{Z}/36$.* The rule $a \bmod 12 \mapsto 3a \bmod 36$ is well defined, since changing $a$ by $12$ changes $3a$ by $36$; likewise $b \bmod 18 \mapsto 2b \bmod 36$, since $2 \cdot 18 = 36$. Each is a homomorphism, so their sum $f(a, b) = 3a + 2b$ is a homomorphism from the product (the target is abelian). Since $f(1, 17) = 3 + 34 = 37 \equiv 1$, the image contains the generator $1$, so $f$ is surjective.

*Not onto $\mathbb{Z}/24$.* Every element $(a, b)$ has order dividing $\operatorname{lcm}(12, 18) = 36$ ([[grp.products.order-in-product]]), and a homomorphism sends an element to one whose order divides the order of the element. If $f$ were onto $\mathbb{Z}/24$, some $(a, b)$ would map to $1$, of order $24$; then $24$ would divide $36$, which is false.

*In general.* $\mathbb{Z}/m \times \mathbb{Z}/n$ maps onto $\mathbb{Z}/k$ exactly when $k$ divides $\operatorname{lcm}(m, n)$. The argument above gives "only if". For "if", use $\mathbb{Z}/m \times \mathbb{Z}/n \cong \mathbb{Z}/\gcd(m, n) \times \mathbb{Z}/\operatorname{lcm}(m, n)$ ([[grp.products.crt-general-gcd]]), project onto the second factor, and reduce modulo $k$.

**Techniques.** None from the registry. The obstruction is the order of an element and its image; the construction defines a map on each factor and adds.

**Where else.** Exercise 14; [[grp.products.homs-out-of-product]]; [[grp.products.false-crt-without-coprime]].

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.19 form=true-false marking=rule level=3 check=attacked -->
**Exercise 19.** Let $G$ and $H$ be finite groups such that every subgroup of $G \times H$ has the form $A \times B$ with $A \le G$ and $B \le H$. True or false: $\gcd(|G|, |H|) = 1$.

<details>
<summary>Solution</summary>

**Answer.** True. With [[grp.products.aut-of-coprime-product]], every subgroup of $G \times H$ is a product exactly when $|G|$ and $|H|$ are coprime.

Suppose a prime $p$ divides both $|G|$ and $|H|$. By Cauchy's theorem ([[grp.actions.cauchy]]) there are $g \in G$ and $h \in H$ of order $p$. Let $L = \langle (g, h) \rangle$; its order is $\operatorname{lcm}(p, p) = p$ ([[grp.products.order-in-product]]). If $L = A \times B$, then $A$ is the image of $L$ under the first projection, so $g \in A$ and $|A| \ge p$; likewise $|B| \ge p$; so $|L| = |A| \cdot |B| \ge p^2 > p$. This contradiction shows that $L$ is not a product, against the hypothesis. So no prime divides both orders. $\blacksquare$

For $G = H = C_2$ the subgroup $L$ is the diagonal of [[grp.products.eg-subgroups-of-c2-c3-and-c2-c2]].

**Techniques.** None from the registry. A diagonal subgroup is built from two elements of the same prime order, which Cauchy's theorem supplies.

**Where else.** [[grp.products.false-subgroups-are-products]]; [[grp.products.goursat]], whose data for $L$ is the isomorphism $\langle g \rangle \to \langle h \rangle$, $g \mapsto h$; [[grp.products.crt.proof-count-elements-of-order-p]].

</details>

<!-- unit: kind=exercise id=x.grp.products.crt.20 form=explore marking=judged level=3 check=attacked -->
**Exercise 20.** For $m, n \ge 1$ the rule $x \bmod mn \mapsto (x \bmod m,\ x \bmod n)$ defines a homomorphism $\theta : \mathbb{Z}/mn \to \mathbb{Z}/m \times \mathbb{Z}/n$ whether or not $m$ and $n$ are coprime. Compute, for several pairs $(m, n)$ that are not coprime, how many pairs $\theta$ hits and how many residues map to each pair that is hit. State a conjecture and prove it. What does it say about the number of solutions modulo $mn$ of the system $x \equiv a \pmod m$, $x \equiv b \pmod n$?

<details>
<summary>Solution</summary>

*Data.* Write $g = \gcd(m, n)$ and $l = \operatorname{lcm}(m, n)$.

| $(m, n)$ | $g$ | $l$ | pairs hit | residues over each pair hit |
|---|---|---|---|---|
| $(2, 4)$ | $2$ | $4$ | $4$ of $8$ | $2$ |
| $(4, 6)$ | $2$ | $12$ | $12$ of $24$ | $2$ |
| $(6, 9)$ | $3$ | $18$ | $18$ of $54$ | $3$ |
| $(4, 4)$ | $4$ | $4$ | $4$ of $16$ | $4$ |

*Conjecture.* $\theta$ hits exactly $l$ pairs, namely those $(a, b)$ with $a \equiv b \pmod g$, and every pair that is hit has exactly $g$ preimages.

*Proof.* The image of $\theta$ is the image of $\pi : \mathbb{Z} \to \mathbb{Z}/m \times \mathbb{Z}/n$, since $\pi(k) = \theta(k \bmod mn)$; by [[grp.products.crt-general-gcd]] it is the set of pairs with $a \equiv b \pmod g$, and it has $l$ elements. The kernel of $\theta$ consists of the residues $x \bmod mn$ with $m \mid x$ and $n \mid x$, that is $l \mid x$ ([[grp.foundations.lattice-of-z]]): the multiples of $l$ modulo $mn$, of which there are $mn / l = g$. The residues mapping to a given pair in the image form a coset of the kernel (if $\theta(x_0)$ is the pair, they are the $x$ with $\theta(x - x_0) = 0$), so each such set has $g$ elements. As a check, $l \cdot g = mn$, the order of $\mathbb{Z}/mn$.

*Systems.* The system has a solution exactly when $a \equiv b \pmod g$, and then it has exactly $g$ solutions modulo $mn$, which together form one class modulo $l$ (Exercise 11).

*What else a reader might find.* The cokernel: the quotient of $\mathbb{Z}/m \times \mathbb{Z}/n$ by the image has $mn / l = g$ elements, and $(a, b) \mapsto (a - b) \bmod g$ is a surjective homomorphism onto $\mathbb{Z}/g$ whose kernel is exactly the image, so the quotient is cyclic of order $g$. This is one way to see the factor $\mathbb{Z}/g$ in part 2 of [[grp.products.crt-general-gcd]].

**Techniques.** [[tech.fibres-are-cosets]].

**Where else.** [[grp.products.crt.proof-kernel-and-counting]]; [[grp.homs.first-isomorphism]]; [[grp.actions.orbit-stabiliser]], where the fibres of $g \mapsto g \cdot x$ are cosets of the stabiliser.

</details>

## Techniques in this lesson

**[[tech.bezout-on-exponents]]: when coprime integers appear, write $1$ as an integer combination of them.** This is the reflex the lesson trains most. Here the combination splits something into components of coprime orders: in Proof C of [[grp.products.crt]] it splits a residue modulo $mn$ into a part that only $m$ sees and a part that only $n$ sees; in the proof of [[grp.products.cyclic-coprime-splitting]] it splits a generator $a$ of a cyclic group of order $d_1 \cdots d_n$ as $a = \prod a_i^{k_i}$ with $a_i$ of order $d_i$, which is where the inverse of the decomposition comes from; in the proof of [[grp.products.aut-of-coprime-product]] the power $(g, h)^{vb}$ pulls the first entry out of a pair. The same move with Euler's theorem in place of Bezout gives Proof B of [[grp.products.crt-congruences]]. Where else: [[grp.foundations.coprime-factorisation]]; [[grp.foundations.order-of-power]]; [[grp.abelian.primary-decomposition]].

**[[tech.compute-order-as-lcm]]: the order of a tuple is the lcm of the orders of its entries.** Used in Proof A of [[grp.products.crt]], Proof A of [[grp.products.product-of-cyclics-cyclic-iff]], and Exercises 2, 7 and 8. Where else: [[grp.permutations.order-from-cycle-type]]; [[grp.foundations.commuting-coprime-orders]]; [[grp.abelian.exponent]].

**[[tech.identify-a-quotient-by-a-surjection]]: compute a kernel and apply the first isomorphism theorem.** Used in Proof B of [[grp.products.crt]], where $\mathbb{Z}/\operatorname{lcm}(m, n)$ is identified with the image of $\mathbb{Z}$. Where else: [[grp.homs.first-isomorphism]]; [[grp.homs.third-isomorphism]].

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion or injectivity, let the count do the rest.** Used in Proofs A and B of [[grp.products.crt]], the proof of [[grp.products.cyclic-coprime-splitting]] (an injective map between groups of order $d$), part 1 of the proof of [[grp.products.crt-general-gcd]] (the image inside $D$, both of size $l$), and Exercise 4(a). Where else: [[grp.products.internal-direct-product]]; [[grp.sylow.order-pq]].

**[[tech.count-elements-by-order]]: count solutions of $x^d = e$.** Used in Proof D of [[grp.products.crt]] ($p^2 - 1$ elements of order $p$ against $p - 1$) and in Exercise 15(b) (four square roots of $1$ against at most two). Where else: [[grp.foundations.cyclic-by-counting]]; [[grp.zoo.units-mod-n]].

**[[tech.map-into-a-product-by-components]]: reduce modulo each modulus.** Every version of the theorem starts from the map $x \mapsto (x \bmod m_1, \dots, x \bmod m_r)$, whose kernel is the intersection of the $m_i\mathbb{Z}$; it is tagged in Exercise 4(a), where the solution has to build and analyse the map. Where else: [[grp.cosets.poincare]]; [[grp.products.internal-direct-product]].

**[[tech.argue-one-prime-at-a-time]]: split along prime powers, treat each prime, reassemble.** Used in part 2 of the proof of [[grp.products.crt-general-gcd]] (the primes where $m$ has the larger power go one way, the rest the other), and in Exercises 1(b) and (c), 12(a), 13 and 15(a). Where else: [[grp.abelian.primary-decomposition]]; [[grp.abelian.finite-structure]]; [[grp.nilpotent.finite-characterisation]].

**[[tech.squeeze-by-coprime-divisibility]]: an order dividing two coprime numbers is $1$.** Used in part 1 of the proof of [[grp.products.aut-of-coprime-product]]: $|h|$ divides $|H|$, and $h^{|G|} = e$ makes it divide $|G|$ too. Where else: [[grp.products.coprime-normal-subgroups]]; [[grp.foundations.commuting-coprime-orders]]; [[grp.sylow.order-pq]].

**[[tech.distinguish-by-an-invariant]]: count elements of a given order.** Used in Exercise 3. Where else: [[grp.products.eg-abelian-groups-of-order-8]]; [[grp.abelian.finite-structure]].

**[[tech.count-two-ways]]: one set, two counts.** Used in Exercises 8(b) and 12(b), where the generators of a cyclic group are counted directly and through a product. Where else: [[grp.actions.orbit-counting]]; [[grp.cosets.product-formula]].

**[[tech.pin-down-a-map-by-generator-images]]: a map out of a cyclic group is its value on a generator.** Used in Exercise 14. Where else: [[grp.homs.aut-of-cyclic]]; [[grp.products.aut-of-elementary-abelian]].

**[[tech.fibres-are-cosets]]: the fibres of a homomorphism are the cosets of its kernel.** Used in Exercise 20. Where else: [[grp.homs.first-isomorphism]]; [[grp.actions.orbit-stabiliser]].

Exercises 5, 6, 9, 10, 11, 16, 17, 18 and 19 use none of these techniques; each says so in its solution, with what it uses in their place. The idempotent move of Proof C of [[grp.products.crt]], Exercise 1(a) and the examples (find the residue that is $1$ modulo one modulus and $0$ modulo the others, then combine) is not yet a technique of the registry.

## Connections

- **What the lesson uses.** The order of an element of a product ([[grp.products.order-in-product]]) for Proof A of Theorem 1 and for Theorem 4; the first isomorphism theorem for Proof B; Euler's theorem ([[grp.cosets.fermat-euler]]) for Proof B of Theorem 2; Bezout's identity and $m\mathbb{Z} \cap n\mathbb{Z} = \operatorname{lcm}(m, n)\mathbb{Z}$ ([[grp.foundations.lattice-of-z]]) almost everywhere; the facts about cyclic groups from the foundations cluster; and $\operatorname{Aut}(C_n) \cong U(n)$ ([[grp.homs.aut-of-cyclic]]) for the last part of Theorem 8.
- **What it generalises and specialises.** Theorem 2 generalises Theorem 1 to $r$ moduli, and Theorem 4 generalises it to any finite cyclic factors (and to arbitrary finite factors, which must then be cyclic). Theorem 5 generalises the splitting of an element of order $d_1 d_2$ into commuting parts ([[grp.foundations.coprime-factorisation]]) to $n$ pairwise coprime factors. Theorem 6 is the primary decomposition of the abelian group $\mathbb{Z}/n$ ([[grp.abelian.primary-decomposition]]). Part 2 of Theorem 9 is the coprime case of Goursat's description of subgroups of a product ([[grp.products.goursat]]), and part 3 is the coprime case of [[grp.products.aut-of-product-factorwise]].
- **What it is the same idea as.** In $\mathbb{Z}/m \times \mathbb{Z}/n$, $(1, 1) = (1, 0) + (0, 1)$ is a sum of commuting elements of orders $m$ and $n$; when these are coprime the sum has order $mn$, which is [[grp.foundations.commuting-coprime-orders]].
- **What uses it.** The multiplicativity of Euler's function ([[grp.foundations.totient-multiplicative]]) follows by counting the two sides of Theorem 8, or by counting generators (Exercise 8). The structure of the unit groups ([[grp.zoo.units-mod-n]]) is assembled prime by prime from Theorem 8. In the structure theorem for finite abelian groups ([[grp.abelian.finite-structure]]), Theorems 6 and 7 are the conversions between its two normal forms, products of cyclic groups of prime-power order and products $C_{d_1} \times \cdots \times C_{d_k}$ with each $d_i$ dividing the next. The groups of order $pq$ with both Sylow subgroups normal are cyclic by Theorem 1 ([[grp.sylow.order-pq]]).
- **What it is easily confused with.** "Coprime" for three or more numbers means pairwise coprime, not coprime as a set ([[grp.products.false-pairwise-versus-jointly-coprime]]). Divisibility by each of several numbers gives divisibility by their lcm, not their product (Exercise 10). And the coprime case of Theorem 9 is special: in general $\operatorname{Aut}(G \times H)$ is larger than $\operatorname{Aut}(G) \times \operatorname{Aut}(H)$ ([[grp.products.false-aut-of-product]]).
- **Outside group theory.** Proof C works in any commutative ring with ideals $I + J = R$, giving $R/(I \cap J) \cong R/I \times R/J$; that ring version belongs to a later cluster on rings, which this library does not yet have, so no id is given.

## Check record

**Attack, round 1 (5 December 2026).** An attacker read the whole lesson, re-derived every proof and solution, and recomputed the concrete claims with two scripts of its own; it found every concrete claim correct. Every unit is therefore marked `attacked`. It raised sixteen objections, about proofs, wording and metadata; all were judged right and fixed, and none is open.

1. [[grp.products.crt-prime-powers.proof-split-inside]], `error`. The proof left the identification of each subgroup $\langle n/p_i^{a_i} \rangle$ with $\mathbb{Z}/p_i^{a_i}$ free and then claimed, citing Proof A, that the resulting isomorphism is inverse to the reduction map; with the natural identification it is not (for $n = 6$ it gives $(s, t) \mapsto 3s + 2t$, which reduces to $(s, 2t)$), and Proof A says nothing about it. So the proof did not establish the theorem's main assertion. Fixed: each subgroup is now identified with $\mathbb{Z}/d_i$ by reduction modulo $d_i$, shown to be an isomorphism, and the reduction map is shown to equal $(\beta_1 \times \cdots \times \beta_r) \circ \mu^{-1}$; the comparison paragraph after it was rewritten and keeps the $n = 6$ example as a warning. The script now checks this identity for $n < 250$ (instances only).
2. [[grp.products.crt-prime-powers.proof-from-r-moduli]], `gap`. "Its multiples correspond to $0 \times \cdots \times \mathbb{Z}/p_i^{a_i} \times \cdots \times 0$" needs that a residue coprime to $q$ generates $\mathbb{Z}/q$. Fixed: the step now says so, citing [[grp.foundations.generators-of-cyclic]], which was added to *Uses* and to that `assumes` reason.
3. [[grp.products.aut-of-coprime-product.proof-torsion-parts-are-characteristic]] (closing paragraph), `unclear`. It said part 1 applied to $\mathbb{Z}/m \times \mathbb{Z}/n$ shows $\mathbb{Z}/m \times 0$ is the set of elements killed by $m$, without the needed hypothesis $\gcd(m, n) = 1$. Fixed: the hypothesis is stated, with $\mathbb{Z}/2 \times \mathbb{Z}/2$ as the case where it fails.
4. Front matter, connection from [[grp.products.crt-congruences]] to [[grp.products.crt]], `error` (minor). The reason said that for $r = 2$ Theorem 2 is the equivalence of (1) and (2) of Theorem 1(b), but Theorem 2 assumes coprimality and gives only (1) ⇒ (2). Fixed: the reason now says so.
5. [[grp.products.crt-congruences.proof-euler-idempotents]] (comparison paragraph), `unclear`. "Euler needs no computation" ignores that $\varphi(m_i)$ in general needs $m_i$ factorised. Fixed: the paragraph now says Euler needs no inverse, only $\varphi(m_i)$, which in general means factorising $m_i$.
6. [[grp.products.crt.proof-count-elements-of-order-p]] (comparison paragraph), `nit`. Proof C was said to work "for any ring" with $I + J = R$, without naming the ring that replaces $\mathbb{Z}/mn$; in a non-commutative ring it does not work verbatim. Fixed: "any commutative ring $R$ with $I + J = R$, with $R/(I \cap J)$ in place of $\mathbb{Z}/mn$".
7. [[grp.products.lcm-equals-product.proof-remove-a-shared-prime]], `gap`. The step "the common multiples of $n_1, \dots, n_{m-1}$ are the multiples of $L$" was unproved for more than two integers, *Uses* was incomplete, and "$m = 1$ is clear" is banned wording. Fixed: a paragraph proves by induction on the number of integers that the common multiples are the multiples of the lcm, from [[grp.foundations.lattice-of-z]]; *Uses* now lists that id and $\gcd \cdot \operatorname{lcm} = $ product; the base case is $\operatorname{lcm}(n_1) = n_1$. The same fact, used without warrant in [[x.grp.products.crt.04]](c), now cites this proof.
8. [[x.grp.products.crt.09]] (closing paragraph), `unclear`. "The route avoids orders of elements throughout" overclaims, since Euler's theorem and the uniqueness of subgroups of a cyclic group are proved with orders. Fixed: "avoids orders of elements of the product throughout", which is what the exercise asks.
9. [[grp.products.eg-z4-times-z6]], `nit`. The step from $\langle u \rangle \cap \langle v \rangle = \lbrace 0 \rbrace$ to "$\langle u \rangle + \langle v \rangle$ has $24$ elements" was unwarranted, and the orders of $u$ and $v$ were computed as lcms without citation. Fixed: the map $(s, t) \mapsto su + tv$ is shown to be a well-defined homomorphism with trivial kernel, and [[grp.products.order-in-product]] is cited.
10. [[grp.products.false-aut-of-product]], `nit`. The witness showed at least six automorphisms of $C_2 \times C_2$ but not at most six; the same step was used in [[x.grp.products.crt.17]]. Fixed: both now give the upper bound (an automorphism is determined by the images of $(1, 0)$ and $(0, 1)$, which are distinct and non-zero), and Exercise 17 also shows that distinct automorphisms induce distinct permutations.
11. [[grp.products.crt.proof-order-of-one-one]] (Remark), `nit`. The Remark took a fact from an exercise of another lesson that is not among the `assumes`. Fixed: the one-line argument is given instead ($(1, \dots, 1)$ has order the lcm, and the lcm kills every element).
12. Front matter, `assumes`, `gap`. The solution of [[x.grp.products.crt.16]] uses the six subgroups of $S_3$, but [[grp.zoo.s3]] was not assumed. Fixed: the entry was added with its reason.
13. Front matter, `assumes` reasons, `nit`. The reasons for `grp.products.order-in-product`, `grp.foundations.cyclic-classification` and `grp.foundations.elements-of-order-d-in-cyclic` omitted places that use them, and that for `grp.foundations.isomorphism-preserves-order` wrongly listed Exercise 17. Fixed: the four reasons were extended or corrected. (Proof B of Theorem 6 no longer uses `cyclic-classification` after fix 1, so it is not listed there.)
14. [[x.grp.products.crt.15]] (odd prime power step), `nit`. "So $p^k$ divides one of them" skipped the reason. Fixed: if $p$ does not divide $x + 1$, then $x + 1$ is coprime to $p^k$ and $p^k$ divides $x - 1$ by the Bezout argument in the proof of (E2), and symmetrically.
15. *Uses* of [[grp.products.product-of-cyclics-cyclic-iff.proof-orders-of-elements]] and [[grp.products.aut-of-coprime-product.proof-torsion-parts-are-characteristic]], `nit`. The first omitted [[grp.foundations.cyclic-classification]], which it cites; the second used [[grp.foundations.order-of-element]] without citing it. Fixed: both *Uses* lines are complete, the second proof cites the id in Part 1, and the `assumes` reason for `order-of-element` mentions it.
16. [[x.grp.products.crt.13]], `nit` (marking). The exercise is rule-marked, but "a direct product of cyclic groups" has many correct answers. Fixed: the statement now asks for non-trivial cyclic factors of prime-power order, the answer gives those forms with an explicit marking rule (the list of factor orders, in any order), and the script asserts the new forms.

**Attack, round 2 (5 December 2026).** A fresh attacker examined the sixteen units changed in round 1, the units with an `error` or `gap` objection in round 1 (adding [[x.grp.products.crt.16]]), the front matter and this record, and recomputed their concrete claims with a script of its own; it found every concrete claim correct and every round-1 fix made and right. It raised six objections (one `unclear`, five `nit`, no `error` or `gap`); all were judged right and fixed, and none is open. The units it did not examine keep their round-1 status.

1. Front matter, `assumes` reasons, `nit`. Four reasons still omitted places that use the id: [[grp.products.product-commutative-associative]] in Exercise 13; [[grp.products.order-in-product]] in [[grp.products.eg-four-factors]], [[grp.products.false-pairwise-versus-jointly-coprime]], [[grp.products.false-crt-without-coprime]] and Exercise 10; [[grp.foundations.subgroups-of-cyclic]] for "a subgroup of a cyclic group is cyclic" and the existence of a subgroup of order $p$ in Exercise 9; [[grp.foundations.order-divides-group-order]] in [[grp.products.false-units-cyclic]] and Exercise 13. Fixed: the four reasons now list these places, and that for [[grp.foundations.order-of-element]] adds Exercise 13 (see 2).
2. [[x.grp.products.crt.13]], `nit`. The argument that $2$ generates $U(25)$ used that the order of $2$ divides $20$, and that an order dividing neither $4$ nor $10$ is not reached by $2^4$ or $2^{10}$, without citing the ids. Fixed: [[grp.foundations.order-divides-group-order]] and [[grp.foundations.order-of-element]] are cited at those steps.
3. [[grp.products.product-of-cyclics-cyclic-iff.proof-orders-of-elements]], `nit`. "The order of every element divides $\operatorname{lcm}(n_1, \dots, n_m)$" and "the lcm divides the product" need that common multiples are multiples of the lcm, which is proved only inside the proof of Lemma 3; the argument itself needs only inequalities. Fixed: the proof now says the order is at most $\operatorname{lcm}(n_1, \dots, n_m)$, a common multiple of the $|g_i|$, and that the lcm is at most the product, a common multiple of the $n_i$.
4. [[x.grp.products.crt.09]] (closing paragraph), `unclear`. It said Proofs B and C of [[grp.products.crt]] compute no order of an element of the product, but Proof B finds the size of $\langle (1, 1) \rangle$, which is the order of $(1, 1)$ in another form, as the paragraph comparing the four proofs of Theorem 1 says. Fixed: the paragraph now rests the claim on Proof B of Theorem 2 alone, and says in brackets that of the proofs of Theorem 1 only Proof C avoids such orders.
5. [[x.grp.products.crt.15]] (a), `nit`. The reduction to prime powers does not cover $n = 1$, where there are no prime powers and Theorem 2 does not apply. Fixed: the case $n = 1$ (one residue, a root, matching $c \cdot 2^0 = 1$) is treated first; the script now checks the count from $n = 1$.
6. [[x.grp.products.crt.15]] (b), `nit`. In the third case ($4$ and an odd prime divide $n$) $c$ may be $4$, as for $n = 24$, so "$c = 2$" was wrong as stated, though the conclusion stands. Fixed: "$c \ge 2$ and $r \ge 1$".

**Script.** `checks/crt.py` (plain Python, using `sympy` for Euler's function, for factorising integers and for the permutations of $S_3$; it runs in about a second) asserts every concrete claim of the following units, which are marked `script`: the pair (both tables, the pairs hit and missed, and the parity condition); the examples of the idempotents $70, 21, 15$ and of their Euler forms, of the four-factor products ($8190$, $8820$ and $630$), of $\mathbb{Z}/4 \times \mathbb{Z}/6$ (the orders of $u$ and $v$, the trivial intersection, and equal counts of elements of each order with $\mathbb{Z}/2 \times \mathbb{Z}/12$), of $U(15)$ and $U(21)$ (the reduction maps, the generators named, and the element orders), of the subgroups of $C_2 \times C_3$ and $C_2 \times C_2$, and of the two systems with moduli $4$ and $6$; the witnesses of the six false statements, including that no smaller witness exists for [[grp.products.false-crt-without-coprime]] and [[grp.products.false-units-cyclic]], the generators named for $U(1), \dots, U(7)$ and the six non-cyclic $U(n)$ listed, and that $\operatorname{Aut}(C_2 \times C_2)$ has six elements; and the answers to Exercises 1, 2, 3, 10, 12, 13 (in both the prime-power forms of the answer and the forms found on the way), 16, 17 and 18. For Exercise 17 it checks the orders of the four automorphism groups, the element orders of $U(15)$ and $U(30)$, and that the six automorphisms of $C_2 \times C_2$ do not commute and permute the three non-zero elements in six different ways.

It also asserts instances only, which do not earn the mark `script`: Theorem 1 for all $m, n \le 15$ (that $\theta$ is injective, that the product is cyclic, and that both happen exactly when the gcd is $1$; the Bezout inverse of Proof C; the count $p^2 - 1$ of Proof D); part 1 of Theorem 7, and equal element-order counts for $\mathbb{Z}/m \times \mathbb{Z}/n$ and $\mathbb{Z}/g \times \mathbb{Z}/l$, for $m, n \le 12$; Proof B of Theorem 6, that reduction modulo the prime powers equals $(\beta_1 \times \cdots \times \beta_r) \circ \mu^{-1}$, for $2 \le n < 250$; Exercise 4(a) for four sets of moduli and the witnesses of 4(b); Exercise 5 for seven tuples; Exercise 7 for six products; Exercise 8(b) for $n, m \le 12$; Exercise 11 for $m, n \le 12$; Exercise 14 for $m, n \le 15$; Exercise 15 for $1 \le n < 400$; Exercise 19 for seven products of cyclic groups; and the data and conjecture of Exercise 20 for $m, n \le 12$. No proof is checked by the script, and Theorems 2 to 5, 8 and 9 are not checked at all; Theorems 1, 6 and 7 are checked only through the instances just listed.
