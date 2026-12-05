---
id: lesson.grp.homs.aut-of-cyclic
title: Automorphisms of cyclic groups and the structure of the units modulo n
cluster: grp.homs
state: draft
assumes:
  - id: grp.homs.homs-between-cyclic
    reason: "Proof A of the main theorem starts from the list of the n endomorphisms of C_n as the power maps p_k, 0 <= k < n, which are distinct and compose by p_k p_l = p_{kl}."
  - id: grp.homs.homs-from-cyclic
    reason: "Proof B of the main theorem builds a homomorphism out of C_n from the image of a generator, which exists when that image has order dividing n; part 4 of the main theorem uses the infinite case."
  - id: grp.homs.injective-iff-trivial-kernel
    reason: "Proof A of the main theorem shows that p_k is not injective when gcd(k, n) > 1 by a non-trivial kernel element, and Proof A of the decomposition proves injectivity from a trivial kernel."
  - id: grp.homs.isomorphism-invariants
    reason: "Proof A of the criterion for cyclic unit groups carries elements of order 2 back along an isomorphism, which keeps orders."
  - id: grp.homs.determined-on-generators
    reason: "The opening pair, Proof B of the main theorem and the false statement on abelian groups use that a homomorphism is fixed by the image of a generator."
  - id: grp.homs.hom-preserves-structure
    reason: "Proof B of the main theorem uses f(a^k) = f(a)^k, to see that f(<a>) = <f(a)> and that automorphisms compose by multiplying exponents; Proof B of the criterion for cyclic unit groups uses it to see that a homomorphic image of a cyclic group is cyclic."
  - id: grp.homs.inversion-automorphism
    reason: "Part 4 of the main theorem and Exercise 3 use that x -> x^{-1} is an automorphism of an abelian group."
  - id: grp.homs.automorphism-group
    reason: "Aut(G) is the group of automorphisms under composition; every statement about Aut(C_n) refers to it."
  - id: grp.homs.order-of-image-element
    reason: "Both proofs on the units modulo an odd prime power use that the order of the image of g under reduction modulo p divides the order of g, so p - 1 divides the order of a lift of a primitive root."
  - id: grp.homs.aut-of-v4
    reason: "The witness of the false statement on abelian groups and the Connections section use that V_4 has six automorphisms and that Aut(V_4) is not abelian."
  - id: grp.homs.fibres-of-homomorphism
    reason: "The solution of Exercise 15 counts square roots by the fibres of the squaring homomorphism, each a coset of its kernel."
  - id: grp.foundations.units-mod-n-form-a-group
    reason: "The units modulo n form a group of order phi(n), and a class [a] is a unit exactly when gcd(a, n) = 1; every statement of the lesson is about these groups."
  - id: grp.foundations.order-of-element
    reason: "Every order computation uses that g^k = e exactly when the order of g divides k."
  - id: grp.foundations.order-of-power
    reason: "Proof A on odd prime powers, Proof B there, and Exercises 12, 15 and 17 use |g^k| = n / gcd(n, k)."
  - id: grp.foundations.subgroups-of-cyclic
    reason: "A cyclic group has exactly one subgroup of each order dividing its order, so at most one element of order 2: used to show unit groups are not cyclic, and in Exercises 12, 16 and 17."
  - id: grp.foundations.commuting-coprime-orders
    reason: "Proof A on odd prime powers multiplies commuting elements of coprime orders p - 1 and p^{e-1} to get an element of order their product."
  - id: grp.foundations.generators-of-cyclic
    reason: "Proof B of the main theorem uses that a^k generates C_n exactly when gcd(k, n) = 1, so that C_n has phi(n) generators."
  - id: grp.cosets.euler-phi
    reason: "The formula phi(p^e) = p^{e-1}(p - 1), and the definition of phi, are used for the orders of the unit groups of prime powers."
  - id: grp.cosets.fermat-euler
    reason: "Proof B on odd prime powers and the solution of Exercise 19 use Fermat's little theorem, g^{p-1} = 1 mod p for p not dividing g."
  - id: grp.cosets.lagrange
    reason: "Proof A on odd prime powers and Exercises 3, 12, 17 and 19 use that the order of an element or subgroup divides the order of a finite group."
  - id: grp.cosets.order-of-element-divides
    reason: "Proof A of the main theorem uses x^n = e for every x in C_n, so that p_k depends only on k modulo n."
  - id: grp.cosets.coset
    reason: "The solution of Exercise 16 splits a subgroup into the cosets of a subgroup of order 4."
  - id: grp.abelian.finite-subgroup-of-field-cyclic
    reason: "Both proofs on odd prime powers start from a primitive root modulo p, which exists because (Z/p)^x is cyclic; this lesson takes that as known."
  - id: grp.products.direct-product
    reason: "The decomposition theorem is an isomorphism onto a direct product of unit groups."
  - id: grp.products.internal-direct-product
    reason: "Proof A on powers of 2 recognises the units modulo 2^e as the internal direct product of <-1> and <5>; Exercise 17 splits C_{mn} as an internal direct product."
  - id: grp.products.crt
    reason: "Proof B of the criterion for cyclic unit groups uses that C_a x C_b is cyclic only when gcd(a, b) = 1; Exercises 7 and 14 use C_2 x C_3 = C_6."
  - id: grp.products.order-in-product
    reason: "The solution of Exercise 7 uses that the order of an element of a direct product is the lcm of the orders of its coordinates."
  - id: grp.foundations.totient-multiplicative
    reason: "The solutions of Exercises 8 and 14 use phi(n) as the product of p^{a-1}(p - 1) over the prime powers p^a exactly dividing n."
  - id: grp.abelian.product-of-all-elements
    reason: "The solution of Exercise 16 uses that the product of all elements of a finite abelian group is the product of its elements of order 2."
  - id: grp.abelian.finite-structure
    reason: "The solution of Exercise 14 uses that the abelian groups of order 4 are C_4 and V_4; the solution of Exercise 7 uses that the prime-power orders of the cyclic factors are determined by the group."
techniques: [tech.pin-down-a-map-by-generator-images, tech.bezout-on-exponents, tech.map-into-a-product-by-components, tech.compare-sizes-to-force-equality, tech.expand-one-plus-nilpotent-binomially, tech.strengthen-the-statement-to-induct, tech.compute-order-as-lcm, tech.count-elements-by-order, tech.distinguish-by-an-invariant, tech.recognise-a-product-from-inside, tech.tabulate-and-guess, tech.drop-a-hypothesis]
connections:
  - from: grp.homs.aut-of-cyclic
    rel: equivalent-to
    to: grp.zoo.cn-automorphisms
    reason: "Both identify the automorphisms of the cyclic group of order n with the units modulo n; the zoo states it for Z/n with multiplication maps, this lesson for an abstract C_n = <a> with power maps, and the two are carried into each other by the isomorphism Z/n -> C_n, k -> a^k."
  - from: grp.homs.units-mod-n-decomposition
    rel: generalises
    to: grp.products.crt-units
    reason: "The planned statement in grp.products is the case r = 2 of the decomposition theorem: for coprime m and n the units modulo mn are the product of the units modulo m and modulo n."
  - from: grp.homs.cyclic-unit-groups
    rel: equivalent-to
    to: grp.zoo.units-mod-n-cyclic-criterion
    reason: "The zoo plans the same criterion (n = 1, 2, 4, p^k or 2p^k) as a data-sheet entry; one of the two should cite the other."
  - from: grp.homs.units-mod-odd-prime-power
    rel: uses
    to: grp.abelian.finite-subgroup-of-field-cyclic
    reason: "Both proofs start from a generator of (Z/p)^x, whose existence is the case F = Z/p of that theorem."
  - from: grp.sylow.order-pq
    rel: uses
    to: grp.homs.aut-of-cyclic
    reason: "A non-abelian group of order pq with p < q needs an automorphism of C_q of order p; Aut(C_q) is cyclic of order q - 1, so such an automorphism exists exactly when p divides q - 1."
  - from: grp.free.metacyclic-by-generators
    rel: uses
    to: grp.homs.aut-of-cyclic
    reason: "The relation b a b^{-1} = a^t asks that x -> x^t be an automorphism of C_m whose n-th power is the identity, that is gcd(t, m) = 1 and t^n = 1 mod m."
  - from: grp.homs.units-mod-power-of-two
    rel: contrasts-with
    to: grp.homs.units-mod-odd-prime-power
    reason: "For odd p the units modulo p^e are cyclic for every e; for p = 2 they stop being cyclic at e = 3, because the binomial estimate behind the order of 1 + p loses a factor of 2 (the false statement on 1 + 2)."
checks:
  scripts: [checks/aut_of_cyclic.py]
  attack: {date: 2026-12-05, objections: 28, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 12 units changed in round 1, the units with an error or gap, the opening, the front matter, Techniques and Connections"}
---

# Automorphisms of cyclic groups and the structure of the units modulo $n$

Throughout, $n \ge 1$ and $C_n = \langle a \rangle$ is a cyclic group of order $n$, written multiplicatively. For an integer $k$, the *$k$-th power map* is $p_k \colon C_n \to C_n$, $p_k(x) = x^k$; it is an endomorphism because $C_n$ is abelian ([[grp.homs.homs-between-cyclic]]). $(\mathbb{Z}/n)^\times$ is the group of classes of integers coprime to $n$ under multiplication; it has $\varphi(n)$ elements ([[grp.foundations.units-mod-n-form-a-group]]). For $n = 1$ it has the single element $[0] = [1]$. For an integer $u$ coprime to $n$ we use $u$ also for its class, and "the order of $u$ modulo $n$" means the order of that class in $(\mathbb{Z}/n)^\times$. Two letters do double duty, as elsewhere in this cluster: $p_k$, with a subscript, is always a power map, while a bare $p$ is always a prime; and $e$ is the identity of $C_n$ and of abstract groups, while in $p^e$ and $2^e$ it is an exponent. Likewise $a$ is the generator of $C_n$ only in the units that speak of $C_n$; elsewhere (as in $2^a$, $p^a$ or $u = 1 + 2a$) it is an ordinary integer, introduced where it is used. The identity of a group of units is written $1$.

## Two cases first

<!-- unit: kind=pair id=grp.homs.pair-c5-and-c8 check=attacked,script -->
**Two cyclic groups, two shapes of automorphism group.** Write a cyclic group of order $n$ additively as $\mathbb{Z}/n = \lbrace 0, 1, \dots, n-1 \rbrace$ under addition modulo $n$. In this notation the power map $x \mapsto x^k$ becomes $\mu_k \colon x \mapsto kx$, reduced modulo $n$. Each $\mu_k$ is a homomorphism, because $k(x + y) = kx + ky$. An automorphism $f$ is fixed by $f(1)$, because $f(x) = f(1 + \dots + 1) = x f(1)$; so $f = \mu_k$ with $k = f(1)$ ([[grp.homs.determined-on-generators]]).

*Case 1: $\mathbb{Z}/5$.* Since $f(0) = 0$ and $f$ is injective, $f(1) \ne 0$, so $f$ is one of $\mu_1, \mu_2, \mu_3, \mu_4$. All four are bijective: on $0, 1, 2, 3, 4$,

$$\mu_2 \colon 0, 2, 4, 1, 3, \qquad \mu_3 \colon 0, 3, 1, 4, 2, \qquad \mu_4 \colon 0, 4, 3, 2, 1 .$$

So $\operatorname{Aut}(\mathbb{Z}/5) = \lbrace \mu_1, \mu_2, \mu_3, \mu_4 \rbrace$. Composing two of them gives $\mu_k \circ \mu_l = \mu_{kl}$, with $kl$ reduced modulo $5$. The powers of $\mu_2$ are $\mu_2$, $\mu_4$, $\mu_8 = \mu_3$ and $\mu_{16} = \mu_1$: every automorphism is a power of doubling, and $\operatorname{Aut}(\mathbb{Z}/5)$ is cyclic of order $4$.

*Case 2: $\mathbb{Z}/8$.* Here $\mu_k$ is bijective exactly when $k$ is odd. If $k$ is even, every value $kx$ reduced modulo $8$ is even, so $1$ is missed. If $k$ is odd and $kx \equiv ky \pmod 8$, then $8$ divides $k(x - y)$, and as $k$ is odd, $8$ divides $x - y$; so $\mu_k$ is injective, hence bijective on a finite set. So $\operatorname{Aut}(\mathbb{Z}/8) = \lbrace \mu_1, \mu_3, \mu_5, \mu_7 \rbrace$. Now

$$\mu_3 \circ \mu_3 = \mu_9 = \mu_1, \qquad \mu_5 \circ \mu_5 = \mu_{25} = \mu_1, \qquad \mu_7 \circ \mu_7 = \mu_{49} = \mu_1, \qquad \mu_3 \circ \mu_5 = \mu_{15} = \mu_7 .$$

Every element is its own inverse, so no element has order $4$, and this group of order $4$ is not cyclic: it is a copy of $V_4$.

**Prompt.** In both cases, what happens to the numbers $k$ when two automorphisms are composed, and which numbers $k$ occur? Both $\mathbb{Z}/5$ and $\mathbb{Z}/8$ are cyclic: why is one automorphism group cyclic and the other not? Count the solutions of $k^2 \equiv 1$ in each case.

<details>
<summary>What the two cases share</summary>

In both, composing automorphisms multiplies the numbers $k$ modulo $n$, and the $k$ that occur are those coprime to $n$. So the automorphism group is the group of units modulo $n$ under multiplication; that is [[grp.homs.aut-of-cyclic]]. Whether it is cyclic is a question about multiplication modulo $n$, and the additive group being cyclic says nothing about it.

Modulo $5$ the equation $k^2 \equiv 1$ has only the solutions $1$ and $4$: $5$ divides $(k - 1)(k + 1)$, and since $5$ is prime it divides one of the factors. Modulo $8$ all four units solve it, because $8 = 2 \cdot 4$ can split between $k - 1$ and $k + 1$, both even. A cyclic group has at most one element of order $2$, so three elements of order $2$ rule out a cyclic group. The rest of the lesson finds, for every $n$, the shape of the units modulo $n$.

</details>

## Statements

<!-- unit: kind=definition id=grp.homs.primitive-root check=attacked,script -->
**Definition (primitive root).** An integer $g$ is a *primitive root modulo $n$* if $\gcd(g, n) = 1$ and the class of $g$ generates $(\mathbb{Z}/n)^\times$, that is, the order of $g$ modulo $n$ is $\varphi(n)$. So primitive roots modulo $n$ exist exactly when $(\mathbb{Z}/n)^\times$ is cyclic. For instance $2$ is a primitive root modulo $5$ (its powers are $2, 4, 3, 1$), $3$ is one modulo $7$ (its powers are $3, 2, 6, 4, 5, 1$), and there is none modulo $8$, by the opening pair. For every prime $p$, primitive roots modulo $p$ exist, because $(\mathbb{Z}/p)^\times$ is cyclic of order $p - 1$ ([[grp.abelian.finite-subgroup-of-field-cyclic]]; also planned in the cluster on foundations as [[grp.foundations.primitive-root-mod-p]]). This lesson takes that fact as known.

<!-- unit: kind=theorem id=grp.homs.aut-of-cyclic check=attacked -->
**Theorem (automorphisms of a cyclic group).** Let $C_n = \langle a \rangle$ have order $n \ge 1$, and let $p_k \colon x \mapsto x^k$.

1. $p_k$ is an automorphism of $C_n$ if and only if $\gcd(k, n) = 1$.
2. Every automorphism $f$ of $C_n$ is $p_k$ for some integer $k$, namely any $k$ with $f(a) = a^k$; and $p_k = p_l$ if and only if $k \equiv l \pmod n$.
3. The rule $[k] \mapsto p_k$ is a well-defined isomorphism $\Phi \colon (\mathbb{Z}/n)^\times \to \operatorname{Aut}(C_n)$. In particular $\operatorname{Aut}(C_n)$ is abelian and has $\varphi(n)$ elements.
4. If $C = \langle a \rangle$ is infinite cyclic, then $\operatorname{Aut}(C) = \lbrace p_1, p_{-1} \rbrace$, a group of order $2$; it is the group $\lbrace 1, -1 \rbrace$ of units of the ring $\mathbb{Z}$, acting by $x \mapsto x^{\pm 1}$.

That $C_n$ is cyclic is used in part 2: an automorphism of a group with no single generator need not be a power map (a false neighbour below).

<!-- unit: kind=theorem id=grp.homs.units-mod-n-decomposition check=attacked -->
**Theorem (the units modulo $n$ split along coprime factors).** Let $m_1, \dots, m_r$ be pairwise coprime positive integers and $n = m_1 m_2 \cdots m_r$. The rule

$$\rho([u]_n) = ([u]_{m_1}, \dots, [u]_{m_r})$$

defines an isomorphism $\rho \colon (\mathbb{Z}/n)^\times \to (\mathbb{Z}/m_1)^\times \times \dots \times (\mathbb{Z}/m_r)^\times$; here $[u]_m$ is the class of $u$ modulo $m$. Consequently $\varphi(n) = \varphi(m_1) \cdots \varphi(m_r)$. In particular, if $n = q_1 \cdots q_r$ with $q_1, \dots, q_r$ powers of distinct primes, then $(\mathbb{Z}/n)^\times \cong (\mathbb{Z}/q_1)^\times \times \dots \times (\mathbb{Z}/q_r)^\times$.

The hypothesis that the $m_i$ are pairwise coprime is used for injectivity, and in both proofs below also for surjectivity; without it the statement fails (a false neighbour below).

<!-- unit: kind=theorem id=grp.homs.powers-near-one check=attacked -->
**Lemma (powers of an integer close to $1$).** Let $p$ be a prime, $j \ge 1$, and $x = 1 + p^j u$ with $u$ an integer not divisible by $p$. If $p = 2$, assume $j \ge 2$. Then for every $k \ge 0$

$$x^{p^k} = 1 + p^{j+k} u_k \quad \text{for an integer } u_k \text{ not divisible by } p .$$

The hypothesis $j \ge 2$ for $p = 2$ is needed: $3 = 1 + 2$ and $3^2 = 9 = 1 + 2^3$, with exponent $3$, not $2$.

<!-- unit: kind=theorem id=grp.homs.order-of-one-plus-p check=attacked -->
**Theorem (the order of a unit close to $1$).** Let $p$, $j$ and $x = 1 + p^j u$ be as in the lemma ($p \nmid u$, and $j \ge 2$ if $p = 2$). For every $e \ge j$ the order of $x$ modulo $p^e$ is $p^{e - j}$. In particular:

1. for an odd prime $p$ and $e \ge 1$, the class of $1 + p$ has order $p^{e-1}$ in $(\mathbb{Z}/p^e)^\times$;
2. for $e \ge 2$, the class of $5 = 1 + 2^2$ has order $2^{e-2}$ in $(\mathbb{Z}/2^e)^\times$.

<!-- unit: kind=theorem id=grp.homs.units-mod-odd-prime-power check=attacked -->
**Theorem (units modulo a power of an odd prime).** Let $p$ be an odd prime and $e \ge 1$.

1. $(\mathbb{Z}/p^e)^\times$ is cyclic of order $p^{e-1}(p-1)$.
2. Let $g$ be a primitive root modulo $p$. The order of $g$ modulo $p^e$ is $(p-1)p^k$ for some $k$ with $0 \le k \le e - 1$; the class of $h = g^{p^k}$ has order $p - 1$; and $h(1 + p)$ is a primitive root modulo $p^e$.
3. If $g$ is a primitive root modulo $p$ and $g^{p-1} \not\equiv 1 \pmod{p^2}$, then $g$ is a primitive root modulo $p^e$ for every $e \ge 1$. For every primitive root $g$ modulo $p$, at least one of $g$ and $g + p$ satisfies this condition.

<!-- unit: kind=theorem id=grp.homs.units-mod-power-of-two check=attacked -->
**Theorem (units modulo a power of $2$).**

1. $(\mathbb{Z}/2)^\times$ is trivial, and $(\mathbb{Z}/4)^\times = \lbrace 1, 3 \rbrace$ is cyclic of order $2$.
2. Let $e \ge 3$. Every unit modulo $2^e$ is $\pm 5^i$ for exactly one sign and exactly one $i$ with $0 \le i < 2^{e-2}$. So $(\mathbb{Z}/2^e)^\times$ is the internal direct product of $\langle -1 \rangle$, of order $2$, and $\langle 5 \rangle$, of order $2^{e-2}$, and $(\mathbb{Z}/2^e)^\times \cong C_2 \times C_{2^{e-2}}$.
3. Let $e \ge 3$. Every unit $u$ modulo $2^e$ satisfies $u^{2^{e-2}} \equiv 1 \pmod{2^e}$. The solutions of $x^2 \equiv 1 \pmod{2^e}$ are exactly the four classes $1$, $-1$, $2^{e-1} + 1$ and $2^{e-1} - 1$. And $(\mathbb{Z}/2^e)^\times$ is not cyclic.

<!-- unit: kind=theorem id=grp.homs.cyclic-unit-groups check=attacked -->
**Theorem (when the units modulo $n$ are cyclic).** For $n \ge 1$, the group $(\mathbb{Z}/n)^\times$ is cyclic if and only if $n$ is $1$, $2$, $4$, $p^e$ or $2p^e$ for an odd prime $p$ and $e \ge 1$. Equivalently, by [[grp.homs.aut-of-cyclic]], $\operatorname{Aut}(C_n)$ is cyclic for exactly these $n$.

The convention for $n = 1$: $\mathbb{Z}/1$ has one class, $[0] = [1]$, which is invertible, so $(\mathbb{Z}/1)^\times$ is the trivial group, which is cyclic; it is also $\operatorname{Aut}(C_1)$.

## Proofs

<!-- unit: kind=proof id=grp.homs.aut-of-cyclic.proof-filter-the-power-maps of=grp.homs.aut-of-cyclic check=attacked -->
**Proof A of the theorem on $\operatorname{Aut}(C_n)$: pick out the bijective power maps.**

*Idea.* The endomorphisms of $C_n$ are already known to be the power maps, composing by multiplication of exponents. A power map with exponent coprime to $n$ has an inverse power map, by Bezout; one with a common factor has a kernel.

By [[grp.homs.homs-between-cyclic]], the endomorphisms of $C_n$ are the $n$ maps $p_k$ with $0 \le k < n$, these are distinct, and $p_k \circ p_l = p_{kl}$. For any integer $k$, $p_k$ depends only on $k$ modulo $n$: if $k = k' + tn$ then $x^k = x^{k'} (x^n)^t = x^{k'}$, since the order of $x$ divides $n$ ([[grp.cosets.order-of-element-divides]]). So the endomorphisms are the $p_k$ for $k \in \mathbb{Z}$, with $p_k = p_l$ exactly when $k \equiv l \pmod n$, and the rule $p_k \circ p_l = p_{kl}$ holds for all integers $k, l$.

*Part 1.* Suppose $\gcd(k, n) = 1$. By Bezout there are integers $s, t$ with $sk + tn = 1$, so $sk \equiv 1 \pmod n$. Then $p_s \circ p_k = p_{sk} = p_1$ and $p_k \circ p_s = p_{ks} = p_1$, and $p_1$ is the identity. So $p_k$ is a bijection with inverse $p_s$, and it is an automorphism. Conversely suppose $d = \gcd(k, n) > 1$. Then $a^{n/d} \ne e$, because $0 < n/d < n$ and $a$ has order $n$; but $p_k(a^{n/d}) = a^{kn/d} = (a^n)^{k/d} = e$. So $p_k$ has a non-trivial kernel and is not injective ([[grp.homs.injective-iff-trivial-kernel]]).

*Part 2.* An automorphism $f$ is an endomorphism, so $f = p_k$ for some $k$; then $f(a) = a^k$. If also $f(a) = a^{k'}$ then $a^{k - k'} = e$, so $k \equiv k' \pmod n$ and $p_{k'} = p_k$. The criterion for $p_k = p_l$ was shown above.

*Part 3.* $\Phi([k]) = p_k$ does not depend on the integer chosen in the class $[k]$, by the paragraph above, and it lies in $\operatorname{Aut}(C_n)$ by part 1, since $\gcd(k, n)$ depends only on the class. It is a homomorphism: $\Phi([k][l]) = p_{kl} = p_k \circ p_l$. It is injective: $p_k = p_1$ forces $k \equiv 1 \pmod n$. It is surjective by part 2 and part 1, since an automorphism $p_k$ has $\gcd(k, n) = 1$. So $\Phi$ is an isomorphism; $(\mathbb{Z}/n)^\times$ is abelian of order $\varphi(n)$, and so is $\operatorname{Aut}(C_n)$.

*Part 4.* Let $C = \langle a \rangle$ be infinite cyclic. By part 1 of [[grp.homs.homs-from-cyclic]] its endomorphisms are the maps $p_k$, $k \in \mathbb{Z}$, with $p_k(a) = a^k$. If $p_k$ is surjective then $a = p_k(a^m) = a^{km}$ for some integer $m$, so $a^{km - 1} = e$; as $a$ has infinite order, $km = 1$ and $k = \pm 1$. Conversely $p_1$ is the identity and $p_{-1}$ is inversion, an automorphism because $C$ is abelian ([[grp.homs.inversion-automorphism]]). They differ because $a^{-1} \ne a$. So $\operatorname{Aut}(C) = \lbrace p_1, p_{-1} \rbrace$, with $p_{-1} \circ p_{-1} = p_1$, matching the units $\pm 1$ of $\mathbb{Z}$ under multiplication. This is also [[grp.homs.eg-aut-of-z]]. $\blacksquare$

*Uses.* [[grp.homs.homs-between-cyclic]], [[grp.homs.homs-from-cyclic]], [[grp.homs.injective-iff-trivial-kernel]], [[grp.homs.inversion-automorphism]], [[grp.cosets.order-of-element-divides]], [[grp.foundations.units-mod-n-form-a-group]].
*Packaging.* Direct; part 1 by exhibiting the inverse in one direction and a kernel element in the other.

<!-- unit: kind=proof id=grp.homs.aut-of-cyclic.proof-generators-to-generators of=grp.homs.aut-of-cyclic check=attacked -->
**Proof B: an automorphism is the same as a choice of generator.**

*Idea.* Fix the generator $a$. An automorphism sends $a$ to a generator and is determined by it, and every generator is reached. So automorphisms correspond to generators, that is, to exponents $k$ coprime to $n$, and composing them multiplies exponents.

Let $\mathrm{Gen}$ be the set of generators of $C_n$. For $f \in \operatorname{Aut}(C_n)$, the element $f(a)$ generates: every element of $C_n$ is $f(a^k) = f(a)^k$ for some $k$ ([[grp.homs.hom-preserves-structure]]), because $f$ is surjective and every element of $C_n$ is a power of $a$. So $\varepsilon(f) = f(a)$ defines a map $\varepsilon \colon \operatorname{Aut}(C_n) \to \mathrm{Gen}$.

*$\varepsilon$ is injective*, because two homomorphisms that agree on a generator are equal ([[grp.homs.determined-on-generators]]).

*$\varepsilon$ is surjective.* Let $b \in \mathrm{Gen}$. Then $b^n = e$, so by [[grp.homs.homs-from-cyclic]] there is a homomorphism $f \colon C_n \to C_n$ with $f(a) = b$. Its image contains $\langle b \rangle = C_n$, so $f$ is surjective, and a surjective map from a finite set to itself is a bijection. So $f \in \operatorname{Aut}(C_n)$ and $\varepsilon(f) = b$.

The generators of $C_n$ are the $a^k$ with $\gcd(k, n) = 1$ ([[grp.foundations.generators-of-cyclic]]). So the automorphisms are the maps $f$ with $f(a) = a^k$, $\gcd(k, n) = 1$; such an $f$ agrees with $p_k$ on $a$, so $f = p_k$, and $p_k = p_l$ exactly when $a^k = a^l$, that is $k \equiv l \pmod n$. This gives parts 1 and 2. For part 3, define $\Psi \colon \operatorname{Aut}(C_n) \to (\mathbb{Z}/n)^\times$ by $\Psi(f) = [k]$ where $f(a) = a^k$; the class $[k]$ is determined by $f$ because $a$ has order $n$. If $f(a) = a^k$ and $g(a) = a^l$ then $(f \circ g)(a) = f(a^l) = f(a)^l = a^{kl}$, so $\Psi(f \circ g) = \Psi(f)\Psi(g)$. $\Psi$ is a bijection, because $\varepsilon$ is one and $k \mapsto a^k$ is a bijection from the classes coprime to $n$ onto $\mathrm{Gen}$; its inverse is $\Phi$. For part 4 the same argument applies to an infinite cyclic group $\langle a \rangle$, whose generators are exactly $a$ and $a^{-1}$: if $\langle a^k \rangle = \langle a \rangle$ then $a = a^{km}$ for some $m$, so $km = 1$. The existence of $f$ with $f(a) = b$ for each generator $b$ comes from part 1 of [[grp.homs.homs-from-cyclic]], and its surjectivity from $\langle b \rangle = \langle a \rangle$; it is injective because its kernel is trivial: $f(a^m) = b^m = e$ forces $m = 0$, as $b = a^{\pm 1}$ has infinite order. $\blacksquare$

*Uses.* [[grp.homs.determined-on-generators]], [[grp.homs.homs-from-cyclic]], [[grp.homs.hom-preserves-structure]], [[grp.foundations.generators-of-cyclic]].
*Packaging.* Direct: an explicit bijection with the set of generators, then a check that it turns composition into multiplication.

**Comparing the two proofs.** Proof A starts from all $n$ endomorphisms and filters out the bijective ones by arithmetic: Bezout exhibits the inverse $p_s$, so bijectivity is proved without counting, and the kernel element $a^{n/d}$ shows exactly how $p_k$ fails when $\gcd(k, n) = d > 1$. Proof B never looks at the endomorphisms that are not automorphisms; it uses finiteness (a surjection of a finite set to itself is a bijection) and the count of generators of a cyclic group, and it makes visible that $\operatorname{Aut}(C_n)$ acts simply transitively on the generators of $C_n$. Proof B is the one that generalises: for any group generated by one element, or by a few, automorphisms are determined by where the generators go, which is how $\operatorname{Aut}(D_n)$ is found ([[grp.zoo.dn-automorphisms]]). Both rest on [[grp.homs.determined-on-generators]], so they are two ideas for the step "which maps are bijective", not for the whole theorem.

<!-- unit: kind=proof id=grp.homs.units-mod-n-decomposition.proof-injective-then-count of=grp.homs.units-mod-n-decomposition check=attacked -->
**Proof A of the decomposition: injective, then count residues.**

*Idea.* Reduction modulo each $m_i$ respects multiplication, so $\rho$ is a homomorphism into the product. Pairwise coprimality makes it injective. For surjectivity, look at all $n$ residues, not only units: there the map is injective between sets of the same size.

Two arithmetic facts are used. (i) *If pairwise coprime positive integers $m_1, \dots, m_r$ all divide an integer $x$, then their product divides $x$.* By induction on $r$: for $r = 1$ there is nothing to prove. For $r > 1$, $M = m_1 \cdots m_{r-1}$ divides $x$ by induction, so $x = My$. A prime dividing both $M$ and $m_r$ would divide some $m_i$ with $i < r$ and $m_r$, which are coprime; so $\gcd(M, m_r) = 1$. As $m_r$ divides $My$ and is coprime to $M$, it divides $y$ (Euclid's lemma), so $M m_r = m_1 \cdots m_r$ divides $x$. (ii) *An integer $u$ is coprime to $n$ if and only if it is coprime to every $m_i$*, because a prime divides $n$ exactly when it divides some $m_i$.

*$\rho$ is well defined and lands in the product of the unit groups.* If $u \equiv u' \pmod n$ then $u \equiv u' \pmod{m_i}$, since $m_i$ divides $n$. If $\gcd(u, n) = 1$ then $\gcd(u, m_i) = 1$ for each $i$, by (ii).

*$\rho$ is a homomorphism.* Each component $[u]_n \mapsto [u]_{m_i}$ respects products, because $uv$ reduces to the product of the reductions; a map into a direct product whose components are homomorphisms is a homomorphism ([[grp.products.direct-product]]).

*$\rho$ is injective.* If $\rho([u]_n)$ is the identity, then $u \equiv 1 \pmod{m_i}$ for every $i$, so every $m_i$ divides $u - 1$, and by (i) $n$ divides $u - 1$. So the kernel is trivial.

*$\rho$ is surjective.* Consider the same rule on all residues, $\sigma \colon \mathbb{Z}/n \to \mathbb{Z}/m_1 \times \dots \times \mathbb{Z}/m_r$, $\sigma([x]_n) = ([x]_{m_1}, \dots, [x]_{m_r})$. If $\sigma([x]_n) = \sigma([y]_n)$ then every $m_i$ divides $x - y$, so $n$ divides $x - y$ by (i): $\sigma$ is injective. Both sides have $n = m_1 \cdots m_r$ elements, so $\sigma$ is a bijection. Now let $([u_1], \dots, [u_r])$ have each $u_i$ coprime to $m_i$. Choose $x$ with $\sigma([x]_n) = ([u_1], \dots, [u_r])$. Then $x \equiv u_i \pmod{m_i}$, so $\gcd(x, m_i) = \gcd(u_i, m_i) = 1$ for each $i$, and $x$ is coprime to $n$ by (ii). So $[x]_n$ is a unit and $\rho([x]_n) = ([u_1], \dots, [u_r])$.

So $\rho$ is an isomorphism, and comparing orders gives $\varphi(n) = \varphi(m_1) \cdots \varphi(m_r)$. For the last sentence, powers of distinct primes are pairwise coprime. $\blacksquare$

*Uses.* [[grp.foundations.units-mod-n-form-a-group]], [[grp.products.direct-product]], [[grp.homs.injective-iff-trivial-kernel]].
*Packaging.* Direct; fact (i) by induction on $r$; surjectivity by comparing sizes.

<!-- unit: kind=proof id=grp.homs.units-mod-n-decomposition.proof-build-the-preimage of=grp.homs.units-mod-n-decomposition check=attacked -->
**Proof B of surjectivity: write down the preimage.**

*Idea.* Build, for each $i$, an integer that is $1$ modulo $m_i$ and $0$ modulo every other $m_j$; then any list of residues is a combination of these.

Well-definedness, the homomorphism property and injectivity are as in Proof A. Let $M_i = n / m_i$, the product of the $m_j$ with $j \ne i$. A prime dividing $M_i$ divides some $m_j$ with $j \ne i$, and $m_j$ is coprime to $m_i$; so $\gcd(M_i, m_i) = 1$. By Bezout choose integers $t_i, s_i$ with $t_i M_i + s_i m_i = 1$, and put $E_i = t_i M_i$. Then $E_i \equiv 1 \pmod{m_i}$, and $E_i \equiv 0 \pmod{m_j}$ for $j \ne i$, because $m_j$ divides $M_i$. Given units $[u_1], \dots, [u_r]$, put

$$x = u_1 E_1 + u_2 E_2 + \dots + u_r E_r .$$

Modulo $m_j$ every term with $i \ne j$ vanishes and $u_j E_j \equiv u_j$, so $x \equiv u_j \pmod{m_j}$ for each $j$. As in Proof A, $x$ is then coprime to $n$ and $\rho([x]_n) = ([u_1], \dots, [u_r])$. $\blacksquare$

*Uses.* Facts (i) and (ii) of [[grp.homs.units-mod-n-decomposition.proof-injective-then-count]], Bezout's identity.
*Packaging.* Direct: an explicit preimage.

**Comparing the two proofs.** The two proofs differ only in surjectivity: Proof A counts (an injective map between finite sets of the same size is onto) and Proof B constructs. Proof A is shorter and shows why $n = m_1 \cdots m_r$ is the right size; Proof B gives an algorithm, and its idempotents $E_i$ (each satisfies $E_i^2 \equiv E_i$ modulo $n$) generalise to any commutative ring with pairwise comaximal ideals, where counting is not available. Exercise 17 asks for a third route, inside group theory, through the automorphisms of $C_{mn}$.

<!-- unit: kind=proof id=grp.homs.powers-near-one.proof-binomial-induction of=grp.homs.powers-near-one check=attacked -->
**Proof of the lemma: expand $(1 + p^j u)^p$.**

*Idea.* Raising $1 + p^j u$ to the $p$-th power multiplies the "distance from $1$" by exactly $p$: the linear term of the binomial expansion contributes $p^{j+1}u$ and every other term is divisible by $p^{j+2}$. Carrying the exact power, not just a divisibility, through the induction is what makes the conclusion usable for orders.

It is enough to prove the case $k = 1$, in the form: *if $x = 1 + p^j u$ with $p \nmid u$ (and $j \ge 2$ when $p = 2$), then $x^p = 1 + p^{j+1} u'$ with $p \nmid u'$.* The general case follows by induction on $k$: $x^{p^0} = x = 1 + p^j u$ gives $k = 0$, and if $x^{p^k} = 1 + p^{j+k} u_k$ with $p \nmid u_k$, apply the case $k = 1$ to $x^{p^k}$, with $j + k$ in place of $j$ (still $\ge 2$ when $p = 2$): $x^{p^{k+1}} = (x^{p^k})^p = 1 + p^{j+k+1} u_{k+1}$ with $p \nmid u_{k+1}$.

By the binomial theorem,

$$x^p = (1 + p^j u)^p = 1 + p \cdot p^j u + \sum_{i=2}^{p-1} \binom{p}{i} p^{ij} u^i + p^{pj} u^p .$$

For $1 \le i \le p - 1$, the prime $p$ divides $\binom{p}{i} = \frac{p!}{i!\,(p-i)!}$, because $p$ divides the numerator and no factor of the denominator, each being less than $p$. So for $2 \le i \le p - 1$ the term $\binom{p}{i} p^{ij} u^i$ is divisible by $p \cdot p^{2j} = p^{2j+1}$, and $2j + 1 \ge j + 2$ because $j \ge 1$. The last term $p^{pj} u^p$ is divisible by $p^{j+2}$ when $pj \ge j + 2$, that is $(p - 1)j \ge 2$: this holds when $p \ge 3$ (and $j \ge 1$), and when $p = 2$ and $j \ge 2$. So

$$x^p = 1 + p^{j+1} u + p^{j+2} w = 1 + p^{j+1}(u + p w)$$

for an integer $w$. Put $u' = u + pw$; since $p \nmid u$, also $p \nmid u'$. $\blacksquare$

*Uses.* The binomial theorem; that $p$ divides $\binom{p}{i}$ for $0 < i < p$.
*Packaging.* Induction on $k$, with the strengthened statement "exactly $p^{j+k}$" as the induction hypothesis.

<!-- unit: kind=proof id=grp.homs.order-of-one-plus-p.proof-read-off-the-exponent of=grp.homs.order-of-one-plus-p check=attacked -->
**Proof of the theorem on orders: read the order off the exact power.**

*Idea.* By the lemma, $x^{p^{e-j}}$ is $1$ modulo $p^e$ and $x^{p^{e-j-1}}$ is not. The order divides a power of $p$, so it is a power of $p$, and these two facts pin it down.

The class of $x$ is a unit modulo $p^e$, because $x \equiv 1 \pmod p$. By [[grp.homs.powers-near-one]] with $k = e - j$, $x^{p^{e-j}} = 1 + p^e u_{e-j} \equiv 1 \pmod{p^e}$. So the order of $x$ divides $p^{e-j}$ ([[grp.foundations.order-of-element]]), and the divisors of $p^{e-j}$ are the powers $p^i$ with $0 \le i \le e - j$, so the order is $p^i$ for one such $i$. If $e = j$ the order is $p^0 = 1$. If $e > j$, suppose $i \le e - j - 1$. Then $x^{p^{e-j-1}} = (x^{p^i})^{p^{e-j-1-i}} \equiv 1 \pmod{p^e}$. But by the lemma with $k = e - j - 1$, $x^{p^{e-j-1}} = 1 + p^{e-1} u_{e-j-1}$ with $p \nmid u_{e-j-1}$, and $p^e$ does not divide $p^{e-1} u_{e-j-1}$. This contradiction shows $i = e - j$.

For 1, take $j = 1$, $u = 1$, $p$ odd: $1 + p$ has order $p^{e-1}$ modulo $p^e$. For 2, take $p = 2$, $j = 2$, $u = 1$: $5$ has order $2^{e-2}$ modulo $2^e$. $\blacksquare$

*Uses.* [[grp.homs.powers-near-one]], [[grp.foundations.order-of-element]].
*Packaging.* Direct, with one step by contradiction.

No proof by a different idea is given here: every proof known to the writer of this lesson, including those through the $p$-adic logarithm, passes through the same binomial estimate.

<!-- unit: kind=proof id=grp.homs.units-mod-odd-prime-power.proof-coprime-orders of=grp.homs.units-mod-odd-prime-power check=attacked -->
**Proof A of parts 1 and 2: multiply elements of coprime orders.**

*Idea.* $(\mathbb{Z}/p^e)^\times$ has order $(p-1) \cdot p^{e-1}$, a product of two coprime numbers. A power of a lift of a primitive root supplies an element of order $p - 1$, and $1 + p$ an element of order $p^{e-1}$; in an abelian group their product has order $(p-1)p^{e-1}$.

Let $G = (\mathbb{Z}/p^e)^\times$; it is abelian of order $\varphi(p^e) = p^{e-1}(p - 1)$ ([[grp.cosets.euler-phi]]). A primitive root $g$ modulo $p$ exists ([[grp.abelian.finite-subgroup-of-field-cyclic]]). Let $m$ be the order of $g$ modulo $p^e$.

*$m = (p-1)p^k$ with $0 \le k \le e - 1$.* Reduction modulo $p$, $[u]_{p^e} \mapsto [u]_p$, is a homomorphism $G \to (\mathbb{Z}/p)^\times$: it is well defined because $p$ divides $p^e$, it sends units to units, and it respects products. The image of $g$ has order $p - 1$, so $p - 1$ divides $m$ ([[grp.homs.order-of-image-element]]). Also $m$ divides $|G| = p^{e-1}(p-1)$ ([[grp.cosets.lagrange]]). So $m/(p-1)$ is an integer dividing $p^{e-1}$, hence equal to $p^k$ for some $k$ with $0 \le k \le e - 1$.

*$h = g^{p^k}$ has order $p - 1$.* By [[grp.foundations.order-of-power]], the order of $g^{p^k}$ is $m / \gcd(m, p^k) = (p-1)p^k / p^k = p - 1$, because $p^k$ divides $m$.

*$h(1 + p)$ generates $G$.* The class of $1 + p$ has order $p^{e-1}$ ([[grp.homs.order-of-one-plus-p]]). The orders $p - 1$ and $p^{e-1}$ are coprime, since $p$ does not divide $p - 1$, and $h$ and $1 + p$ commute. By [[grp.foundations.commuting-coprime-orders]], $h(1+p)$ has order $(p-1)p^{e-1} = |G|$, so it generates $G$. This proves parts 1 and 2. $\blacksquare$

*Uses.* [[grp.abelian.finite-subgroup-of-field-cyclic]], [[grp.homs.order-of-image-element]], [[grp.cosets.lagrange]], [[grp.foundations.order-of-power]], [[grp.homs.order-of-one-plus-p]], [[grp.foundations.commuting-coprime-orders]], [[grp.cosets.euler-phi]].
*Packaging.* Direct: a generator is constructed.

<!-- unit: kind=proof id=grp.homs.units-mod-odd-prime-power.proof-lift-a-generator of=grp.homs.units-mod-odd-prime-power check=attacked -->
**Proof B of parts 3 and 1: lift a primitive root once, and it lifts for ever.**

*Idea.* A primitive root $c$ modulo $p$ has $c^{p-1} = 1 + pu$ by Fermat. If $p \nmid u$, the order of $c^{p-1}$ modulo $p^e$ is $p^{e-1}$ by the lemma, which forces the order of $c$ to be $(p-1)p^{e-1}$ for every $e$. And moving from $g$ to $g + p$ changes $u$ modulo $p$, so one of the two works.

*First claim of part 3.* Let $c$ be a primitive root modulo $p$ with $c^{p-1} \not\equiv 1 \pmod{p^2}$. By Fermat's little theorem ([[grp.cosets.fermat-euler]]) $c^{p-1} \equiv 1 \pmod p$, so $c^{p-1} = 1 + pu$, and $p \nmid u$ by the hypothesis. As $p$ is odd, [[grp.homs.order-of-one-plus-p]] with $j = 1$ says $c^{p-1}$ has order $p^{e-1}$ modulo $p^e$. Let $m$ be the order of $c$ modulo $p^e$. As in Proof A, $p - 1$ divides $m$, by [[grp.homs.order-of-image-element]] applied to reduction modulo $p$. Then by [[grp.foundations.order-of-power]] the order of $c^{p-1}$ is $m / \gcd(m, p-1) = m/(p-1)$. So $m/(p-1) = p^{e-1}$, and $m = (p-1)p^{e-1} = \varphi(p^e)$: $c$ is a primitive root modulo $p^e$.

*Second claim of part 3.* Let $g$ be a primitive root modulo $p$ with $g^{p-1} \equiv 1 \pmod{p^2}$. Then $g + p \equiv g \pmod p$ is also a primitive root modulo $p$. By the binomial theorem, every term of $(g + p)^{p-1} = \sum_{i} \binom{p-1}{i} g^{p-1-i} p^i$ with $i \ge 2$ is divisible by $p^2$, so

$$(g + p)^{p-1} \equiv g^{p-1} + (p-1) g^{p-2} p \equiv 1 + p^2 g^{p-2} - p g^{p-2} \equiv 1 - p g^{p-2} \pmod{p^2} .$$

Since $p \nmid g$, $p$ does not divide $g^{p-2}$, so $p^2$ does not divide $p g^{p-2}$, and $(g+p)^{p-1} \not\equiv 1 \pmod{p^2}$.

*Part 1.* A primitive root $g$ modulo $p$ exists ([[grp.abelian.finite-subgroup-of-field-cyclic]]); one of $g$, $g + p$ satisfies the condition, and by the first claim it generates $(\mathbb{Z}/p^e)^\times$, which has order $\varphi(p^e) = p^{e-1}(p-1)$. $\blacksquare$

*Uses.* [[grp.cosets.fermat-euler]], [[grp.homs.order-of-one-plus-p]], [[grp.homs.order-of-image-element]], [[grp.foundations.order-of-power]], [[grp.abelian.finite-subgroup-of-field-cyclic]].
*Packaging.* Direct; the lifting from $p^2$ to every $p^e$ is carried by the induction inside [[grp.homs.powers-near-one]].

**Comparing the two proofs.** Proof A splits the group by its order into a part of order $p - 1$ and a part of order $p^{e-1}$ and finds a generator of each; it needs no condition on $g$, and its generator $h(1 + p)$ changes with $e$ (the exponent $p^k$ depends on $e$). Proof B shows something Proof A hides: a single integer, once it is a primitive root modulo $p^2$, is a primitive root modulo every power of $p$. Both use the lemma on powers close to $1$; Proof A applies it to $1 + p$, Proof B to $c^{p-1}$, so they share the arithmetic and differ in the group theory (assembling from coprime orders against reading off one element's order). Proof A is the one that generalises: the same splitting by coprime orders proves that a finite abelian group is the product of its primary parts ([[grp.abelian.primary-decomposition]]).

<!-- unit: kind=proof id=grp.homs.units-mod-power-of-two.proof-split-off-minus-one of=grp.homs.units-mod-power-of-two check=attacked -->
**Proof A: split off $-1$.**

*Idea.* The powers of $5$ are all $1$ modulo $4$ and $-1$ is not, so $\pm 5^i$ gives twice as many units as $\langle 5 \rangle$ has elements, which is all of them.

*Part 1.* The only unit modulo $2$ is $1$. The units modulo $4$ are $1$ and $3$, and $3^2 = 9 \equiv 1 \pmod 4$, so $(\mathbb{Z}/4)^\times = \langle 3 \rangle$ is cyclic of order $2$.

*Part 2.* Let $e \ge 3$. By [[grp.homs.order-of-one-plus-p]], $5$ has order $2^{e-2}$ modulo $2^e$. Reduction modulo $4$ is well defined on residues modulo $2^e$, since $4$ divides $2^e$, and respects products. As $5 \equiv 1 \pmod 4$, every power of $5$ is $1$ modulo $4$, while $-1 \equiv 3 \pmod 4$. Suppose $\varepsilon 5^i \equiv \varepsilon' 5^{i'} \pmod{2^e}$ with signs $\varepsilon, \varepsilon'$ and $0 \le i, i' < 2^{e-2}$. Reducing modulo $4$ gives $\varepsilon \equiv \varepsilon' \pmod 4$, so $\varepsilon = \varepsilon'$; cancelling, $5^{i - i'} \equiv 1$, so $2^{e-2}$ divides $i - i'$ and $i = i'$. So the $2 \cdot 2^{e-2} = 2^{e-1}$ elements $\pm 5^i$ are distinct. There are $\varphi(2^e) = 2^{e-1}$ units, so these are all of them. In group terms: $\langle -1 \rangle = \lbrace 1, -1 \rbrace$ has order $2$ (as $2^e > 2$, $-1 \not\equiv 1$), it meets $\langle 5 \rangle$ only in $1$ (every power of $5$ is $1$ modulo $4$ and $-1$ is not), both are normal because the group is abelian, and their product is the whole group; so the group is their internal direct product ([[grp.products.internal-direct-product]]), isomorphic to $C_2 \times C_{2^{e-2}}$.

*Part 3.* Let $u = \varepsilon 5^i$. Then $u^{2^{e-2}} = \varepsilon^{2^{e-2}} (5^{2^{e-2}})^i = 1$, because $2^{e-2}$ is even for $e \ge 3$ and $5$ has order $2^{e-2}$. Next, $u^2 = 5^{2i}$, and $5^{2i} \equiv 1$ exactly when $2^{e-2}$ divides $2i$, that is when $2^{e-3}$ divides $i$; with $0 \le i < 2^{e-2}$ this means $i = 0$ or $i = 2^{e-3}$. Every integer solution $x$ of $x^2 \equiv 1 \pmod{2^e}$ is a unit, since $x \cdot x \equiv 1$, so it is $\pm 5^i$ by part 2, and $(\pm 5^i)^2 = 5^{2i}$. So the solutions of $x^2 \equiv 1$ are $\pm 1$ and $\pm 5^{2^{e-3}}$, four distinct units by part 2. By [[grp.homs.powers-near-one]] with $p = 2$, $j = 2$, $k = e - 3$: $5^{2^{e-3}} = 1 + 2^{e-1} w$ with $w$ odd, and $2^{e-1} w \equiv 2^{e-1} \pmod{2^e}$ because $w - 1$ is even. So $5^{2^{e-3}} \equiv 2^{e-1} + 1$, and $-5^{2^{e-3}} \equiv 2^e - 2^{e-1} - 1 = 2^{e-1} - 1$. Finally, $-1$, $2^{e-1} + 1$ and $2^{e-1} - 1$ are three different elements of order $2$. A cyclic group has at most one element of order $2$, because it has only one subgroup of order $2$ ([[grp.foundations.subgroups-of-cyclic]]). So $(\mathbb{Z}/2^e)^\times$ is not cyclic. $\blacksquare$

*Uses.* [[grp.homs.order-of-one-plus-p]], [[grp.homs.powers-near-one]], [[grp.products.internal-direct-product]], [[grp.foundations.subgroups-of-cyclic]], [[grp.foundations.order-of-element]], [[grp.cosets.euler-phi]].
*Packaging.* Direct; the count of part 2 compares sizes.

<!-- unit: kind=proof id=grp.homs.units-mod-power-of-two.proof-repeated-squaring of=grp.homs.units-mod-power-of-two check=attacked -->
**Proof B that the units modulo $2^e$ are not cyclic for $e \ge 3$: square repeatedly.**

*Idea.* Squaring an odd number makes it $1$ modulo $8$, and each further squaring raises by at least one the exponent of the power of $2$ dividing the number minus $1$. So $e - 2$ squarings, that is the power $u^{2^{e-2}}$, reach $1$ modulo $2^e$, and no unit can have order $2^{e-1}$.

Let $u = 1 + 2a$ be odd. Then $u^2 = 1 + 4a + 4a^2 = 1 + 4a(a+1)$, and $a(a+1)$ is even, being a product of two consecutive integers; so $u^2 = 1 + 2^3 x_1$ for an integer $x_1$. Suppose that for some $k \ge 1$, $u^{2^k} = 1 + 2^{k+2} x_k$. Squaring,

$$u^{2^{k+1}} = 1 + 2^{k+3} x_k + 2^{2k+4} x_k^2 = 1 + 2^{k+3}(x_k + 2^{k+1} x_k^2) .$$

So by induction on $k \ge 1$, $u^{2^k} = 1 + 2^{k+2} x_k$ for an integer $x_k$. For $e \ge 3$ take $k = e - 2 \ge 1$: $u^{2^{e-2}} \equiv 1 \pmod{2^e}$. So every element of $(\mathbb{Z}/2^e)^\times$ has order dividing $2^{e-2}$, which is less than $2^{e-1} = |(\mathbb{Z}/2^e)^\times|$. A cyclic group has an element whose order is the order of the group, so $(\mathbb{Z}/2^e)^\times$ is not cyclic. $\blacksquare$

The induction starts at $k = 1$, not $k = 0$: the formula would say $u = 1 + 2^2 x_0$, which is false for $u = 3$.

*Uses.* [[grp.foundations.order-of-element]], [[grp.cosets.euler-phi]].
*Packaging.* Induction on $k$, then contradiction with the existence of a generator.

**Comparing the two proofs.** Proof A finds the whole structure, $C_2 \times C_{2^{e-2}}$, and the obstruction it exhibits is local: three square roots of $1$ besides $1$. Proof B finds only the exponent, $2^{e-2}$, and the obstruction it exhibits is global: no element is large enough. Proof B uses nothing about $5$ or about $-1$, and it gives for free the fact (part 3) that every unit satisfies $u^{2^{e-2}} \equiv 1$; Proof A gives more and needs the order of $5$. They are different ideas, and they correspond to the two standard tests that a finite abelian group is not cyclic: too many elements of some order, or an exponent smaller than the order.

<!-- unit: kind=proof id=grp.homs.cyclic-unit-groups.proof-count-involutions of=grp.homs.cyclic-unit-groups check=attacked -->
**Proof A of the criterion: count the elements of order $2$.**

*Idea.* Split $(\mathbb{Z}/n)^\times$ into the unit groups of the prime powers dividing $n$. Every factor $(\mathbb{Z}/q)^\times$ with $q > 2$ contains $-1$, of order $2$. Two such factors give two different elements of order $2$, which a cyclic group cannot have.

*The listed $n$ give cyclic groups.* For $n = 1$ and $n = 2$ the group has one element. For $n = 4$ it is cyclic by part 1 of [[grp.homs.units-mod-power-of-two]]. For $n = p^e$ it is cyclic by [[grp.homs.units-mod-odd-prime-power]]. For $n = 2p^e$, [[grp.homs.units-mod-n-decomposition]] with $m_1 = 2$, $m_2 = p^e$ gives $(\mathbb{Z}/n)^\times \cong (\mathbb{Z}/2)^\times \times (\mathbb{Z}/p^e)^\times$, a trivial group times a cyclic group, which is cyclic; concretely, reduction modulo $p^e$ is an isomorphism $(\mathbb{Z}/2p^e)^\times \to (\mathbb{Z}/p^e)^\times$.

*The other $n$ give non-cyclic groups.* Let $n$ not be in the list, and write $n = 2^e m$ with $m$ odd. One of three cases holds. If $e \ge 3$, case (i). Otherwise $e \le 2$; if $m$ has two different prime divisors, case (ii); otherwise $m = 1$ or $m = p^a$ with $a \ge 1$. If $m = 1$ then $n \in \lbrace 1, 2, 4 \rbrace$, and if $m = p^a$ with $e \le 1$ then $n$ is $p^a$ or $2p^a$, both excluded; so $m = p^a$ and $e = 2$, case (iii).

By [[grp.homs.units-mod-n-decomposition]], applied to the prime-power factors of $n$, $(\mathbb{Z}/n)^\times$ is isomorphic to the product $P$ of the groups $(\mathbb{Z}/q)^\times$ over the prime powers $q$ exactly dividing $n$. For a prime power $q \ge 3$, the class of $-1$ in $(\mathbb{Z}/q)^\times$ has order $2$, because $-1 \not\equiv 1 \pmod q$ and $(-1)^2 = 1$. Write $\delta_q(x)$ for the element of $P$ with $x$ in the coordinate of $q$ and $1$ elsewhere.

- (i) $e \ge 3$: by part 3 of [[grp.homs.units-mod-power-of-two]], $-1$ and $2^{e-1} + 1$ are different elements of order $2$ in $(\mathbb{Z}/2^e)^\times$, so $\delta_{2^e}(-1)$ and $\delta_{2^e}(2^{e-1} + 1)$ are different elements of order $2$ in $P$.
- (ii) $m$ is divisible by different odd primes $p$ and $p'$, exactly to the powers $q = p^a$ and $q' = p'^b$: then $\delta_q(-1)$ and $\delta_{q'}(-1)$ are different elements of order $2$ in $P$.
- (iii) $e = 2$, $m = p^a$: $\delta_4(-1)$ and $\delta_{p^a}(-1)$ are different elements of order $2$.

An isomorphism keeps orders, so in each case $(\mathbb{Z}/n)^\times$ has two different elements of order $2$. A cyclic group has at most one ([[grp.foundations.subgroups-of-cyclic]]). So $(\mathbb{Z}/n)^\times$ is not cyclic. $\blacksquare$

*Uses.* [[grp.homs.units-mod-n-decomposition]], [[grp.homs.units-mod-odd-prime-power]], [[grp.homs.units-mod-power-of-two]], [[grp.foundations.subgroups-of-cyclic]], [[grp.homs.isomorphism-invariants]].
*Packaging.* The forward direction case by case; the converse by contraposition, exhibiting two elements of order $2$.

<!-- unit: kind=proof id=grp.homs.cyclic-unit-groups.proof-coprime-cyclic-factors of=grp.homs.cyclic-unit-groups check=attacked -->
**Proof B of the converse: compare the orders of the cyclic factors.**

*Idea.* If the product of the unit groups of the prime powers is cyclic, every factor is cyclic and any two factors have coprime orders. But $\varphi(q)$ is even for every prime power $q > 2$, so at most one such factor can occur.

That the listed $n$ give cyclic groups is shown in Proof A. Conversely suppose $(\mathbb{Z}/n)^\times$ is cyclic, and let $q_1, \dots, q_r$ be the prime powers exactly dividing $n$, so that $(\mathbb{Z}/n)^\times \cong P = \prod_i (\mathbb{Z}/q_i)^\times$ by [[grp.homs.units-mod-n-decomposition]].

*Each factor is cyclic.* The projection of $P$ onto one factor, or onto the product of two factors, is a surjective homomorphism, and the image of a cyclic group $\langle c \rangle$ under a homomorphism $f$ is $\langle f(c) \rangle$, again cyclic ([[grp.homs.hom-preserves-structure]]). So every $(\mathbb{Z}/q_i)^\times$ is cyclic, and by part 3 of [[grp.homs.units-mod-power-of-two]] no $q_i$ is $2^e$ with $e \ge 3$. Each factor is then cyclic of order $\varphi(q_i)$.

*Two factors have coprime orders.* For $i \ne j$, the product $(\mathbb{Z}/q_i)^\times \times (\mathbb{Z}/q_j)^\times \cong C_{\varphi(q_i)} \times C_{\varphi(q_j)}$ is cyclic, so $\gcd(\varphi(q_i), \varphi(q_j)) = 1$ ([[grp.products.crt]]).

*Parity.* For an odd prime power $q = p^a$, $\varphi(q) = p^{a-1}(p-1)$ is even since $p - 1$ is; $\varphi(4) = 2$; $\varphi(2) = 1$. So at most one $q_i$ lies in the set of odd prime powers and $4$, and apart from it only $q = 2$ can occur. As $2$ and $4$ are powers of the same prime, they cannot both occur. The possibilities are: no $q_i$ ($n = 1$); only $2$; only $4$; only $p^a$; or $2$ and $p^a$. These are the listed $n$. $\blacksquare$

*Uses.* [[grp.homs.units-mod-n-decomposition]], [[grp.homs.units-mod-power-of-two]], [[grp.products.crt]], [[grp.homs.hom-preserves-structure]], [[grp.cosets.euler-phi]].
*Packaging.* Direct, through the decomposition.

**Comparing the two proofs.** Both pass through the decomposition and both locate the obstruction at the prime $2$. Proof A uses only that a cyclic group has at most one element of order $2$, and it names the offending elements, which is what Exercise 16 needs; Exercise 18 turns the same count into a formula. Proof B uses the stronger fact that a product of two cyclic groups is cyclic only when their orders are coprime ([[grp.products.crt]]), and in return it says more: it shows that in a cyclic $(\mathbb{Z}/n)^\times$ at most one factor has even order, the "parity" form of the criterion. The two ideas are close; the difference is which invariant of a cyclic group is used.

## Examples and false neighbours

<!-- unit: kind=example id=grp.homs.eg-units-table check=attacked,script -->
**Example (the units modulo $n$ for $n \le 20$).** The last column gives, for each cyclic factor, a unit generating it; for a cyclic group it is the least primitive root.

| $n$ | $\varphi(n)$ | $(\mathbb{Z}/n)^\times \cong$ | generators of the factors |
|---|---|---|---|
| $1$, $2$ | $1$ | trivial | $1$ |
| $3$ | $2$ | $C_2$ | $2$ |
| $4$ | $2$ | $C_2$ | $3$ |
| $5$ | $4$ | $C_4$ | $2$ |
| $6$ | $2$ | $C_2$ | $5$ |
| $7$ | $6$ | $C_6$ | $3$ |
| $8$ | $4$ | $C_2 \times C_2$ | $3$, $5$ |
| $9$ | $6$ | $C_6$ | $2$ |
| $10$ | $4$ | $C_4$ | $3$ |
| $11$ | $10$ | $C_{10}$ | $2$ |
| $12$ | $4$ | $C_2 \times C_2$ | $5$, $7$ |
| $13$ | $12$ | $C_{12}$ | $2$ |
| $14$ | $6$ | $C_6$ | $3$ |
| $15$ | $8$ | $C_2 \times C_4$ | $14$, $2$ |
| $16$ | $8$ | $C_2 \times C_4$ | $15$, $5$ |
| $17$ | $16$ | $C_{16}$ | $3$ |
| $18$ | $6$ | $C_6$ | $5$ |
| $19$ | $18$ | $C_{18}$ | $2$ |
| $20$ | $8$ | $C_2 \times C_4$ | $19$, $3$ |

The non-cyclic cases up to $20$ are $8$, $12$, $15$, $16$, $20$, the $n \le 20$ outside the list of [[grp.homs.cyclic-unit-groups]]. Where two generators are given, the group is the internal direct product of the two cyclic subgroups they generate. For $n = 15$, for instance, $14 \equiv -1$ has order $2$, $2$ has powers $2, 4, 8, 1$, and $\pm 2^i$ for $0 \le i < 4$ are the eight units $2, 4, 8, 1, 13, 11, 7, 14$. By [[grp.homs.aut-of-cyclic]], the third column is also $\operatorname{Aut}(C_n)$.

<!-- unit: kind=example id=grp.homs.eg-generator-mod-25 check=attacked,script -->
**Example (a primitive root modulo $25$, found both ways).** The integer $7$ is a primitive root modulo $5$, since $7 \equiv 2$ and $2$ has order $4$ modulo $5$. Modulo $25$: $7^2 = 49 \equiv -1$, so $7^4 \equiv 1$ and $7$ has order $4$, not $\varphi(25) = 20$. So $7$ is not a primitive root modulo $25$.

*Proof A's route.* The order of $7$ modulo $25$ is $4 = (5 - 1) \cdot 5^0$, so $k = 0$ and $h = 7$ has order $4$. The class of $1 + 5 = 6$ has order $5$ ([[grp.homs.order-of-one-plus-p]]; directly, $6^5 = 7776 = 311 \cdot 25 + 1$). So $7 \cdot 6 = 42 \equiv 17$ has order $20$ and is a primitive root modulo $25$.

*Proof B's route.* $7^4 = 2401 = 1 + 5 \cdot 480$ and $5$ divides $480$, so $7^4 \equiv 1 \pmod{25}$: the condition of part 3 fails for $7$. Try $7 + 5 = 12$: $12^2 = 144 \equiv 19$ and $12^4 \equiv 19^2 = 361 \equiv 11 \not\equiv 1 \pmod{25}$. So $12$ is a primitive root modulo $25$, and by part 3 of [[grp.homs.units-mod-odd-prime-power]] modulo $5^e$ for every $e$. As a check, $12^{10} \equiv 11^2 \cdot 19 \equiv 21 \cdot 19 = 399 \equiv 24 \equiv -1 \pmod{25}$, so the order of $12$ divides neither $4$ nor $10$, and divides $20$: it is $20$.

<!-- unit: kind=example id=grp.homs.eg-units-mod-32 check=attacked,script -->
**Example (the units modulo $32$).** By [[grp.homs.units-mod-power-of-two]], $5$ has order $2^{5-2} = 8$ modulo $32$. Its powers are

$$1,\ 5,\ 25,\ 29,\ 17,\ 21,\ 9,\ 13 ,$$

all congruent to $1$ modulo $4$, and their negatives $31, 27, 7, 3, 15, 11, 23, 19$ are the other eight units, all congruent to $3$ modulo $4$. So $(\mathbb{Z}/32)^\times = \langle -1 \rangle \times \langle 5 \rangle \cong C_2 \times C_8$. The solutions of $x^2 \equiv 1 \pmod{32}$ are $1$, $31$, $17 = 5^4$ and $15 = -17$, that is $\pm 1$ and $2^4 \pm 1$. The unit $3 = -29 = -5^3$ has order $8$, not $16$.

<!-- unit: kind=false-statement id=grp.homs.false-aut-of-cyclic-is-cyclic check=attacked,script -->
**False: "the automorphism group of a cyclic group is cyclic."**

*Why it is tempting.* $\operatorname{Aut}(\mathbb{Z})$ has order $2$, $\operatorname{Aut}(C_n)$ is cyclic for every $n \le 7$, and $\operatorname{Aut}(C_n)$ is always abelian, since power maps commute.

*Witness.* $\operatorname{Aut}(C_8) \cong (\mathbb{Z}/8)^\times \cong V_4$, by the opening pair; $8$ is the smallest witness. The smallest odd witness is $15$: $(\mathbb{Z}/15)^\times \cong C_2 \times C_4$ has the three elements $4$, $11$, $14$ of order $2$. The same statement appears with the same witness in the zoo, as [[grp.zoo.false-aut-of-cyclic-is-cyclic]].

*Where the argument fails.* Being abelian is not being cyclic. The automorphism group is the multiplicative group of units modulo $n$, and its cyclicity is decided by [[grp.homs.cyclic-unit-groups]], not by the cyclicity of $C_n$.

<!-- unit: kind=false-statement id=grp.homs.false-aut-of-abelian-is-units check=attacked,script -->
**False: "for every finite abelian group $G$, $\operatorname{Aut}(G) \cong (\mathbb{Z}/|G|)^\times$" (the hypothesis that $G$ is cyclic, dropped).**

*Why it is tempting.* The power maps $x \mapsto x^k$ are endomorphisms of every abelian group, and for cyclic groups they are all the automorphisms.

*Witness.* $V_4$. It has six automorphisms ([[grp.homs.aut-of-v4]]), while $(\mathbb{Z}/4)^\times$ has two. On $V_4$ the power maps are only the identity ($k$ odd) and the trivial map ($k$ even), since $x^2 = e$ for every $x$.

*Where the argument fails.* In Proof B of [[grp.homs.aut-of-cyclic]], an automorphism is recorded by the image of one generator. $V_4$ has no single generator, and an automorphism may send its two generators to any two distinct non-identity elements, $3 \cdot 2 = 6$ choices, while a power map $x \mapsto x^k$ sends both generators to their own $k$-th powers, which leaves only the identity map and the trivial map. The related false statement [[grp.homs.false-aut-of-abelian-is-abelian]] fails for the same reason.

<!-- unit: kind=false-statement id=grp.homs.false-decomposition-without-coprime check=attacked,script -->
**False: "$(\mathbb{Z}/mn)^\times \cong (\mathbb{Z}/m)^\times \times (\mathbb{Z}/n)^\times$ for all positive integers $m, n$" (the coprimality hypothesis, dropped).**

*Why it is tempting.* The rule $[u]_{mn} \mapsto ([u]_m, [u]_n)$ is a homomorphism for all $m, n$, since $m$ and $n$ both divide $mn$.

*Witness.* $m = n = 2$: $(\mathbb{Z}/4)^\times$ has $2$ elements and $(\mathbb{Z}/2)^\times \times (\mathbb{Z}/2)^\times$ has $1$. Also $m = 2$, $n = 4$: $(\mathbb{Z}/8)^\times$ has $4$ elements and $(\mathbb{Z}/2)^\times \times (\mathbb{Z}/4)^\times$ has $2$.

*Where the argument fails.* At injectivity, fact (i) of Proof A: $2$ and $2$ both divide $3 - 1$, but $4$ does not. So the rule sends $3$ modulo $4$ to the identity $(1, 1)$, and its kernel is not trivial.

<!-- unit: kind=false-statement id=grp.homs.false-primitive-root-lifts check=attacked,script -->
**False: "a primitive root modulo an odd prime $p$ is a primitive root modulo $p^2$."**

*Why it is tempting.* For most $g$ it holds, and the condition $g^{p-1} \not\equiv 1 \pmod{p^2}$ of [[grp.homs.units-mod-odd-prime-power]] looks like a technicality.

*Witness.* $p = 3$, $g = 8$: $8 \equiv 2$ is a primitive root modulo $3$, but $8 \equiv -1 \pmod 9$ has order $2$, not $\varphi(9) = 6$. For the least modulus, $p = 3$, the least odd prime, the witnesses are exactly the $g \equiv 8 \equiv -1 \pmod 9$, and $8$ is the least positive one: the primitive roots modulo $3$ are the $g \equiv 2 \pmod 3$, that is $g \equiv 2, 5, 8 \pmod 9$, and $2$ and $5$ are primitive roots modulo $9$ (their powers are $2, 4, 8, 7, 5, 1$ and $5, 7, 8, 4, 2, 1$). Another witness, with a smaller $g$ but a larger modulus, is $7$ modulo $5$ and modulo $25$ (the example above). If $g$ is required to lie between $1$ and $p - 1$, the smallest witness is $p = 29$, $g = 14$: $14$ is a primitive root modulo $29$ and $14^{28} \equiv 1 \pmod{29^2}$.

*Where the argument fails.* The order of $g$ modulo $p^2$ is a multiple of $p - 1$ (by [[grp.homs.order-of-image-element]] applied to reduction modulo $p$) dividing $p(p-1)$ ([[grp.cosets.lagrange]]), so it is $p - 1$ or $p(p - 1)$, and the information modulo $p$ cannot tell which. It is $p - 1$ exactly when $g^{p-1} \equiv 1 \pmod{p^2}$, here $8^2 = 64 = 7 \cdot 9 + 1$.

<!-- unit: kind=false-statement id=grp.homs.false-units-of-product-cyclic check=attacked,script -->
**False: "if the units modulo $m$ and modulo $n$ are cyclic and $\gcd(m, n) = 1$, then the units modulo $mn$ are cyclic."**

*Why it is tempting.* For the additive groups it is true: $\mathbb{Z}/mn \cong \mathbb{Z}/m \times \mathbb{Z}/n$ is cyclic when $\gcd(m, n) = 1$ ([[grp.products.crt]]), and the decomposition theorem makes the multiplicative groups look the same.

*Witness.* $m = 3$, $n = 5$: $(\mathbb{Z}/3)^\times \cong C_2$ and $(\mathbb{Z}/5)^\times \cong C_4$ are cyclic, but $(\mathbb{Z}/15)^\times \cong C_2 \times C_4$ is not; no unit modulo $15$ has order more than $4$.

*Where the argument fails.* The decomposition gives a product of cyclic groups of orders $\varphi(m)$ and $\varphi(n)$, and such a product is cyclic only when $\gcd(\varphi(m), \varphi(n)) = 1$. Coprimality of $m$ and $n$ does not give that: here $\gcd(2, 4) = 2$. Since $\varphi(q)$ is even for every $q \ge 3$, the statement holds only when one of $m, n$ is $1$ or $2$.

<!-- unit: kind=false-statement id=grp.homs.false-two-plus-one-pattern check=attacked,script -->
**False: "for every prime $p$ and every $e \ge 1$, the class of $1 + p$ has order $p^{e-1}$ modulo $p^e$" (the hypothesis that $p$ is odd, dropped).**

*Why it is tempting.* For odd $p$ it is part 1 of [[grp.homs.order-of-one-plus-p]], and the proof seems to use nothing about $p$.

*Witness.* $p = 2$, $e = 3$: $3^2 = 9 \equiv 1 \pmod 8$, so $3$ has order $2$, not $4$. (For $e = 1, 2$ the statement holds: $3$ has order $1$ modulo $2$ and order $2$ modulo $4$.)

*Where the argument fails.* In the proof of [[grp.homs.powers-near-one]], at the last term of the binomial expansion: for $p = 2$ and $j = 1$, $p^{pj} = 2^2$ is not divisible by $p^{j+2} = 2^3$. Indeed $3^2 = 1 + 2 \cdot 2 + 2^2 = 1 + 2^3$: the two terms $2^2$ add up to a higher power of $2$, so the exponent jumps from $1$ to $3$, not to $2$. This is why the theorem for $p = 2$ starts from $5 = 1 + 2^2$.

## Exercises

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $C_{12} = \langle a \rangle$. List the automorphisms of $C_{12}$ by the image of $a$, give the order of each in $\operatorname{Aut}(C_{12})$, and say which familiar group $\operatorname{Aut}(C_{12})$ is.

<details>
<summary>Solution</summary>

**Answer.** The automorphisms send $a$ to $a$, $a^5$, $a^7$, $a^{11}$; they are $p_1$ (order $1$), $p_5$, $p_7$, $p_{11}$ (order $2$ each). $\operatorname{Aut}(C_{12}) \cong V_4$.

By [[grp.homs.aut-of-cyclic]] the automorphisms are the power maps $p_k$ with $k$ coprime to $12$, that is $k = 1, 5, 7, 11$, and $p_k(a) = a^k$. Composition multiplies exponents modulo $12$: $5^2 = 25$, $7^2 = 49$ and $11^2 = 121$ are all $1$ more than a multiple of $12$, so $p_5$, $p_7$, $p_{11}$ have order $2$. A group of order $4$ with no element of order $4$ is a copy of $V_4$; for instance $p_5 \circ p_7 = p_{35} = p_{11}$. The automorphism $p_{11}$ is inversion, $x \mapsto x^{-1}$.

**Techniques.** None from the registry. The solution applies [[grp.homs.aut-of-cyclic]] and squares three numbers modulo $12$.

**Where else.** The same group appears as $(\mathbb{Z}/8)^\times$ in the opening pair and in the row $n = 12$ of the table [[grp.homs.eg-units-table]]; the zoo's table of [[grp.zoo.cn-automorphisms]] lists it for $n = 12$, and [[grp.homs.aut-of-v4]] shows that $V_4$ has six automorphisms of its own.

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Find the order of: (a) $4$ modulo $3^5 = 243$; (b) $6$ modulo $5^3 = 125$; (c) $17$ modulo $2^6 = 64$; (d) $10$ modulo $3^4 = 81$.

<details>
<summary>Solution</summary>

**Answer.** (a) $81$. (b) $25$. (c) $4$. (d) $9$.

Each number is $1 + p^j u$ with $p \nmid u$, and [[grp.homs.order-of-one-plus-p]] gives the order $p^{e-j}$ modulo $p^e$ (for $p = 2$ it needs $j \ge 2$).

(a) $4 = 1 + 3$, so $j = 1$, $e = 5$: order $3^4 = 81$.
(b) $6 = 1 + 5$, so $j = 1$, $e = 3$: order $5^2 = 25$.
(c) $17 = 1 + 2^4$, so $j = 4 \ge 2$, $e = 6$: order $2^2 = 4$. Directly: $17^2 = 289 = 4 \cdot 64 + 33$, so $17^2 \equiv 33 \not\equiv 1$, and $33^2 = 1089 = 17 \cdot 64 + 1$.
(d) $10 = 1 + 3^2$, so $j = 2$, $e = 4$: order $3^2 = 9$.

**Techniques.** None from the registry. The solution reads each order off [[grp.homs.order-of-one-plus-p]] once the number is written as $1 + p^j u$.

**Where else.** The same reading-off appears in [[grp.homs.eg-units-mod-32]] for the powers of $5$; for matrices, the order of a unitriangular matrix modulo $p$ is found the same way ([[grp.sylow.sylow-of-gl]]).

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.03 form=true-false marking=rule level=1 check=attacked -->
**Exercise 3.** True or false? For every $n \ge 3$, the order of $\operatorname{Aut}(C_n)$ is even.

<details>
<summary>Solution</summary>

**Answer.** True.

$C_n$ is abelian, so inversion $\iota \colon x \mapsto x^{-1}$ is an automorphism ([[grp.homs.inversion-automorphism]]). For $n \ge 3$ the generator $a$ has order $n > 2$, so $a^2 \ne e$ and $a^{-1} \ne a$: $\iota$ is not the identity. Since $\iota \circ \iota$ is the identity, $\lbrace \mathrm{id}, \iota \rbrace$ is a subgroup of order $2$ of $\operatorname{Aut}(C_n)$, and by Lagrange's theorem ([[grp.cosets.lagrange]]) $2$ divides $|\operatorname{Aut}(C_n)|$. By [[grp.homs.aut-of-cyclic]] this says that $\varphi(n)$ is even for $n \ge 3$. For $n = 1, 2$ the group $\operatorname{Aut}(C_n)$ is trivial, of odd order $1$.

**Techniques.** None from the registry. The solution exhibits one element of order $2$ and applies Lagrange's theorem.

**Where else.** Pairing each unit $u$ modulo $n$ with $-u$, which is different from $u$ when $n \ge 3$, gives the same parity count without Lagrange's theorem; [[grp.abelian.product-of-all-elements]] pairs elements with their inverses in the same way. The evenness of $\varphi(q)$ is what drives Proof B of [[grp.homs.cyclic-unit-groups]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.04 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 4.** Supply the missing step (2).

*Claim.* Let $p$ be an odd prime, $e \ge 1$, and $x$ an integer with $x^2 \equiv 1 \pmod{p^e}$. Then $x \equiv 1$ or $x \equiv -1 \pmod{p^e}$.

(1) $p^e$ divides $x^2 - 1 = (x - 1)(x + 1)$.
(2) ...
(3) So $p$ fails to divide one of the two factors; that factor is coprime to $p^e$, and as $p^e$ divides the product, $p^e$ divides the other factor.
(4) Hence $p^e$ divides $x - 1$ or $x + 1$, that is, $x \equiv 1$ or $x \equiv -1 \pmod{p^e}$.

<details>
<summary>Solution</summary>

**Answer.** (2) $p$ cannot divide both $x - 1$ and $x + 1$: it would then divide their difference $(x + 1) - (x - 1) = 2$, and $p$ is an odd prime.

Step (3) then uses Euclid's lemma in the form: if $d$ divides $bc$ and $\gcd(d, b) = 1$ then $d$ divides $c$. For $p = 2$ step (2) fails, since $2$ divides $2$; that is why modulo $8$ there are four solutions $1, 3, 5, 7$ (the opening pair).

**Techniques.** None from the registry. The missing step is one line of divisibility.

**Where else.** The claim says that $(\mathbb{Z}/p^e)^\times$ has exactly one element of order $2$, as a cyclic group of even order must ([[grp.homs.units-mod-odd-prime-power]], [[grp.foundations.subgroups-of-cyclic]]); over a field the analogous step, that a product is zero only when one of its factors is, shows that $x^2 = 1$ has only the roots $\pm 1$, an instance of the bound (at most $d$ roots for a polynomial of degree $d$) used in [[grp.abelian.finite-subgroup-of-field-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** Find the least positive primitive root modulo $50$ and the least positive primitive root modulo $54$.

<details>
<summary>Solution</summary>

**Answer.** $3$ modulo $50$ and $5$ modulo $54$.

Both moduli have the form $2p^e$: $50 = 2 \cdot 5^2$ and $54 = 2 \cdot 3^3$. By [[grp.homs.units-mod-n-decomposition]], $(\mathbb{Z}/2p^e)^\times \cong (\mathbb{Z}/2)^\times \times (\mathbb{Z}/p^e)^\times$ by reduction, and $(\mathbb{Z}/2)^\times$ is trivial; so reduction modulo $p^e$ is an isomorphism from $(\mathbb{Z}/2p^e)^\times$ onto $(\mathbb{Z}/p^e)^\times$, and an integer is a primitive root modulo $2p^e$ exactly when it is odd and a primitive root modulo $p^e$.

*Modulo $50$.* The only unit below $3$ is $1$, which has order $1$. Now $3$ is odd. Modulo $5$, the powers of $3$ are $3, 4, 2, 1$, so $3$ is a primitive root modulo $5$; and $3^4 = 81 = 3 \cdot 25 + 6 \not\equiv 1 \pmod{25}$. By part 3 of [[grp.homs.units-mod-odd-prime-power]], $3$ is a primitive root modulo $25$, hence modulo $50$.

*Modulo $54$.* The units below $5$: $2$ and $4$ are even and $3$ is not coprime to $54$, so only $1$, of order $1$. Now $5$ is odd, $5 \equiv 2$ is a primitive root modulo $3$, and $5^2 = 25 \not\equiv 1 \pmod 9$. So $5$ is a primitive root modulo $27$, hence modulo $54$.

**Techniques.** None from the registry. The solution combines the decomposition with the lifting criterion.

**Where else.** The same reduction from $2p^e$ to $p^e$ is the step "$n = 2p^e$" in Proof A of [[grp.homs.cyclic-unit-groups]]; [[grp.homs.eg-generator-mod-25]] applies the lifting criterion to $7$ and $12$.

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.06 form=compute marking=rule level=2 check=attacked -->
**Exercise 6.** For each $e \ge 1$, find the order of $2$ modulo $3^e$.

<details>
<summary>Solution</summary>

**Answer.** $2 \cdot 3^{e-1}$: $2$ is a primitive root modulo every power of $3$.

Modulo $3$, $2 \not\equiv 1$ and $2^2 = 4 \equiv 1$, so $2$ has order $2 = 3 - 1$ and is a primitive root modulo $3$. And $2^{3-1} = 4 \not\equiv 1 \pmod 9$. By part 3 of [[grp.homs.units-mod-odd-prime-power]], $2$ is a primitive root modulo $3^e$ for every $e$, so its order is $\varphi(3^e) = 2 \cdot 3^{e-1}$. Modulo $9$ its powers are $2, 4, 8, 7, 5, 1$, all six units.

**Techniques.** None from the registry. The solution checks the two conditions of the lifting criterion.

**Where else.** The same check, with $10$ in place of $2$ and $7$ in place of $3$, shows that $1/7^e$ has a decimal period of length $6 \cdot 7^{e-1}$; [[grp.homs.false-primitive-root-lifts]] shows what happens when the second condition fails.

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** Let $n = 360$. (a) Write $(\mathbb{Z}/n)^\times$ as a direct product of cyclic groups, each of prime-power order. (b) How many solutions $x$ with $0 \le x < 360$ has $x^2 \equiv 1 \pmod{360}$? (c) What is the largest order of a unit modulo $360$?

<details>
<summary>Solution</summary>

**Answer.** (a) $C_2 \times C_2 \times C_2 \times C_3 \times C_4$ (the factors in any order), of order $96$. (b) $16$. (c) $12$.

(a) $360 = 8 \cdot 9 \cdot 5$, pairwise coprime prime powers. By [[grp.homs.units-mod-n-decomposition]], $(\mathbb{Z}/360)^\times \cong (\mathbb{Z}/8)^\times \times (\mathbb{Z}/9)^\times \times (\mathbb{Z}/5)^\times$. The first factor is $C_2 \times C_2$ ([[grp.homs.units-mod-power-of-two]]), the second is cyclic of order $6$ and the third cyclic of order $4$ ([[grp.homs.units-mod-odd-prime-power]]). The order is $4 \cdot 6 \cdot 4 = 96 = \varphi(360)$. To reach factors of prime-power order, split $C_6 \cong C_2 \times C_3$ ([[grp.products.crt]]): $(\mathbb{Z}/360)^\times \cong C_2 \times C_2 \times C_2 \times C_3 \times C_4$. By [[grp.abelian.finite-structure]] the orders $2, 2, 2, 3, 4$ of such factors are determined by the group, so this is the only answer up to the order of the factors; other correct decompositions, such as $C_2 \times C_2 \times C_6 \times C_4$ or $C_2 \times C_2 \times C_2 \times C_{12}$, are the same group with some factors merged.

(b) Every solution is a unit modulo $360$, since $x \cdot x \equiv 1$, so the solutions with $0 \le x < 360$ correspond to the elements of $(\mathbb{Z}/360)^\times$ that square to $1$. An element of a direct product squares to the identity exactly when each coordinate does. In $C_2 \times C_2$ all $4$ elements do; in $C_6$ and in $C_4$, exactly $2$ do (the elements of the unique subgroup of order $2$). So there are $4 \cdot 2 \cdot 2 = 16$ solutions.

(c) The order of an element of a direct product is the least common multiple of the orders of its coordinates ([[grp.products.order-in-product]]). The coordinates have orders dividing $2$, $6$ and $4$, so every order divides $\operatorname{lcm}(2, 6, 4) = 12$; and an element whose coordinates in $(\mathbb{Z}/8)^\times$, $(\mathbb{Z}/9)^\times$, $(\mathbb{Z}/5)^\times$ have orders $1$, $6$, $4$ (for instance the unit $\equiv 1 \pmod 8$, $\equiv 2 \pmod 9$, $\equiv 2 \pmod 5$, which is $137$) has order $\operatorname{lcm}(1, 6, 4) = 12$. So the largest order is $12$, and in particular the group is not cyclic.

**Techniques.** [[tech.compute-order-as-lcm]].

**Where else.** Element orders in products are computed the same way for permutations from their disjoint cycles ([[grp.permutations.order-from-cycle-type]]); the largest order $12$ is the exponent of the group, in the sense of [[grp.abelian.exponent]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.08 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 8.** Find every $n \ge 1$ for which $C_n$ has exactly $8$ automorphisms, and for each such $n$ identify $\operatorname{Aut}(C_n)$ as a product of cyclic groups.

<details>
<summary>Solution</summary>

**Answer.** $n = 15, 16, 20, 24, 30$. $\operatorname{Aut}(C_n) \cong C_2 \times C_4$ for $n = 15, 16, 20, 30$, and $\operatorname{Aut}(C_{24}) \cong C_2 \times C_2 \times C_2$.

By [[grp.homs.aut-of-cyclic]] we need $\varphi(n) = 8$. Write $n = \prod p^{a_p}$; then $\varphi(n) = \prod p^{a_p - 1}(p - 1)$ over the primes dividing $n$ ([[grp.foundations.totient-multiplicative]]). Each factor $p^{a_p - 1}(p - 1)$ divides $8$, so $p - 1$ divides $8$, and $p \in \lbrace 2, 3, 5 \rbrace$ (since $p - 1 \in \lbrace 1, 2, 4, 8 \rbrace$ gives $p \in \lbrace 2, 3, 5, 9 \rbrace$, and $9$ is not prime). For $p = 3$ the factor is $2 \cdot 3^{a - 1}$, which divides $8$ only for $a = 1$; for $p = 5$ the factor is $4 \cdot 5^{a-1}$, so $a = 1$. So $n = 2^a 3^b 5^c$ with $b, c \in \lbrace 0, 1 \rbrace$, and $\varphi(2^a) \cdot 2^b \cdot 4^c = 8$:

- $b = c = 1$: $\varphi(2^a) = 1$, so $a \in \lbrace 0, 1 \rbrace$: $n = 15, 30$.
- $b = 0$, $c = 1$: $\varphi(2^a) = 2$, so $a = 2$: $n = 20$.
- $b = 1$, $c = 0$: $\varphi(2^a) = 4$, so $a = 3$: $n = 24$.
- $b = c = 0$: $\varphi(2^a) = 8$, so $a = 4$: $n = 16$.

By [[grp.homs.units-mod-n-decomposition]]: $(\mathbb{Z}/15)^\times \cong C_2 \times C_4$; $(\mathbb{Z}/30)^\times \cong (\mathbb{Z}/15)^\times$, as $(\mathbb{Z}/2)^\times$ is trivial; $(\mathbb{Z}/20)^\times \cong (\mathbb{Z}/4)^\times \times (\mathbb{Z}/5)^\times \cong C_2 \times C_4$; $(\mathbb{Z}/24)^\times \cong (\mathbb{Z}/8)^\times \times (\mathbb{Z}/3)^\times \cong C_2 \times C_2 \times C_2$; and $(\mathbb{Z}/16)^\times \cong C_2 \times C_4$ by [[grp.homs.units-mod-power-of-two]]. None of the five is cyclic.

**Techniques.** None from the registry. The solution bounds the primes through the formula for $\varphi$ and runs through the cases.

**Where else.** The same search, for $\varphi(n) = 6$, gives $n = 7, 9, 14, 18$, all with cyclic unit groups; the fact that no $n$ has $\operatorname{Aut}(C_n) \cong C_8$ is Exercise 14. Searches of this kind settle many questions about small groups: [[grp.classification.order-up-to-15]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.09 form=true-false marking=rule level=2 check=attacked -->
**Exercise 9.** True or false? Give a proof or a witness for each.

(a) If $(\mathbb{Z}/n)^\times$ is cyclic and $d$ divides $n$, then $(\mathbb{Z}/d)^\times$ is cyclic.
(b) If $(\mathbb{Z}/d)^\times$ is cyclic for every divisor $d$ of $n$ with $d < n$, then $(\mathbb{Z}/n)^\times$ is cyclic.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False; the smallest witness is $n = 8$.

(a) By [[grp.homs.cyclic-unit-groups]], $n$ is $1$, $2$, $4$, $p^e$ or $2p^e$ with $p$ an odd prime. The divisors of $1$, $2$, $4$ are among $1, 2, 4$; those of $p^e$ are the $p^f$ with $0 \le f \le e$; those of $2p^e$ are the $p^f$ and the $2p^f$. All of these are in the list, so $(\mathbb{Z}/d)^\times$ is cyclic. There is also a reason that does not use the list: reduction $(\mathbb{Z}/n)^\times \to (\mathbb{Z}/d)^\times$ is a surjective homomorphism, and the image of a cyclic group is cyclic. It is onto because, given $u$ coprime to $d$, let $P$ be the product of the primes that divide $n$ but not $d$; then $\gcd(d, P) = 1$, and [[grp.homs.units-mod-n-decomposition]] gives a unit $x$ modulo $dP$ with $x \equiv u \pmod d$ and $x \equiv 1 \pmod P$; every prime dividing $n$ divides $dP$, so $x$ is coprime to $n$.

(b) $n = 8$: the divisors $1$, $2$, $4$ give cyclic unit groups, but $(\mathbb{Z}/8)^\times \cong V_4$ is not cyclic. No $n < 8$ is a witness, since $(\mathbb{Z}/n)^\times$ is cyclic for every $n \le 7$ by the table [[grp.homs.eg-units-table]]. Other witnesses: $12$ (divisors $1, 2, 3, 4, 6$) and $15$ (divisors $1, 3, 5$).

**Techniques.** None from the registry. Part (a) reads the list of the criterion; part (b) is settled by the first non-cyclic case of the table.

**Where else.** The second argument for part (a), that a homomorphic image of a cyclic group is cyclic, is the first step of Proof B of [[grp.homs.cyclic-unit-groups]]; part (b) asks whether a property of all proper pieces passes to the whole, as [[grp.zoo.false-all-proper-subgroups-cyclic-means-cyclic]] does for subgroups.

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.10 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 10.** The following argument claims that for every $e \ge 2$ the class of $3$ has order $2^{e-1}$ modulo $2^e$, so that $(\mathbb{Z}/2^e)^\times$ is cyclic, generated by $3$. Exactly one step is wrong. Which, and why?

(A) We prove by induction on $k \ge 0$ that $3^{2^k} = 1 + 2^{k+1} u_k$ with $u_k$ odd.
(B) For $k = 0$: $3 = 1 + 2 \cdot 1$, so $u_0 = 1$.
(C) Suppose $3^{2^k} = 1 + 2^{k+1} u_k$ with $u_k$ odd. Squaring, $3^{2^{k+1}} = 1 + 2^{k+2} u_k + 2^{2k+2} u_k^2 = 1 + 2^{k+2}(u_k + 2^k u_k^2)$. As $u_k$ is odd and $2^k u_k^2$ is even, $u_{k+1} = u_k + 2^k u_k^2$ is odd.
(D) With $k = e - 2$: $3^{2^{e-2}} = 1 + 2^{e-1} u_{e-2}$ with $u_{e-2}$ odd, so $3^{2^{e-2}} \not\equiv 1 \pmod{2^e}$. With $k = e - 1$: $3^{2^{e-1}} \equiv 1 \pmod{2^e}$.
(E) So the order of $3$ modulo $2^e$ divides $2^{e-1}$ and does not divide $2^{e-2}$; it is $2^{e-1}$.

<details>
<summary>Solution</summary>

**Answer.** Step (C). For $k = 0$ the number $2^k u_k^2 = u_0^2 = 1$ is odd, not even, so $u_1 = u_0 + u_0^2 = 2$ is even: $3^2 = 9 = 1 + 2^2 \cdot 2$. The claim "$2^k u_k^2$ is even" needs $k \ge 1$.

The algebra of (C) is right, and for $k \ge 1$ the step is valid. So the induction can be repaired by starting at $k = 1$ with the true base $3^2 = 1 + 2^3 \cdot 1$, which shifts every exponent by one: $3^{2^k} = 1 + 2^{k+2} w_k$ with $w_k$ odd for $k \ge 1$, and the argument of (D) and (E) then shows that $3$ has order $2^{e-2}$ modulo $2^e$ for $e \ge 3$ (for $e = 3$ the needed fact that $3^{2^{e-3}} = 3$ is not $1$ modulo $8$ is direct, since the repaired formula starts at $k = 1$). The conclusion is false from $e = 3$ on: $3^2 \equiv 1 \pmod 8$. This is the failure recorded in [[grp.homs.false-two-plus-one-pattern]].

**Techniques.** [[tech.expand-one-plus-nilpotent-binomially]].

**Where else.** The same expansion, done correctly, is the proof of [[grp.homs.powers-near-one]] and Proof B of [[grp.homs.units-mod-power-of-two]]; for matrices it gives the order of a unitriangular matrix ([[grp.sylow.sylow-of-gl]]).

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.11 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 11.** Put the lines in order to prove: *if $n$ is divisible by two different odd primes $p$ and $q$, then $(\mathbb{Z}/n)^\times$ is not cyclic.* Two lines do not belong.

- (A) Write $n = p^a q^b m$ with $a, b \ge 1$ and $m$ coprime to $pq$.
- (B) By the decomposition theorem, $(\mathbb{Z}/n)^\times \cong (\mathbb{Z}/p^a)^\times \times (\mathbb{Z}/q^b)^\times \times (\mathbb{Z}/m)^\times$.
- (C) In each of the first two factors of the product in (B), the class of $-1$ has order $2$, since $p^a \ge 3$ and $q^b \ge 3$.
- (D) So $(-1, 1, 1)$ and $(1, -1, 1)$ are two different elements of order $2$ in the product in (B).
- (E) The isomorphism of (B) carries them back to two different elements of order $2$ in $(\mathbb{Z}/n)^\times$, while a cyclic group has at most one element of order $2$.
- (F) So $(\mathbb{Z}/n)^\times$ is not cyclic.
- (X) Since $p - 1$ and $q - 1$ are even, the orders of the first two factors are even, so $4$ divides $\varphi(n)$.
- (Y) A cyclic group of even order has no element of order $2$.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D, E, F. Lines X and Y do not belong.

Each line uses the one before: B needs the exponents of A, C refers to the factors in B, D is built from C, E transports D and F concludes from E. Line X is true but does not help: $4$ divides $\varphi(n)$ for cyclic groups too, for instance $\varphi(5) = 4$. Line Y is false: a cyclic group of even order has exactly one element of order $2$ ([[grp.foundations.subgroups-of-cyclic]]).

**Techniques.** [[tech.count-elements-by-order]], [[tech.distinguish-by-an-invariant]].

**Where else.** The same count of elements of order $2$ separates $C_4$ from $V_4$ and $C_8$ from $C_2 \times C_4$ ([[grp.homs.eg-telling-groups-apart]]); it is case (ii) of Proof A of [[grp.homs.cyclic-unit-groups]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $p$ be an odd prime and $e \ge 1$. Prove that $-1$ is a square modulo $p^e$ (that is, $x^2 \equiv -1 \pmod{p^e}$ for some integer $x$) if and only if $p \equiv 1 \pmod 4$.

<details>
<summary>Solution</summary>

Let $G = (\mathbb{Z}/p^e)^\times$. By [[grp.homs.units-mod-odd-prime-power]] it is cyclic of order $N = p^{e-1}(p - 1)$. As $p^e \ge 3$, $-1 \not\equiv 1$, and $(-1)^2 = 1$, so $-1$ has order $2$ in $G$; it is the only element of order $2$, because a cyclic group has only one subgroup of order $2$ ([[grp.foundations.subgroups-of-cyclic]]). A solution $x$ of $x^2 \equiv -1$ is coprime to $p$, so it is a unit.

*If $-1$ is a square.* Let $x^2 \equiv -1$. Then $x^4 \equiv 1$ and $x^2 \not\equiv 1$, so the order of $x$ divides $4$ and does not divide $2$: it is $4$. By Lagrange's theorem ([[grp.cosets.lagrange]]) $4$ divides $N = p^{e-1}(p-1)$, and since $p^{e-1}$ is odd, $4$ divides $p - 1$.

*If $p \equiv 1 \pmod 4$.* Then $4$ divides $N$, and the cyclic group $G$ has an element $x$ of order $4$ (if $c$ generates $G$, take $x = c^{N/4}$, of order $4$ by [[grp.foundations.order-of-power]]). Then $x^2$ has order $2$, so $x^2 = -1$, the only element of order $2$. $\blacksquare$

For $p = 2$ the answer is different: $-1$ is a square modulo $2$ but not modulo $4$, since odd squares are $1$ modulo $4$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** The same argument shows that $(\mathbb{Z}/p)^\times$ contains an element of order $d$ exactly when $d$ divides $p - 1$, which is used in [[grp.sylow.order-pq]] to decide when $C_q$ has an automorphism of order $p$; the uniqueness of the element of order $2$ in a cyclic group also drives [[grp.abelian.unique-subgroup-of-order-p-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.13 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 13.** Find every $n \ge 1$ such that every automorphism of $C_n$ is its own inverse.

<details>
<summary>Solution</summary>

**Answer.** Exactly the divisors of $24$: $n = 1, 2, 3, 4, 6, 8, 12, 24$.

By [[grp.homs.aut-of-cyclic]] the condition is that $u^2 \equiv 1 \pmod n$ for every unit $u$. By [[grp.homs.units-mod-n-decomposition]], $(\mathbb{Z}/n)^\times$ is isomorphic to the product of the $(\mathbb{Z}/q)^\times$ over the prime powers $q$ exactly dividing $n$, and an element of a product squares to the identity exactly when every coordinate does. So the condition holds for $n$ exactly when it holds for every such $q$.

- $q = p^a$, $p$ odd: $(\mathbb{Z}/q)^\times$ is cyclic of order $p^{a-1}(p-1)$ ([[grp.homs.units-mod-odd-prime-power]]). If its generator $c$ satisfies $c^2 = 1$, the group has at most $2$ elements, so $p^{a-1}(p - 1) \le 2$, which forces $p = 3$, $a = 1$. Conversely the units modulo $3$ are $1, 2$, and $2^2 = 4 \equiv 1$.
- $q = 2^a$: for $a \le 2$ the group has order at most $2$, so its elements square to $1$. For $a = 3$, all of $1, 3, 5, 7$ square to $1$ modulo $8$. For $a \ge 4$, $5$ has order $2^{a-2} \ge 4$ ([[grp.homs.order-of-one-plus-p]]), so $5^2 \not\equiv 1$.

So $n = 2^a 3^b$ with $a \le 3$ and $b \le 1$, that is, $n$ divides $24$.

**Techniques.** None from the registry. The solution reduces to prime powers through the decomposition and reads each case off the structure theorems.

**Where else.** The same reduction to prime powers is used in Exercise 18 to count square roots of $1$; groups in which every element squares to the identity are abelian ([[grp.foundations.exponent-two-abelian]]), and $(\mathbb{Z}/24)^\times \cong C_2^3$ is the largest of these unit groups.

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.14 form=true-false marking=rule level=3 check=attacked,script -->
**Exercise 14.** True or false? Every finite abelian group of even order is isomorphic to $\operatorname{Aut}(C_n)$ for some $n$. If false, find a witness of the smallest possible order.

<details>
<summary>Solution</summary>

**Answer.** False. The smallest witness is $C_8$.

*Orders $2$, $4$, $6$ are all realised.* The abelian groups of these orders are $C_2$; $C_4$ and $V_4$; and $C_6$ ([[grp.abelian.finite-structure]]; a group of order $6$ that is abelian is $C_2 \times C_3 \cong C_6$ by [[grp.products.crt]]). By [[grp.homs.aut-of-cyclic]] and the table [[grp.homs.eg-units-table]]: $\operatorname{Aut}(C_3) \cong C_2$, $\operatorname{Aut}(C_5) \cong C_4$, $\operatorname{Aut}(C_8) \cong V_4$, $\operatorname{Aut}(C_7) \cong C_6$.

*$C_8$ is not realised.* If $\operatorname{Aut}(C_n) \cong C_8$ then $\varphi(n) = 8$. Write $n = \prod p^{a_p}$. Each factor $p^{a_p - 1}(p - 1)$ of $\varphi(n)$ divides $8$, so $p \in \lbrace 2, 3, 5 \rbrace$ with $a_3, a_5 \le 1$, and checking the four choices of $a_3, a_5$ gives $n \in \lbrace 15, 16, 20, 24, 30 \rbrace$. None of these is in the list of [[grp.homs.cyclic-unit-groups]]: $15$ and $30$ have two odd prime factors, $16 = 2^4$, $20 = 4 \cdot 5$ and $24 = 8 \cdot 3$. So none of the five has a cyclic automorphism group, and $C_8$ is not $\operatorname{Aut}(C_n)$ for any $n$.

Among groups of odd order the statement would fail already for $C_3$, since $\varphi(n)$ is $1$ for $n \le 2$ and even for $n \ge 3$.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** Which groups occur as automorphism groups at all is a harder question; [[grp.homs.false-same-aut-same-group]] shows that the automorphism group forgets most of a group. The search for $\varphi(n) = 8$ is the one in Exercise 8.

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $e \ge 3$. Prove that an odd integer $x$ is a square modulo $2^e$ if and only if $x \equiv 1 \pmod 8$, and that each such $x$ has exactly four square roots modulo $2^e$.

<details>
<summary>Solution</summary>

*Only if.* If $x \equiv y^2 \pmod{2^e}$ with $x$ odd, then $y$ is odd, $y = 2a + 1$, and $y^2 = 4a(a+1) + 1 \equiv 1 \pmod 8$ because $a(a+1)$ is even. As $8$ divides $2^e$, $x \equiv 1 \pmod 8$.

*If.* Let $G = (\mathbb{Z}/2^e)^\times$, $S = \lbrace u^2 : u \in G \rbrace$ and $T = \lbrace u \in G : u \equiv 1 \pmod 8 \rbrace$. The previous paragraph shows $S \subseteq T$. By part 2 of [[grp.homs.units-mod-power-of-two]] every unit is $\pm 5^i$, so $S = \lbrace 5^{2i} \rbrace = \langle 25 \rangle$. Since $5$ has order $2^{e-2}$, which is even, $25 = 5^2$ has order $2^{e-2}/2 = 2^{e-3}$ ([[grp.foundations.order-of-power]]), so $|S| = 2^{e-3}$. The units $1, 9, 17, \dots$ congruent to $1$ modulo $8$ between $1$ and $2^e$ number $2^e / 8 = 2^{e-3}$, so $|T| = 2^{e-3}$. A subset of a finite set of the same size is the whole set: $S = T$.

*Four roots.* Squaring $u \mapsto u^2$ is a homomorphism of the abelian group $G$, with kernel the solutions of $u^2 \equiv 1$, of which there are exactly four (part 3 of [[grp.homs.units-mod-power-of-two]]). Each fibre of a homomorphism over a point of its image is a coset of the kernel ([[grp.homs.fibres-of-homomorphism]]), so each square has exactly four square roots. $\blacksquare$

**Techniques.** [[tech.compare-sizes-to-force-equality]].

**Where else.** The same comparison of sizes identifies the squares modulo an odd prime $p$ as the $(p-1)/2$ units of the subgroup of index $2$ in the cyclic group $(\mathbb{Z}/p)^\times$; it is also the last step of Proof A of [[grp.homs.units-mod-n-decomposition]] and of part 2 of [[grp.homs.units-mod-power-of-two]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.16 form=prove marking=judged level=3 check=attacked -->
**Exercise 16.** Let $n \ge 3$ and let $\Pi$ be the product of all integers $u$ with $1 \le u \le n$ and $\gcd(u, n) = 1$. Prove that $\Pi \equiv -1 \pmod n$ if $n$ is $4$, $p^e$ or $2p^e$ with $p$ an odd prime, and $\Pi \equiv 1 \pmod n$ for every other $n \ge 3$. (For $n$ prime this is Wilson's theorem, $(n-1)! \equiv -1$.)

<details>
<summary>Solution</summary>

Let $G = (\mathbb{Z}/n)^\times$, a finite abelian group; $\Pi$ is the product of its elements. By [[grp.abelian.product-of-all-elements]], this equals the product of the elements of order $2$, and that is the product of all elements of $V = \lbrace x \in G : x^2 = 1 \rbrace$, since $V$ consists of $1$ and the elements of order $2$. $V$ is a subgroup, because $G$ is abelian: $(xy)^2 = x^2 y^2$.

*$n$ in the list.* By [[grp.homs.cyclic-unit-groups]], $G$ is cyclic. As $n \ge 3$, $-1 \not\equiv 1$ has order $2$, and a cyclic group has at most one element of order $2$ ([[grp.foundations.subgroups-of-cyclic]]). So $V = \lbrace 1, -1 \rbrace$ and $\Pi \equiv -1$.

*$n$ not in the list.* By Proof A of [[grp.homs.cyclic-unit-groups]], $G$ has two different elements $v, w$ of order $2$. Then $W = \lbrace 1, v, w, vw \rbrace$ is a subgroup of $V$ of order $4$ (it is closed under products, as each element squares to $1$ and $G$ is abelian; and $vw \ne 1, v, w$ because $v \ne w$ and $v, w \ne 1$). The cosets of $W$ partition $V$ ([[grp.cosets.coset]]). For a coset $xW$ with $x \in V$, the product of its four elements is $x^4 \cdot v \cdot w \cdot vw = x^4 v^2 w^2 = 1$. So the product over $V$, a product of the products over its cosets, is $1$, and $\Pi \equiv 1$. $\blacksquare$

For example, modulo $8$: $1 \cdot 3 \cdot 5 \cdot 7 = 105 = 13 \cdot 8 + 1$; modulo $9$: $1 \cdot 2 \cdot 4 \cdot 5 \cdot 7 \cdot 8 = 2240 = 249 \cdot 9 - 1$.

**Techniques.** None from the registry. The solution quotes the theorem on the product of all elements and splits $V$ into cosets of a four-group.

**Where else.** [[grp.abelian.product-of-all-elements]] pairs each element with its inverse, the move of [[tech.pair-off-with-an-involution]]; the criterion used here is [[grp.homs.cyclic-unit-groups]], so this exercise shows that the product of the units detects whether $(\mathbb{Z}/n)^\times$ is cyclic.

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.17 form=prove marking=judged level=3 check=attacked -->
**Exercise 17.** Let $m, n$ be coprime positive integers. Without computing any group of units, prove that $\operatorname{Aut}(C_{mn}) \cong \operatorname{Aut}(C_m) \times \operatorname{Aut}(C_n)$. Deduce that $(\mathbb{Z}/mn)^\times \cong (\mathbb{Z}/m)^\times \times (\mathbb{Z}/n)^\times$.

<details>
<summary>Solution</summary>

Let $G = C_{mn} = \langle a \rangle$, $M = \langle a^n \rangle$ and $N = \langle a^m \rangle$. By [[grp.foundations.order-of-power]], $a^n$ has order $mn / \gcd(mn, n) = m$ and $a^m$ has order $n$, so $|M| = m$ and $|N| = n$.

*$G$ is the internal direct product of $M$ and $N$.* The order of $M \cap N$ divides $m$ and $n$ ([[grp.cosets.lagrange]]), so it is $1$. Both are normal, as $G$ is abelian, and $MN$ is a subgroup with $|M||N| = mn$ elements (the products $xy$ are distinct, since $xy = x'y'$ gives $x'^{-1}x = y' y^{-1} \in M \cap N$). So $MN = G$, and every $g \in G$ is $xy$ for exactly one $x \in M$, $y \in N$ ([[grp.products.internal-direct-product]]).

*Automorphisms keep $M$ and $N$.* For $f \in \operatorname{Aut}(G)$, $f(M)$ is a subgroup of $G$ of order $m$. A cyclic group has exactly one subgroup of each order dividing its order ([[grp.foundations.subgroups-of-cyclic]]), so $f(M) = M$; likewise $f(N) = N$. So $f$ restricts to automorphisms $f|_M$ of $M$ and $f|_N$ of $N$.

*The restriction map is an isomorphism.* $R(f) = (f|_M, f|_N)$ defines $R \colon \operatorname{Aut}(G) \to \operatorname{Aut}(M) \times \operatorname{Aut}(N)$, and $R(f \circ g) = R(f)R(g)$ because restricting a composite is composing the restrictions. If $R(f)$ is the identity then $f(xy) = f(x)f(y) = xy$ for all $x \in M$, $y \in N$, so $f$ is the identity: $R$ is injective. Given $\alpha \in \operatorname{Aut}(M)$ and $\beta \in \operatorname{Aut}(N)$, define $f(xy) = \alpha(x)\beta(y)$; this is well defined by uniqueness of the factors. It is a homomorphism: $f(xy \cdot x'y') = f(xx' \cdot yy') = \alpha(x)\alpha(x')\beta(y)\beta(y') = f(xy)f(x'y')$, using that $G$ is abelian. The same rule with $\alpha^{-1}, \beta^{-1}$ gives its inverse. So $f \in \operatorname{Aut}(G)$ with $R(f) = (\alpha, \beta)$: $R$ is surjective. Finally $M \cong C_m$ and $N \cong C_n$, and isomorphic groups have isomorphic automorphism groups: if $\theta \colon M \to C_m$ is an isomorphism, $\alpha \mapsto \theta \alpha \theta^{-1}$ is an isomorphism $\operatorname{Aut}(M) \to \operatorname{Aut}(C_m)$, with inverse $\gamma \mapsto \theta^{-1} \gamma \theta$. So $\operatorname{Aut}(G) \cong \operatorname{Aut}(C_m) \times \operatorname{Aut}(C_n)$.

*Deduction.* By [[grp.homs.aut-of-cyclic]], $(\mathbb{Z}/mn)^\times \cong \operatorname{Aut}(C_{mn}) \cong \operatorname{Aut}(C_m) \times \operatorname{Aut}(C_n) \cong (\mathbb{Z}/m)^\times \times (\mathbb{Z}/n)^\times$. Following $[k]$ through: $p_k$ restricts to $x \mapsto x^k$ on $M$ and on $N$, which depends only on $k$ modulo $m$ and modulo $n$; so the composite isomorphism is the reduction map $\rho$ of [[grp.homs.units-mod-n-decomposition]]. $\blacksquare$

**Techniques.** [[tech.recognise-a-product-from-inside]].

**Where else.** That automorphisms keep a subgroup determined by its order is the idea of characteristic subgroups ([[grp.homs.characteristic-subgroup]]); the same splitting proves $\operatorname{Aut}(H \times K) \cong \operatorname{Aut}(H) \times \operatorname{Aut}(K)$ for finite $H$, $K$ of coprime orders, and fails without coprimality ([[grp.homs.false-aut-of-product]]).

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.18 form=explore marking=judged level=4 check=attacked -->
**Exercise 18.** Let $s(n)$ be the number of solutions of $x^2 \equiv 1 \pmod n$ with $0 \le x < n$.

(a) Compute $s(n)$ for $n \le 24$.
(b) Conjecture a formula for $s(n)$ in terms of the factorisation of $n$.
(c) Prove it.
(d) For which $n$ is $s(n) \le 2$? Compare with the list of $n$ for which $(\mathbb{Z}/n)^\times$ is cyclic, and say whether "at most two elements whose square is the identity" implies "cyclic" for finite abelian groups in general.

<details>
<summary>Solution</summary>

(a) $s(n) = 1$ for $n = 1, 2$; $s(n) = 2$ for $n = 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 18, 19, 22, 23$; $s(n) = 4$ for $n = 8, 12, 15, 16, 20, 21$; and $s(24) = 8$.

(b) The table suggests: each odd prime dividing $n$ doubles the count, and the power of $2$ contributes a factor $1$, $2$ or $4$. Conjecture: if $n = 2^a m$ with $m$ odd having $r$ distinct prime divisors, then $s(n) = 2^r t$ with $t = 1$ for $a \le 1$, $t = 2$ for $a = 2$, $t = 4$ for $a \ge 3$. Check: $24 = 8 \cdot 3$ gives $2 \cdot 4 = 8$; $21 = 3 \cdot 7$ gives $4$; $20 = 4 \cdot 5$ gives $2 \cdot 2 = 4$.

(c) A solution of $x^2 \equiv 1 \pmod n$ is a unit, since $x \cdot x \equiv 1$. Let $n = q_1 \cdots q_k$ be the factorisation into prime powers. By [[grp.homs.units-mod-n-decomposition]], $x \mapsto (x \bmod q_i)_i$ is an isomorphism onto the product of the $(\mathbb{Z}/q_i)^\times$, and $x^2 = 1$ exactly when every coordinate squares to $1$. So $s(n) = s(q_1) \cdots s(q_k)$. For an odd prime power $s(p^b) = 2$ (Exercise 4: the solutions are $\pm 1$, which differ as $p^b \ge 3$). For powers of $2$: $s(2) = 1$, $s(4) = 2$ ($1$ and $3$), and $s(2^a) = 4$ for $a \ge 3$ by part 3 of [[grp.homs.units-mod-power-of-two]]. Multiplying gives the formula.

(d) $s(n) \le 2$ exactly when $r + \log_2 t \le 1$: either $r = 0$ and $a \le 2$ ($n = 1, 2, 4$), or $r = 1$ and $a \le 1$ ($n = p^e, 2p^e$). This is exactly the list of [[grp.homs.cyclic-unit-groups]]. So for unit groups, "at most two square roots of $1$" is equivalent to "cyclic": another form of the criterion, close to Proof A. For finite abelian groups in general it is not: $C_3 \times C_3$ has no element of order $2$ at all, so $1$ is the only element whose square is the identity, and it is not cyclic. Unit groups pass the test because every factor $(\mathbb{Z}/q)^\times$ with $q \ge 3$ has even order, so every failure of cyclicity shows up at the prime $2$.

A reader might also find: the solutions other than $\pm 1$ give factorisations, since $x^2 \equiv 1$ with $x \not\equiv \pm 1$ means $n$ divides $(x - 1)(x + 1)$ but neither factor, so $\gcd(x - 1, n)$ is a proper divisor of $n$; and the formula $s(n) = $ product over prime powers holds for $x^k \equiv 1$ with any $k$.

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** Counting solutions of $x^d = e$ is the test for cyclicity in [[grp.foundations.cyclic-by-counting]]; the multiplicativity of $s$ is the same move as the multiplicativity of $\varphi$ ([[grp.foundations.totient-multiplicative]]).

</details>

<!-- unit: kind=exercise id=x.grp.homs.aut-of-cyclic.19 form=prove marking=judged level=4 check=attacked -->
**Exercise 19.** Let $p$ be an odd prime and $g$ a primitive root modulo $p$. (a) Prove that exactly $p - 1$ of the $p$ integers $g + tp$, $0 \le t \le p - 1$, are primitive roots modulo $p^2$. (b) Deduce the number of primitive roots between $1$ and $p^2$ that are coprime to $p$, and check that it equals the number of generators of a cyclic group of order $\varphi(p^2)$.

<details>
<summary>Solution</summary>

(a) Let $c = g + tp$. It is a primitive root modulo $p$, since $c \equiv g$. Its order modulo $p^2$ is a multiple of $p - 1$ (reduction modulo $p$ is a homomorphism and [[grp.homs.order-of-image-element]]) and divides $p(p - 1)$ ([[grp.cosets.lagrange]]), so it is $p - 1$ or $p(p-1)$; it is $p - 1$ exactly when $c^{p-1} \equiv 1 \pmod{p^2}$. Expand by the binomial theorem; the terms with $(tp)^i$, $i \ge 2$, are divisible by $p^2$:

$$c^{p-1} \equiv g^{p-1} + (p-1) g^{p-2} tp \equiv g^{p-1} - t p\, g^{p-2} \pmod{p^2} .$$

By Fermat ([[grp.cosets.fermat-euler]]) $g^{p-1} = 1 + ps$ for an integer $s$. So $c^{p-1} \equiv 1 + p(s - t g^{p-2}) \pmod{p^2}$, and this is $1$ exactly when $p$ divides $s - t g^{p-2}$, that is $t \equiv s \cdot (g^{p-2})^{-1} \pmod p$, where the inverse exists because $p \nmid g$. Exactly one $t$ with $0 \le t \le p - 1$ satisfies this. So exactly $p - 1$ of the $p$ lifts are primitive roots modulo $p^2$.

(b) Every primitive root modulo $p^2$ reduces to a primitive root modulo $p$, because reduction $(\mathbb{Z}/p^2)^\times \to (\mathbb{Z}/p)^\times$ is a surjective homomorphism (an integer prime to $p$ is a unit for both), and a surjective homomorphism carries a generator to a generator. The residues modulo $p^2$ that reduce to a given class modulo $p$ are its $p$ lifts $g + tp$. There are $\varphi(p - 1)$ primitive roots modulo $p$ (the generators of a cyclic group of order $p - 1$, [[grp.foundations.generators-of-cyclic]]), and each has $p - 1$ lifts that are primitive roots modulo $p^2$, by (a). So there are $(p - 1)\varphi(p - 1)$ primitive roots modulo $p^2$. A cyclic group of order $\varphi(p^2) = p(p-1)$ has $\varphi(p(p-1)) = \varphi(p)\varphi(p-1) = (p-1)\varphi(p-1)$ generators, using $\gcd(p, p-1) = 1$ ([[grp.homs.units-mod-n-decomposition]]). The two counts agree. $\blacksquare$

For $p = 5$, $g = 2$: the lifts are $2, 7, 12, 17, 22$, and all but $7$ are primitive roots modulo $25$; there are $4 \cdot \varphi(4) = 8$ primitive roots modulo $25$ in all.

**Techniques.** [[tech.expand-one-plus-nilpotent-binomially]].

**Where else.** The same expansion proves the second claim of part 3 of [[grp.homs.units-mod-odd-prime-power]], which is the case of (a) saying at least one of $t = 0, 1$ works; counting generators of a cyclic group by $\varphi$ is [[grp.foundations.generators-of-cyclic]].

</details>

## Techniques in this lesson

**[[tech.pin-down-a-map-by-generator-images]]: an automorphism of a cyclic group is fixed by the image of a generator.** Used in the opening pair (an automorphism of $\mathbb{Z}/n$ is $\mu_{f(1)}$) and in Proof B of [[grp.homs.aut-of-cyclic]], which turns automorphisms into generators. Where else: [[grp.homs.aut-of-v4]], [[grp.homs.aut-of-s3]], [[grp.zoo.dn-automorphisms]].

**[[tech.bezout-on-exponents]]: an exponent coprime to the order is invertible.** Used in Proof A of [[grp.homs.aut-of-cyclic]], where $sk + tn = 1$ gives the inverse power map $p_s$. Where else: [[grp.foundations.order-of-power]]; [[grp.foundations.commuting-coprime-orders]].

**[[tech.map-into-a-product-by-components]]: give a homomorphism into a product by its components.** Used in Proof A of [[grp.homs.units-mod-n-decomposition]], whose components are the reductions modulo each $m_i$ and whose kernel is the intersection of their kernels. Where else: [[grp.homs.quotient-of-product]]; [[grp.products.crt]].

**[[tech.compare-sizes-to-force-equality]]: prove one inclusion or injectivity, and let the count do the rest.** Used in Proof A of the decomposition (an injective map from $\mathbb{Z}/n$ to a product of the same size), in part 2 of Proof A on powers of $2$ ($2^{e-1}$ distinct units $\pm 5^i$), and in Exercise 15 (squares inside the units $\equiv 1 \bmod 8$, of the same size). Where else: Proof B of [[grp.homs.aut-of-cyclic]] (a surjection of a finite set to itself); [[grp.homs.aut-of-s3]].

**[[tech.expand-one-plus-nilpotent-binomially]]: expand a power of $1$ plus a multiple of $p$ by the binomial theorem, keeping the terms that survive modulo the next power of $p$.** Used in [[grp.homs.powers-near-one]], in Proof B of [[grp.homs.units-mod-odd-prime-power]] (the lifts $g$ and $g + p$), in Exercise 10 (the flawed step is in such an expansion) and in Exercise 19. In Proof B and in Exercise 19 the base is $g + tp$ rather than $1$ plus a multiple of $p$; modulo $p^2$ it is $g(1 + tpg')$ with $g'$ an inverse of $g$ modulo $p^2$, so $(g + tp)^{p-1} \equiv g^{p-1}(1 + tpg')^{p-1}$ and the expansion written there is this move with the factor $g^{p-1}$ carried along. Where else: [[grp.sylow.sylow-of-gl]], for unitriangular matrices.

**[[tech.strengthen-the-statement-to-induct]]: carry the exact power through the induction.** Used in [[grp.homs.powers-near-one]]. The order needs a lower bound, $x^{p^k} \not\equiv 1 \pmod{p^{j+k+1}}$, and that alone does not carry the step: knowing that $y \not\equiv 1$ says nothing about $y^p$. The upper bound alone, $x^{p^k} \equiv 1 \pmod{p^{j+k}}$, does carry the step by the same expansion, but gives no lower bound for the order. The induction carries both at once, as $x^{p^k} = 1 + p^{j+k} u_k$ with $p \nmid u_k$. Where else: [[grp.abelian.p-group-product-of-cyclics]].

**[[tech.compute-order-as-lcm]]: the order of a product of commuting elements.** Used in Proof A of [[grp.homs.units-mod-odd-prime-power]] (orders $p - 1$ and $p^{e-1}$, coprime) and in Exercise 7. Where else: [[grp.permutations.order-from-cycle-type]]; [[grp.products.order-in-product]].

**[[tech.count-elements-by-order]]: count the solutions of $x^d = e$.** Used in Proof A of [[grp.homs.cyclic-unit-groups]] and Proof A of [[grp.homs.units-mod-power-of-two]] (too many elements of order $2$ for a cyclic group), and in Exercises 11 and 12. Where else: [[grp.foundations.cyclic-by-counting]]; [[grp.abelian.finite-subgroup-of-field-cyclic]].

**[[tech.distinguish-by-an-invariant]]: tell a group from a cyclic group by an invariant.** Used in Proof A of [[grp.homs.cyclic-unit-groups]] (the number of elements of order $2$), in Proof B on powers of $2$ (the exponent) and in Exercises 11 and 14. Where else: [[grp.homs.eg-telling-groups-apart]]; [[grp.homs.false-same-order-isomorphic]].

**[[tech.recognise-a-product-from-inside]]: find two subgroups meeting only in the identity whose product is the group.** Used in Proof A of [[grp.homs.units-mod-power-of-two]] ($\langle -1 \rangle$ and $\langle 5 \rangle$) and in Exercise 17 ($C_{mn}$ as $M \times N$). Where else: [[grp.products.internal-direct-product]]; [[grp.products.eg-units-mod-8-and-15]].

**[[tech.tabulate-and-guess]]: compute a run of cases and look for the pattern.** Used in Exercise 18 and in the table [[grp.homs.eg-units-table]], whose non-cyclic rows suggest the criterion. Where else: [[grp.homs.eg-out-small-groups]].

**[[tech.drop-a-hypothesis]]: remove one hypothesis and look for a witness.** Used for the false neighbours: cyclicity ([[grp.homs.false-aut-of-abelian-is-units]]), coprimality ([[grp.homs.false-decomposition-without-coprime]]), oddness of $p$ ([[grp.homs.false-two-plus-one-pattern]]), and the condition modulo $p^2$ ([[grp.homs.false-primitive-root-lifts]]). Where else: [[grp.homs.false-third-without-containment]].

Exercises 1 to 6, 8, 9, 13 and 16 use none of these techniques. Each says so in its solution, with what it does instead.

## Connections

- **What the lesson uses.** The list of endomorphisms of a cyclic group and their composition rule ([[grp.homs.homs-between-cyclic]]), the units modulo $n$ as a group of order $\varphi(n)$ ([[grp.foundations.units-mod-n-form-a-group]]), orders of powers and of products of commuting elements ([[grp.foundations.order-of-power]], [[grp.foundations.commuting-coprime-orders]]), Lagrange's and Fermat's theorems ([[grp.cosets.lagrange]], [[grp.cosets.fermat-euler]]), and direct products ([[grp.products.direct-product]], [[grp.products.internal-direct-product]], [[grp.products.order-in-product]], [[grp.products.crt]]). The one deep result from another cluster on which the main theorems depend is the existence of a primitive root modulo a prime ([[grp.abelian.finite-subgroup-of-field-cyclic]]); two more from that cluster, the product of all elements of a finite abelian group ([[grp.abelian.product-of-all-elements]]) and the structure of finite abelian groups ([[grp.abelian.finite-structure]]), are used only in exercises. The arithmetic is elementary: Bezout, Euclid's lemma and the binomial theorem.
- **What it is the same as elsewhere.** [[grp.zoo.cn-automorphisms]] states the main theorem for $\mathbb{Z}/n$; the zoo plans the structure of the unit groups as data ([[grp.zoo.units-mod-n]], [[grp.zoo.units-mod-n-cyclic-criterion]]), and the cluster on products plans the two-factor case of the decomposition ([[grp.products.crt-units]]). The decomposition is the Chinese remainder theorem for rings restricted to units; the group-theoretic form for the additive groups is [[grp.products.crt]].
- **What uses it.** Every construction that needs an automorphism of a cyclic group of a given order: the non-abelian groups of order $pq$ exist exactly when $p$ divides $q - 1$ ([[grp.sylow.order-pq]]); the metacyclic groups $\langle a, b \mid a^m, b^n, bab^{-1} = a^t \rangle$ need $t^n \equiv 1 \pmod m$ ([[grp.free.metacyclic-by-generators]]); the holomorph of $C_n$ has order $n\varphi(n)$ ([[grp.products.holomorph-of-cyclic]]); for $n \ge 3$, $\operatorname{Aut}(D_n)$ has order $n\varphi(n)$ ([[grp.zoo.dn-automorphisms]]; for $n = 2$, $D_2 \cong V_4$ has six automorphisms, not $2\varphi(2) = 2$). Through the N/C theorem ([[grp.homs.n-over-c]]), a cyclic subgroup $H$ has $N_G(H)/C_G(H)$ embedded in the abelian group $\operatorname{Aut}(H)$; for a cyclic normal $H$ this quotient is $G/C_G(H)$.
- **What it contrasts with.** The prime $2$ against odd primes: the binomial estimate of [[grp.homs.powers-near-one]] loses a factor at $p = 2$, $j = 1$, and that one fact is why $(\mathbb{Z}/2^e)^\times$ stops being cyclic at $e = 3$. Non-cyclic groups against cyclic ones: for $V_4$ the automorphism group is non-abelian ([[grp.homs.aut-of-v4]]), while $\operatorname{Aut}(C_n)$ is always abelian.
- **What it is easily confused with.** The additive group $\mathbb{Z}/n$, always cyclic, against the multiplicative group $(\mathbb{Z}/n)^\times$, cyclic only for the listed $n$; and the coprimality of $m$ and $n$, which splits $(\mathbb{Z}/mn)^\times$, against the coprimality of $\varphi(m)$ and $\varphi(n)$, which is what cyclicity needs. Each confusion is a false statement above with a witness.
- **No connection was looked for** outside group theory and elementary number theory, beyond the remark in the comparison of the decomposition proofs about rings with comaximal ideals.

## Check record

**Written** on 5 December 2026.

**Attack, round 1 (5 December 2026).** An independent agent, given only this file, read the whole lesson and re-derived by hand every proof (the main theorem, both proofs of the decomposition, the lemma on powers near $1$, the theorem on orders, both proofs for odd prime powers, both for powers of $2$, both of the criterion) and every exercise solution, checking the induction bases and the cases $p = 2$, $j = 1$, $e = j$ and $n = 1, 2, 4$. With throwaway scripts it recomputed the table for $n \le 20$, the examples modulo $25$ and $32$, every witness of the false statements, the answers to Exercises 2, 5, 6, 7, 8, 13, 15, 18(a) and 19 on ranges, and the criterion with the generalised Wilson theorem for $n < 400$. It found every number, answer and witness right and no false step in any proof. It raised fifteen objections, about commentary, how some exercises are posed, warrants and wording: one `error`, four `gap`, four `unclear`, six `nit`. Each was re-derived before acting, and each was found right. All fifteen were fixed by changes to the text, objection 13 only in part, with the rest of it answered; objections 1, 4, 8, 9 and part of 13 were fixed outside the units, in the Techniques and Connections sections, the front matter and the opening paragraph. None is open, and no unit is disputed. Every unit of the lesson was examined in this round, so every unit is marked `attacked`; the units changed now are listed for the next round.

1. **Techniques section, entry for [[tech.strengthen-the-statement-to-induct]], error.** It said that proving only $x^{p^k} \equiv 1 \pmod{p^{j+k}}$ "would not carry the step". That is false: if $y = 1 + p^m v$ with $m \ge 1$, the expansion gives $y^p \equiv 1 \pmod{p^{m+1}}$ for every integer $v$, so the weak statement proves itself by induction; the condition $p \nmid u_k$ is needed only for the lower bound that gives the order. *Fixed:* the entry now says that the lower bound alone, $x^{p^k} \not\equiv 1 \pmod{p^{j+k+1}}$, does not carry the step (that $y \not\equiv 1$ says nothing about $y^p$), that the upper bound alone carries it but gives no lower bound, and that the induction carries both at once as $p \nmid u_k$. The tag stays, as the registry's move is exactly this: a statement stronger than the one needed, so that the hypothesis carries the step.
2. **`x.grp.homs.aut-of-cyclic.07`, gap.** Part (a), marked `rule`, asked for "a direct product of cyclic groups", which has many correct answers ($C_2 \times C_2 \times C_6 \times C_4$, $C_2^3 \times C_{12}$, $C_2^3 \times C_3 \times C_4$), so a rule had no single target. *Fixed:* (a) now asks for cyclic factors of prime-power order; the answer is $C_2 \times C_2 \times C_2 \times C_3 \times C_4$ in any order, and the solution splits $C_6 \cong C_2 \times C_3$ ([[grp.products.crt]]) and cites the uniqueness of the prime-power orders ([[grp.abelian.finite-structure]], added to that entry's reason in `assumes`), naming the other forms as the same group. The script asserts that all three forms have the element-order profile of $(\mathbb{Z}/360)^\times$.
3. **`x.grp.homs.aut-of-cyclic.17`, gap.** The statement said "by restricting each automorphism of $C_{mn}$ to two suitable subgroups", which gives away the method ([[tech.recognise-a-product-from-inside]] and the characteristic-subgroup step); FORMAT section 5 forbids naming the technique in a statement. *Fixed:* the clause is deleted. The comparison after the proofs of [[grp.homs.units-mod-n-decomposition]] (inside unit `grp.homs.units-mod-n-decomposition.proof-build-the-preimage`) gave the same method away before the exercise, and now says only that Exercise 17 asks for a third route through the automorphisms of $C_{mn}$.
4. **Connections, "What uses it", gap.** "$\operatorname{Aut}(D_n)$ has order $n\varphi(n)$" fails for $n = 2$: $D_2 \cong V_4$ has six automorphisms, not $2\varphi(2) = 2$. *Fixed:* the bullet now says "for $n \ge 3$" and gives the case $n = 2$.
5. **`grp.homs.false-primitive-root-lifts`, unclear.** "The smallest witness" did not say what is minimised; ordered by $g$, the paragraph's own second witness $7$ (for $p = 5$) is smaller than $8$, and $g = -1$ smaller still. *Fixed:* the witness is now "the witness with the least modulus", with the reason ($3$ is the least odd prime, and the smaller positive primitive roots $2$ and $5$ modulo $3$ are primitive roots modulo $9$, with their powers listed), and $7$ modulo $25$ is called "a smaller $g$ but a larger modulus". No claim is made about the least $g$ over all primes, which no finite search settles. The script asserts the new claims.
6. **`grp.homs.units-mod-power-of-two.proof-repeated-squaring`, unclear.** The *Idea* said "$2^{e-2}$ squarings" where $e - 2$ squarings (giving $u^{2^{e-2}}$) are meant, "within $8$ of $1$" where "$1$ modulo $8$" is meant, and "doubles the power of $2$" where the exponent rises by one. *Fixed:* "Squaring an odd number makes it $1$ modulo $8$, and each further squaring raises by at least one the exponent of the power of $2$ dividing the number minus $1$. So $e - 2$ squarings, that is the power $u^{2^{e-2}}$, reach $1$ modulo $2^e$." ("At least" because the proof tracks only a divisibility, the integer $x_k$ may be even, and the number may be $1$ itself; this parenthesis was corrected in round 2, objection 13.)
7. **`x.grp.homs.aut-of-cyclic.10`, nit.** The repaired induction holds for $k \ge 1$, and for $e = 3$ the argument of (D) and (E) needs $3^{2^0} \not\equiv 1 \pmod 8$, outside that range. *Fixed:* the solution says that for $e = 3$ this fact is direct, since the repaired formula starts at $k = 1$.
8. **`grp.homs.false-aut-of-abelian-is-units` and the front matter, gap.** The witness rests on [[grp.homs.aut-of-v4]], which was not in `assumes`; the Connections section also uses that $\operatorname{Aut}(V_4)$ is not abelian. *Fixed:* [[grp.homs.aut-of-v4]] is in `assumes` with that reason. The unit's text is unchanged; the script already asserts the six automorphisms by brute force.
9. **Connections, "What the lesson uses", unclear.** It said the lesson uses "one result from another cluster that is not proved here", while `assumes` lists further results of grp.products and grp.abelian used without proof. *Fixed:* the bullet now names the four results on direct products, says that the existence of a primitive root modulo a prime is the one deep result from another cluster on which the main theorems depend, and names the two grp.abelian results used only in exercises. ([[grp.homs.fibres-of-homomorphism]], also listed by the attacker, is in this cluster.)
10. **`grp.homs.cyclic-unit-groups.proof-coprime-cyclic-factors` (the comparison of the two proofs), nit.** It said Proof A's naming of the offending elements "is what Exercises 16 and 18 need"; Exercise 18 counts square roots through the decomposition instead. *Fixed:* "which is what Exercise 16 needs; Exercise 18 turns the same count into a formula."
11. **`grp.homs.units-mod-n-decomposition`, nit.** The remark said pairwise coprimality is used for injectivity; both proofs also use it for surjectivity (Proof A through fact (i) for $\sigma$, Proof B through $\gcd(M_i, m_i) = 1$). *Fixed:* "is used for injectivity, and in both proofs below also for surjectivity".
12. **`x.grp.homs.aut-of-cyclic.04`, unclear.** *Where else* said the same divisibility step proves that a quadratic over a field has at most two roots; step (2) is about $x^2 - 1$ modulo prime powers and does not prove the general bound. *Fixed:* it now says that over a field the analogous step, that a product is zero only when a factor is, shows that $x^2 = 1$ has only the roots $\pm 1$, an instance of the bound used in [[grp.abelian.finite-subgroup-of-field-cyclic]].
13. **Notation across the lesson (opening paragraph, the lemma, Exercises 11 and 18), nit.** $p_k$ is a power map while $p$ is a prime; $e$ is both the identity and an exponent; $q$ is a prime power in the proofs and a prime in Exercise 11. *Fixed in part:* the opening paragraph now states the conventions ($p_k$ with a subscript is always a power map, a bare $p$ a prime; $e$ is the identity of $C_n$ and of abstract groups and an exponent in $p^e$; the identity of a group of units is written $1$), and Exercise 18(d), the one unit where $e$ appeared in both senses, now says "elements whose square is the identity". *Answered* for the rest: $p_k$ is the cluster's name for power maps from lesson 01 on, so renaming it here would break agreement with the lessons this one cites; within each unit $q$ has one meaning, and each unit says what it is.
14. **`grp.homs.units-mod-n-decomposition.proof-injective-then-count`, nit.** The induction step of fact (i) ended "$M m_r = n$ divides $x$", but fact (i) is stated for any pairwise coprime list. *Fixed:* "$M m_r = m_1 \cdots m_r$ divides $x$".
15. **`grp.homs.units-mod-power-of-two.proof-split-off-minus-one`, nit.** "It meets $\langle 5 \rangle$ only in $1$" had no stated reason. *Fixed:* "(every power of $5$ is $1$ modulo $4$ and $-1$ is not)".

**Attack, round 2 (5 December 2026).** An independent agent, given only this file, re-derived by hand the twelve units changed in round 1 and the units that had an `error` or `gap` objection: [[grp.homs.units-mod-n-decomposition]] and both its proofs (fact (i) with the base $r = 1$, fact (ii), the counting step, the idempotents $E_i$, the cases $m_i = 1$ and $r = 1$), [[grp.homs.powers-near-one]] (the empty middle sum for $p = 2$, the bound $(p-1)j \ge 2$, the induction with $j + k$ for $j$), both proofs on powers of $2$ (the bases $e = 3$, $k = 1$ and the identification of $5^{2^{e-3}}$ with $2^{e-1} + 1$), Proof B of the criterion (including $n = 1$ and the exclusion of $2^e$, $e \ge 3$), the false statements on lifting primitive roots and on automorphisms of abelian groups, Exercises 4, 7, 10, 17 and 18, the opening paragraph, every `assumes` reason, the seven front-matter connections, and the Techniques and Connections sections. With a throwaway script it recomputed $s(n)$ for $n \le 24$ and the formula of Exercise 18(b) for $n < 3000$, the data of Exercise 7 for $n = 360$, the witnesses for primitive roots, the orders of $3$ modulo $2^e$, the idempotents $E_i$, and the square roots of $1$ modulo $2^e$ for $e \le 11$; all were right. It found no false step in any proof and no wrong answer, and checked that each round-1 fix says what this record claims. It raised thirteen objections, about wording, warrants and record-keeping: one `unclear`, twelve `nit`, no `error` and no `gap`. Each was re-derived before acting, and each was found right. All thirteen were fixed by changes to the text; none was only answered, none is open, and no unit is disputed. Objections 7, 8, 9, 12 and 13 were fixed outside the units (the opening paragraph, the front matter, the Techniques and Connections sections, and this record). The six units changed in this round were examined before the change and were changed in direct answer to an objection on them, so they keep the mark `attacked`; they are listed for any later round.

1. **`x.grp.homs.aut-of-cyclic.07`, nit.** Part (c) first used three coordinates, in $(\mathbb{Z}/8)^\times$, $(\mathbb{Z}/9)^\times$ and $(\mathbb{Z}/5)^\times$, then spoke of "coordinates of orders $1$, $1$, $6$, $4$", four of them, silently switching to the split $C_2 \times C_2 \times C_6 \times C_4$. *Fixed:* "an element whose coordinates in $(\mathbb{Z}/8)^\times$, $(\mathbb{Z}/9)^\times$, $(\mathbb{Z}/5)^\times$ have orders $1$, $6$, $4$ ... has order $\operatorname{lcm}(1, 6, 4) = 12$", with the unit $137$ as an instance. The script asserts the coordinates and order of $137$.
2. **`x.grp.homs.aut-of-cyclic.07` (b) and `grp.homs.units-mod-power-of-two.proof-split-off-minus-one` (part 3), nit.** Both counted square roots of $1$ only inside the unit group without saying that every integer solution of $x^2 \equiv 1$ is a unit; and the rule-marked count of 7(b) did not say what counts as a solution. *Fixed:* 7(b) now asks for solutions with $0 \le x < 360$, and its solution and part 3 of Proof A both say that a solution is a unit since $x \cdot x \equiv 1$. The script asserts that all sixteen solutions below $360$ are units.
3. **`grp.homs.false-primitive-root-lifts`, unclear (round-1 objection 5 resolved only in part).** "The witness with the least modulus" still named one witness where there are many: for $p = 3$ every $g \equiv 8 \pmod 9$ is one, and so is $g = -1$. *Fixed:* "For the least modulus, $p = 3$, the witnesses are exactly the $g \equiv 8 \equiv -1 \pmod 9$, and $8$ is the least positive one", with the reason (the primitive roots modulo $3$ are $g \equiv 2, 5, 8 \pmod 9$, and $2$, $5$ are primitive roots modulo $9$). The script asserts the characterisation for $-50 \le g \le 50$.
4. **`grp.homs.false-primitive-root-lifts`, nit.** *Where the argument fails* gave no warrant for "a multiple of $p - 1$ dividing $p(p-1)$". *Fixed:* it cites [[grp.homs.order-of-image-element]] applied to reduction modulo $p$, and [[grp.cosets.lagrange]], as Exercise 19(a) does.
5. **`grp.homs.false-aut-of-abelian-is-units`, nit.** "An automorphism may move its two generators independently" was inaccurate: the images must be two distinct non-identity elements. *Fixed:* "an automorphism may send its two generators to any two distinct non-identity elements, $3 \cdot 2 = 6$ choices, while a power map ... leaves only the identity map and the trivial map". The script asserts that the pairs of images are exactly the six ordered pairs of distinct non-identity elements.
6. **`grp.homs.units-mod-power-of-two.proof-split-off-minus-one`, nit.** The proof uses that $g^k = 1$ exactly when the order of $g$ divides $k$ (parts 2 and 3), but [[grp.foundations.order-of-element]] was not in its *Uses*. *Fixed:* added.
7. **`grp.homs.units-mod-power-of-two.proof-repeated-squaring`, nit.** "Let $u = 1 + 2a$" reuses $a$, which the opening fixes as the generator of $C_n$; Exercise 18 does the same with $n = 2^a m$, and so do other units ($2^a$, $p^a$). *Fixed* in the opening paragraph, which lists the letters with two meanings: $a$ is the generator of $C_n$ only in the units that speak of $C_n$, and elsewhere an ordinary integer introduced where it is used. No unit was renamed, since the same use of $a$ runs through several units and each introduces it.
8. **Front matter, `assumes` entry for [[grp.homs.hom-preserves-structure]], nit.** The reason named only Proof B of the main theorem; Proof B of the criterion also cites it, for the image of a cyclic group. *Fixed:* the reason now names both.
9. **Techniques section, entry for [[tech.expand-one-plus-nilpotent-binomially]], nit.** The entry described the move as expanding a power of $1$ plus a multiple of $p$, but credited Proof B on odd prime powers and Exercise 19, which expand $(g + tp)^{p-1}$. *Fixed:* the entry now says that there the base is $g + tp$, which is $g(1 + tpg')$ modulo $p^2$ with $g'$ an inverse of $g$ modulo $p^2$, so the expansion is this move with the factor $g^{p-1}$ carried along. The tag stays, as the registry's cue is the order of a unit congruent to $1$ modulo $p$.
10. **`x.grp.homs.aut-of-cyclic.17`, nit.** "As $M \cong C_m$ and $N \cong C_n$, $\operatorname{Aut}(G) \cong \operatorname{Aut}(C_m) \times \operatorname{Aut}(C_n)$" used without saying so that isomorphic groups have isomorphic automorphism groups. *Fixed:* the solution now says it, with the conjugation $\alpha \mapsto \theta \alpha \theta^{-1}$ and its inverse.
11. **`x.grp.homs.aut-of-cyclic.18` (d), nit.** "So $s = 1$" applied $s$, defined for integers, to a group. *Fixed:* "so $1$ is the only element whose square is the identity".
12. **Connections, "What uses it", nit.** "A cyclic normal subgroup $H$ has $N_G(H)/C_G(H)$ embedded in $\operatorname{Aut}(H)$": for normal $H$, $N_G(H) = G$, and the N/C theorem needs no normality. *Fixed:* "a cyclic subgroup $H$ has $N_G(H)/C_G(H)$ embedded in the abelian group $\operatorname{Aut}(H)$; for a cyclic normal $H$ this quotient is $G/C_G(H)$."
13. **Check record, nit.** (a) It said "objections 1, 4, 8 and 9 were fixed outside the units", but objection 13 was also fixed partly outside, in the opening paragraph. (b) The parenthesis on objection 6 gave the wrong reason for "at least": for $y \equiv 1 \pmod 4$, $y \ne 1$, the exponent of $2$ in $y^2 - 1$ is exactly one more than in $y - 1$, since $y + 1$ contributes exactly one factor $2$, so after the first squaring "at least" is needed only because the proof tracks a divisibility and the number may be $1$. *Fixed:* both sentences of the round-1 record are corrected. The lesson text was right.

**Script.** `checks/aut_of_cyclic.py` asserts the concrete claims of: the opening pair (all automorphisms of $\mathbb{Z}/5$ and $\mathbb{Z}/8$ by brute force over bijections, the maps listed, the powers of doubling, the squares and the product $\mu_3 \circ \mu_5$); the definition of a primitive root (its three examples); the table of units for $n \le 20$ (each $\varphi(n)$, cyclicity, each pair of generators giving an internal direct product of the stated orders, and the element-order profile matching the stated product of cyclic groups); the examples modulo $25$ and $32$; every witness of the six false statements, including the smallest witnesses claimed ($8$ and $15$ for the automorphism group, $8$ modulo $9$ and $14$ modulo $29$ for primitive roots); and the answers to Exercises 1, 2, 5, 7 (from round 1 also the prime-power form of part (a) and the two other forms named in the solution), 8, 13 and 14; and, from round 1, the reason given for the least-modulus witness of [[grp.homs.false-primitive-root-lifts]]; from round 2, the witnesses for $p = 3$ as the $g \equiv 8 \pmod 9$, the six pairs of generator images in $V_4$, and the new claims of Exercise 7 (sixteen solutions below $360$, all units, and the unit $137$ of order $12$). It also checks instances only, which do not earn the mark `script`: the main theorem by brute force for $n \le 8$ and by power maps for $n \le 60$; the decomposition for $n \le 300$; the lemma on powers near $1$ for small $p$, $j$, $u$, $k$; the orders of $1 + p$ and of $5$; both constructions of primitive roots for odd primes below $60$; the structure modulo $2^e$ for $e \le 12$; the criterion for $n \le 1500$; and the claims of Exercises 3, 4, 6, 9, 10, 12, 15, 16, 18 and 19 on ranges of their parameters.

**Marks.** A unit is marked `script` only where the script asserts every concrete claim in it; the instances listed above do not earn the mark. Every unit was examined in round 1, so every unit is marked `attacked`. The twelve units changed in round 1 were changed in direct answer to its objections, and round 2 re-examined them. The six units changed in round 2 were examined in that round and changed in direct answer to its objections, so they keep the mark `attacked`; no later round has re-examined them.
