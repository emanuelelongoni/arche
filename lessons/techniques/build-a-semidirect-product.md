---
id: lesson.tech.build-a-semidirect-product
title: Build a group as a semidirect product
technique: tech.build-a-semidirect-product
state: draft
near:
  - tech.classify-actions-up-to-equivalence
  - tech.realise-inside-a-concrete-group
  - tech.define-on-generators-and-check-relations
checks:
  scripts: [checks/build-a-semidirect-product.py]
  attack: {date: 2026-12-10, objections: 5, open: 0, note: "first mathematical attack with SageMath"}
---

# Build a group as a semidirect product

Notation used throughout. For groups $N$ and $H$ and a homomorphism $f \colon H \to \operatorname{Aut}(N)$, the semidirect product $N \rtimes_f H$ is the set of pairs $(n, h)$ with the product

$$(n, h)(m, k) = (n \cdot f(h)(m),\ hk)$$

([[grp.products.semidirect-product]]). When $N$ is written additively the first coordinate is $n + f(h)(m)$. The subscript $f$ is dropped when the action has been named. $\mathbb{Z}/m$ is the additive group of integers modulo $m$, and for an integer $t$ coprime to $m$, $\mu_t$ is the automorphism $x \mapsto tx$ of $\mathbb{Z}/m$; every automorphism of $\mathbb{Z}/m$ is one of these, and $\mu_s \mu_t = \mu_{st}$ ([[grp.homs.aut-of-cyclic]]). The cyclic group $C_k$ is written $\langle b \rangle$, or as $\mathbb{Z}/k$ when it is convenient to name its elements $0, 1, \dots, k - 1$. $(\mathbb{Z}/p)^2$ is the additive group of column vectors of length $2$ over the field $\mathbb{F}_p$, and its automorphisms are the invertible $2 \times 2$ matrices over $\mathbb{F}_p$ ([[grp.pgroups.elementary-abelian]]). $D_n$ is the dihedral group of order $2n$, $\mathrm{Dic}_n$ the dicyclic group of order $4n$ ([[grp.zoo.dicn]]), and $F_{20}$ the Frobenius group of order $20$ ([[grp.zoo.f20]]).

Four facts about $G = N \rtimes_f H$ are used again and again ([[grp.products.semidirect-product-is-a-group]], [[grp.products.semidirect-structure]], [[grp.products.semidirect-abelian-iff]], [[grp.products.semidirect-inverse-and-powers]]).

- $G$ is a group with $|N||H|$ elements.
- $\hat N = \lbrace (n, e) \rbrace$ is a normal subgroup isomorphic to $N$; $\hat H = \lbrace (e, h) \rbrace$ is a subgroup isomorphic to $H$ with $\hat N \cap \hat H$ trivial; $G / \hat N$ is isomorphic to $H$; and conjugation by $(e, h)$ acts on $\hat N$ as $f(h)$.
- $G$ is abelian exactly when $N$ and $H$ are abelian and $f$ is trivial.
- $(n, h)^k = \big(n \cdot f(h)(n) \cdot f(h^2)(n) \cdots f(h^{k-1})(n),\ h^k\big)$.

## Three problems first

Try each problem before opening its solution.

**Problem 1** (from [[grp.sylow.order-pq]]). Is there a non-abelian group of order $55$?

<details>
<summary>Solution</summary>

Yes.

$55 = 11 \times 5$. Try $N = \mathbb{Z}/11$ and $H = C_5 = \langle b \rangle$. A homomorphism $f \colon C_5 \to \operatorname{Aut}(\mathbb{Z}/11)$ is fixed by $f(b) = \mu_t$, and it exists exactly when $\mu_t^5 = \mu_{t^5}$ is the identity, that is, when $t^5 \equiv 1 \pmod{11}$ (one relator, $b^5$). The powers of $3$ modulo $11$ are $3, 9, 5, 4, 1$, so $t = 3$ works, and $\mu_3$ is not the identity.

So $G = \mathbb{Z}/11 \rtimes C_5$, with $b$ acting as $\mu_3$, is a group with $55$ elements. It is not abelian:

$$(0, b)(1, e) = (3, b), \qquad (1, e)(0, b) = (1, b).$$

The other order of the factors gives nothing: $\operatorname{Aut}(\mathbb{Z}/5)$ has $4$ elements, and a homomorphism $C_{11} \to \operatorname{Aut}(\mathbb{Z}/5)$ sends $b$ to an element whose order divides both $11$ and $4$, so it is trivial.

</details>

**Problem 2** (from [[grp.pgroups.order-p-cubed]]). Is there a group of order $27$ that is not abelian and in which $x^3 = e$ for every element $x$?

<details>
<summary>Solution</summary>

Yes.

The first factorisation that comes to mind, $27 = 9 \times 3$ with $N = \mathbb{Z}/9$, cannot work: $(1, e)$ would have order $9$. So take $N = (\mathbb{Z}/3)^2$, in which every element has order $1$ or $3$, and $H = C_3 = \langle b \rangle$. Let $\alpha$ be the shear $(x, y) \mapsto (x + y, y)$, the matrix with rows $(1, 1)$ and $(0, 1)$. Then $\alpha^3$ is $(x, y) \mapsto (x + 3y, y) = (x, y)$, so $b \mapsto \alpha$ defines a homomorphism $C_3 \to \operatorname{Aut}(N)$, and it is not trivial because $\alpha(0, 1) = (1, 1)$.

$G = N \rtimes C_3$ has $27$ elements and is not abelian. For the exponent, use the power formula. For $v \in N$ and $\beta = \alpha^k$,

$$(v, b^k)^3 = \big(v + \beta v + \beta^2 v,\ b^{3k}\big) = \big((1 + \beta + \beta^2) v,\ e\big).$$

If $k \equiv 0 \pmod 3$ then $\beta$ is the identity and $(1 + \beta + \beta^2)v = 3v = 0$. Otherwise $\beta$ is the shear $(x, y) \mapsto (x + ky, y)$, $\beta^2$ is $(x, y) \mapsto (x + 2ky, y)$, and

$$(1 + \beta + \beta^2)(x, y) = (3x + 3ky,\ 3y) = (0, 0).$$

So every element of $G$ has cube $e$.

</details>

**Problem 3** (from [[grp.extensions.extension]]). Find a non-abelian group $G$ with a normal subgroup $N$ such that $N$ is cyclic of order $3$ and $G/N$ is cyclic of order $4$.

<details>
<summary>Solution</summary>

Take $N = \mathbb{Z}/3$ and $H = C_4 = \langle b \rangle$, and let $b$ act by the inversion $\mu_{-1} = \mu_2$. Since $\mu_{-1}^4 = \mu_1$ is the identity, $b \mapsto \mu_{-1}$ defines a homomorphism $C_4 \to \operatorname{Aut}(\mathbb{Z}/3)$, and it is not trivial.

In $G = \mathbb{Z}/3 \rtimes C_4$ the subgroup $\hat N$ is normal and cyclic of order $3$, and $G / \hat N$ is isomorphic to $C_4$. $G$ is not abelian: $(0, b)(1, e) = (2, b)$ while $(1, e)(0, b) = (1, b)$. This is the dicyclic group $\mathrm{Dic}_3$ ([[grp.zoo.dic3]]).

The familiar non-abelian group of order $12$ does not serve. If $|N| = 3$ and $gN$ has order $4$ in $G/N$, then $4$ divides the order of $g$, which is $4$ or $12$; and $D_6$ has no element of order $4$.

</details>

**What did the three solutions share?**

<details>
<summary>Answer</summary>

Each was an existence question, and each was answered by producing a group, not by finding one among known groups. The recipe was the same three times: choose a group $N$ and a group $H$ whose orders multiply to the order wanted (or that are prescribed by the problem), find a homomorphism $H \to \operatorname{Aut}(N)$ that is not trivial, and form $N \rtimes H$. The group axioms, the order, the normal subgroup and the quotient then came for nothing, from the general facts listed above. Non-commutativity came from one pair of elements.

The work was all in $\operatorname{Aut}(N)$: finding an automorphism whose order divides $|H|$. In Problem 2 the choice of $N$ was itself part of the answer, because the property asked for (exponent $3$) ruled out the cyclic choice.

</details>

## The move

**What you do.** To construct a group of a wanted kind, choose groups $N$ and $H$ and a homomorphism $f \colon H \to \operatorname{Aut}(N)$, and form $G = N \rtimes_f H$. Read off what $G$ has: order $|N||H|$, a normal subgroup isomorphic to $N$ with a complement isomorphic to $H$, quotient $H$, and conjugation by $H$ on $N$ equal to $f$. If $f$ is not trivial then $G$ is not abelian. Further properties (centre, element orders, conjugacy classes) are computed from the product formula and the power formula.

**What you need.**

1. A factorisation of the wanted order as $|N||H|$, or the groups $N$ and $H$ prescribed by the problem.
2. Knowledge of $\operatorname{Aut}(N)$. The two cases met most often: $\operatorname{Aut}(\mathbb{Z}/m)$ is the group of units modulo $m$, of order $\varphi(m)$ ([[grp.homs.aut-of-cyclic]]); $\operatorname{Aut}((\mathbb{Z}/p)^k)$ is $GL_k(\mathbb{F}_p)$ ([[grp.pgroups.elementary-abelian]], [[grp.linear.order-of-gl]]).
3. A homomorphism $H \to \operatorname{Aut}(N)$. When $H = C_k$ is cyclic, this is an automorphism $\alpha$ with $\alpha^k$ the identity: one relator to check ([[tech.define-on-generators-and-check-relations]]). For finite $N$, such an $\alpha \ne \mathrm{id}$ exists exactly when $k$ and $|\operatorname{Aut}(N)|$ have a common prime factor $p$: then $\operatorname{Aut}(N)$ has an element of order $p$ ([[grp.actions.cauchy]]), and it serves since $p$ divides $k$; conversely the order of $\alpha$ divides both $k$ and $|\operatorname{Aut}(N)|$. When $H$ is a subgroup of $\operatorname{Aut}(N)$, the inclusion is the homomorphism and there is nothing to check.

**What it gives.** Existence: a group with the order, the normal subgroup, the quotient and the conjugation action that were designed in.

**What it does not give.**

- That the group is new. $\mathbb{Z}/3 \rtimes C_2$ with inversion is $S_3$; the move does not say so, and it does not care.
- That different actions give different groups. They often do not (the second false statement below).
- That every group of the kind is a semidirect product. Some are not: $C_4$, $Q_8$ (the third false statement).

The second and third are the business of [[tech.classify-actions-up-to-equivalence]], [[tech.recognise-a-product-from-inside]] and [[tech.separate-existence-completeness-distinctness]].

## The cue

Reach for the move when a group is to be **produced**:

- "Is there a non-abelian group of order $n$?" Factor $n$, look for a prime dividing both $|H|$ and $|\operatorname{Aut}(N)|$.
- "Find a group with a normal subgroup isomorphic to $N$ and quotient isomorphic to $H$." The semidirect product is the first candidate, and the only one that needs no further idea.
- "Find a group of order $n$ with property $P$" (exponent, trivial centre, no element of a given order). Choose $N$, $H$ and the action so that the formula forces $P$.
- "Find a group containing $N$ as a normal subgroup in which a given automorphism of $N$ becomes conjugation." Take $H$ generated by that automorphism.

What looks like the cue and is not:

- **"Every group of order $n$ is …" or "how many groups of order $n$ are there?"** Producing groups gives a lower bound only. The upper bound needs an argument from inside an arbitrary group: Sylow theory, [[tech.recognise-a-product-from-inside]], then [[tech.classify-actions-up-to-equivalence]].
- **A wanted property that no split group has.** "A non-abelian group of order $8$ with only one element of order $2$" is not reached: in any $N \rtimes H$ with both factors non-trivial, $\hat N$ and $\hat H$ meet trivially, so a group with a single involution can have at most one factor of even order, and of order $8$ that forces $H$ or $N$ trivial. $Q_8$ answers the question, and it is found by [[tech.realise-inside-a-concrete-group]] or from a presentation.
- **Orders for which every action is trivial.** When $|H|$ and $|\operatorname{Aut}(N)|$ are coprime for every choice, the move yields only direct products, and either another idea is needed or the answer is "no". Order $15$ is the example ([[grp.products.false-nonabelian-pq-always-exists]]).
- **An action by inner automorphisms.** If $f(h)$ is conjugation by an element of $N$ depending homomorphically on $h$, the product is direct ([[grp.products.inner-action-gives-direct-product]]). For a centreless group with no outer automorphisms, such as $S_3$, the map $N \to \operatorname{Aut}(N)$ given by conjugation is an isomorphism, so every action has the required homomorphic lift.

## Worked instances

Six instances, in order of increasing disguise. In the first the move is the whole content; in the last the question does not mention products at all.

<!-- unit: kind=example id=tech.build-a-semidirect-product.eg-order-pq check=attacked -->
**Non-abelian groups of order $pq$.** *Serves* [[grp.sylow.order-pq]] and [[grp.products.nonabelian-group-of-order-pq]].

Let $p < q$ be primes with $p$ dividing $q - 1$. *Then there is a non-abelian group of order $pq$.*

$\operatorname{Aut}(\mathbb{Z}/q)$ has $q - 1$ elements, and $p$ divides $q - 1$, so it has an element of order $p$ ([[grp.actions.cauchy]]); it is $\mu_t$ for some $t$ with $t^p \equiv 1$ and $t \not\equiv 1 \pmod q$. Then $b \mapsto \mu_t$ defines a non-trivial homomorphism $C_p \to \operatorname{Aut}(\mathbb{Z}/q)$, and $\mathbb{Z}/q \rtimes C_p$ is non-abelian of order $pq$. Some instances, with $t$:

- $(p, q) = (2, 3)$, $t = 2$: this is $S_3$;
- $(2, 5)$, $t = 4$: this is $D_5$;
- $(3, 7)$, $t = 2$, since $2^3 = 8$; $(3, 13)$, $t = 3$, since $3^3 = 27 = 2 \cdot 13 + 1$;
- $(5, 11)$, $t = 3$ (Problem 1); $(7, 29)$, $t = 7$.

If $p$ does not divide $q - 1$, every homomorphism $C_p \to \operatorname{Aut}(\mathbb{Z}/q)$ is trivial, and so is every homomorphism $C_q \to \operatorname{Aut}(\mathbb{Z}/p)$, since $q$ does not divide $p - 1 < q$. The move then gives only $C_q \times C_p$. That no other group of order $pq$ exists is a different statement, proved from inside by Sylow's theorems in [[grp.sylow.order-pq]].

<!-- unit: kind=example id=tech.build-a-semidirect-product.eg-three-actions-of-c4-on-c5 check=attacked,script -->
**Four actions of $C_4$ on $\mathbb{Z}/5$.** *Serves* [[grp.zoo.f20]] and [[grp.zoo.f20-not-dicyclic]].

$\operatorname{Aut}(\mathbb{Z}/5) = \lbrace \mu_1, \mu_2, \mu_3, \mu_4 \rbrace$ is cyclic of order $4$, generated by $\mu_2$ (the powers of $2$ modulo $5$ are $2, 4, 3, 1$). Since $t^4 \equiv 1 \pmod 5$ for each of these $t$, every choice $b \mapsto \mu_t$ defines a homomorphism $C_4 \to \operatorname{Aut}(\mathbb{Z}/5)$. Write $G_t = \mathbb{Z}/5 \rtimes C_4$ for the product with $b$ acting as $\mu_t$.

- $t = 1$: the action is trivial and $G_1 = \mathbb{Z}/5 \times C_4$, cyclic of order $20$ ([[grp.products.crt]]).
- $t = 4$: $b$ acts by inversion, and $b^2$ acts trivially. In $G_4$, $(x, b^2)^2 = (2x, e)$, which is $e$ only for $x = 0$; and for odd $j$, $(x, b^j)^2 = (x - x, b^2) = (0, b^2)$. So $G_4$ has exactly one involution, $(0, b^2)$; this is $\mathrm{Dic}_5$.
- $t = 2$: the action is faithful. In $G_2$, $b^2$ acts as $\mu_4$, so $(x, b^2)^2 = (x + 4x, e) = (0, e)$: all five elements $(x, b^2)$ are involutions. The element $(x, b^j)$ is central only if it commutes with $(1, e)$, which needs $2^j \equiv 1 \pmod 5$, so $j \equiv 0 \pmod 4$; and $(x, e)$ commutes with $(0, b)$ only if $2x = x$, so $x = 0$. The centre of $G_2$ is trivial. This is $F_{20}$, with $1$ element of order $1$, $5$ of order $2$, $10$ of order $4$ and $4$ of order $5$.
- $t = 3$: since $\mu_3 = \mu_2^3$, replacing the generator $b$ by $b^3$ turns this action into the one for $t = 2$, and $G_3$ is isomorphic to $G_2$.

The four actions produced three isomorphism types of groups of order $20$: $G_1$ is abelian, $G_4$ has one involution and $G_2$ has five. What decided which group came out was the kernel of the action: everything, $\langle b^2 \rangle$, or nothing. The dihedral group $D_{10}$, also non-abelian of order $20$, does not arise with $H = C_4$ at all, since it has no element of order $4$; it is $\mathbb{Z}/10 \rtimes C_2$ ([[grp.products.dihedral-as-semidirect]]).

<!-- unit: kind=example id=tech.build-a-semidirect-product.eg-smallest-non-abelian-odd-order check=attacked -->
**The smallest non-abelian group of odd order.** *Serves* [[grp.zoo.c7-c3]] and [[grp.zoo.false-odd-order-groups-are-abelian]].

*Every group of odd order less than $21$ is abelian, and there is a non-abelian group of order $21$.*

The odd numbers below $21$ are $1$, the primes $3, 5, 7, 11, 13, 17, 19$, and $9$ and $15$. A group of prime order is cyclic ([[grp.cosets.lagrange]]), a group of order $9 = 3^2$ is abelian ([[grp.pgroups.order-p-squared]]), and a group of order $15 = 3 \cdot 5$ is cyclic because $3$ does not divide $5 - 1$ ([[grp.sylow.order-pq]]). That disposes of every odd order below $21$, by theorems about all groups of those orders.

At $21 = 3 \cdot 7$ the move applies, since $3$ divides $7 - 1$: with $2^3 = 8 \equiv 1 \pmod 7$, the product $\mathbb{Z}/7 \rtimes C_3$ with $b$ acting as $\mu_2$ is non-abelian of order $21$. The other order of factors, $\mathbb{Z}/3 \rtimes C_7$, gives only the direct product, since $\operatorname{Aut}(\mathbb{Z}/3)$ has order $2$.

The disguise is that the question is about odd orders and does not mention products. The search runs through the orders one at a time, and at each one asks the move's question: is there a factorisation $|N||H|$ with a prime dividing both $|H|$ and $|\operatorname{Aut}(N)|$? The answer is first "yes" at $21$; the "no" answers below $21$ had to be confirmed by theorems from inside, because the move cannot prove non-existence.

<!-- unit: kind=example id=tech.build-a-semidirect-product.eg-order-p-cubed check=attacked -->
**Two non-abelian groups of order $p^3$.** *Serves* [[grp.pgroups.order-p-cubed]] and [[grp.products.order-p-cubed-as-semidirect]].

Let $p$ be a prime. *There are non-abelian semidirect products $\mathbb{Z}/p^2 \rtimes C_p$ and $(\mathbb{Z}/p)^2 \rtimes C_p$. For odd $p$ the first has exponent $p^2$ and the second exponent $p$, so they are not isomorphic.*

*First, $N$ cyclic.* Put $t = 1 + p$, which is coprime to $p^2$. By the binomial theorem

$$(1 + p)^p = 1 + p \cdot p + \binom{p}{2} p^2 + \dots + p^p \equiv 1 \pmod{p^2},$$

since every term after the first is divisible by $p^2$. So $b \mapsto \mu_{1+p}$ defines a homomorphism $C_p \to \operatorname{Aut}(\mathbb{Z}/p^2)$, not trivial because $1 + p \not\equiv 1 \pmod{p^2}$. The product $A_p = \mathbb{Z}/p^2 \rtimes C_p$ is non-abelian of order $p^3$, and $(1, e)$ has order $p^2$. No element has order $p^3$, since it would generate the entire non-abelian group. Thus the exponent is $p^2$.

*Second, $N$ elementary abelian.* Let $\alpha$ be the shear $(x, y) \mapsto (x + y, y)$ of $(\mathbb{Z}/p)^2$. Then $\alpha^p$ is $(x, y) \mapsto (x + py, y)$, the identity, so $b \mapsto \alpha$ defines a non-trivial homomorphism $C_p \to GL_2(\mathbb{F}_p)$, and $B_p = (\mathbb{Z}/p)^2 \rtimes C_p$ is non-abelian of order $p^3$. For odd $p$, every element of $B_p$ has order dividing $p$: with $\beta = \alpha^k$, the shear $(x, y) \mapsto (x + ky, y)$, the power formula gives $(v, b^k)^p = \big((1 + \beta + \dots + \beta^{p-1})v, e\big)$, and

$$(1 + \beta + \dots + \beta^{p-1})(x, y) = \Big(px + k\,y\,(0 + 1 + \dots + (p-1)),\ py\Big) = \Big(k\,y\,\tfrac{p(p-1)}{2},\ 0\Big) = (0, 0),$$

because $p$ divides $p(p-1)/2$ when $p$ is odd. So $A_p$ has an element of order $p^2$ and $B_p$ has none ([[tech.distinguish-by-an-invariant]]).

For $p = 2$ the two constructions give the same group: both are non-abelian of order $8$ with five involutions, so both are $D_4$. In $B_2$ the computation above fails at the last step, since $2$ does not divide $2 \cdot 1 / 2 = 1$. The other non-abelian group of order $8$, $Q_8$, is not a semidirect product of proper subgroups at all ([[grp.pgroups.false-q8-is-split]]).

The disguise here is in the choice of $N$. The group of exponent $p$ cannot be built on a cyclic $N$ of order $p^2$, and $\operatorname{Aut}(\mathbb{Z}/p)$, of order $p - 1$, has no element of order $p$; the move succeeds only after moving to a non-cyclic $N$ whose automorphism group, $GL_2(\mathbb{F}_p)$, has order divisible by $p$.

<!-- unit: kind=example id=tech.build-a-semidirect-product.eg-holomorph check=attacked -->
**The holomorph: the action that needs no choosing.** *Serves* [[grp.products.holomorph]], [[grp.products.holomorph-of-cyclic]] and [[grp.products.sn-as-semidirect]].

For any group $N$, take $H = \operatorname{Aut}(N)$ and let $f$ be the identity map of $\operatorname{Aut}(N)$. It is a homomorphism with nothing to check, and $N \rtimes \operatorname{Aut}(N)$ is the holomorph of $N$, of order $|N||\operatorname{Aut}(N)|$.

*$N = \mathbb{Z}/n$.* The holomorph is the set of pairs $(c, a)$ with $c \in \mathbb{Z}/n$ and $a$ a unit modulo $n$, with $(c, a)(d, a') = (c + ad, aa')$. Send $(c, a)$ to the map $x \mapsto ax + c$ of $\mathbb{Z}/n$. Following $x \mapsto a'x + d$ by $x \mapsto ax + c$ gives $x \mapsto aa'x + (ad + c)$, which is the image of the product; and different pairs give different maps (put $x = 0$, then $x = 1$). So the holomorph of $C_n$ is the group of the $n \varphi(n)$ maps $x \mapsto ax + c$ with $a$ a unit. For $n = 5$ it is $F_{20}$.

*$N = V_4 = (\mathbb{Z}/2)^2$.* $\operatorname{Aut}(V_4) = GL_2(\mathbb{F}_2)$ has $6$ elements and permutes the three non-zero vectors faithfully, so it is isomorphic to $S_3$. The holomorph has $24$ elements. The pair $(w, A)$ acts on the four vectors of $V_4$ by $v \mapsto w + Av$, and the product $(w, A)(w', A') = (w + Aw', AA')$ is the composite of the two maps, so this is an action. It is faithful: if $w + Av = v$ for all $v$, then $v = 0$ gives $w = 0$ and then $A = I$. So the holomorph of $V_4$ is isomorphic to a subgroup of order $24$ of the group of permutations of four points, that is, to $S_4$. This is the decomposition $S_4 = V_4 \rtimes S_3$.

The disguise: there is no hunt for an automorphism of the right order, because every automorphism is used at once. The move is still the same move, with the largest possible $H$.

<!-- unit: kind=example id=tech.build-a-semidirect-product.eg-automorphism-made-inner check=attacked,script -->
**Making an automorphism inner.** *Serves* [[grp.products.automorphisms-become-inner]] and [[grp.zoo.sl2-f3]].

*Question.* In $Q_8$ the elements $i$, $j$, $k$ are not conjugate: the class of $i$ is $\lbrace i, -i \rbrace$. Is there a group containing $Q_8$ as a normal subgroup in which $i$, $j$ and $k$ are conjugate?

Nothing in the question mentions semidirect products. But "make the map $i \mapsto j \mapsto k \mapsto i$ into a conjugation" is exactly what the move does, because conjugation by $(e, h)$ in $N \rtimes H$ acts on $\hat N$ as $f(h)$. So what is needed is an automorphism $\alpha$ of $Q_8$ with $\alpha(i) = j$ and $\alpha(j) = k$.

Such an $\alpha$ exists: check the relators of $Q_8 = \langle a, b \mid a^4,\ a^2 = b^2,\ b a b^{-1} = a^{-1} \rangle$ (with $a = i$, $b = j$) at $a \mapsto j$, $b \mapsto k$. First, $j^4 = 1$ and $j^2 = -1 = k^2$. Second, $k j k^{-1} = kj(-k) = (-i)(-k) = ik = -j = j^{-1}$. So there is a homomorphism $\alpha \colon Q_8 \to Q_8$ with $\alpha(i) = j$, $\alpha(j) = k$; its image contains $j$ and $k$, which generate $Q_8$, so $\alpha$ is an automorphism. Then $\alpha(k) = \alpha(i)\alpha(j) = jk = i$, and $\alpha^3$ fixes $i$ and $j$, so $\alpha^3$ is the identity and $\alpha$ has order $3$. (This is [[x.tech.define-on-generators-and-check-relations.11]].)

So $c \mapsto \alpha$ defines a homomorphism $C_3 = \langle c \rangle \to \operatorname{Aut}(Q_8)$, and $G = Q_8 \rtimes C_3$ has $24$ elements, with

$$(1, c)(i, e)(1, c)^{-1} = (\alpha(i), c)(1, c^{-1}) = (j, e).$$

In $G$ the six elements $\pm i, \pm j, \pm k$ of $\hat N$ form a single conjugacy class. The group $G$ is isomorphic to $SL_2(\mathbb{F}_3)$, which contains a copy of $Q_8$ as its subgroup of order $8$ ([[grp.zoo.sl2-f3]]); but the construction did not need to know that.

The same recipe works for any group $N$ and any automorphism $\alpha$ of $N$ of finite order $m$: in $N \rtimes C_m$, with the generator acting as $\alpha$, the automorphism $\alpha$ is conjugation by an element. For $\alpha$ of infinite order use $\mathbb{Z}$ in place of $C_m$.

## Where it fails

<!-- unit: kind=false-statement id=tech.build-a-semidirect-product.false-nontrivial-automorphisms-give-a-nonabelian-product check=attacked,script -->
**False: "$N$ has non-trivial automorphisms and $H$ is non-trivial, so some $N \rtimes H$ is non-abelian."**

*The claim.* Let $N$ and $H$ be non-trivial groups with $\operatorname{Aut}(N)$ non-trivial. Then there is a non-trivial homomorphism $H \to \operatorname{Aut}(N)$, and so a non-abelian semidirect product $N \rtimes H$.

*Why it is tempting.* The move needs an automorphism to act with, and one is there. In the first examples one meets ($S_3$, $D_n$, order $pq$ with $p \mid q - 1$) an action is always found.

*A witness.* $N = H = C_3$. $\operatorname{Aut}(\mathbb{Z}/3) = \lbrace \mu_1, \mu_2 \rbrace$ has order $2$. A homomorphism $C_3 \to \operatorname{Aut}(\mathbb{Z}/3)$ sends the generator to an element whose order divides $3$ and $2$, so to the identity. Every $C_3 \rtimes C_3$ is $C_3 \times C_3$. This is the smallest witness: $\operatorname{Aut}(N)$ is trivial when $|N| \le 2$, so $|N| \ge 3$ and $|H| \ge 2$; the products $6$ and $8$ come from $|N| = 3$ or $4$ with $|H| = 2$, and each of $C_3$, $C_4$, $V_4$ has an automorphism of order $2$, which $C_2$ can act by. Order $15$ gives another witness: $\operatorname{Aut}(\mathbb{Z}/5)$ has order $4$ and $\operatorname{Aut}(\mathbb{Z}/3)$ has order $2$, so neither $C_5 \rtimes C_3$ nor $C_3 \rtimes C_5$ has a non-trivial action.

*The step that breaks.* A homomorphism $H \to \operatorname{Aut}(N)$ sends $h$ to an element whose order divides the order of $h$. So the image of $H$ is a quotient of $H$ sitting inside $\operatorname{Aut}(N)$, and its order divides both $|H|$ and $|\operatorname{Aut}(N)|$. Non-trivial automorphisms are not enough; one is needed whose order shares a prime with $|H|$ (and, for $H$ not cyclic, more: a non-trivial quotient of $H$ must embed).

<!-- unit: kind=false-statement id=tech.build-a-semidirect-product.false-different-actions-give-different-groups check=attacked,script -->
**False: "different actions give different groups."**

*The claim.* If $f$ and $f'$ are two different non-trivial homomorphisms $H \to \operatorname{Aut}(N)$, then $N \rtimes_f H$ and $N \rtimes_{f'} H$ are not isomorphic.

*Why it is tempting.* The multiplication is written in terms of $f$, and a different $f$ gives a different multiplication on the same set $N \times H$. A list of actions looks like a list of groups.

*A witness.* $N = V_4$, $H = C_2$. $\operatorname{Aut}(V_4)$, which permutes the three non-zero vectors as $S_3$ does, has three elements of order $2$; each swaps two non-zero vectors and fixes the third. So there are three different non-trivial homomorphisms $C_2 \to \operatorname{Aut}(V_4)$. Each product is non-abelian of order $8$. In each, if $\sigma$ is the swap used and $u$ the vector it fixes, the involutions are the three $(v, e)$ with $v \ne 0$, and the $(v, b)$ with $(v, b)^2 = (v + \sigma v, e) = e$, that is $\sigma v = v$, that is $v \in \lbrace 0, u \rbrace$: five in all. A non-abelian group of order $8$ with five involutions is $D_4$ ([[grp.classification.order-8]]), so all three products are $D_4$. This is the smallest witness: below order $8$ the only case with $\operatorname{Aut}(N)$ and $H$ both non-trivial is $\mathbb{Z}/3 \rtimes C_2$, with one non-trivial action, and at order $8$ the case $N = C_4$ also has only one. A witness with a cyclic $N$ is $\mathbb{Z}/7 \rtimes C_3$, with $b$ acting as $\mu_2$ or as $\mu_4$.

*The step that breaks.* An isomorphism between the two products need not be the identity on the set $N \times H$. If $\beta \in \operatorname{Aut}(N)$ and $a \in \operatorname{Aut}(H)$ satisfy $f'(a(h)) = \beta f(h) \beta^{-1}$ for all $h$, then $(n, h) \mapsto (\beta(n), a(h))$ is an isomorphism ([[grp.products.semidirect-isomorphism-criterion]]). In the witness the three swaps are conjugate in $\operatorname{Aut}(V_4)$, so $\beta$ can be chosen with $a$ the identity; for $\mathbb{Z}/7 \rtimes C_3$, $\mu_4 = \mu_2^2$, so $a(b) = b^2$ works with $\beta$ the identity.

<!-- unit: kind=false-statement id=tech.build-a-semidirect-product.false-every-extension-splits check=attacked,script -->
**False: "a group with normal subgroup $N$ and quotient $H$ is some $N \rtimes H$."**

*The claim.* If $N$ is a normal subgroup of $G$ and $G/N$ is isomorphic to $H$, then $G$ is isomorphic to $N \rtimes_f H$ for some $f$. So the move, run over all actions, finds every group with normal subgroup $N$ and quotient $H$.

*Why it is tempting.* $N \rtimes H$ has a normal subgroup $N$ with quotient $H$, and this is how the cue is phrased. The first groups one meets with a normal subgroup and a quotient ($S_3$, $D_n$, $S_4$ over $V_4$) all arise this way.

*A witness.* $G = C_4$, $N$ its subgroup of order $2$, $G/N$ of order $2$. $\operatorname{Aut}(C_2)$ is trivial, so every $C_2 \rtimes C_2$ is $C_2 \times C_2$, which has no element of order $4$. This is the smallest witness, since a group of order $2$ or $3$ has no normal subgroup other than itself and $\lbrace e \rbrace$, and for those the claim holds. A non-abelian witness: $Q_8$ with $N = \langle i \rangle$ of order $4$. The two products $\mathbb{Z}/4 \rtimes C_2$ (with $b$ acting as $\mu_1$ or $\mu_3$) have $3$ and $5$ involutions, while $Q_8$ has one.

*The step that breaks.* $N \rtimes H$ contains a copy $\hat H$ of $H$ meeting $\hat N$ trivially. In $C_4$ the only element of order $2$ lies in $N$, and in $Q_8$ every element outside $\langle i \rangle$ has order $4$, so its square lies in $\langle i \rangle$; no subgroup of order $2$ misses $N$. The move produces split extensions only ([[grp.extensions.false-every-extension-splits]], [[grp.products.false-quotient-lifts-to-subgroup]]). For "find a group with normal $N$ and quotient $H$" it is enough; for "find all of them", or "find one with a single involution", it is not.

## Near techniques

**[[tech.classify-actions-up-to-equivalence]].** Problem: how many groups of the form $\mathbb{Z}/7 \rtimes C_3$ are there, up to isomorphism? The build lists the homomorphisms: $b \mapsto \mu_t$ with $t^3 \equiv 1 \pmod 7$, so $t \in \lbrace 1, 2, 4 \rbrace$, three products, one abelian and two not. The present move stops there; it shows there is at least one non-abelian group and says nothing about whether $t = 2$ and $t = 4$ give different ones. The near technique finishes: $\mu_4 = \mu_2^2$, so the automorphism $b \mapsto b^2$ of $C_3$ carries one action to the other, and there are exactly two groups. Building answers "is there one?"; classifying answers "how many, among the semidirect products?", and needs the build's list as its input. Neither answers "is every group of order $21$ one of these?", which is [[grp.sylow.order-pq]].

**[[tech.realise-inside-a-concrete-group]].** Problem: find a non-abelian group of order $21$. Realisation: the maps $x \mapsto ax + c$ of $\mathbb{F}_7$ with $a \in \lbrace 1, 2, 4 \rbrace$ and $c \in \mathbb{F}_7$. Since $\lbrace 1, 2, 4 \rbrace$ is a subgroup of $\mathbb{F}_7^\times$, these $21$ maps are closed under composition and inverses, and $x \mapsto 2x$ does not commute with $x \mapsto x + 1$. Both moves work, and they give the same group (the holomorph instance above explains why). Realising gives more for free: an action on $7$ points and easy computation. Building needs no ambient group, which matters when none is to hand: $(\mathbb{Z}/5)^2 \rtimes C_3$ (Exercise 3) needs only a $2 \times 2$ matrix of order $3$. The reverse case: $Q_8$ is not a semidirect product of two proper subgroups, so the move cannot produce it, while realising it as $\lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ inside the quaternions, or as a subgroup of $SL_2(\mathbb{F}_3)$, does.

**[[tech.define-on-generators-and-check-relations]].** When $H$ is cyclic, the action is found by the near technique: choose $\alpha$ and check the one relator $\alpha^{|H|} = \mathrm{id}$. That is the inner step of Problems 1 to 3. The two separate in both directions. With $H = \operatorname{Aut}(N)$, or any subgroup of it, acting by inclusion, no relator is checked: $V_4 \rtimes \operatorname{Aut}(V_4) = S_4$ was built without one. And the near technique produces homomorphisms, not groups. To define a homomorphism *out of* a semidirect product, one defines it on $N$ and on $H$ and checks the compatibility condition of [[grp.products.semidirect-universal-property]], which is a relation check; to define a homomorphism out of $Q_8$ one checks the relators of $Q_8$, although $Q_8$ is not a semidirect product of proper subgroups.

## Choose the technique

Fourteen exercises. Some are solved by the move of this lesson and some are not; deciding which is part of each exercise.

<!-- unit: kind=exercise id=x.tech.build-a-semidirect-product.01 form=compute marking=rule level=1 check=attacked -->
**Exercise 1.** For which primes $q < 50$ is there a non-abelian group of order $3q$?

<details>
<summary>Solution</summary>

*How the choice could be made.* "Is there" is half of the question: for each $q$ where the answer is yes, a group has to be produced, and for each $q$ where it is no, a reason that applies to every group of order $3q$ is needed. The two halves need different tools.

**Answer.** $q = 2, 7, 13, 19, 31, 37, 43$.

*$q = 2$.* Order $6$: $\mathbb{Z}/3 \rtimes C_2$ with inversion is $S_3$, which is not abelian.

*$q = 3$.* Order $9$: every group of order $p^2$ is abelian ([[grp.pgroups.order-p-squared]]).

*$q > 3$ with $3 \mid q - 1$.* $\operatorname{Aut}(\mathbb{Z}/q)$ has order $q - 1$, divisible by $3$, so it has an element $\mu_t$ of order $3$ ([[grp.actions.cauchy]]), and $\mathbb{Z}/q \rtimes C_3$ with $b$ acting as $\mu_t$ is non-abelian of order $3q$. Explicit choices: $t = 2$ for $q = 7$; $t = 3$ for $q = 13$; $t = 7$ for $q = 19$ ($343 = 18 \cdot 19 + 1$); $t = 5$ for $q = 31$ ($125 = 4 \cdot 31 + 1$); $t = 10$ for $q = 37$ ($1000 = 27 \cdot 37 + 1$); $t = 6$ for $q = 43$ ($216 = 5 \cdot 43 + 1$).

*$q > 3$ with $3 \nmid q - 1$*, that is $q = 5, 11, 17, 23, 29, 41, 47$. Every group of order $3q$ is cyclic by [[grp.sylow.order-pq]], since $3 < q$ and $3$ does not divide $q - 1$. The move alone could only say that no semidirect product $\mathbb{Z}/q \rtimes C_3$ or $\mathbb{Z}/3 \rtimes C_q$ is non-abelian.

**Techniques.** [[tech.build-a-semidirect-product]] for the existence half. The non-existence half applies [[grp.sylow.order-pq]] and [[grp.pgroups.order-p-squared]] directly.

**Where else.** [[grp.products.nonabelian-group-of-order-pq]]; [[grp.sylow.roots-of-one-mod-q]], which finds the elements of order $p$ modulo $q$; [[grp.classification.eg-order-21]].

</details>

<!-- unit: kind=exercise id=x.tech.build-a-semidirect-product.02 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $G = \mathbb{Z}/3 \rtimes C_4$, with the generator $b$ of $C_4$ acting by inversion. True or false: $G$ is isomorphic to $D_6$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Both groups are given; nothing is to be built. The question is whether two named groups differ, so look for a property that every isomorphism preserves and compute it on both sides.

**Answer.** False.

Count the elements of order $2$. Since $b^2$ acts as inversion twice, that is, as the identity, the power formula gives:

- $(x, e)^2 = (2x, e)$, which is $e$ only for $x = 0$;
- $(x, b^2)^2 = (x + x, b^4) = (2x, e)$, which is $e$ only for $x = 0$;
- for odd $j$, $(x, b^j)^2 = (x - x, b^{2j}) = (0, b^2) \ne e$.

So $G$ has exactly one element of order $2$, namely $(0, b^2)$. In $D_6$, with $r$ of order $6$ and the reflections $r^k s$, the rotation $r^3$ and all six reflections have order $2$: seven elements. An isomorphism would carry elements of order $2$ to elements of order $2$ bijectively, so there is none.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** [[grp.classification.order-12-five-distinct]]; [[grp.zoo.f20-not-dicyclic]], the same comparison at order $20$; [[grp.classification.pair-d6-and-dic3]].

</details>

<!-- unit: kind=exercise id=x.tech.build-a-semidirect-product.03 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 3.** Find a non-abelian group of order $75$, or show that none exists.

<details>
<summary>Solution</summary>

*How the choice could be made.* An existence question with a factorisation $75 = 3 \cdot 5^2$ in plain view. The move asks for $N$, $H$ and a non-trivial action. The obvious cyclic choices fail, and the question is whether some other choice of $N$ succeeds.

**Answer.** $(\mathbb{Z}/5)^2 \rtimes C_3$, with the generator acting by the matrix $A$ with rows $(0, -1)$ and $(1, -1)$ over $\mathbb{F}_5$.

*The cyclic choices fail.* $\operatorname{Aut}(\mathbb{Z}/25)$ has $\varphi(25) = 20$ elements, and $3 \nmid 20$, so every action of $C_3$ on $\mathbb{Z}/25$ is trivial. $\operatorname{Aut}(\mathbb{Z}/3)$ has $2$ elements, and $2$ does not divide $25$, so no group of order $25$ acts non-trivially on $\mathbb{Z}/3$.

*Change $N$.* $\operatorname{Aut}((\mathbb{Z}/5)^2) = GL_2(\mathbb{F}_5)$ has $(25 - 1)(25 - 5) = 480 = 3 \cdot 160$ elements ([[grp.linear.order-of-gl]]), so it has an element of order $3$. An explicit one: over $\mathbb{F}_5$,

$$A = \begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}, \qquad A^2 = \begin{pmatrix} -1 & 1 \\ -1 & 0 \end{pmatrix}, \qquad A^3 = A^2 A = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}.$$

(The matrix comes from the polynomial $x^2 + x + 1$, which divides $x^3 - 1$.) So $b \mapsto A$ defines a non-trivial homomorphism $C_3 \to GL_2(\mathbb{F}_5)$, and $(\mathbb{Z}/5)^2 \rtimes C_3$ is a non-abelian group of order $75$.

**Techniques.** [[tech.build-a-semidirect-product]], with [[tech.do-linear-algebra-over-fp]] to treat $\operatorname{Aut}((\mathbb{Z}/5)^2)$ as a group of matrices.

**Where else.** [[grp.classification.eg-order-45-and-75]]; [[tech.build-a-semidirect-product.eg-order-p-cubed]], where the move also succeeds only on a non-cyclic $N$; [[grp.products.holomorph-of-elementary-abelian]].

</details>

<!-- unit: kind=exercise id=x.tech.build-a-semidirect-product.04 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 4.** True or false: every non-abelian group of order $8$ is the internal semidirect product of two proper subgroups, one of them normal.

<details>
<summary>Solution</summary>

*How the choice could be made.* "Every" asks about all groups of a kind, and the move only produces groups; it cannot show that a given group is a product. Two non-abelian groups of order $8$ come to mind, $D_4 = \langle r \rangle \rtimes \langle s \rangle$ and $Q_8$. For $Q_8$, look at what a complement would need.

**Answer.** False; $Q_8$ is not.

In $Q_8$ the only element of order $2$ is $-1$, because each of $\pm i, \pm j, \pm k$ has square $-1$. Every subgroup $K \ne \lbrace 1 \rbrace$ of $Q_8$ contains $-1$: it contains some $g \ne 1$, and either $g = -1$ or $g^2 = -1$. An internal semidirect product of proper subgroups $N$ and $H$ needs $|N||H| = 8$ with $N \cap H = \lbrace 1 \rbrace$, so both are non-trivial, and then both contain $-1$. So no such pair exists.

**Techniques.** [[tech.rule-out-a-complement-by-element-orders]].

**Where else.** [[grp.pgroups.false-q8-is-split]]; [[grp.products.q8-is-no-product]]; [[tech.build-a-semidirect-product.false-every-extension-splits]].

</details>

<!-- unit: kind=exercise id=x.tech.build-a-semidirect-product.05 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 5.** The following argument claims to construct a non-abelian group of order $15$. Exactly one step is wrong. Which one, and why?

1. The automorphisms of $\mathbb{Z}/5$ are $\mu_1, \mu_2, \mu_3, \mu_4$.
2. $\mu_2$ is not the identity, since $\mu_2(1) = 2$.
3. Write $C_3 = \lbrace e, b, b^2 \rbrace$ and define $f \colon C_3 \to \operatorname{Aut}(\mathbb{Z}/5)$ by $f(e) = \mu_1$, $f(b) = \mu_2$ and $f(b^2) = \mu_2^2 = \mu_4$.
4. $f$ is a homomorphism, because it sends $e$ to the identity, $b$ to $\mu_2$ and $b^2$ to the square of $\mu_2$.
5. So $\mathbb{Z}/5 \rtimes_f C_3$ has $15$ elements, and it is not abelian because $f$ is not trivial.

<details>
<summary>Solution</summary>

*How the choice could be made.* The argument is an instance of the move, so test the step the move depends on: is the proposed action a homomorphism? For a cyclic $H = C_3$ that is one check, whether $f(b)^3$ is the identity.

**Answer.** Step 4.

$f(b)^3 = \mu_2^3 = \mu_8 = \mu_3$, which is not the identity, while $b^3 = e$. Equivalently, $f(b) f(b^2) = \mu_2 \mu_4 = \mu_8 = \mu_3$ but $f(b \cdot b^2) = f(e) = \mu_1$. So $f$ is not a homomorphism, and the "product" of step 5 is not a group: it is not associative. With the formula $(x, h)(y, k) = (x + f(h)(y), hk)$,

$$\big((0, b)(0, b^2)\big)(1, e) = (0, e)(1, e) = (1, e), \qquad (0, b)\big((0, b^2)(1, e)\big) = (0, b)(4, b^2) = (8, e) = (3, e).$$

No repair is possible inside the move: $\mu_t^3 = \mu_{t^3}$ is the identity only for $t = 1$, since $\operatorname{Aut}(\mathbb{Z}/5)$ has order $4$, prime to $3$.

**Techniques.** [[tech.define-on-generators-and-check-relations]], the check that step 4 skipped, inside [[tech.build-a-semidirect-product]].

**Where else.** [[grp.products.false-nonabelian-pq-always-exists]]; [[grp.sylow.false-presentation-with-any-t]]; [[tech.build-a-semidirect-product.false-nontrivial-automorphisms-give-a-nonabelian-product]].

</details>

<!-- unit: kind=exercise id=x.tech.build-a-semidirect-product.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** How many groups of the form $\mathbb{Z}/9 \rtimes C_3$ are there, up to isomorphism?

<details>
<summary>Solution</summary>

*How the choice could be made.* The form of the groups is given, so nothing needs inventing; the question is how many different groups the list of actions yields. List the actions, then decide which give the same group.

**Answer.** Two.

$\operatorname{Aut}(\mathbb{Z}/9) = \lbrace \mu_t : t = 1, 2, 4, 5, 7, 8 \rbrace$. The action $b \mapsto \mu_t$ is a homomorphism exactly when $t^3 \equiv 1 \pmod 9$. The cubes modulo $9$ are $1^3 = 1$, $2^3 = 8$, $4^3 = 64 \equiv 1$, $5^3 = 125 \equiv 8$, $7^3 = 343 \equiv 1$, $8^3 = 512 \equiv 8$. So $t \in \lbrace 1, 4, 7 \rbrace$: three products $P_1$, $P_4$, $P_7$.

$P_1 = \mathbb{Z}/9 \times C_3$ is abelian; $P_4$ and $P_7$ are not. Since $4^2 = 16 \equiv 7 \pmod 9$, the action for $t = 7$ is the action for $t = 4$ composed with the automorphism $b \mapsto b^2$ of $C_3$. So $(x, b^j) \mapsto (x, b^{2j})$ is an isomorphism $P_7 \to P_4$ ([[grp.products.semidirect-isomorphism-criterion]]): the product $(x, b^j)(y, b^k) = (x + 7^j y, b^{j+k})$ is sent to $(x + 7^j y, b^{2j + 2k})$, and the product of the images is $(x + 4^{2j} y, b^{2j+2k})$, the same because $4^{2j} = 16^j \equiv 7^j$. An abelian group is not isomorphic to a non-abelian one, so there are exactly two isomorphism classes.

**Techniques.** [[tech.classify-actions-up-to-equivalence]].

**Where else.** [[grp.products.unique-nontrivial-action-of-prime]]; [[grp.pgroups.non-abelian-order-p-cubed-odd]], where the non-abelian product found here is one of the two non-abelian groups of order $27$; [[grp.classification.faithful-c4-on-cp-unique]].

</details>

<!-- unit: kind=exercise id=x.tech.build-a-semidirect-product.07 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 7.** Find a non-abelian group of order $12$ in which no element has order $6$.

<details>
<summary>Solution</summary>

*How the choice could be made.* An existence question with a property attached. The groups of order $12$ that come to mind first, $D_6$ and the group of Problem 3, both have elements of order $6$ ($r$ in $D_6$; $(1, b^2)$ in the other, since $b^2$ acts trivially). The move offers a design: pick $N$ and an action so that the power formula kills every candidate for order $6$. Realising $A_4$ inside $S_4$ works equally well.

**Answer.** $V_4 \rtimes C_3$, where the generator $c$ of $C_3$ acts by the automorphism $\alpha$ that permutes the three non-zero vectors cyclically; this is $A_4$.

Let $\alpha$ be the matrix with rows $(0, 1)$ and $(1, 1)$ over $\mathbb{F}_2$. It sends $(1, 0) \mapsto (0, 1) \mapsto (1, 1) \mapsto (1, 0)$, so $\alpha^3$ fixes the three non-zero vectors, which span $V_4$, and is the identity. So $c \mapsto \alpha$ defines a non-trivial homomorphism $C_3 \to \operatorname{Aut}(V_4)$, and $G = V_4 \rtimes C_3$ is non-abelian of order $12$.

Orders of elements. $(v, e)$ with $v \ne 0$ has order $2$. For $k = 1, 2$, put $\beta = \alpha^k$, which also permutes the three non-zero vectors cyclically. By the power formula $(v, c^k)^3 = \big((1 + \beta + \beta^2) v, e\big)$. For $v \ne 0$, the vectors $v, \beta v, \beta^2 v$ are the three non-zero vectors, whose sum is $(1, 0) + (0, 1) + (1, 1) = (0, 0)$; for $v = 0$ the sum is $0$. So $(v, c^k)^3 = e$, and $(v, c^k) \ne e$, so it has order $3$. The orders in $G$ are $1$, $2$ and $3$.

The double transpositions and the identity form the normal Klein four-group in $A_4$. The subgroup generated by $(1\,2\,3)$ intersects it trivially and cyclically permutes the three nonidentity elements by conjugation. Sending $(1,0)$ and $(0,1)$ to the first two elements of this orbit identifies that action with $\alpha$. The two subgroups generate $A_4$ by their orders, so the internal semidirect product identifies $G$ with $A_4$ ([[grp.products.internal-semidirect-product]]).

**Techniques.** [[tech.build-a-semidirect-product]] or [[tech.realise-inside-a-concrete-group]]; either finds the group, and the build designs the property in.

**Where else.** [[grp.zoo.a4]]; [[grp.products.semidirect-products-of-order-12]]; [[grp.classification.order-12]].

</details>

<!-- unit: kind=exercise id=x.tech.build-a-semidirect-product.08 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 8.** Let $G = \mathbb{Z}/7 \rtimes C_3$, where the generator $b$ of $C_3$ acts as $\mu_2$. Show that $G$ is isomorphic to a subgroup of $S_7$, and that no group of order $21$ is isomorphic to a subgroup of $S_6$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The group is already built; what is wanted is a model of it as permutations of a small set. Cayley's theorem gives permutations of $21$ points, too many. The semidirect product suggests seven points: $\mathbb{Z}/7$ itself, with $\hat N$ translating and $\hat H$ multiplying.

Send $(x, b^j)$ to the permutation $\pi_{x, j} \colon y \mapsto 2^j y + x$ of $\mathbb{Z}/7$; it is a bijection because $2^j$ is a unit. It is a homomorphism. The product is $(x, b^j)(y, b^k) = (x + 2^j y, b^{j+k})$, sent to $z \mapsto 2^{j+k} z + x + 2^j y$; and $\pi_{x, j}\pi_{y, k}$ sends $z \mapsto 2^j(2^k z + y) + x$, the same map. It is injective: $\pi_{x, j}$ is the identity only if it fixes $0$, so $x = 0$, and fixes $1$, so $2^j \equiv 1 \pmod 7$, so $3 \mid j$ and $b^j = e$. Numbering the points of $\mathbb{Z}/7$ as $1, \dots, 7$, the image is a subgroup of $S_7$ isomorphic to $G$.

$S_6$ has $720 = 2^4 \cdot 3^2 \cdot 5$ elements, and $7$ does not divide $720$, so by [[grp.cosets.lagrange]] $S_6$ has no subgroup of order $21$.

**Techniques.** [[tech.realise-inside-a-concrete-group]].

**Where else.** [[grp.zoo.eg-order-21-in-s7]]; [[grp.sylow.affine-group-of-order-pq]]; [[tech.build-a-semidirect-product.eg-holomorph]], where the same map identifies the holomorph of $C_n$ with affine maps.

</details>

<!-- unit: kind=exercise id=x.tech.build-a-semidirect-product.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** Put the lines below in order to prove the statement, and say which lines do not belong.

*For every prime $p$ there is a non-abelian group of order $p^3$ that contains an element of order $p^2$.*

- **A.** By the binomial theorem $t^p = (1 + p)^p = 1 + p \cdot p + \binom{p}{2} p^2 + \dots + p^p$, and every term after the first is divisible by $p^2$; so $t^p \equiv 1 \pmod{p^2}$.
- **B.** Put $t = 1 + p$. It is coprime to $p^2$, so $\mu_t$ is an automorphism of $\mathbb{Z}/p^2$.
- **C.** Since $\mu_t^p = \mu_{t^p}$ is the identity, there is a homomorphism $f \colon C_p \to \operatorname{Aut}(\mathbb{Z}/p^2)$ with $f(b) = \mu_t$.
- **D.** Since $t \not\equiv 1 \pmod{p^2}$, $f(b)$ is not the identity and $f$ is not trivial.
- **E.** The semidirect product $G = \mathbb{Z}/p^2 \rtimes_f C_p$ has $p^3$ elements, and it is not abelian because $f$ is not trivial.
- **F.** In $G$ the powers of $(1, e)$ are the elements $(k, e)$, so $(1, e)$ has order $p^2$.
- **G.** Every group of order $p^3$ has a cyclic normal subgroup of order $p^2$, so $G$ is the only possibility.
- **H.** Since $p$ divides $p^2 - 1$, the group $C_p$ acts non-trivially on $\mathbb{Z}/p^2$.

<details>
<summary>Solution</summary>

*How the choice could be made.* An existence statement; the proof builds the group, so its skeleton is fixed by the move: an automorphism, the check that it has order dividing $p$, non-triviality, the product, the extra property. Lines that claim something about all groups of order $p^3$, or that derive the action from a divisibility that is false, cannot belong.

**Answer.** B, A, C, D, E, F. Lines G and H do not belong.

B defines $t$, which A uses. A is the relation check that C cites. D refers to $f$, defined in C. E needs $f$ non-trivial, from D. F computes in $G$, defined in E.

*Why G does not belong.* It is false: for odd $p$ the group $(\mathbb{Z}/p)^2 \rtimes C_p$ of [[tech.build-a-semidirect-product.eg-order-p-cubed]] has exponent $p$ and so no cyclic subgroup of order $p^2$. It is also not needed: an existence proof does not need uniqueness.

*Why H does not belong.* $p$ does not divide $p^2 - 1$, since $p^2 - 1 \equiv -1 \pmod p$. The divisibility that matters is that $p$ divides $|\operatorname{Aut}(\mathbb{Z}/p^2)| = p(p - 1)$, and lines A to C exhibit an element of order $p$ there directly.

For $p = 2$ the proof gives $t = 3$, with $3^2 = 9 \equiv 1 \pmod 4$, and $G$ is $D_4$.

**Techniques.** [[tech.build-a-semidirect-product]], with [[tech.define-on-generators-and-check-relations]] for line C.

**Where else.** [[grp.products.order-p-cubed-as-semidirect]]; [[grp.homs.order-of-one-plus-p]], which finds the order of $1 + p$ modulo every power of $p$; [[grp.pgroups.non-abelian-order-p-cubed-odd]].

</details>

<!-- unit: kind=exercise id=x.tech.build-a-semidirect-product.10 form=true-false marking=rule level=3 check=attacked -->
**Exercise 10.** True or false: there is a group $G$ with a normal subgroup $N$ isomorphic to $S_3$ such that $G/N$ has order $2$ and $G$ is not isomorphic to $S_3 \times C_2$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The wording invites the move: $N = S_3$, $H = C_2$, and $S_3$ has non-trivial automorphisms. But every automorphism of $S_3$ is inner, and an action by inner automorphisms gives a direct product ([[grp.products.inner-action-gives-direct-product]]); and a non-split $G$ would not come from the move anyway. So the move cannot settle the question, and the natural thing is to study an arbitrary $G$ through the action of $G$ on $N$ by conjugation.

**Answer.** False.

Let $G$ be such a group; it has $12$ elements. Conjugation gives a homomorphism $\gamma \colon G \to \operatorname{Aut}(N)$, $\gamma(g)(n) = g n g^{-1}$, with kernel the centraliser $C_G(N)$. Restricted to $N$, $\gamma$ is injective, because its kernel there is $Z(N) = Z(S_3) = \lbrace e \rbrace$. So $\gamma(G)$ has at least $6$ elements. $\operatorname{Aut}(S_3)$ has exactly $6$ elements ([[x.tech.define-on-generators-and-check-relations.08]]), so $\gamma$ is onto and $K = C_G(N)$ has $12/6 = 2$ elements. Now $K$ is normal (a kernel), $N$ is normal, $K \cap N = Z(N) = \lbrace e \rbrace$, and $|NK| = 6 \cdot 2 = 12$ ([[grp.cosets.product-formula]]), so $NK = G$. By [[grp.products.internal-direct-product]], $G \cong N \times K \cong S_3 \times C_2$.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]], then [[tech.recognise-a-product-from-inside]].

**Where else.** [[grp.homs.n-over-c]]; [[grp.products.holomorph-of-complete-group]], for groups whose automorphisms are all inner and whose centre is trivial; [[grp.classification.eg-s3-times-c2-is-d6]].

</details>

<!-- unit: kind=exercise id=x.tech.build-a-semidirect-product.11 form=fill-step marking=rule level=2 check=attacked,script -->
**Exercise 11.** The following proof that there is a non-abelian group of order $28$ with exactly one element of order $2$ has one step missing. Supply it.

1. Let $\iota$ be the inversion $x \mapsto -x$ of $\mathbb{Z}/7$. It is an automorphism, $\iota \ne \mathrm{id}$ because $\iota(1) = 6$, and $\iota^2 = \mathrm{id}$.
2. (Missing.)
3. Let $G = \mathbb{Z}/7 \rtimes_f C_4$. It has $28$ elements and is not abelian, because $f$ is not trivial.
4. $b^2$ acts as $f(b)^2 = \iota^2 = \mathrm{id}$. So $(x, b^2)^2 = (x + x, b^4) = (2x, e)$, which is $e$ only for $x = 0$. Also $(x, e)^2 = (2x, e) \ne e$ when $x \ne 0$.
5. For odd $j$, $(x, b^j)^2 = (x + \iota(x), b^{2j}) = (0, b^2) \ne e$.
6. So $(0, b^2)$ is the only element of order $2$ in $G$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Step 3 uses a homomorphism $f$ from $C_4$ to $\operatorname{Aut}(\mathbb{Z}/7)$ that is not trivial, and step 4 uses $f(b) = \iota$. So step 2 must produce that homomorphism from the automorphism of step 1.

**The missing step.** Write $C_4 = \langle b \mid b^4 \rangle$. Since $\iota^4 = (\iota^2)^2 = \mathrm{id}$, the one relator holds at $b \mapsto \iota$, so there is a homomorphism $f \colon C_4 \to \operatorname{Aut}(\mathbb{Z}/7)$ with $f(b) = \iota$ ([[grp.free.von-dyck]]); it is not trivial because $\iota \ne \mathrm{id}$.

The group is $\mathrm{Dic}_7$.

**Techniques.** [[tech.define-on-generators-and-check-relations]] for the missing step, inside [[tech.build-a-semidirect-product]].

**Where else.** [[grp.zoo.dicn-small-and-odd-cases]], where for odd $n$ the dicyclic group is $\mathbb{Z}/n \rtimes C_4$ with inversion; [[grp.zoo.dicn-existence]]; [[grp.classification.order-4p]].

</details>

<!-- unit: kind=exercise id=x.tech.build-a-semidirect-product.12 form=prove marking=judged level=3 check=attacked -->
**Exercise 12.** Let $G$ be a non-abelian group of order $21$. Show that $G$ is isomorphic to $\mathbb{Z}/7 \rtimes C_3$ with the generator of $C_3$ acting as $\mu_2$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The group is given, and arbitrary; nothing is to be constructed. The statement is a completeness claim, so the work is inside $G$: find a normal subgroup and a complement, then pin down the action.

*A normal subgroup of order $7$.* The number $n_7$ of Sylow $7$-subgroups divides $3$ and is $\equiv 1 \pmod 7$, so $n_7 = 1$ and the Sylow $7$-subgroup $P = \langle a \rangle$ is normal ([[grp.sylow.counting]], [[grp.sylow.normal-iff-unique]]). Let $Q = \langle c \rangle$ be a subgroup of order $3$ ([[grp.actions.cauchy]]).

*$G$ is a semidirect product.* $P \cap Q = \lbrace e \rbrace$, since its order divides $7$ and $3$, and $|PQ| = 21$, so $PQ = G$. By [[grp.products.internal-semidirect-product]], $G \cong P \rtimes Q$ with $Q$ acting on $P$ by conjugation.

*The action.* $c a c^{-1} = a^t$ for some $t$, since $P$ is normal. Then $a = c^3 a c^{-3} = a^{t^3}$, so $t^3 \equiv 1 \pmod 7$, and $t \in \lbrace 1, 2, 4 \rbrace$. If $t = 1$ then $a$ and $c$ commute and $G$ is abelian, which is excluded. If $t = 4$, replace $c$ by $c^2$, another generator of $Q$: $c^2 a c^{-2} = a^{16} = a^2$. So $Q$ has a generator acting on $P$ as $a \mapsto a^2$, and with $P \cong \mathbb{Z}/7$ via $a^x \leftrightarrow x$ this is the action $\mu_2$.

**Techniques.** [[tech.narrow-the-sylow-count]], [[tech.recognise-a-product-from-inside]], then [[tech.classify-actions-up-to-equivalence]] (the change of generator).

**Where else.** [[grp.sylow.order-pq-structure]]; [[grp.classification.twist-up-to-generator-change]]; [[grp.classification.eg-order-21]].

</details>

<!-- unit: kind=exercise id=x.tech.build-a-semidirect-product.13 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 13.** Show that there is a group $G$ of order $56$ with a normal subgroup $N$ isomorphic to $(\mathbb{Z}/2)^3$, such that $G/N$ is cyclic of order $7$ and the only normal subgroups of $G$ contained in $N$ are $\lbrace e \rbrace$ and $N$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A group with a prescribed normal subgroup and quotient is wanted; build it. $\operatorname{Aut}((\mathbb{Z}/2)^3) = GL_3(\mathbb{F}_2)$ has $(8 - 1)(8 - 2)(8 - 4) = 168 = 7 \cdot 24$ elements ([[grp.linear.order-of-gl]]), so an element of order $7$ exists. The last condition is about the action, and an element of order $7$ that moves the non-zero vectors in a single cycle will give it.

*An automorphism of order $7$.* Let $e_1, e_2, e_3$ be the standard basis of $N = \mathbb{F}_2^3$ and let $C$ be the linear map with $C e_1 = e_2$, $C e_2 = e_3$, $C e_3 = e_1 + e_2$. Following $e_1$:

$$e_1 \mapsto e_2 \mapsto e_3 \mapsto e_1 + e_2 \mapsto e_2 + e_3 \mapsto e_1 + e_2 + e_3 \mapsto e_1 + e_3 \mapsto e_1 .$$

(For instance $C(e_1 + e_2 + e_3) = e_2 + e_3 + e_1 + e_2 = e_1 + e_3$.) This orbit has $7$ elements, all the non-zero vectors. So $C$ is a bijection of $N$, hence an automorphism, $C \ne \mathrm{id}$, and $C^7$ fixes $e_1$; since $C^7$ commutes with $C$, it fixes every $C^k e_1$, that is every non-zero vector, so $C^7 = \mathrm{id}$.

*The group.* $b \mapsto C$ defines a homomorphism $C_7 \to \operatorname{Aut}(N)$, and $G = N \rtimes C_7$ has $56$ elements, a normal subgroup $\hat N \cong (\mathbb{Z}/2)^3$, and $G/\hat N \cong C_7$.

*Normal subgroups inside $\hat N$.* Let $M \le \hat N$ be normal in $G$. Conjugation by $(0, b)$ sends $(v, e)$ to $(Cv, e)$, so $M$ corresponds to a subgroup of $N$ mapped into itself by $C$. If it contains a non-zero vector, it contains its orbit under $C$, which is every non-zero vector; then $M = \hat N$. Otherwise $M$ is trivial.

**Techniques.** [[tech.build-a-semidirect-product]], with [[tech.do-linear-algebra-over-fp]] for the automorphism.

**Where else.** [[grp.products.holomorph-of-elementary-abelian]]; [[grp.solvable.minimal-normal-elementary-abelian]], of which $\hat N$ is an instance; [[grp.linear.order-of-gl]], which counts $GL_n(\mathbb{F}_q)$.

</details>

<!-- unit: kind=exercise id=x.tech.build-a-semidirect-product.14 form=explore marking=judged level=3 check=attacked -->
**Exercise 14.** (a) For each $n \le 30$, decide whether every group of order $n$ is abelian. (b) Look at the list of $n$ for which the answer is yes, and state a conjecture about which $n$ have this property. (c) Test the conjecture on the odd numbers from $31$ to $55$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Every "no" in (a) is an existence claim, answered by producing one non-abelian group; every "yes" is a claim about all groups of order $n$, answered by a theorem. Treat the two kinds separately.

**(a)** *A non-abelian group exists* for $n = 6, 8, 10, 12, 14, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30$. For even $n = 2m$ with $m \ge 3$, $D_m = \mathbb{Z}/m \rtimes C_2$ with inversion is non-abelian, since inversion is not the identity on $\mathbb{Z}/m$ for $m \ge 3$. For $21$: $\mathbb{Z}/7 \rtimes C_3$ with $\mu_2$. For $27$: $\mathbb{Z}/9 \rtimes C_3$ with $\mu_4$ ([[tech.build-a-semidirect-product.eg-order-p-cubed]]).

*Every group is abelian* for $n = 1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29$: $1$ and primes, since groups of prime order are cyclic ([[grp.cosets.lagrange]]); $4, 9, 25$, squares of primes ([[grp.pgroups.order-p-squared]]); and $15$, by [[grp.sylow.order-pq]].

**(b)** In the "yes" list, no prime appears to a power above $2$; and whenever $p$ and $q$ both divide $n$, $p$ does not divide $q - 1$, nor $q^2 - 1$ when $q^2$ divides $n$. The second clause is what rules out $6$ ($2 \mid 3 - 1$), $21$ ($3 \mid 7 - 1$) and also $12$ ($3 \mid 2^2 - 1$, which is how $A_4 = V_4 \rtimes C_3$ arises). Conjecture: *every group of order $n = p_1^{a_1} \cdots p_k^{a_k}$ is abelian if and only if every $a_i \le 2$ and no $p_j$ divides $p_i^{a_i} - 1$.* The "only if" half is a list of constructions by the move: $p^3 \mid n$ gives a non-abelian group of order $p^3$ times a cyclic group; $p_j \mid p_i - 1$ gives $\mathbb{Z}/p_i \rtimes C_{p_j}$; $p_j \mid p_i + 1$ with $p_i^2 \mid n$ gives $(\mathbb{Z}/p_i)^2 \rtimes C_{p_j}$, since $p_j$ then divides $|GL_2(\mathbb{F}_{p_i})| = (p_i^2 - 1)(p_i^2 - p_i)$. Each times a cyclic group of the remaining order. The "if" half needs more than this lesson; it is a known theorem, and is not proved here.

**(c)** Odd $n$ from $31$ to $55$: primes $31, 37, 41, 43, 47, 53$ are "yes". Composite: $33 = 3 \cdot 11$ and $35 = 5 \cdot 7$ pass the test (yes); $39 = 3 \cdot 13$ fails, as $3 \mid 12$ (no, and indeed $\mathbb{Z}/13 \rtimes C_3$ exists); $45 = 3^2 \cdot 5$ passes, as $5 \nmid 8$ and $3 \nmid 4$ (yes); $49 = 7^2$ passes (yes); $51 = 3 \cdot 17$ passes (yes); $55 = 5 \cdot 11$ fails, as $5 \mid 10$ (no, Problem 1). Where a theorem from the earlier clusters is available (orders $pq$ and $p^2$) it agrees; at order $45$, the Sylow $5$-subgroup count divides $9$ and is $1$ modulo $5$, and the Sylow $3$-subgroup count divides $5$ and is $1$ modulo $3$. Both counts are therefore $1$. The two normal Sylow subgroups have coprime orders and form an internal direct product. Each is abelian, by its prime or prime-square order.

*What else a reader might find.* The only even "yes" orders are $2$ and $4$, since $D_m$ is non-abelian for every $m \ge 3$; in the test this is the case $p_j = 2$, which divides $p_i - 1$ for every odd prime $p_i$. And the "yes" orders are cube-free. More than one prime can occur to the second power: $5^2 7^2$ passes the test because $5$ does not divide $7^2-1$ and $7$ does not divide $5^2-1$.

**Techniques.** [[tech.build-a-semidirect-product]] for every "no"; [[tech.tabulate-and-guess]] for (b). The "yes" cases apply theorems directly.

**Where else.** [[grp.classification.order-up-to-15]]; [[grp.zoo.false-odd-order-groups-are-abelian]]; [[tech.build-a-semidirect-product.eg-smallest-non-abelian-odd-order]].

</details>

## Where it lives

The move is [[tech.build-a-semidirect-product]] in the registry. Places where it is used, or where the plan of the library calls for it:

- **Its foundation.** [[grp.products.semidirect-product]], [[grp.products.semidirect-product-is-a-group]] and [[grp.products.semidirect-structure]] say what the move produces; [[grp.products.semidirect-abelian-iff]] says when the result is non-abelian.
- **Groups of order $pq$ and metacyclic groups.** [[grp.products.nonabelian-group-of-order-pq]], [[grp.sylow.order-pq]], [[grp.sylow.affine-group-of-order-pq]], [[grp.products.metacyclic-construction]] and [[grp.zoo.c7-c3]].
- **The holomorph and affine groups.** [[grp.products.holomorph]], [[grp.products.holomorph-of-cyclic]], [[grp.products.holomorph-of-elementary-abelian]], [[grp.products.affine-group]], [[grp.products.automorphisms-become-inner]] and [[grp.zoo.f20]].
- **Dihedral and dicyclic groups.** [[grp.products.dihedral-as-semidirect]], [[grp.products.generalised-dihedral]], [[grp.zoo.dicn-existence]] (built as a semidirect product, then a quotient taken) and [[grp.zoo.dicn-small-and-odd-cases]].
- **$p$-groups.** [[grp.products.order-p-cubed-as-semidirect]], [[grp.pgroups.order-p-cubed]], [[grp.pgroups.non-abelian-order-p-cubed-odd]] and [[grp.zoo.heisenberg-p]].
- **Classification, the existence half.** [[grp.products.semidirect-products-of-order-12]], [[grp.classification.order-12]], [[grp.classification.order-4p]], [[grp.classification.order-30]] and [[grp.classification.eg-order-45-and-75]]: each list of groups is shown to be realised by building its members.
- **Symmetric groups and geometry.** [[grp.products.sn-as-semidirect]] ($S_4 = V_4 \rtimes S_3$) and [[grp.products.euclidean-group]].
- **Extensions.** [[grp.extensions.split-extension]]: a semidirect product is exactly a split extension, so the move builds every split extension and no other.
- **In this lesson.** Problems 1 to 3; the six worked instances; Exercises 1, 3, 7, 9, 11 and 13, the existence half of Exercise 14, and the failed construction in Exercise 5.

## Check record

**Attack, 10 December 2026.** The mathematical review re-derived the constructions, non-existence arguments and isomorphism claims. [SageMath checks](../audit/cas/sage/technique-build-semidirect.py) recompute matrix orders, concrete actions, element counts and the finite census in Exercise 14.

- The inner-action example now explains why every action on the centreless group $S_3$ has a homomorphic lift.
- The worked example distinguishes four actions on the group of order five from three resulting isomorphism types.
- The cyclic-kernel construction of order $p^3$ now justifies its exponent by ruling out an element of order $p^3$.
- Exercise 7 identifies the constructed group with $A_4$ by identifying its conjugation action.
- Exercise 14 now forces both Sylow subgroups at order 45 to be normal and allows more than one squared prime in an abelian order.

**Script.** `checks/build-a-semidirect-product.py` runs in about four seconds and prints one line for each unit it checks. It builds each semidirect product literally, as a set of pairs with the twisted product, and checks associativity outright for every such product of order at most $60$ (and for the group of order $24$ in the automorphism instance). A claimed homomorphism or isomorphism is checked by building the map element by element from images of generators and testing consistency; claimed non-isomorphisms are checked by comparing numbers of elements of each order, and claimed isomorphisms by finding an explicit isomorphism.

**Units marked `script`.** Every concrete claim in the unit is asserted. [[tech.build-a-semidirect-product.eg-three-actions-of-c4-on-c5]]: the four actions, the order statistics, centres and involution counts, $G_2 \cong G_3$, $G_2 \not\cong G_4$, that $G_2$ is isomorphic to the group of affine maps of $\mathbb{F}_5$ and $G_4$ is generated by an element of order $10$ and one of order $4$ that inverts it, and that $D_{10}$ has no element of order $4$. [[tech.build-a-semidirect-product.eg-automorphism-made-inner]]: that $\alpha$ is an automorphism of order $3$, the conjugation formula, the class of six elements, and an explicit isomorphism with $SL_2(\mathbb{F}_3)$. The three false statements: hom counts into $\operatorname{Aut}(N)$ for $N = C_1, C_2, C_3, C_4, V_4$ (the "smallest witness" arguments take as known that these are all the groups of order at most $4$), the three products $V_4 \rtimes C_2$ each isomorphic to $D_4$, the order-$21$ isomorphism, and the involution counts for $C_4$, $Q_8$ and the two $\mathbb{Z}/4 \rtimes C_2$. Exercises 2, 3, 4, 5, 6, 7, 8, 11 and 13: in Exercise 4 the script lists all subgroups of $Q_8$ and of $D_4$ and searches for a normal subgroup with a complement; in Exercise 5 it computes the failure of associativity; in Exercise 13 it counts $GL_3(\mathbb{F}_2)$ and lists the normal subgroups of $G$ inside $\hat N$.

**Units for which the original script checks instances only.** [[tech.build-a-semidirect-product.eg-order-pq]]: the six pairs $(p, q)$ in the list, and the identification with $S_3$ and $D_5$. [[tech.build-a-semidirect-product.eg-smallest-non-abelian-odd-order]]: the arithmetic and the group of order $21$; the statements that groups of orders $9$ and $15$ are abelian are cited, not checked. [[tech.build-a-semidirect-product.eg-order-p-cubed]]: $p = 2, 3, 5, 7$, including exponents and the identification with $D_4$ for $p = 2$. [[tech.build-a-semidirect-product.eg-holomorph]]: $n = 2, \dots, 12$, and the isomorphism of the holomorph of $V_4$ with $S_4$. Exercise 1: every $t$ in the list, and the arithmetic; the non-existence half is the cited theorem. Exercise 9: $p = 2, 3, 5, 7$. Exercise 10: $|\operatorname{Aut}(S_3)| = 6$, and that among the five groups $C_{12}$, $C_6 \times C_2$, $D_6$, $\mathrm{Dic}_3$, $A_4$ only $D_6$ has a normal subgroup isomorphic to $S_3$, with $D_6 \cong S_3 \times C_2$; the script computation covers only these finite examples. Exercise 12: the arithmetic modulo $7$. Exercise 14: the constructions for $n \le 30$, and that the arithmetic test of (b) picks out exactly the "yes" list up to $30$ and the verdicts given for $31$ to $55$; the "yes" verdicts themselves rest on the cited theorems.

**Not checked by the script.** The general arguments of the units; the "if" half of the conjecture in Exercise 14, which is stated as known and not proved. The three opening problems and the comparisons under "Near techniques" are not units; their concrete claims are asserted.
