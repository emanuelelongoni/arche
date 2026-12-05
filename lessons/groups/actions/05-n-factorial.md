---
id: lesson.grp.actions.n-factorial
title: The n! theorem and subgroups of smallest prime index
cluster: grp.actions
state: draft
assumes:
  - id: grp.actions.coset-action
    reason: Every proof starts from the action of G on the left cosets of H by left multiplication, and uses that it is an action, that it is transitive, that the stabiliser of aH is aHa^{-1} and that its kernel is the core of H.
  - id: grp.actions.action
    reason: The proof of the n! theorem uses the second form of an action, a homomorphism from G to the symmetric group of the set acted on, and takes its kernel and image.
  - id: grp.actions.orbit-stabiliser
    reason: Proof B of the theorem on smallest prime index uses that the size of an orbit of the finite group H divides the order of H.
  - id: grp.actions.stabilisers-conjugate
    reason: The example on the bounds uses that the conjugates of the stabiliser of a point in S_n are the stabilisers of the other points, to find a core.
  - id: grp.actions.orbit
    reason: Proof B of the theorem on smallest prime index uses that the orbits of H partition the set of cosets.
  - id: grp.cosets.core
    reason: The theorems are stated with the core of H, the intersection of the conjugates of H; the worked example on S_4 uses that it is the largest normal subgroup of G inside H.
  - id: grp.cosets.index-multiplicative
    reason: The proof of the n! theorem writes the index of the core in G as n times its index in H.
  - id: grp.cosets.lagrange
    reason: The proof of the n! theorem uses that the order of a subgroup of S_n divides n!, and both proofs of the theorem on smallest prime index use that the order of H divides the order of G.
  - id: grp.cosets.normal-subgroup
    reason: Proof B of the theorem on smallest prime index ends by checking the definition of a normal subgroup.
  - id: grp.homs.first-isomorphism
    reason: The proof of the n! theorem identifies the quotient of G by the core with the image of G in the symmetric group.
  - id: grp.homs.kernel-normal
    reason: The proof of the n! theorem obtains that the core is normal from its being a kernel.
  - id: grp.homs.simple-group
    reason: The theorem on simple groups is stated for a simple group, and its proof uses that a normal subgroup of a simple group is trivial or the whole group.
  - id: grp.permutations.sign
    reason: The proof of the theorem on simple groups follows the action by the sign homomorphism.
  - id: grp.permutations.alternating-group
    reason: The theorem on simple groups places the group inside A_n, and uses that A_n has order n!/2.
  - id: grp.zoo.a4
    reason: Case 1 of the opening pair computes in A_4 and uses that V_4 is normal in it.
  - id: grp.zoo.dn
    reason: Case 2 of the opening pair computes in D_6 with the relations of a dihedral group.
techniques: [tech.act-on-cosets, tech.compare-the-order-with-n-factorial, tech.use-the-smallest-prime-divisor, tech.squeeze-by-coprime-divisibility, tech.show-normal-as-a-kernel, tech.combine-all-conjugates, tech.list-the-possible-kernels, tech.restrict-the-action-to-a-subgroup, tech.compare-sizes-to-force-equality, tech.realise-inside-a-concrete-group, tech.search-the-small-groups-first, tech.work-in-a-quotient, tech.lift-from-a-quotient, tech.act-on-itself-by-translation, tech.pair-off-with-an-involution, tech.pin-down-a-map-by-generator-images, tech.test-against-infinite-groups]
connections:
  - from: grp.actions.n-factorial
    rel: uses
    to: grp.actions.coset-action
    reason: The theorem is the first isomorphism theorem applied to the homomorphism from G to the symmetric group of the set of cosets of H, whose kernel is the core of H, followed by Lagrange's theorem in S_n.
  - from: grp.actions.n-factorial
    rel: generalises
    to: grp.permutations.cayley
    reason: For H the trivial subgroup the set of cosets is G itself and the core is trivial, so part 1 says that G is isomorphic to a subgroup of the symmetric group of the set G.
  - from: grp.cosets.index-two-normal
    rel: specialises
    to: grp.actions.n-factorial
    reason: For n = 2 part 3 says that the index of the core in H divides 1! = 1, so H equals its core and is normal; this holds for infinite groups too.
  - from: grp.actions.smallest-prime-index
    rel: generalises
    to: grp.cosets.index-two-normal
    reason: For a finite group of even order the smallest prime dividing the order is 2, and the theorem then says that a subgroup of index 2 is normal.
  - from: grp.actions.smallest-prime-index
    rel: uses
    to: grp.actions.n-factorial
    reason: Proof A takes the divisibility of (p-1)! by the index of the core in H from part 3 of the n! theorem. Proof B does not use the n! theorem.
  - from: grp.actions.n-factorial
    rel: illuminates
    to: grp.cosets.poincare
    reason: A subgroup of index n has at most n conjugates, so Poincaré's theorem bounds the index of the core by n^n; part 2 improves the bound to n! and adds that the index divides n!.
  - from: grp.actions.small-primes-missing-from-h
    rel: generalises
    to: grp.actions.smallest-prime-index
    reason: When the index is the smallest prime p dividing the order of the finite group G, every prime dividing |H| is at least p, so the hypothesis on |H| holds; G is finite in both theorems.
  - from: grp.actions.index-three
    rel: uses
    to: grp.actions.n-factorial
    reason: Its proof takes the image of G in S_3 from part 2, of order 3 or 6, and pulls back the even permutations.
  - from: grp.pgroups.maximal-subgroups
    rel: uses
    to: grp.actions.smallest-prime-index
    reason: In a group of order a power of p the only prime dividing the order is p, so a subgroup of index p is normal; this is Exercise 4, and it is half of the statement about maximal subgroups of a p-group.
  - from: grp.sylow.no-simple-below-60
    rel: uses
    to: grp.actions.n-factorial
    reason: A group with a proper subgroup of index n whose order does not divide n! has a normal subgroup other than the identity and itself; with a Sylow subgroup of small index this rules out many orders.
checks:
  scripts: [checks/n_factorial.py]
  attack: {date: 2026-12-05, objections: 15, open: 0, note: "two rounds: round 1 read the whole lesson (2 errors, 2 unclear, 6 nits); round 2, a fresh attacker, examined the 7 changed or erroneous units and the Check record (2 unclear, 3 nits); all 15 accepted and fixed; the round-2 changes to 4 units (grp.actions.small-primes-missing-from-h, grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points, grp.actions.index-three.proof-transitive-subgroups-of-s3, grp.actions.core-nontrivial-criterion.proof-an-embedding-would-force-divisibility) and to the Techniques section are not re-examined"}
---

# The n! theorem and subgroups of smallest prime index

Throughout, $G$ is a group with identity $e$ and $H$ is a subgroup of $G$. The set of left cosets of $H$ in $G$ is written $G/H$; it is a set, and a group only when $H$ is normal. The group $G$ acts on $G/H$ by left multiplication, $g \cdot aH = gaH$ ([[grp.actions.coset-action]]). The *core* of $H$ in $G$ is the intersection of all the conjugates of $H$,

$$\operatorname{core}_G(H) = \bigcap_{g \in G} gHg^{-1},$$

and it is the largest normal subgroup of $G$ contained in $H$ ([[grp.cosets.core]]). For a set $X$, $\mathrm{Sym}(X)$ is the group of all bijections from $X$ to $X$ under composition, and $S_n$ is $\mathrm{Sym}(X)$ for the set $X$ with elements $1, \dots, n$.

## Two cases first

<!-- unit: kind=pair id=grp.actions.pair-twelve-elements-on-three-cosets check=attacked,script -->
**Two groups of order twelve, each permuting three cosets.**

*Case 1: $A_4$ and the cosets of $V_4$.* Let $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, a subgroup of $A_4$ with four elements, and let $c = (1\,2\,3)$. The subgroup $V$ has three left cosets in $A_4$: $V$, $cV$ and $c^2V$. Multiplying on the left by $c$ carries $V$ to $cV$, $cV$ to $c^2V$, and $c^2V$ to $c^3V = V$. Now take $v \in V$. Conjugation in $S_4$ keeps the cycle type of a permutation, and $V$ contains every permutation of $A_4$ that is a product of two disjoint transpositions, so $a^{-1}va \in V$ for every $a \in A_4$. Hence $v \cdot aV = vaV = a(a^{-1}va)V = aV$: each of the four elements of $V$ leaves every coset where it is. Every element of $A_4$ is $c^iv$ with $i \in \lbrace 0, 1, 2 \rbrace$ and $v \in V$, and it moves the cosets exactly as $c^i$ does. So the twelve elements of $A_4$ produce only three permutations of the three cosets, each produced by four elements.

*Case 2: $D_6$ and the cosets of a subgroup of order four.* Let $D_6$ be the group of the twelve symmetries of a regular hexagon, with $r$ a rotation of order $6$ and $s$ a reflection, so that $r^6 = e$, $s^2 = e$ and $sr = r^{-1}s$. The half turn $r^3$ commutes with $r$ and with $s$ (because $sr^3 = r^{-3}s = r^3s$), hence with every element. Let

$$K = \lbrace e,\ r^3,\ s,\ r^3s \rbrace ,$$

a subgroup of order $4$. It has three left cosets: $K$, $rK$ and $r^2K$. Multiplying on the left by $r$ carries $K$ to $rK$, $rK$ to $r^2K$, and $r^2K$ to $r^3K = K$. Multiplying by $s$ fixes $K$, carries $rK$ to $srK = r^{-1}sK = r^{-1}K = r^2r^3K = r^2K$, and carries $r^2K$ back to $rK$. Multiplying by $r^3$ fixes every coset, because $r^3aK = ar^3K = aK$. Working through all twelve elements in this way gives the table.

| What happens to the three cosets | Produced by exactly |
|---|---|
| each coset stays where it is | $e,\ r^3$ |
| $K \to rK \to r^2K \to K$ | $r,\ r^4$ |
| $K \to r^2K \to rK \to K$ | $r^2,\ r^5$ |
| $K$ stays; $rK$ and $r^2K$ change places | $s,\ r^3s$ |
| $rK$ stays; $K$ and $r^2K$ change places | $r^2s,\ r^5s$ |
| $r^2K$ stays; $K$ and $rK$ change places | $rs,\ r^4s$ |

So the twelve elements of $D_6$ produce all six permutations of the three cosets, each produced by two elements.

**Prompt.** In each case, how many elements of the group leave every coset where it is? Could that number have been $1$? Where do those elements lie in relation to the subgroup whose cosets are being permuted, and in relation to its conjugates? How many different permutations of the cosets arise in each case, and how are those two numbers related to $3$ and to $6 = 3!$?

<details>
<summary>What the two cases share</summary>

In Case 1 four elements leave every coset where it is; in Case 2 two do. The number could not have been $1$ in either case. There are only $3! = 6$ permutations of three cosets and the group has $12$ elements, so two different elements $g \ne h$ produce the same permutation, and then $g^{-1}h \ne e$ leaves every coset where it is.

An element $k$ that fixes every coset fixes in particular the coset $H$ itself, the subgroup whose cosets are permuted: $kH = H$, so $k \in H$. More exactly, $k$ fixes the coset $aH$ when $a^{-1}ka \in H$, that is, when $k \in aHa^{-1}$. So the elements fixing every coset are the elements common to all the conjugates of $H$. In Case 1 the subgroup $V$ is normal, its conjugates all equal $V$, and all of $V$ fixes every coset. In Case 2 the subgroup $K$ is not normal: $rKr^{-1} = \lbrace e, r^3, r^2s, r^5s \rbrace$ and $r^2Kr^{-2} = \lbrace e, r^3, r^4s, rs \rbrace$. The three conjugates have only $e$ and $r^3$ in common, and only that half of $K$ fixes every coset.

The numbers of permutations that arise are $12/4 = 3$ and $12/2 = 6$. Both are multiples of $3$, the number of cosets, and both divide $6 = 3!$, the number of all permutations of three objects. The theorem below says that this always happens.

</details>

## Statements

<!-- unit: kind=theorem id=grp.actions.n-factorial check=attacked -->
**Theorem (the $n!$ theorem).** Let $H$ be a subgroup of a group $G$, and let $N = \operatorname{core}_G(H)$ be the intersection of all the conjugates of $H$ in $G$.

1. $N$ is the kernel of the action of $G$ on the set $G/H$ of left cosets of $H$. It is a normal subgroup of $G$ contained in $H$, and the quotient group $G/N$ is isomorphic to a subgroup of $\mathrm{Sym}(G/H)$, namely to the group of permutations of the cosets that the elements of $G$ produce. That group of permutations is transitive on $G/H$.

Suppose now that the index $[G : H] = n$ is finite. Then:

2. $G/N$ is isomorphic to a subgroup of $S_n$. So the index $[G : N]$ is finite, $n$ divides $[G : N]$, and $[G : N]$ divides $n!$.
3. $[H : N]$ divides $(n-1)!$.

Part 1 needs no finiteness at all. Parts 2 and 3 need only that the index of $H$ is finite; $G$ itself may be infinite. Since $[G : N] = n\,[H : N]$, the divisibility in part 3 and the divisibility "$[G:N]$ divides $n!$" in part 2 say the same thing.

<!-- unit: kind=theorem id=grp.actions.core-nontrivial-criterion check=attacked -->
**Theorem (when the core cannot be trivial).** Let $H$ be a proper subgroup of finite index $n$ in a group $G$, and let $N = \operatorname{core}_G(H)$. Suppose that $G$ is not isomorphic to a subgroup of $S_n$. This holds in particular in each of the following cases:

- $G$ is finite and $|G|$ does not divide $n!$ (for instance, when $|G| > n!$, since a divisor of $n!$ is at most $n!$);
- $G$ is infinite.

Then $N$ is a normal subgroup of $G$ with $N \ne \lbrace e \rbrace$ and $N \ne G$. In particular $G$ is not simple.

The hypothesis that $H$ is proper gives $N \ne G$; the hypothesis on $G$ gives $N \ne \lbrace e \rbrace$.

<!-- unit: kind=theorem id=grp.actions.smallest-prime-index check=attacked -->
**Theorem (a subgroup of smallest prime index is normal).** Let $G$ be a finite group with more than one element, and let $p$ be the smallest prime that divides $|G|$. If $H$ is a subgroup of $G$ with $[G : H] = p$, then $H$ is normal in $G$.

The theorem does not say that a subgroup of index $p$ exists. For $p = 2$ it says that a subgroup of index $2$ in a finite group is normal, which is [[grp.cosets.index-two-normal]] for finite groups.

<!-- unit: kind=theorem id=grp.actions.simple-group-embeds-in-an check=attacked -->
**Theorem (a simple group with a subgroup of index $n$ lies in $A_n$).** Let $G$ be a simple group with more than two elements, and suppose that $G$ has a subgroup $H$ of finite index $n > 1$. Then $G$ is isomorphic to a subgroup of the alternating group $A_n$. In particular $G$ is finite and $|G|$ divides $n!/2$.

Each hypothesis is used: that $G$ is simple, twice; that $n > 1$, to make the core a proper subgroup; that $|G| > 2$, to rule out an injective homomorphism from $G$ to a group of order $2$.

<!-- unit: kind=theorem id=grp.actions.small-primes-missing-from-h check=attacked -->
**Theorem (no small primes in the order of $H$).** Let $H$ be a finite subgroup of finite index $n \ge 2$ in a group $G$, and suppose that no prime smaller than $n$ divides $|H|$. Then $H$ is normal in $G$.

$G$ is then finite, of order $[G : H]\,|H| = n\,|H|$, since it is the union of $n$ cosets of $H$, each with $|H|$ elements. When $n = p$ is the smallest prime dividing $|G|$, every prime dividing $|H|$ divides $|G|$ and so is at least $p$; so [[grp.actions.smallest-prime-index]] is a special case. Conversely, when $n = p$ is any prime, the hypothesis already makes $p$ the smallest prime dividing $|G|$, because the primes dividing $|G| = p\,|H|$ are $p$ and the primes dividing $|H|$, which are all at least $p$. So for a prime $n$ the theorem says exactly what [[grp.actions.smallest-prime-index]] says, and what it adds is the case of a composite $n$, such as $n = 4$ with $|H| = 35$ ([[grp.actions.eg-normal-by-core-arithmetic]]).

<!-- unit: kind=theorem id=grp.actions.index-three check=attacked -->
**Theorem (index three).** Let $H$ be a subgroup of index $3$ in a group $G$, and suppose that $H$ is not normal. Then $G/\operatorname{core}_G(H)$ is isomorphic to $S_3$, and $G$ has a normal subgroup of index $2$.

$G$ need not be finite.

<!-- unit: kind=theorem id=grp.actions.power-lands-in-subgroup check=attacked -->
**Theorem (a power lands in the subgroup).** Let $H$ be a subgroup of finite index $n$ in a group $G$. For every $g \in G$ there is an integer $k$ with $1 \le k \le n$ and $g^k \in H$; and $g^{n!}$ lies in the core of $H$.

## Proofs

<!-- unit: kind=proof id=grp.actions.n-factorial.proof-act-on-cosets of=grp.actions.n-factorial check=attacked -->
**Proof of the $n!$ theorem.**

*Idea.* The action of $G$ on the cosets of $H$ is a homomorphism from $G$ to a symmetric group, and its kernel is the core. The first isomorphism theorem places $G/N$ inside the symmetric group, and Lagrange's theorem in $S_n$ gives the divisibility.

*Part 1.* Write $X = G/H$. By [[grp.actions.coset-action]], the rule $g \cdot aH = gaH$ is an action of $G$ on $X$; it is transitive; the stabiliser of the coset $aH$ is $aHa^{-1}$ (because $gaH = aH$ exactly when $a^{-1}ga \in H$); and so the set of elements that fix every coset is $\bigcap_{a \in G} aHa^{-1} = N$. In its second form ([[grp.actions.action]]) the action is the homomorphism

$$\varphi \colon G \to \mathrm{Sym}(X), \qquad \varphi(g)(aH) = gaH ,$$

and the kernel of $\varphi$ is the set of elements fixing every coset, which is $N$. A kernel is a normal subgroup ([[grp.homs.kernel-normal]]), so $N$ is normal in $G$. It is contained in $H$ because $H = eHe^{-1}$ is one of the conjugates that are intersected. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $G/N$ is isomorphic to the image $\varphi(G)$, a subgroup of $\mathrm{Sym}(X)$. The image is transitive on $X$: given cosets $aH$ and $bH$, the permutation $\varphi(ba^{-1})$ carries $aH$ to $bH$.

*Part 2.* Now $X$ has $n$ elements. Choose a bijection $\beta$ from $X$ to the set with elements $1, \dots, n$. The map $\sigma \mapsto \beta \sigma \beta^{-1}$ is an isomorphism from $\mathrm{Sym}(X)$ to $S_n$: it is a homomorphism because $\beta \sigma \tau \beta^{-1} = (\beta \sigma \beta^{-1})(\beta \tau \beta^{-1})$, and $\tau \mapsto \beta^{-1} \tau \beta$ is its inverse. So $G/N$ is isomorphic to a subgroup $P$ of $S_n$. Then $[G : N] = |G/N| = |P|$ is finite, and by Lagrange's theorem ([[grp.cosets.lagrange]]) applied to $P \le S_n$ it divides $|S_n| = n!$. Since $N \le H \le G$, the index is multiplicative ([[grp.cosets.index-multiplicative]]):

$$[G : N] = [G : H]\,[H : N] = n\,[H : N] ,$$

so $n$ divides $[G : N]$.

*Part 3.* By part 2 there is an integer $k$ with $n! = [G : N] \cdot k = n\,[H : N]\,k$. Dividing by $n$ gives $(n-1)! = [H : N] \cdot k$. $\blacksquare$

*Uses.* [[grp.actions.coset-action]], [[grp.actions.action]], [[grp.homs.kernel-normal]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]] (in $S_n$), [[grp.cosets.index-multiplicative]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.n-factorial.proof-stabiliser-acts-on-the-other-cosets of=grp.actions.n-factorial check=attacked -->
**A second proof of part 3, given part 1: let $H$ act on the other cosets.**

*Idea.* $H$ fixes the coset $H$, so it permutes the other $n - 1$ cosets among themselves. An element of $H$ that fixes all of those fixes every coset, so the kernel of this smaller action is again $N$, and $H/N$ sits inside $S_{n-1}$.

If $n = 1$ then $H = G = N$ and there is nothing to prove; let $n \ge 2$. Let $Y$ be the set of the $n - 1$ left cosets of $H$ other than $H$ itself. For $h \in H$ the permutation $\varphi(h)$ of $G/H$ fixes the point $H$, because $hH = H$. A permutation that fixes one point maps the set of the remaining points to itself, so $\varphi(h)$ restricts to a permutation of $Y$. This gives an action of the group $H$ on $Y$, the action of $G$ restricted to $H$ and to $Y$, and so a homomorphism $\rho \colon H \to \mathrm{Sym}(Y)$. An element $h \in H$ lies in the kernel of $\rho$ exactly when it fixes every coset in $Y$; since it fixes the coset $H$ as well, that is exactly when $h$ fixes every coset, that is, when $h \in N$ by part 1. So $\ker \rho = N$. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $H/N$ is isomorphic to a subgroup of $\mathrm{Sym}(Y)$, which is isomorphic to $S_{n-1}$ as in the proof above. By Lagrange's theorem, $[H : N]$ divides $(n-1)!$. $\blacksquare$

*Uses.* Part 1 of [[grp.actions.n-factorial]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]] (in $S_{n-1}$).
*Packaging.* Direct.

**Comparing the two proofs of part 3.** The first divides the statement about $G$ by $n$; it needs the multiplicativity of the index. The second never divides: it shows the stronger fact that $H/N$ is isomorphic to a subgroup of $S_{n-1}$, which says something about the structure of $H/N$ and not only about its order. For $n = 4$, for instance, the first proof allows $[H : N] = 6$, and the second adds that $H/N$ is then isomorphic to $S_3$ and so is not cyclic, since $S_3$ has no element of order $6$. Both rest on the one action of $G$ on the cosets of $H$, so they are one idea looked at from $G$ and from $H$. The second is the one that leads to Proof B below, where $H$ is again made to act on the cosets other than itself.

<!-- unit: kind=proof id=grp.actions.core-nontrivial-criterion.proof-an-embedding-would-force-divisibility of=grp.actions.core-nontrivial-criterion check=attacked -->
**Proof of the theorem on when the core cannot be trivial.**

*Idea.* If the core were trivial, $G$ itself would be the group $G/N$ that the $n!$ theorem places inside $S_n$.

By part 1 of [[grp.actions.n-factorial]], $N$ is a normal subgroup of $G$ and $N \le H$. Since $H \ne G$, also $N \ne G$. Suppose $N = \lbrace e \rbrace$. The map $g \mapsto g\lbrace e \rbrace$ is an isomorphism from $G$ to $G/\lbrace e \rbrace = G/N$, and by part 2 the group $G/N$ is isomorphic to a subgroup of $S_n$. So $G$ is isomorphic to a subgroup of $S_n$, against the hypothesis. Hence $N \ne \lbrace e \rbrace$.

For the two cases: a group isomorphic to a subgroup of $S_n$ is finite, and by Lagrange's theorem ([[grp.cosets.lagrange]]) its order divides $n!$. So an infinite group, and a finite group whose order does not divide $n!$, are not isomorphic to a subgroup of $S_n$. A finite group of order greater than $n!$ is a case of a finite group whose order does not divide $n!$, because a positive divisor of $n!$ is at most $n!$.

Last, a simple group has no normal subgroups other than $\lbrace e \rbrace$ and itself ([[grp.homs.simple-group]]), and $N$ is a normal subgroup that is neither. So $G$ is not simple. $\blacksquare$

*Uses.* Parts 1 and 2 of [[grp.actions.n-factorial]], [[grp.cosets.lagrange]], [[grp.homs.simple-group]].
*Packaging.* Contradiction, for the claim $N \ne \lbrace e \rbrace$; the rest is direct.

<!-- unit: kind=proof id=grp.actions.smallest-prime-index.proof-index-of-core-divides-p-minus-one-factorial of=grp.actions.smallest-prime-index check=attacked -->
**Proof A that a subgroup of smallest prime index is normal: squeeze the index of the core.**

*Idea.* The number $[H : N]$ divides $(p-1)!$, whose prime factors are all smaller than $p$, and it divides $|G|$, whose prime factors are all at least $p$. A number with both properties is $1$.

Let $N = \operatorname{core}_G(H)$ and $m = [H : N]$. By part 3 of [[grp.actions.n-factorial]] with $n = p$, the number $m$ divides $(p-1)!$. By Lagrange's theorem ([[grp.cosets.lagrange]]), $|H| = m\,|N|$ and $|H|$ divides $|G|$, so $m$ divides $|G|$.

Suppose $m > 1$, and let $q$ be a prime dividing $m$. Then $q$ divides $(p-1)! = 1 \cdot 2 \cdots (p-1)$. A prime that divides a product divides one of the factors, so $q$ divides some integer $j$ with $1 \le j \le p-1$, and therefore $q \le j < p$. But $q$ also divides $|G|$, and $p$ is the smallest prime dividing $|G|$, so $q \ge p$. The two inequalities contradict each other. So $m = 1$, that is, $H = N$. By part 1 of [[grp.actions.n-factorial]], $N$ is normal in $G$. $\blacksquare$

*Uses.* Parts 1 and 3 of [[grp.actions.n-factorial]], [[grp.cosets.lagrange]].
*Packaging.* Direct, with a contradiction inside to show $m = 1$. The techniques are [[tech.squeeze-by-coprime-divisibility]] (the number $m$ divides two numbers with no common prime factor), [[tech.use-the-smallest-prime-divisor]] and [[tech.show-normal-as-a-kernel]] ($H$ is shown to equal the kernel of the action).

<!-- unit: kind=proof id=grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points of=grp.actions.smallest-prime-index check=attacked -->
**Proof B that a subgroup of smallest prime index is normal: the orbits of $H$ on the cosets are single points.**

*Idea.* Let only $H$ act on the $p$ cosets. It fixes the coset $H$. The other $p - 1$ cosets fall into orbits of $H$, each of size less than $p$ and each of size dividing $|H|$. No divisor of $|G|$ lies strictly between $1$ and $p$, so every orbit is a single coset: $H$ fixes every coset, and that says $H$ is normal.

Let $X = G/H$, a set with $p$ elements, and let $H$ act on $X$ by $h \cdot aH = haH$. This is an action of $H$, because it is the action of $G$ of [[grp.actions.coset-action]] with only elements of $H$ allowed to act, and the two axioms hold for all elements of $G$. The coset $H$ is a fixed point, since $hH = H$ for every $h \in H$; so the set whose only element is the coset $H$ is an orbit. The orbits of $H$ partition $X$ ([[grp.actions.orbit]]), so every other orbit $O$ lies among the remaining $p - 1$ cosets, and $|O| \le p - 1$.

By [[grp.actions.orbit-stabiliser]] applied to the finite group $H$, the size $|O|$ divides $|H|$, and $|H|$ divides $|G|$ by Lagrange's theorem ([[grp.cosets.lagrange]]). If $|O| > 1$, then $|O|$ has a prime factor $q$, and $q \le |O| \le p - 1 < p$ while $q$ divides $|G|$; that contradicts the choice of $p$ as the smallest prime dividing $|G|$. So $|O| = 1$ for every orbit $O$ of $H$ on $X$.

That is: $haH = aH$ for all $h \in H$ and all $a \in G$. Now $haH = aH$ means $a^{-1}ha \in H$. So $a^{-1}Ha \subseteq H$ for every $a \in G$, and as $a$ runs over $G$ so does $a^{-1}$; hence $gHg^{-1} \subseteq H$ for every $g \in G$, which is the definition of a normal subgroup ([[grp.cosets.normal-subgroup]]). $\blacksquare$

*Uses.* [[grp.actions.coset-action]], [[grp.actions.orbit]], [[grp.actions.orbit-stabiliser]], [[grp.cosets.lagrange]], [[grp.cosets.normal-subgroup]]. Not [[grp.actions.n-factorial]], no symmetric group and no factorial.
*Packaging.* Direct, with a contradiction inside to show each orbit has one element. The techniques are [[tech.restrict-the-action-to-a-subgroup]] and [[tech.use-the-smallest-prime-divisor]].

**Comparing the two proofs.** Both start from the action on the cosets of $H$, and both end with the same piece of arithmetic: a number greater than $1$ that divides $|G|$ is at least $p$. They differ in what that number is. In Proof A it is the order of a group of permutations, $[H : N]$, and the bound on it comes from the order of a symmetric group. In Proof B it is the size of an orbit, and the bound on it comes from counting the cosets that are left. So Proof A needs the homomorphism to $S_p$, the first isomorphism theorem and Lagrange's theorem in $S_p$; Proof B needs only that the orbits partition the cosets, the orbit–stabiliser theorem and Lagrange's theorem for $H \le G$, with no homomorphism and no symmetric group.

What each shows that the other hides. Proof A passes through a statement that is true without any hypothesis on primes: for any finite subgroup $H$ of finite index $n$, $[H : N]$ divides $\gcd(|H|, (n-1)!)$. That statement still gives information when the squeeze does not reach $1$ (Exercises 7 and 8), and it is the form used in the second proof of [[grp.actions.small-primes-missing-from-h]] and in [[grp.actions.eg-normal-by-core-arithmetic]]. The other theorems of this lesson use part 2 instead, the image in $S_n$ or the divisibility of $[G : N]$ by $n!$, and in three of them, [[grp.actions.index-three]], [[grp.actions.core-nontrivial-criterion]] and [[grp.actions.power-lands-in-subgroup]], $H$ may be infinite, where $|H|$ has no meaning. Proof B shows what normality means for the action: $H$ is normal exactly when $H$ fixes every coset of $H$. For a finite subgroup $H$, the cosets fixed by $H$ are the cosets $aH$ with $a$ in the normaliser of $H$, since $a^{-1}Ha \subseteq H$ forces $a^{-1}Ha = H$ when $H$ is finite. Counting those fixed cosets is how the lesson on the fixed-point congruence ([[grp.actions.fixed-point-congruence]]) shows that normalisers grow in a group of prime power order.

Which generalises. Each proof yields, with only $p$ replaced by $n$ and $|G|$ by $|H|$, the statement that a finite subgroup $H$ of index $n$ is normal as soon as no prime smaller than $n$ divides $|H|$; that is [[grp.actions.small-primes-missing-from-h]], proved below in both ways. In that statement $G$ is finite too, of order $n\,|H|$; what is gained is that $n$ may be composite. For a prime $n$ nothing is gained, since the hypothesis on $|H|$ then makes $n$ the smallest prime dividing $|G| = n\,|H|$. Part 3 of [[grp.actions.n-factorial]], on which Proof A rests, holds for infinite $G$ as well, but the squeeze that follows it needs $|H|$ to be finite. Proof B is the first instance of a method that returns in the proofs of the Sylow theorems, where a subgroup other than $H$ is made to act on the cosets of $H$ ([[grp.sylow.conjugacy]]). If part 3 is taken from its second proof, the two proofs meet: there $H$ acts on the $p - 1$ cosets other than itself; Proof A looks at the group of permutations this gives, and Proof B at its orbits. So they share their set-up and differ in what they measure, the order of the image or the sizes of the orbits; that difference is why Proof B needs no symmetric group, and it is the reason for counting them as two ideas.

<!-- unit: kind=proof id=grp.actions.simple-group-embeds-in-an.proof-intersect-with-the-even-permutations of=grp.actions.simple-group-embeds-in-an check=attacked -->
**Proof that a simple group with a subgroup of index $n$ lies in $A_n$.**

*Idea.* A homomorphism out of a simple group is injective or sends everything to the identity. Apply this twice: to the action on the cosets, and to the action followed by the sign.

*The action is injective.* Let $N = \operatorname{core}_G(H)$. By part 1 of [[grp.actions.n-factorial]], $N$ is normal in $G$ and $N \le H$; since $n > 1$, $H \ne G$ and so $N \ne G$. As $G$ is simple, $N = \lbrace e \rbrace$ ([[grp.homs.simple-group]]). By the proof of part 2 there is a homomorphism $\psi \colon G \to S_n$ with kernel $N$ (the homomorphism $\varphi$ followed by the isomorphism from $\mathrm{Sym}(G/H)$ to $S_n$). So $\psi$ is injective, and $G$ is isomorphic to the subgroup $\psi(G)$ of $S_n$. In particular $G$ is finite.

*The image consists of even permutations.* Let $\mathrm{sgn} \colon S_n \to \lbrace 1, -1 \rbrace$ be the sign homomorphism ([[grp.permutations.sign]]), and put $\varepsilon = \mathrm{sgn} \circ \psi$, a homomorphism from $G$ to the group with elements $1$ and $-1$ under multiplication. Its kernel is a normal subgroup of $G$, so it is $\lbrace e \rbrace$ or $G$. If it were $\lbrace e \rbrace$, then $\varepsilon$ would be injective and $G$ would have at most two elements, against the hypothesis. So the kernel of $\varepsilon$ is $G$: every $\psi(g)$ has sign $1$. The permutations of sign $1$ form $A_n$ ([[grp.permutations.alternating-group]]), so $\psi(G) \le A_n$.

Since $n > 1$, $|A_n| = n!/2$, and by Lagrange's theorem $|G| = |\psi(G)|$ divides $n!/2$. $\blacksquare$

*Uses.* [[grp.actions.n-factorial]], [[grp.homs.simple-group]], [[grp.permutations.sign]], [[grp.permutations.alternating-group]], [[grp.cosets.lagrange]].
*Packaging.* Direct. The technique is [[tech.list-the-possible-kernels]], used twice. The slug of this proof describes the second use in other words: $\psi(G) \cap A_n$ is a normal subgroup of $\psi(G)$ of index $1$ or $2$, and index $2$ is impossible in a simple group with more than two elements.

<!-- unit: kind=proof id=grp.actions.small-primes-missing-from-h.proof-orbits-of-h-on-its-cosets-again of=grp.actions.small-primes-missing-from-h check=attacked -->
**Proof that a subgroup with no small primes in its order is normal: orbits on the cosets.**

*Idea.* Proof B of [[grp.actions.smallest-prime-index]] again, with $n$ in place of $p$: the orbits of $H$ on the cosets other than $H$ are too small to have a size other than $1$.

Let $H$ act on the $n$ left cosets of $H$ by left multiplication, the action of [[grp.actions.coset-action]] with only elements of $H$ acting. The coset $H$ is fixed, so every other orbit $O$ lies among the remaining $n - 1$ cosets and $|O| \le n - 1$. By [[grp.actions.orbit-stabiliser]] for the finite group $H$, $|O|$ divides $|H|$. If $|O| > 1$, a prime factor $q$ of $|O|$ satisfies $q \le n - 1 < n$ and divides $|H|$, against the hypothesis. So every orbit has one element: $haH = aH$, that is $a^{-1}ha \in H$, for all $h \in H$ and $a \in G$. As $a$ runs over $G$ so does $a^{-1}$, so $gHg^{-1} \subseteq H$ for every $g \in G$, and $H$ is normal ([[grp.cosets.normal-subgroup]]). $\blacksquare$

*Uses.* [[grp.actions.coset-action]], [[grp.actions.orbit]], [[grp.actions.orbit-stabiliser]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct, with a contradiction inside. The technique is [[tech.restrict-the-action-to-a-subgroup]].

<!-- unit: kind=proof id=grp.actions.small-primes-missing-from-h.proof-squeeze-the-index-of-the-core of=grp.actions.small-primes-missing-from-h check=attacked -->
**Second proof: squeeze the index of the core.**

*Idea.* Proof A of [[grp.actions.smallest-prime-index]] with $n$ in place of $p$: $[H : N]$ divides both $(n-1)!$ and $|H|$, which have no common prime factor.

Let $N$ be the core of $H$. By part 3 of [[grp.actions.n-factorial]], $[H : N]$ divides $(n-1)!$; by Lagrange's theorem ([[grp.cosets.lagrange]]) it divides $|H|$. Suppose $[H : N] > 1$ and let $q$ be a prime dividing it. Then $q$ divides $(n-1)! = 1 \cdot 2 \cdots (n-1)$, so $q$ divides one of the factors and $q \le n - 1 < n$; and $q$ divides $|H|$. That contradicts the hypothesis. So $[H : N] = 1$, $H = N$, and $H$ is normal by part 1 of [[grp.actions.n-factorial]]. $\blacksquare$

*Uses.* Parts 1 and 3 of [[grp.actions.n-factorial]], [[grp.cosets.lagrange]].
*Packaging.* Direct, with a contradiction inside. The technique is [[tech.squeeze-by-coprime-divisibility]].

The two proofs differ as Proofs A and B of [[grp.actions.smallest-prime-index]] differ, and the comparison made there applies unchanged.

<!-- unit: kind=proof id=grp.actions.index-three.proof-transitive-subgroups-of-s3 of=grp.actions.index-three check=attacked -->
**Proof of the theorem on index three.**

*Idea.* The image of $G$ in $S_3$ has order $3$ or $6$, and order $3$ would make $H$ normal; so the image is $S_3$, whose even permutations pull back to a subgroup of index $2$.

Let $N$ be the core of $H$. By the proof of part 2 of [[grp.actions.n-factorial]] there is a homomorphism $\psi \colon G \to S_3$ (the action on the three cosets followed by a numbering of them) with kernel $N$, and $[G : N] = |\psi(G)|$ is a multiple of $3$ that divides $6$. If it were $3$, then $[H : N] = [G : N]/[G : H] = 1$ ([[grp.cosets.index-multiplicative]]), so $H = N$ would be normal, against the hypothesis. So $|\psi(G)| = 6$, $\psi(G) = S_3$, and $G/N \cong S_3$ by [[grp.homs.first-isomorphism]]. Now $\mathrm{sgn} \circ \psi$ is a homomorphism from $G$ to $\lbrace 1, -1 \rbrace$ ([[grp.permutations.sign]]), onto because $\psi(G)$ contains a transposition. Its kernel is a normal subgroup of $G$ ([[grp.homs.kernel-normal]]), of index $2$ by the first isomorphism theorem. $\blacksquare$

*Uses.* [[grp.actions.n-factorial]] (part 2 and its proof), [[grp.cosets.index-multiplicative]], [[grp.homs.kernel-normal]], [[grp.homs.first-isomorphism]], [[grp.permutations.sign]].
*Packaging.* Direct, after ruling out one of two cases. The techniques are [[tech.act-on-cosets]], [[tech.show-normal-as-a-kernel]] and [[tech.lift-from-a-quotient]] (the subgroup $A_3$ of the image $S_3 \cong G/N$ is pulled back to $G$).

<!-- unit: kind=proof id=grp.actions.power-lands-in-subgroup.proof-pigeonhole-on-cosets of=grp.actions.power-lands-in-subgroup check=attacked -->
**Proof that a power lands in the subgroup.**

*Idea.* Among the $n + 1$ cosets $H, gH, \dots, g^nH$ two coincide. For the second claim, the image of $g$ in $G/N$ has order dividing $n!$.

The $n + 1$ cosets $g^iH$ with $0 \le i \le n$ lie among the $n$ left cosets of $H$, so two of them are equal: $g^iH = g^jH$ with $0 \le i < j \le n$. Then $g^{-i}g^j = g^{j-i} \in H$, and $k = j - i$ satisfies $1 \le k \le n$.

Let $N$ be the core of $H$. By part 2 of [[grp.actions.n-factorial]] the group $G/N$ has order $[G : N]$ dividing $n!$. By Lagrange's theorem ([[grp.cosets.lagrange]]) the order of the element $gN$ divides $|G/N|$, hence divides $n!$, so $(gN)^{n!} = g^{n!}N = N$, that is, $g^{n!} \in N$. $\blacksquare$

*Uses.* [[grp.actions.n-factorial]], [[grp.cosets.lagrange]] (in $G/N$).
*Packaging.* Direct; the first part is a pigeonhole argument.

The first part does not need the core and gives a smaller exponent, but one that depends on $g$; the second gives one exponent, $n!$, that works for every $g$ at once, because it passes through a normal subgroup.

## Examples and false neighbours

<!-- unit: kind=example id=grp.actions.eg-s4-on-cosets-of-d4 check=attacked,script -->
**Example ($S_4$ acting on the cosets of a subgroup of order $8$).** Let $G = S_4$ and let $H$ be the subgroup generated by $(1\,2\,3\,4)$ and $(1\,3)$, a copy of $D_4$:

$$H = \lbrace e,\ (1\,2\,3\,4),\ (1\,3)(2\,4),\ (1\,4\,3\,2),\ (1\,3),\ (2\,4),\ (1\,2)(3\,4),\ (1\,4)(2\,3) \rbrace .$$

Its index is $24/8 = 3$. Let $N$ be its core. The theorems give the order of $N$ before $N$ itself is found. Since $|S_4| = 24$ does not divide $3! = 6$, [[grp.actions.core-nontrivial-criterion]] says $N \ne \lbrace e \rbrace$. By part 2 of [[grp.actions.n-factorial]], $[G : N]$ is a multiple of $3$ that divides $6$, so it is $3$ or $6$. If it were $3 = [G : H]$ then $N = H$ and $H$ would be normal; but $(1\,2)(1\,2\,3\,4)(1\,2)^{-1} = (1\,3\,4\,2)$ is not in $H$. So $[G : N] = 6$, $|N| = 4$, and $G/N$ is isomorphic to a subgroup of $S_3$ of order $6$, that is, to $S_3$ itself.

Which subgroup is $N$? The subgroup $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ is normal in $S_4$, because conjugation keeps cycle type, and it lies in $H$. The core is the largest normal subgroup of $G$ inside $H$ ([[grp.cosets.core]]), so $V \le N$, and both have four elements. So $N = V$, and the example has shown that $S_4 / V_4$ is isomorphic to $S_3$.

<!-- unit: kind=example id=grp.actions.eg-normal-by-core-arithmetic check=attacked,script -->
**Example (a method: to show that a subgroup is normal, show that it equals its core).** Proof A of [[grp.actions.smallest-prime-index]] is one use of a method that works more widely. To prove that a subgroup $H$ of finite index $n$ is normal:

1. let $N$ be the core of $H$, so that $H$ is normal exactly when $[H : N] = 1$;
2. record that $[H : N]$ divides $(n-1)!$ (part 3 of [[grp.actions.n-factorial]]);
3. record that $[H : N]$ divides $|H|$, when $H$ is finite (Lagrange's theorem);
4. use arithmetic on $|G|$ to show that the only number satisfying 2 and 3 is $1$.

*An instance where $n$ is not prime.* Let $G$ be a group of order $140 = 4 \cdot 35$ and $H$ a subgroup of order $35$. Then $n = 4$, so $[H : N]$ divides $3! = 6$ and divides $35$. As $\gcd(6, 35) = 1$, $[H : N] = 1$ and $H$ is normal. The theorem on smallest prime index does not apply here, since $4$ is not a prime; the method does. (One group of this kind is $D_{70}$, where the rotations through even multiples of the smallest angle form a subgroup of order $35$.)

*An instance where the method gives nothing.* In $S_3$ a subgroup $H$ of order $2$ has index $3$, and steps 2 and 3 say only that $[H : N]$ divides $\gcd(2!, 2) = 2$. That leaves $[H : N] = 2$ possible, and it is what happens: see the first false statement below.

When the arithmetic does not reach $1$ it still bounds $[H : N]$, and so bounds the order of a normal subgroup inside $H$ from below (Exercise 7).

<!-- unit: kind=example id=grp.actions.eg-bounds-and-hypotheses check=attacked,script -->
**Example (the bounds are attained, and each hypothesis is needed).**

*The upper bounds $n!$ and $(n-1)!$ are attained.* Let $G = S_n$ with $n \ge 2$, acting on the points $1, \dots, n$, and let $H$ be the stabiliser of the point $n$, a copy of $S_{n-1}$. The action is transitive, so $[G : H] = n$ by [[grp.actions.orbit-stabiliser]], and the conjugates of $H$ are the stabilisers of the $n$ points by [[grp.actions.stabilisers-conjugate]]. A permutation lying in all of them fixes every point, so the core is $\lbrace e \rbrace$. Here $[G : N] = n!$ and $[H : N] = (n-1)!$: neither factorial in [[grp.actions.n-factorial]] can be replaced by a smaller number that works for every group.

*The lower bound $n$ is attained exactly by normal subgroups.* $[G : N] = n$ means $[H : N] = 1$, that is, $H = N$; and $H = N$ holds exactly when $H$ is normal, since $N$ is normal and, conversely, a normal subgroup equals each of its conjugates.

*"Proper" cannot be dropped from [[grp.actions.core-nontrivial-criterion]].* Take $G = H = C_5$. Then $n = 1$ and $|G| = 5$ does not divide $1! = 1$, but the core is $G$ itself.

*"More than two elements" cannot be dropped from [[grp.actions.simple-group-embeds-in-an]].* The group $C_2$ is simple and its trivial subgroup has index $2$. The element of order $2$ exchanges the two cosets, an odd permutation. So $C_2$ is isomorphic to $S_2$ and not to a subgroup of $A_2$, which is trivial.

*"Simple" cannot be dropped from it either.* In $S_3$ the subgroup generated by $(1\,2)$ has index $3$ and trivial core, so $S_3$ acts faithfully on its three cosets. But the image is all of $S_3$ and contains odd permutations, and $S_3$, of order $6$, is not isomorphic to a subgroup of $A_3$, of order $3$.

<!-- unit: kind=false-statement id=grp.actions.false-prime-index-is-normal check=attacked,script -->
**False: "a subgroup of prime index in a finite group is normal."**

*Why it is tempting.* It is the theorem with the word "smallest" left out, and for index $2$ it is true in every group.

*Witness.* In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$. Its index is $3$, a prime, and $(1\,3)H(1\,3)^{-1} = \lbrace e, (2\,3) \rbrace \ne H$.

*Where the argument fails.* Run Proof A with $p = 3$: $[H : N]$ divides $2! = 2$ and divides $|H| = 2$. The prime $2$ is smaller than $3$ and divides $|G| = 6$, so nothing excludes $[H : N] = 2$; and indeed $N = \lbrace e \rbrace$. In Proof B the two cosets other than $H$ may form one orbit of size $2$, and they do.

The same subgroup refutes a second misreading, with "order" in place of "index": $H$ has order $2$, the smallest prime dividing $|S_3|$, and is not normal. The true statement about order has normality as a hypothesis, not as a conclusion: a normal subgroup whose order is the smallest prime dividing the order of the group lies in the centre. It is proved in the lesson on the class equation ([[grp.actions.class-equation]]).

<!-- unit: kind=false-statement id=grp.actions.false-smallest-prime-index-exists check=attacked,script -->
**False: "a finite group always has a subgroup whose index is the smallest prime dividing its order."**

*Why it is tempting.* The theorem speaks of such a subgroup as though one were always at hand, and there is one in every finite abelian group and in every group of prime power order.

*Witness.* $A_4$ has order $12$ and no subgroup of index $2$, that is, of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]). In brief: a subgroup $K$ of index $2$ is normal with a quotient of order $2$, so $g^2 \in K$ for every $g \in A_4$; each $3$-cycle $c$ is a square, $c = (c^2)^2$, so $K$ would contain all eight $3$-cycles, more than its six elements. The orders of the subgroups of $A_4$ are $1, 2, 3, 4$ and $12$.

*Where the argument fails.* The theorem is conditional: if a subgroup of index $p$ exists, it is normal. It gives no subgroup. Lagrange's theorem has no converse, and this witness is the smallest example of that.

<!-- unit: kind=false-statement id=grp.actions.false-non-normal-index-n-gives-all-of-sn check=attacked,script -->
**False: "if a subgroup $H$ of index $n$ is not normal, then $G/\operatorname{core}_G(H)$ is isomorphic to $S_n$."**

*Why it is tempting.* It is true for $n = 3$. There $[G : N]$ is a multiple of $3$ dividing $6$, so it is $3$ or $6$; it is $3$ exactly when $H = N$ is normal; so a subgroup of index $3$ that is not normal has $[G : N] = 6$ and $G/N \cong S_3$. Both the second case of the opening pair and the example of $S_4$ above are of this kind.

*Witness.* In $D_4$, with $r$ a rotation of order $4$ and $s$ a reflection, let $H = \lbrace e, s \rbrace$, of index $4$. Then $rHr^{-1} = \lbrace e, r^2s \rbrace \ne H$, so $H$ is not normal, and the core of $H$ is $\lbrace e \rbrace$. So $G/N$ is $D_4$ itself, of order $8$, not $S_4$, of order $24$.

*Where the argument fails.* Part 2 of [[grp.actions.n-factorial]] gives a transitive subgroup of $S_n$ and nothing more. In $S_3$ the only subgroups whose order is a multiple of $3$ are $A_3$ and $S_3$, which is why $n = 3$ leaves no room. In $S_4$ there are subgroups of orders $4$, $8$, $12$ and $24$ that are transitive, and each order occurs as $[G : N]$ (Exercise 10).

<!-- unit: kind=false-statement id=grp.actions.false-index-three-is-normal-in-an-infinite-group check=attacked,script -->
**False: "a subgroup of index $3$ in an infinite group is normal" (the hypothesis that $G$ is finite, dropped).**

*Why it is tempting.* A subgroup of index $2$ is normal in every group, finite or infinite. For an infinite group there is no order for the prime $2$ to divide, so it can seem that nothing stands in the way of the next prime.

*Witness.* The infinite dihedral group ([[grp.zoo.infinite-dihedral]]), taken as the group $G$ of all maps of the integers of the form $x \mapsto \varepsilon x + k$ with $\varepsilon \in \lbrace 1, -1 \rbrace$ and $k$ an integer. Let $a$ be $x \mapsto x + 1$ and $b$ be $x \mapsto -x$. Let

$$H = \lbrace x \mapsto \varepsilon x + k \ :\ 3 \text{ divides } k \rbrace ,$$

the subgroup generated by $a^3$ and $b$. Two elements of $G$ lie in the same left coset of $H$ exactly when they send $0$ to integers that are congruent modulo $3$, so $H$ has index $3$. But $aba^{-1}$ is the map $x \mapsto -(x - 1) + 1 = -x + 2$, which is not in $H$ although $b$ is. So $H$ is not normal. The cosets of $H$ are the three classes of $k$ modulo $3$, and $g = (x \mapsto \varepsilon x + k)$ carries the coset of the class $j$ to the coset of the class of $g(j) = \varepsilon j + k$. So $g$ fixes every coset exactly when $\varepsilon j + k \equiv j$ modulo $3$ for $j = 0, 1, 2$: the case $j = 0$ gives $3 \mid k$, and then $j = 1$ gives $\varepsilon = 1$. The core $N$ is therefore the set of translations $x \mapsto x + k$ with $3$ dividing $k$. By part 2 of [[grp.actions.n-factorial]], $G/N$ is isomorphic to a subgroup of $S_3$ of order $[G : N]$; that order is $6$. Indeed, for $g = (x \mapsto \varepsilon x + k)$ and $g' = (x \mapsto \varepsilon' x + k')$ the composite $g^{-1} g'$ is $x \mapsto \varepsilon\varepsilon' x + \varepsilon(k' - k)$, which lies in $N$ exactly when $\varepsilon' = \varepsilon$ and $k' \equiv k$ modulo $3$; so the cosets of $N$ correspond to the six pairs ($\varepsilon$, $k$ modulo $3$), and every pair occurs. So $G/N \cong S_3$, non-abelian of order $6$, as [[grp.actions.index-three]] also says.

*Where the argument fails.* Part 3 of [[grp.actions.n-factorial]] holds for this $G$: $[H : N]$ divides $2$. For a finite group the squeeze to $1$ came from the order of $G$ having no factor $2$. An infinite group has no order to consult, and what has to take its place is a condition on subgroups: a group with no subgroup of index $2$ has every subgroup of index $3$ normal ([[grp.actions.index-three]]). The infinite dihedral group has a subgroup of index $2$, the translations. Forbidding elements of order $2$ is not enough (Exercise 16).

<!-- unit: kind=false-statement id=grp.actions.false-largest-prime-index-is-normal check=attacked,script -->
**False: "a subgroup whose index is the largest prime dividing $|G|$ is normal."**

*Why it is tempting.* If the smallest prime works, the other extreme looks as if it should too, for a reason of the same kind.

*Witness.* In $D_5$, with $r$ a rotation of order $5$ and $s$ a reflection, let $H = \lbrace e, s \rbrace$. Its index is $5$, the largest prime dividing $10$. From $sr = r^{-1}s$ we get $rsr^{-1} = r^2s \ne s$, so $H$ is not normal. (In $S_3$ the subgroup $\lbrace e, (1\,2) \rbrace$, of index $3$, is a witness too.)

*Where the argument fails.* In Proof B of [[grp.actions.smallest-prime-index]] the four cosets other than $H$ split into orbits of $H$ of size dividing $2$, and $2$ is now smaller than the index; here they form two orbits of size $2$.

<!-- unit: kind=false-statement id=grp.actions.false-normal-only-if-smallest-prime check=attacked,script -->
**False: "a normal subgroup of prime index has, as its index, the smallest prime dividing $|G|$."**

*Why it is tempting.* It is the converse of [[grp.actions.smallest-prime-index]].

*Witness.* $V_4$ is normal in $A_4$, of index $3$, and the smallest prime dividing $12$ is $2$.

*Where the argument fails.* The theorem gives a sufficient condition for normality only; nothing was ever argued in the other direction. Every subgroup of an abelian group is normal, whatever its index, which gives more witnesses: $C_6$ has a normal subgroup of index $3$.

<!-- unit: kind=false-statement id=grp.actions.false-index-of-core-is-n-factorial check=attacked,script -->
**False: "if $[G : H] = n$, then the core of $H$ has index $n!$."**

*Why it is tempting.* The index of the core divides $n!$, and $n!$ is attained by the stabiliser of a point in $S_n$ ([[grp.actions.eg-bounds-and-hypotheses]]).

*Witness.* In $C_3$ the trivial subgroup has index $3$ and is its own core, of index $3$, not $3! = 6$.

*Where the argument fails.* Part 2 of [[grp.actions.n-factorial]] gives two divisibilities, $n \mid [G : N]$ and $[G : N] \mid n!$, and nothing more: the index of the core can be any value allowed by them that some group realises (Exercise 10).

## Exercises

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In each case find the index $n$ of $H$ in $G$, the order of the core $N$ of $H$, and the number of different permutations of the cosets of $H$ that the elements of $G$ produce.

(a) $G = S_4$ and $H$ is the set of permutations fixing the point $4$.
(b) $G = S_4$ and $H = \langle (1\,2\,3\,4) \rangle$.
(c) $G = D_6$, with $r$ a rotation of order $6$ and $s$ a reflection, and $H = \langle s \rangle$.
(d) $G = D_6$ and $H = \langle r^2, s \rangle$.

<details>
<summary>Solution</summary>

**Answer.** (a) $n = 4$, $|N| = 1$, $24$ permutations. (b) $n = 6$, $|N| = 1$, $24$ permutations. (c) $n = 6$, $|N| = 1$, $12$ permutations. (d) $n = 2$, $|N| = 6$, $2$ permutations.

In every case the number of permutations produced is the order of the image of $G$ in $\mathrm{Sym}(G/H)$, which is $[G : N]$ by part 1 of [[grp.actions.n-factorial]]. So it is enough to find $N$.

(a) $H$ has $3! = 6$ elements, so $n = 4$. The conjugate $\sigma H \sigma^{-1}$ is the set of permutations fixing $\sigma(4)$ ([[grp.actions.stabilisers-conjugate]]), and $\sigma(4)$ takes every value. A permutation in all four conjugates fixes all four points, so $N = \lbrace e \rbrace$ and $[G : N] = 24$. Here $24 = 4!$: every permutation of the four cosets is produced.

(b) $H = \lbrace e, (1\,2\,3\,4), (1\,3)(2\,4), (1\,4\,3\,2) \rbrace$ has $4$ elements, so $n = 6$. Conjugating by $(1\,2)$ replaces each point by its image under $(1\,2)$ in every cycle, so $(1\,2)H(1\,2)^{-1} = \lbrace e, (2\,1\,3\,4), (2\,3)(1\,4), (2\,4\,3\,1) \rbrace$. This meets $H$ only in $e$, so $N = \lbrace e \rbrace$ and $[G : N] = 24$. Here only $24$ of the $6! = 720$ permutations of the six cosets are produced.

(c) $H = \lbrace e, s \rbrace$, so $n = 6$. From $sr = r^{-1}s$ we get $rs = sr^{-1}$ and so $rsr^{-1} = sr^{-2} = r^2s$, which is not $s$. So $rHr^{-1} = \lbrace e, r^2s \rbrace$ meets $H$ only in $e$; $N = \lbrace e \rbrace$ and $[G : N] = 12$.

(d) $H = \lbrace e, r^2, r^4, s, r^2s, r^4s \rbrace$ has $6$ elements (it is closed because $sr^2 = r^{-2}s = r^4s$), so $n = 2$. By part 3 of the theorem $[H : N]$ divides $1! = 1$, so $N = H$, of order $6$, and $[G : N] = 2$.

**Techniques.** None from the registry. Each core is found from its definition, as an intersection of conjugates, or from part 3 of the theorem read off for $n = 2$.

**Where else.** Part (a) is the case $n = 4$ of [[grp.actions.eg-bounds-and-hypotheses]]. Part (b) is a faithful transitive action of a group of order $24$ on six objects, with stabilisers of order $4$; compare the $24$ rotations of a cube acting on its six faces, where the stabiliser of a face also has order $4$ ([[grp.actions.eg-cube-rotations]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.02 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 2.** Supply the missing expression, with the reason for the equality it completes, and say how the last sentence follows.

> Let $H$ be a subgroup of index $n$ in $G$ and let $N$ be the core of $H$. The quotient $G/N$ is isomorphic to a subgroup of $S_n$, so $[G : N]$ divides $n!$. Since $N \le H \le G$, we have $[G : N] = \underline{\qquad\qquad}$. Hence $[H : N]$ divides $(n-1)!$.

<details>
<summary>Solution</summary>

**Answer.** The missing expression is $[G : H]\,[H : N] = n\,[H : N]$.

The equality $[G : N] = [G : H]\,[H : N]$ is the multiplicativity of the index for a chain of subgroups $N \le H \le G$ ([[grp.cosets.index-multiplicative]]), and $[G : H] = n$ by hypothesis. For the last sentence: $n\,[H : N]$ divides $n! = n \cdot (n-1)!$, say $n \cdot (n-1)! = n\,[H : N]\,k$ with $k$ an integer; cancelling $n$ gives $(n-1)! = [H : N]\,k$.

**Techniques.** None from the registry. The step is the multiplicativity of the index, followed by cancelling $n$.

**Where else.** The same splitting of an index along a chain of subgroups appears in [[grp.sylow.counting]]: the number of Sylow $p$-subgroups is the index of the normaliser of one of them, $P$, and so divides $[G : P]$. The second proof of part 3, [[grp.actions.n-factorial.proof-stabiliser-acts-on-the-other-cosets]], reaches the same conclusion without cancelling.

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.03 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 3.** True or false? Give a proof or a witness for each.

(a) In every group of order $21$, every subgroup of index $3$ is normal.
(b) In every group of order $21$, every subgroup of index $7$ is normal.
(c) In every infinite group, every subgroup of index $2$ is normal.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) The primes dividing $21$ are $3$ and $7$, so $3$ is the smallest, and [[grp.actions.smallest-prime-index]] applies.

(b) Let $G$ be the set of maps $x \mapsto ax + b$ of the integers modulo $7$ with $a \in \lbrace 1, 2, 4 \rbrace$ and $b$ any residue. The composite of $x \mapsto ax + b$ and $x \mapsto a'x + b'$ is $x \mapsto aa'x + (ab' + b)$, and $\lbrace 1, 2, 4 \rbrace$ is closed under multiplication modulo $7$ (it is the set of powers of $2$), so $G$ is closed under composition. Each of these maps is a bijection, because $a$ is invertible modulo $7$, and a finite set of bijections that is closed under composition is a group: each element has finite order, so its inverse is one of its powers. So $G$ is a group, of order $3 \cdot 7 = 21$. Let $H$ be the set of the three maps $x \mapsto ax$, a subgroup of order $3$ and index $7$. Conjugating $x \mapsto 2x$ by the translation $t \colon x \mapsto x + 1$ gives $x \mapsto 2(x - 1) + 1 = 2x - 1$, which is not in $H$. So $H$ is not normal.

The method of [[grp.actions.eg-normal-by-core-arithmetic]] shows why nothing forces normality here: $[H : N]$ divides $6!$ and $|H| = 3$, and $3$ divides $6!$.

(c) Let $H$ have index $2$ in a group $G$ of any size, with core $N$. By part 3 of [[grp.actions.n-factorial]], $[H : N]$ divides $1! = 1$. So $H = N$, which is normal.

**Techniques.** (a) [[tech.use-the-smallest-prime-divisor]]. (b) [[tech.realise-inside-a-concrete-group]]: the witness is built as a group of maps $x \mapsto ax + b$. (c) [[tech.act-on-cosets]] and [[tech.show-normal-as-a-kernel]]: $H$ is the kernel of the action on its two cosets.

**Where else.** The group in (b) is the non-abelian group of order $21$ ([[grp.zoo.c7-c3]]); its subgroup of order $7$ is normal by part (a), which is the first step in classifying the groups of order $pq$ ([[grp.sylow.order-pq]]). Part (c) is [[grp.cosets.index-two-normal]], proved there by comparing left and right cosets.

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.04 form=prove marking=judged level=1 check=attacked -->
**Exercise 4.** Let $p$ be a prime and let $G$ be a group of order $p^k$ with $k \ge 1$. Show that every subgroup of $G$ of index $p$ is normal.

<details>
<summary>Solution</summary>

*First solution.* The only prime dividing $|G| = p^k$ is $p$, so $p$ is the smallest prime dividing $|G|$, and [[grp.actions.smallest-prime-index]] says that a subgroup of index $p$ is normal.

*Second solution, from the action alone.* Let $H$ have index $p$ and let $G$ act on the $p$ left cosets of $H$. This gives a homomorphism $G \to S_p$ whose kernel $N$ is contained in $H$ ([[grp.actions.n-factorial]], part 1). The index $[G : N]$ divides $|G| = p^k$, so it is a power of $p$, and it divides $p!$ by part 2. Now $p^2$ does not divide $p! = p \cdot (p-1)!$, because the prime $p$ divides none of the factors $1, 2, \dots, p-1$ and hence does not divide $(p-1)!$. So $[G : N]$ is $1$ or $p$. Since $N \le H$, $[G : N] \ge [G : H] = p$. Hence $[G : N] = p = [G : H]$, so $|N| = |H|$; together with $N \le H$ this gives $N = H$. So $H$ is the kernel of a homomorphism, and is normal.

**Techniques.** [[tech.use-the-smallest-prime-divisor]] in the first solution. [[tech.act-on-cosets]], [[tech.show-normal-as-a-kernel]] and [[tech.compare-sizes-to-force-equality]] (an inclusion $N \le H$ between sets of equal size) in the second.

**Where else.** This is half of [[grp.pgroups.maximal-subgroups]]; the other half is that a maximal subgroup of a group of order $p^k$ has index $p$. A different proof goes through [[grp.pgroups.normalisers-grow]]: the normaliser of $H$ is larger than $H$, and nothing lies strictly between a subgroup of index $p$ and $G$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** Let $G$ be a finite simple group that has a subgroup $H$ of prime index $p$. Prove that $p^2$ does not divide $|G|$, and that $p$ is the largest prime dividing $|G|$.

<details>
<summary>Solution</summary>

Let $N$ be the core of $H$. It is a normal subgroup of $G$ contained in $H$ ([[grp.actions.n-factorial]], part 1), and $H \ne G$ because its index is $p > 1$. As $G$ is simple, $N = \lbrace e \rbrace$. So $|G| = [G : N]$, and by part 2 of the theorem $|G|$ divides $p!$.

*$p^2$ does not divide $|G|$.* Write $p! = p \cdot (p-1)!$. The prime $p$ divides none of $1, 2, \dots, p-1$, so it does not divide their product $(p-1)!$. Hence $p^2$ does not divide $p!$, nor its divisor $|G|$.

*$p$ is the largest prime dividing $|G|$.* First, $p$ does divide $|G|$, since $|G| = [G : H]\,|H| = p\,|H|$. Next, let $q$ be any prime dividing $|G|$. Then $q$ divides $p! = 1 \cdot 2 \cdots p$, so $q$ divides one of the factors, and $q \le p$. $\blacksquare$

The statement includes the groups $C_p$, with $H$ trivial. For $A_5$, which has a subgroup of index $5$ (the even permutations fixing one point), it says that $5$ is the largest prime dividing $60$ and that $25$ does not divide $60$.

**Techniques.** [[tech.act-on-cosets]]; [[tech.list-the-possible-kernels]] (the core is a normal subgroup of a simple group, so it is trivial); [[tech.compare-the-order-with-n-factorial]].

**Where else.** The same three steps prove [[grp.actions.simple-group-embeds-in-an]], which sharpens "divides $p!$" to "divides $p!/2$" when $|G| > 2$. Read backwards, the exercise limits where to look for subgroups: a simple group of order $168 = 2^3 \cdot 3 \cdot 7$ has no subgroup of index $2$ or $3$, and this kind of restriction is used throughout [[grp.sylow.no-simple-below-60]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.06 form=prove marking=judged level=2 check=attacked -->
**Exercise 6.** Let $G$ be a finite group of order $p^a m$, with $p$ a prime, $a \ge 1$ and $1 \le m < p$. Prove that a subgroup of $G$ of order $p^a$ is normal, and that $G$ has at most one subgroup of that order.

<details>
<summary>Solution</summary>

Let $H$ be a subgroup of order $p^a$. Its index is $m$. If $m = 1$ then $H = G$, which is normal. Otherwise $n = m \ge 2$, and the only prime dividing $|H| = p^a$ is $p$, which is larger than $m$; so no prime smaller than $n$ divides $|H|$, and $H$ is normal by [[grp.actions.small-primes-missing-from-h]]. ([[grp.actions.smallest-prime-index]] would not be enough: it applies only when $m$ is a prime, which is then the smallest prime dividing $|G|$. For $|G| = 4 \cdot 5^a$, say, the index $4$ is not a prime.)

Now let $K$ be any subgroup of order $p^a$. Since $H$ is normal, $HK = KH$ and so $HK$ is a subgroup of $G$ ([[grp.cosets.permutable-subgroups]], [[grp.cosets.product-is-subgroup]]), and by the product formula ([[grp.cosets.product-formula]]) its order is $|H|\,|K| / |H \cap K| = p^{2a} / |H \cap K|$, a power of $p$. By Lagrange's theorem this power of $p$ divides $|G| = p^a m$. Since $0 < m < p$, the prime $p$ does not divide $m$, so the power is at most $p^a$. Thus $|HK| \le p^a = |H|$, and since $H \subseteq HK$ this forces $HK = H$. So $K \subseteq H$, and as the two have the same order, $K = H$. $\blacksquare$

**Techniques.** [[tech.compare-sizes-to-force-equality]]: $H \subseteq HK$ with $|HK| \le |H|$, and $K \subseteq H$ with $|K| = |H|$.

**Where else.** The subgroup is a Sylow $p$-subgroup, and the Sylow theorems give the same conclusion another way: the number of Sylow $p$-subgroups divides $m$ and is congruent to $1$ modulo $p$, and $m < p$ leaves only $1$ ([[grp.sylow.counting]], [[grp.sylow.normal-iff-unique]]). The exercise is the first step for the groups of order $pq$ ([[grp.sylow.order-pq]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** A group $G$ of order $108$ has a subgroup $H$ of order $27$. List the values that the order of the core of $H$ can take, and for each value give a group $G$ and a subgroup $H$ for which it occurs.

<details>
<summary>Solution</summary>

**Answer.** $9$ and $27$. The value $27$ occurs for $G = C_{108}$; the value $9$ occurs for $G = C_9 \times A_4$ with $H = C_9 \times \langle (1\,2\,3) \rangle$.

*The possible values.* The index of $H$ is $108/27 = 4$. Let $N$ be the core. By part 3 of [[grp.actions.n-factorial]], $[H : N]$ divides $3! = 6$, and by Lagrange's theorem it divides $|H| = 27$. So $[H : N]$ divides $\gcd(6, 27) = 3$: it is $1$ or $3$, and $|N|$ is $27$ or $9$.

*The value $27$.* In the cyclic group $C_{108}$ every subgroup is normal, so the subgroup of order $27$ is its own core.

*The value $9$.* Let $G = C_9 \times A_4$, of order $9 \cdot 12 = 108$, and $H = C_9 \times P$ with $P = \langle (1\,2\,3) \rangle$, of order $27$. Conjugating by $(x, \sigma)$ in a direct product conjugates each coordinate separately, so $(x, \sigma) H (x, \sigma)^{-1} = C_9 \times \sigma P \sigma^{-1}$, and the core of $H$ is $C_9 \times M$ where $M$ is the core of $P$ in $A_4$. Taking $\sigma = (1\,2)(3\,4)$ gives $\sigma (1\,2\,3) \sigma^{-1} = (2\,1\,4)$, which is not in $P$; so $\sigma P \sigma^{-1} \ne P$, and two different subgroups of order $3$ meet only in $e$. Hence $M = \lbrace e \rbrace$ and the core of $H$ is $C_9 \times \lbrace e \rbrace$, of order $9$.

So every group of order $108$ that has a subgroup of order $27$ has a normal subgroup of order $9$ or $27$.

**Techniques.** [[tech.act-on-cosets]] and [[tech.compare-the-order-with-n-factorial]]: the order $108$ does not divide $4! = 24$, and the comparison is carried further to bound the core from below.

**Where else.** Every group of order $108$ does have a subgroup of order $27$, by [[grp.sylow.existence]]; so no group of order $108$ is simple. Arguments of this shape, a Sylow subgroup of small index and an order that does not divide the factorial, fill much of [[grp.sylow.no-simple-below-60]] and [[grp.classification.simple-up-to-200]]. The opening pair, [[grp.actions.pair-twelve-elements-on-three-cosets]], is the same computation for order $12$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.08 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 8.** The following argument claims to show that in a group $G$ of order $12$ every subgroup $H$ of index $3$ is normal. Exactly one step is wrong. Which, and why? What do the correct steps prove?

> Let $N$ be the core of $H$.
> (1) $G$ acts on the three left cosets of $H$, which gives a homomorphism from $G$ to $S_3$ with kernel $N$.
> (2) By the first isomorphism theorem $G/N$ is isomorphic to a subgroup of $S_3$, so $[G : N]$ divides $6$.
> (3) $[G : N] = [G : H]\,[H : N] = 3\,[H : N]$, so $[H : N]$ divides $2$.
> (4) By Lagrange's theorem $[H : N]$ divides $|H| = 4$.
> (5) The index of $H$ is the prime $3$, so, as in the theorem on subgroups of smallest prime index, no prime smaller than $3$ divides $[H : N]$.
> (6) A divisor of $2$ that no prime smaller than $3$ divides is $1$. So $H = N$, and $H$ is normal.

<details>
<summary>Solution</summary>

**Answer.** Step (5).

The theorem needs $3$ to be the smallest prime dividing $|G|$. Here $|G| = 12$ is even, so the smallest prime is $2$, and $2$ can divide $[H : N]$; step (4) even shows that $[H : N]$ divides the even number $4$. Steps (1) to (4) are correct, and step (6) is a correct deduction from (3) and (5).

The claim itself is false. In $D_6$ the subgroup $K = \lbrace e, r^3, s, r^3s \rbrace$ of the opening pair has index $3$, its core is $\lbrace e, r^3 \rbrace$, and $[K : N] = 2$.

*What the correct steps prove.* By (3), $[H : N]$ is $1$ or $2$, so $|N|$ is $4$ or $2$. So a group of order $12$ with a subgroup of order $4$ has a normal subgroup of order $4$ or of order $2$. In $A_4$ the first happens, in $D_6$ the second.

**Techniques.** None from the registry for finding the flaw: each step is tested against the hypotheses of the statement it quotes. The correct steps are [[tech.act-on-cosets]] and [[tech.compare-the-order-with-n-factorial]].

**Where else.** The false statement [[grp.actions.false-prime-index-is-normal]] is the same slip with $S_3$ as witness. Checking which prime is the smallest is also what separates the two cases in the classification of the groups of order $pq$ ([[grp.sylow.order-pq]]): the subgroup of order $q$, of index the smaller prime $p$, is always normal, and the subgroup of order $p$ need not be.

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** Let $p < q$ be primes, and let $G$ be a group of order $pq$ that has a subgroup $H$ of order $q$. The lines below, put in the right order, prove that $H$ is normal in $G$ and that $H$ is the only subgroup of $G$ of order $q$. Two lines do not belong to the proof. Give the order and name the two lines that do not belong.

- **A.** If that order were $1$, the set $HK$ would have $|H|\,|K| / |H \cap K| = q^2$ elements, which is more than $pq = |G|$.
- **B.** That index is the smallest prime dividing $|G|$, because the primes dividing $pq$ are $p$ and $q$, and $p < q$.
- **C.** Since $q$ does not divide $p - 1$, the group $G$ is abelian.
- **D.** So $H \cap K$ has order $q$, the order of both $H$ and $K$; hence $H = H \cap K = K$.
- **E.** By Lagrange's theorem the index of $H$ in $G$ is $pq/q = p$.
- **F.** It remains to show that $H$ is the only subgroup of order $q$. Let $K$ be a subgroup of $G$ of order $q$. Then $H \cap K$ is a subgroup of $H$, so its order is $1$ or $q$, because $q$ is prime.
- **G.** So $H$ is normal in $G$, since a subgroup whose index is the smallest prime dividing the order of the group is normal.
- **H.** Since $p$ is a prime, every subgroup of index $p$ is normal.

<details>
<summary>Solution</summary>

**Answer.** E, B, G, F, A, D. Lines C and H do not belong.

E finds the index of $H$. B starts from "that index" and shows it is the smallest prime dividing $|G|$. G draws the conclusion from [[grp.actions.smallest-prime-index]], whose two hypotheses are what E and B supply. F opens the second half ("it remains") and introduces $K$ and the two possible orders of $H \cap K$. A excludes the order $1$, by the product formula ([[grp.cosets.product-formula]]), which counts the elements of the set $HK$ for any two finite subgroups. D concludes from the order that is left.

Line H is false: in $S_3$ the subgroup $\lbrace e, (1\,2) \rbrace$ has the prime index $3$ and is not normal ([[grp.actions.false-prime-index-is-normal]]). The primality of the index is not enough; line B is the hypothesis that is needed. Line C is also false in general: $q$ never divides $p - 1$ when $p < q$, and $S_3$, with $p = 2$ and $q = 3$, is not abelian. The condition that matters for commutativity is whether $p$ divides $q - 1$.

**Techniques.** [[tech.use-the-smallest-prime-divisor]] (lines E, B, G); [[tech.compare-sizes-to-force-equality]] (line D: $H \cap K$ is contained in $H$ and in $K$ and has their order).

**Where else.** This is the first step of [[grp.sylow.order-pq]]. The count in lines F, A and D never uses that $H$ is normal, so it is a second proof of normality: every conjugate of $H$ is a subgroup of order $q$, hence equals $H$. That is the method of [[grp.sylow.normal-iff-unique]]. A subgroup of order $q$ always exists, by [[grp.actions.cauchy]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.10 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 10.** Let $H$ be a subgroup of index $4$ in a finite group $G$, and let $N$ be the core of $H$.

(a) List the values that $[G : N]$ can take.
(b) For each value give a group $G$ and a subgroup $H$ of index $4$ for which it occurs.
(c) Which value occurs exactly when $H$ is normal in $G$?

<details>
<summary>Solution</summary>

**Answer.** (a) $4$, $8$, $12$ and $24$. (b) $4$: $G = C_4$, $H = \lbrace e \rbrace$. $8$: $G = D_4$, $H = \lbrace e, s \rbrace$ with $s$ a reflection. $12$: $G = A_4$, $H = \langle (1\,2\,3) \rangle$. $24$: $G = S_4$, $H$ the permutations fixing $4$. (c) $4$.

(a) By part 2 of [[grp.actions.n-factorial]], $[G : N]$ is a multiple of $4$ and divides $4! = 24$. The divisors of $24$ are $1, 2, 3, 4, 6, 8, 12, 24$, and the multiples of $4$ among them are $4, 8, 12, 24$. Part (b) shows that each of them occurs.

(b) *The value $4$.* In $C_4$ the trivial subgroup has index $4$, and its only conjugate is itself, so its core is $\lbrace e \rbrace$ and $[G : N] = 4$.

*The value $8$.* In $D_4$ the subgroup $\lbrace e, s \rbrace$ has index $4$ and trivial core, as shown in [[grp.actions.false-non-normal-index-n-gives-all-of-sn]]; so $[G : N] = 8$.

*The value $12$.* In $A_4$ the subgroup $H = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ has order $3$ and index $4$. Conjugating by $\sigma = (1\,2)(3\,4)$ replaces each point of a cycle by its image under $\sigma$, so $\sigma (1\,2\,3) \sigma^{-1} = (2\,1\,4) = (1\,4\,2)$, which is not in $H$. So $\sigma H \sigma^{-1}$ is a subgroup of order $3$ different from $H$. Two different subgroups of prime order $3$ meet only in $e$, because their intersection is a subgroup of each and by Lagrange's theorem has order $1$ or $3$. So $N = \lbrace e \rbrace$ and $[G : N] = 12$.

*The value $24$.* In $S_4$ the permutations fixing $4$ form a subgroup of order $6$ and index $4$ with trivial core (Exercise 1(a)); so $[G : N] = 24$.

(c) $[G : N] = 4 = [G : H]$ holds exactly when $[H : N] = 1$, that is, when $H = N$, and that holds exactly when $H$ is normal ([[grp.actions.eg-bounds-and-hypotheses]]). So a subgroup of index $4$ that is not normal gives an image of order $8$, $12$ or $24$, and all three happen.

**Techniques.** [[tech.search-the-small-groups-first]]: the four witnesses are taken from $C_4$, $D_4$, $A_4$ and $S_4$ in turn.

**Where else.** For index $3$ the same list has only the values $3$ and $6$, which is why the false statement [[grp.actions.false-non-normal-index-n-gives-all-of-sn]] is true for $n = 3$. Exercise 7 makes the same comparison with the order of $G$ added in.

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.**

(a) Let $G$ be an infinite group that has a subgroup $H \ne G$ of finite index. Prove that $G$ is not simple, and that $G$ has a normal subgroup of finite index other than $G$ itself.
(b) Prove that the additive group $\mathbb{Q}$ of rational numbers has no subgroup of finite index other than $\mathbb{Q}$.

<details>
<summary>Solution</summary>

(a) Let $n = [G : H]$ and let $N$ be the core of $H$. By part 1 of [[grp.actions.n-factorial]], $N$ is a normal subgroup of $G$ contained in $H$, so $N \ne G$. By part 2, $[G : N]$ is finite (it divides $n!$). If $N$ were $\lbrace e \rbrace$, then $G$ would have $[G : \lbrace e \rbrace] = |G|$ finite, which it is not. So $N$ is a normal subgroup other than $\lbrace e \rbrace$ and $G$, and $G$ is not simple; and $N$ is a normal subgroup of finite index other than $G$.

(b) Write $\mathbb{Q}$ additively and let $H$ be a subgroup of finite index $n$. The group $\mathbb{Q}$ is abelian, so $H$ is normal and the quotient $\mathbb{Q}/H$ is a group with $n$ elements. By Lagrange's theorem in $\mathbb{Q}/H$, the order of every element divides $n$, so $n(x + H) = H$, that is, $nx \in H$, for every $x \in \mathbb{Q}$. Now let $y \in \mathbb{Q}$. Then $y/n$ is rational and $y = n \cdot (y/n) \in H$. So $H = \mathbb{Q}$. $\blacksquare$

So part (a) has nothing to say about $\mathbb{Q}$: the hypothesis "a proper subgroup of finite index" can fail in an infinite group. ($\mathbb{Q}$ is not simple for another reason: it is abelian and the integers form a normal subgroup other than $\lbrace 0 \rbrace$ and $\mathbb{Q}$.) Infinite simple groups exist, and by (a) none of them has a proper subgroup of finite index.

**Techniques.** [[tech.act-on-cosets]] in (a), through the theorem. [[tech.work-in-a-quotient]] in (b): the statement "$nx$ differs from $0$ by an element of $H$" becomes the equation $n(x + H) = H$ in $\mathbb{Q}/H$, where Lagrange's theorem applies.

**Where else.** The argument of (b) works for every divisible abelian group ([[grp.abelian.divisible-group]]), for instance $\mathbb{Q}/\mathbb{Z}$ ([[grp.zoo.q-and-q-mod-z]]). The second claim of (a) holds in every group: a subgroup of finite index contains a normal subgroup of finite index ([[grp.actions.finite-index-contains-normal-finite-index]]). The normal subgroup of (a) is also reached by [[grp.cosets.poincare]], which bounds the index of the core by $n^n$ instead of $n!$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.12 form=prove marking=judged level=3 check=attacked -->
**Exercise 12.**

(a) Prove that $A_5$ has no subgroup of index $2$, $3$ or $4$.
(b) Let $n \ge 5$. Prove that $A_n$ has no subgroup of index $m$ with $1 < m < n$.
(c) Let $n \ge 5$. Prove that the only subgroup of $S_n$ whose index $m$ satisfies $1 < m < n$ is $A_n$.
(d) Show that the statements of (b) and (c) are false for $n = 4$.

<details>
<summary>Solution</summary>

(b) Suppose that $H \le A_n$ has index $m$ with $1 < m < n$. For $n \ge 5$ the group $A_n$ is simple ([[grp.permutations.an-simple]]), and it has $n!/2 > 2$ elements. By [[grp.actions.simple-group-embeds-in-an]], $A_n$ is isomorphic to a subgroup of $A_m$, so $n!/2 \le m!/2$. But $m \le n - 1$, so $m!/2 \le (n-1)!/2 < n!/2$. This is a contradiction, so no such $H$ exists.

(a) is (b) for $n = 5$.

(c) First, $A_n$ has index $2$, and $1 < 2 < n$. Now let $H \le S_n$ have index $m$ with $1 < m < n$, and put $K = H \cap A_n$, a subgroup of $A_n$. Send each left coset $aK$ of $K$ in $A_n$ to the left coset $aH$ of $H$ in $S_n$. For $a, b \in A_n$ we have $aH = bH$ exactly when $a^{-1}b \in H$, and since $a^{-1}b \in A_n$ that holds exactly when $a^{-1}b \in K$, that is, when $aK = bK$. So the rule is well defined and injective, and $[A_n : K] \le [S_n : H] = m < n$. By (b), $[A_n : K] = 1$, so $A_n \le H$. Then $[S_n : A_n] = [S_n : H]\,[H : A_n]$ ([[grp.cosets.index-multiplicative]]), so $m$ divides $2$; as $m > 1$, $m = 2$ and $[H : A_n] = 1$, that is, $H = A_n$. $\blacksquare$

(d) In $A_4$ the subgroup $V_4$ of the opening pair has index $3$, and $1 < 3 < 4$. In $S_4$ the copy of $D_4$ of [[grp.actions.eg-s4-on-cosets-of-d4]] has index $3$ and is not $A_4$. The proof of (b) fails at its first step: $A_4$ is not simple, since $V_4$ is a normal subgroup of it, and the action of $A_4$ on the three cosets of $V_4$ has kernel $V_4$, as in the opening pair.

**Techniques.** [[tech.list-the-possible-kernels]], through [[grp.actions.simple-group-embeds-in-an]]: the kernel of the action of the simple group $A_n$ on the cosets is trivial. [[tech.compare-the-order-with-n-factorial]]: $n!/2$ is larger than $m!/2$.

**Where else.** Part (c) can also be read off from the list of normal subgroups of $S_n$ ([[grp.permutations.normal-subgroups-of-sn]]): the core of $H$ is $\lbrace e \rbrace$, $A_n$ or $S_n$, and $n! > m!$ rules out $\lbrace e \rbrace$. The same comparison shows that a simple group of order $60$ has no subgroup of index less than $5$, the first step of [[grp.sylow.simple-of-order-60]]. Exercise 14 uses part (a).

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.13 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 13.** Let $G$ be a finite group of order $2m$ with $m$ odd. For $g \in G$ let $\lambda_g$ be the permutation $x \mapsto gx$ of the set $G$.

(a) Prove that $G$ has an element of order $2$.
(b) Let $t \in G$ have order $2$. Prove that $\lambda_t$ is an odd permutation of $G$.
(c) Prove that the elements $g$ with $\lambda_g$ even form a normal subgroup of $G$ of index $2$. Deduce that no group of order $2m$ with $m$ odd and $m > 1$ is simple.
(d) What does the same argument give for a group of order $12$?

<details>
<summary>Solution</summary>

(a) The map $g \mapsto g^{-1}$ is a bijection of $G$ that is its own inverse. It pairs each element with its inverse, and the elements left unpaired are those with $g = g^{-1}$, that is, $g^2 = e$. The paired elements come in sets of two, so the number of unpaired elements has the same parity as $|G| = 2m$, which is even. The identity is unpaired, so at least one other element $t$ is unpaired: $t \ne e$ and $t^2 = e$, so $t$ has order $2$.

(b) Each $\lambda_g$ is a bijection of $G$, with inverse $\lambda_{g^{-1}}$, and $\lambda_{gh} = \lambda_g \lambda_h$ because $(gh)x = g(hx)$. So $\lambda$ is a homomorphism from $G$ to the group of permutations of the set $G$ ([[grp.permutations.cayley]]). The permutation $\lambda_t$ fixes no element, since $tx = x$ would give $t = e$; and $\lambda_t \lambda_t = \lambda_{t^2}$ is the identity. So $\lambda_t$ exchanges $x$ and $tx$ for every $x$, and its cycles are the $m$ sets $\lbrace x, tx \rbrace$, each of two elements. A product of $m$ disjoint transpositions has sign $(-1)^m = -1$, as $m$ is odd ([[grp.permutations.sign]]).

(c) Let $\varepsilon(g)$ be the sign of $\lambda_g$. Then $\varepsilon$ is a homomorphism from $G$ to the group $\lbrace 1, -1 \rbrace$, being the homomorphism $\lambda$ followed by the sign homomorphism. By (b), $\varepsilon(t) = -1$, so $\varepsilon$ is onto. Its kernel, the set of $g$ with $\lambda_g$ even, is a normal subgroup, and by the first isomorphism theorem its index is $2$. If $m > 1$, this kernel has $m$ elements with $1 < m < 2m$, so it is a normal subgroup other than $\lbrace e \rbrace$ and $G$, and $G$ is not simple.

(d) The argument needs some $g$ with $\lambda_g$ odd, and for $|G| = 12$ that depends on the group.

First the sign of $\lambda_g$ in general. Let $g$ have order $k$ in a finite group $G$. The cycle of $\lambda_g$ through $x$ is $x, gx, g^2x, \dots$, and $g^ix = x$ exactly when $g^i = e$, so every cycle has exactly $k$ elements; the cycles are the $|G|/k$ right cosets $\langle g \rangle x$. A cycle of length $k$ has sign $(-1)^{k-1}$, so $\lambda_g$ has sign $(-1)^{(k-1)|G|/k}$.

For $|G| = 12$ the possible orders are $1, 2, 3, 4, 6, 12$, and $(k - 1) \cdot 12/k$ is $0, 6, 8, 9, 10, 11$. So $\lambda_g$ is odd exactly when the order of $g$ is $4$ or $12$, that is, divisible by $4$. In particular an element $t$ of order $2$ gives six transpositions, an even permutation, and the argument as written in (b) and (c) gives nothing.

- If $G$ has an element of order divisible by $4$, then $\varepsilon$ is onto and its kernel, the $g$ with $\lambda_g$ even, is a normal subgroup of index $2$. This happens in $C_{12}$ and in the dicyclic group $C_3 \rtimes C_4$ ([[grp.zoo.dic3]]), which has elements of order $4$.
- If every element has order $1$, $2$, $3$ or $6$, then $\varepsilon$ sends everything to $1$ and the argument gives nothing. This happens in $A_4$, $D_6$ and $C_2 \times C_6$. In $D_6$ a subgroup of index $2$ exists all the same, the rotations, so the argument can give nothing where the conclusion is true. In $A_4$ there is no subgroup of index $2$ at all ([[grp.actions.false-smallest-prime-index-exists]]), so no argument could have produced one.

The link with this lesson: $\lambda$ is the action of $G$ on the cosets of the trivial subgroup. By [[grp.actions.simple-group-embeds-in-an]], a simple group of order greater than $2$ acts there by even permutations only; (b) shows that this fails when $|G| = 2m$ with $m$ odd, so such a group is simple only when $|G| = 2$.

**Techniques.** [[tech.pair-off-with-an-involution]] in (a). [[tech.act-on-itself-by-translation]] in (b). [[tech.show-normal-as-a-kernel]] in (c).

**Where else.** The element of order $2$ in (a) is the case $p = 2$ of [[grp.actions.cauchy]]. Groups of order $2m$ with $m$ odd are among the first orders cleared in [[grp.sylow.no-simple-below-60]], and the same argument applies to orders $2m$ up to $200$ in [[grp.classification.simple-up-to-200]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.14 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 14.** For each $n \in \lbrace 2, 3, 4, 5 \rbrace$, find, up to isomorphism, every simple group that has a subgroup of index $n$.

<details>
<summary>Solution</summary>

**Answer.** Index $2$: $C_2$ only. Index $3$: $C_3$ only. Index $4$: none. Index $5$: $C_5$ and $A_5$.

Let $G$ be a simple group with a subgroup $H$ of index $n > 1$. A simple group has more than one element ([[grp.homs.simple-group]]). If $|G| = 2$ then $G \cong C_2$, whose only subgroup other than itself is $\lbrace e \rbrace$, of index $2$. If $|G| > 2$, then by [[grp.actions.simple-group-embeds-in-an]] $G$ is finite and isomorphic to a subgroup of $A_n$; and $n$ divides $|G| = n\,|H|$. So $G$ is isomorphic to a subgroup of $A_n$ whose order is a multiple of $n$, and it remains to see which of those are simple. For $n > 2$ the case $|G| = 2$ does not arise, since $n$ divides $|G|$.

*$n = 2$.* $A_2$ has one element, so $|G| > 2$ is impossible, and $G \cong C_2$.

*$n = 3$.* $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, and its only subgroup of order a multiple of $3$ is itself, a cyclic group of order $3$. $C_3$ is simple, since a group of prime order has no subgroups but itself and $\lbrace e \rbrace$, and its trivial subgroup has index $3$. So $G \cong C_3$.

*$n = 4$.* The subgroups of $A_4$ have orders $1, 2, 3, 4$ and $12$ ([[grp.actions.false-smallest-prime-index-exists]]); those of order a multiple of $4$ are $V_4$ and $A_4$. $V_4$ is abelian with a subgroup of order $2$, which is normal; $A_4$ has the normal subgroup $V_4$. Neither is simple. So there is no simple group with a subgroup of index $4$.

*$n = 5$.* $G$ is isomorphic to a subgroup $K$ of $A_5$ whose order is a multiple of $5$ and divides $60$: $5, 10, 15, 20, 30$ or $60$. Orders $30$, $20$ and $15$ would give index $2$, $3$ and $4$ in $A_5$, which Exercise 12(a) rules out. A group of order $10$ has an element of order $5$ ([[grp.actions.cauchy]]), which generates a subgroup of index $2$, normal by [[grp.cosets.index-two-normal]]; so it is not simple. That leaves order $5$, where $K \cong C_5$, simple with the trivial subgroup of index $5$; and order $60$, where $K = A_5$, simple by [[grp.permutations.a5-simple]], with the subgroup of even permutations fixing $5$, of order $12$ and index $5$.

A remark that the computation does not need: $A_5$ also has a subgroup of order $10$, generated by $(1\,2\,3\,4\,5)$ and $(2\,5)(3\,4)$, of index $6$. The action on its six cosets is faithful and consists of even permutations, as [[grp.actions.simple-group-embeds-in-an]] requires: a copy of $A_5$ inside $A_6$ that fixes none of the six points.

**Techniques.** [[tech.list-the-possible-kernels]]: the kernel of the action of a simple group on the cosets of a proper subgroup is trivial, and so is the kernel of the action followed by the sign. [[tech.act-on-cosets]].

**Where else.** The same search, with $n = 5$ and the order $60$ given, shows that a simple group of order $60$ with a subgroup of index $5$ is isomorphic to $A_5$, one step of [[grp.sylow.simple-of-order-60]]. Lists of this kind for larger $n$ are behind [[grp.classification.simple-up-to-200]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.**

(a) Let $G$ be a group, finite or infinite, in which every element is a square: for each $g \in G$ there is $x \in G$ with $x^2 = g$. Prove that every subgroup of $G$ of index $3$ is normal. Show that every group of odd order satisfies the hypothesis.
(b) True or false: if a group has no subgroup of index $2$, $3$ or $4$, then every subgroup of index $5$ is normal.

<details>
<summary>Solution</summary>

(a) Let $H$ have index $3$, and suppose $H$ is not normal. By [[grp.actions.index-three]], $G$ has a normal subgroup $K$ of index $2$. The quotient $G/K$ has two elements, so the square of each of its elements is the identity ([[grp.cosets.lagrange]] in $G/K$): $x^2K = (xK)^2 = K$, that is, $x^2 \in K$ for every $x \in G$. Every element of $G$ is such a square, so $G \subseteq K$, against $[G : K] = 2$. So $H$ is normal.

If $|G|$ is odd and $g \in G$, the order $m$ of $g$ divides $|G|$ and so is odd; then $x = g^{(m+1)/2}$ satisfies $x^2 = g^{m+1} = g$.

(b) False. $A_5$ has no subgroup of index $2$, $3$ or $4$ (Exercise 12(a)). The even permutations fixing $5$ form a subgroup $H$ of order $12$ and index $5$, and it is not normal: $(1\,2\,5) \in A_5$, and conjugating $(1\,2\,3) \in H$ by it gives $(2\,5\,3)$, which moves $5$.

Part (a) rests on [[grp.actions.index-three]], which used a property of $S_3$: the only possible image other than one of order $3$ is $S_3$ itself, and $S_3$ has a subgroup of index $2$. For index $5$ the image can be $A_5$, which has no subgroup of index $2$ to pull back.

**Techniques.** [[tech.work-in-a-quotient]] in (a): that every square lies in $K$ is read off in the group $G/K$ of order $2$. [[tech.act-on-cosets]], through [[grp.actions.index-three]].

**Where else.** By its last part, (a) contains the case $p = 3$ of [[grp.actions.smallest-prime-index]], and it extends that case to infinite groups in which every element is a square. The false statement [[grp.actions.false-index-three-is-normal-in-an-infinite-group]] shows that the hypothesis of (a) cannot be dropped, and Exercise 16 shows that it cannot be replaced by "no element of order $2$".

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.16 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 16.** Find a group in which no element other than $e$ has finite order and which has a subgroup of index $3$ that is not normal, or show that none exists.

<details>
<summary>Solution</summary>

**Answer.** One exists. For integers $k$ and $m$ let $f_{k,m}$ be the map of the integer grid $\mathbb{Z} \times \mathbb{Z}$ to itself given by

$$f_{k,m}(x, y) = \big( (-1)^m x + k,\ y + m \big),$$

let $G$ be the set of all $f_{k,m}$, and let $H$ be the set of those $f_{k,m}$ with $3$ dividing $k$.

*Where to look.* The group must be infinite, since a finite group has elements of finite order, and non-abelian, since every subgroup of an abelian group is normal. By [[grp.actions.index-three]] it must have a subgroup of index $2$. The infinite dihedral group of [[grp.actions.false-index-three-is-normal-in-an-infinite-group]] has the right kind of subgroup but contains reflections of order $2$; the map above replaces the reflection $x \mapsto -x$ by a reflection followed by a step in a new direction, which has infinite order.

*$G$ is a group.* Composing,

$$\begin{aligned} f_{k,m} \circ f_{k',m'}(x, y) &= \big( (-1)^m ((-1)^{m'} x + k') + k,\ y + m' + m \big) \\ &= f_{k + (-1)^m k',\ m + m'}(x, y). \end{aligned}$$

So $G$ is closed under composition, it contains the identity $f_{0,0}$, and $f_{k,m} \circ f_{-(-1)^m k,\, -m} = f_{0,0}$, so the inverse of $f_{k,m}$ is $f_{-(-1)^m k,\, -m}$, which is in $G$. Each $f_{k,m}$ is a bijection of the grid, so $G$ is a group of bijections under composition. Different pairs give different maps, since $f_{k,m}(0, 0) = (k, m)$.

*No element other than $e$ has finite order.* By the product rule, the second index of a composite is the sum of the second indices, so the $j$-th power of $f_{k,m}$ has second index $jm$. If $m \ne 0$ that is not $0$ for $j \ge 1$. If $m = 0$, then $f_{k,0}$ is the translation by $(k, 0)$ and its $j$-th power is the translation by $(jk, 0)$, which is the identity only if $k = 0$.

*$H$ is a subgroup of index $3$.* If $3$ divides $k$ and $k'$, it divides $k + (-1)^m k'$ and $-(-1)^m k$; so $H$ is closed under composition and inverses, and contains $f_{0,0}$. For two elements, $f_{k,m}^{-1} \circ f_{k',m'} = f_{(-1)^m (k' - k),\, m' - m}$, which lies in $H$ exactly when $k \equiv k'$ modulo $3$. So two elements lie in the same left coset of $H$ exactly when their first indices are congruent modulo $3$, and there are three cosets.

*$H$ is not normal.* Let $u = f_{1,0}$ and $w = f_{0,1}$, so $w \in H$. Then $u \circ w \circ u^{-1} = f_{1,1} \circ f_{-1,0} = f_{1 + (-1)(-1),\, 1} = f_{2,1}$, which is not in $H$.

As [[grp.actions.index-three]] requires, $G$ has a subgroup of index $2$: the $f_{k,m}$ with $m$ even. An element $f_{k,m}$ fixes every coset of $H$ exactly when $k + (-1)^m j \equiv j$ modulo $3$ for $j = 0, 1, 2$, that is, when $3$ divides $k$ and $m$ is even; that is the core, and $G$ acts on the three cosets as all of $S_3$. The group $G$ is generated by $u$ and $w$ with $w u w^{-1} = u^{-1}$; it is known as the fundamental group of the Klein bottle.

**Techniques.** [[tech.realise-inside-a-concrete-group]]: the group is built as maps of the grid, so that associativity comes free. [[tech.test-against-infinite-groups]].

**Where else.** The map sending $f_{k,m}$ to the map $x \mapsto (-1)^m x + k$ of the integers is, by the product rule, a homomorphism onto the infinite dihedral group ([[grp.zoo.infinite-dihedral]]), with kernel the $f_{0,m}$ with $m$ even, the subgroup generated by $w^2$. Groups given by generators and one relation, like $\langle u, w \mid w u w^{-1} = u^{-1} \rangle$, are the subject of [[grp.free.presentation]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.17 form=explore marking=judged level=4 check=attacked -->
**Exercise 17.** For $n \ge 3$ and a point $i$, the permutations in $S_n$ fixing $i$ form a subgroup $(S_n)_i$ of index $n$. Is every subgroup of $S_n$ of index $n$ of this form?

(a) Settle the question for $n = 3$ and $n = 4$.
(b) Let $H \le S_n$ have index $n$ and trivial core. Show that there is an automorphism $\alpha$ of $S_n$ with $H = \lbrace g : \alpha(g)(1) = 1 \rbrace$, and that $H$ is the stabiliser of a point if $\alpha$ is conjugation by some $\sigma \in S_n$.
(c) Show that the core of a subgroup of index $n$ in $S_n$ is trivial.
(d) State a conjecture about which $n$ the answer is yes for, and test it.

<details>
<summary>Solution</summary>

(a) *$n = 3$.* A subgroup of index $3$ has order $2$, so it is $\lbrace e, \tau \rbrace$ with $\tau$ of order $2$. The elements of order $2$ in $S_3$ are the transpositions, and $\lbrace e, (a\,b) \rbrace$ is the stabiliser of the third point. Yes.

*$n = 4$.* Let $H$ have order $6$. It has an element $c$ of order $3$ ([[grp.actions.cauchy]]), which in $S_4$ is a $3$-cycle fixing one point $d$. The subgroup $C = \langle c \rangle$ has index $2$ in $H$, so it is normal in $H$ ([[grp.cosets.index-two-normal]]). For $h \in H$, the conjugate $hch^{-1}$ lies in $C$ and fixes the point $h(d)$, since $hch^{-1}(h(d)) = h(c(d)) = h(d)$. The two $3$-cycles in $C$, $c$ and $c^{-1}$, fix only $d$; so $h(d) = d$. Hence $H \le (S_4)_d$, and both have $6$ elements, so $H = (S_4)_d$. Yes.

(b) By part 1 of [[grp.actions.n-factorial]] the action on the cosets of $H$ is a homomorphism $\varphi$ from $S_n$ to the permutations of the $n$ cosets, with kernel the core, here trivial. Number the cosets $1, \dots, n$ with $H$ itself numbered $1$, and let $\alpha \colon S_n \to S_n$ be $\varphi$ followed by this numbering. Then $\alpha$ is an injective homomorphism from the finite group $S_n$ to itself, so it is a bijection, an automorphism. An element $g$ satisfies $\alpha(g)(1) = 1$ exactly when $gH = H$, that is, when $g \in H$. If $\alpha(g) = \sigma g \sigma^{-1}$ for all $g$, then $g \in H$ exactly when $\sigma g \sigma^{-1}(1) = 1$, that is, when $g(\sigma^{-1}(1)) = \sigma^{-1}(1)$; so $H = (S_n)_j$ with $j = \sigma^{-1}(1)$.

(c) For $n = 3$ and $n = 4$, (a) shows $H$ is a point stabiliser, whose core is trivial ([[grp.actions.eg-bounds-and-hypotheses]]). For $n \ge 5$ the normal subgroups of $S_n$ are $\lbrace e \rbrace$, $A_n$ and $S_n$ ([[grp.permutations.normal-subgroups-of-sn]]). The core is a normal subgroup inside $H$, which has $(n-1)!$ elements, fewer than $n!/2 = |A_n|$ when $n \ge 3$. So the core is $\lbrace e \rbrace$.

(d) By (b) and (c), the answer is yes whenever every automorphism of $S_n$ is a conjugation. *Conjecture:* the answer is yes for every $n \ge 3$ except $n = 6$. The automorphisms of $S_n$ are all conjugations for $n \ne 6$ ([[grp.permutations.aut-of-sn]]), which proves the "yes" half. For $n = 6$ the answer is no. Take the six points of the projective line over the field of five elements, that is, the residues modulo $5$ together with a point $\infty$, and the maps $x \mapsto (ax + b)/(cx + d)$ with $ad - bc \not\equiv 0$ modulo $5$. They give $120$ different permutations of the six points, closed under composition (the script lists them), so a subgroup of $S_6$ of index $6$. Every point can be sent to every other, so this subgroup fixes no point and is not a stabiliser. By (b), it comes from an automorphism of $S_6$ that is not a conjugation.

A reader might go on to the same question for $A_n$, or to the question of how the automorphism of $S_6$ found here permutes the conjugacy classes of $S_6$.

**Techniques.** [[tech.act-on-cosets]] and [[tech.list-the-possible-kernels]] in (b) and (c); [[tech.compare-sizes-to-force-equality]] in (a).

**Where else.** The automorphism found in (b) is the one at the heart of [[grp.permutations.aut-of-sn]]. Exercise 12 classifies the subgroups of index less than $n$; this exercise looks at index exactly $n$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.n-factorial.18 form=prove marking=judged level=4 check=attacked -->
**Exercise 18.**

(a) Let $G$ be a group generated by $d$ elements, and let $n \ge 1$. Prove that $G$ has at most $(n!)^d$ subgroups of index $n$.
(b) Deduce that in a group generated by finitely many elements, the intersection of all the subgroups of index at most $n$ is a normal subgroup of finite index.
(c) Show that (a) fails for groups that are not generated by finitely many elements: give a group with infinitely many subgroups of index $2$.

<details>
<summary>Solution</summary>

(a) Let $H$ be a subgroup of index $n$. Number its left cosets $1, \dots, n$ with $H$ itself numbered $1$, and let $\psi_H \colon G \to S_n$ be the action on the cosets ([[grp.actions.n-factorial]], part 1) followed by this numbering, a homomorphism. Then $\psi_H(g)(1) = 1$ exactly when $gH = H$, that is, when $g \in H$. So $H$ is the set of $g$ with $\psi_H(g)(1) = 1$, and different subgroups $H$ give different homomorphisms $\psi_H$. Now let $g_1, \dots, g_d$ generate $G$. Every element of $G$ is a product of the $g_i$ and their inverses, so a homomorphism from $G$ is determined by the images of $g_1, \dots, g_d$; each image is one of the $n!$ elements of $S_n$, so there are at most $(n!)^d$ homomorphisms from $G$ to $S_n$. Hence there are at most $(n!)^d$ subgroups of index $n$.

(b) By (a) there are finitely many subgroups of index at most $n$: at most $\sum_{k=1}^{n} (k!)^d$. Let $M$ be their intersection. By [[grp.cosets.poincare]], the intersection of finitely many subgroups of finite index has finite index. For $g \in G$, conjugation by $g$ is an automorphism of $G$ and carries the left cosets of a subgroup $K$ to the left cosets of $gKg^{-1}$, so $gKg^{-1}$ has the same index as $K$. Hence conjugation by $g$ permutes the subgroups of index at most $n$, and $gMg^{-1}$, the intersection of their images, is $M$. So $M$ is normal. $\blacksquare$

(c) Let $V$ be the set of finite sets of positive integers, with the symmetric difference $A \mathbin{\triangle} B$ (the elements in exactly one of $A$ and $B$) as product. It is a group: the empty set is the identity, each set is its own inverse, and the symmetric difference is associative. For each positive integer $i$, the sets not containing $i$ form a subgroup $K_i$, since $i$ lies in $A \mathbin{\triangle} B$ only if it lies in exactly one of $A$ and $B$. It has two cosets: $K_i$ and the sets containing $i$. The subgroups $K_1, K_2, \dots$ are all different, since $\lbrace i \rbrace$ lies in $K_j$ exactly when $j \ne i$. So $V$ has infinitely many subgroups of index $2$, and by (a) it is not generated by finitely many elements.

For a check of (a) on small cases: the group $C_2 \times C_2 \times C_2$ is generated by $3$ elements and has $7$ subgroups of index $2$, at most $(2!)^3 = 8$; $S_3$ is generated by $2$ elements and has $3$ subgroups of index $3$, at most $(3!)^2 = 36$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]] in (a); [[tech.act-on-cosets]] in (a); [[tech.combine-all-conjugates]] in (b), where a family of subgroups closed under conjugation is intersected to give a normal subgroup.

**Where else.** The bound of (a) is one reason the subgroups of finite index of a group given by generators can be listed one index at a time; see [[grp.free.finitely-generated-group]] and, for the generators of a subgroup of finite index, [[grp.free.schreier-lemma]]. The count of homomorphisms by images of generators also bounds the automorphisms of a cyclic group ([[grp.homs.aut-of-cyclic]]).

</details>

## Techniques in this lesson

**[[tech.act-on-cosets]]: let $G$ act on the cosets of a subgroup of index $n$, which gives a homomorphism to $S_n$ whose kernel is the core.** It is the whole of the proof of [[grp.actions.n-factorial]], and it reappears in the proof of [[grp.actions.index-three]] and in Exercises 3(c), 4, 5, 7, 8, 11(a), 14, 15, 17 and 18. Where else: [[grp.actions.coset-action]], where the action is set up; [[grp.sylow.conjugacy]], where a Sylow subgroup acts on the cosets of another; [[grp.actions.transitive-is-coset-action]].

**[[tech.compare-the-order-with-n-factorial]]: if $H$ is a proper subgroup of index $n$ and $|G|$ does not divide $n!$, the kernel of the action on $n$ cosets is a proper normal subgroup other than $\lbrace e \rbrace$.** It is [[grp.actions.core-nontrivial-criterion]] made into a habit, used in [[grp.actions.eg-s4-on-cosets-of-d4]] and in Exercises 5, 7, 8 and 12. Where else: [[grp.sylow.no-simple-below-60]]; [[grp.sylow.simple-of-order-60]]; [[grp.classification.simple-up-to-200]].

**[[tech.use-the-smallest-prime-divisor]]: no prime factor of $|G|$ is smaller than $p$.** It is the arithmetic of both proofs of [[grp.actions.smallest-prime-index]], and of Exercises 3(a), 4 and 9. Where else: [[grp.actions.class-equation]], where a normal subgroup of order the smallest prime is shown to be central; [[grp.sylow.order-pq]].

**[[tech.squeeze-by-coprime-divisibility]]: a number dividing two coprime numbers is $1$.** In Proof A, $[H : N]$ divides $(p-1)!$ and divides $|G|$; in [[grp.actions.eg-normal-by-core-arithmetic]] and the second proof of [[grp.actions.small-primes-missing-from-h]] it divides $(n-1)!$ and $|H|$. Where else: [[grp.cosets.lagrange]], applied to an intersection of subgroups of coprime orders; [[grp.sylow.order-pq]].

**[[tech.show-normal-as-a-kernel]]: prove a subgroup normal by finding a homomorphism with that kernel.** The core is normal because it is the kernel of the action (part 1 of [[grp.actions.n-factorial]]); the subgroup of smallest prime index is normal because it equals the core (Proof A); the subgroup of index $2$ in [[grp.actions.index-three]] is the kernel of a sign; and in Exercises 3(c), 4 and 13(c). Where else: [[grp.homs.kernel-normal]]; [[grp.permutations.alternating-group]], the kernel of the sign.

**[[tech.combine-all-conjugates]]: intersect all the conjugates to get a normal subgroup.** The core is this intersection, and part 1 of [[grp.actions.n-factorial]] identifies it with a kernel; Exercise 18(b) intersects a family closed under conjugation. Exercises 1, 7 and 10 compute particular cores from the definition; that is a computation and not the move, so they are not tagged with it. Where else: [[grp.cosets.core]]; [[grp.cosets.normal-closure]].

**[[tech.list-the-possible-kernels]]: a homomorphism out of a simple group is injective or trivial.** Used twice in the proof of [[grp.actions.simple-group-embeds-in-an]], and in Exercises 5, 12, 14 and 17. Where else: [[grp.permutations.an-simple]]; [[grp.sylow.simple-of-order-60]].

**[[tech.restrict-the-action-to-a-subgroup]]: let only $H$ act.** Used in Proof B of [[grp.actions.smallest-prime-index]] (the orbits of $H$ on the cosets of $H$) and in the second proof of part 3 of [[grp.actions.n-factorial]]. Where else: the lesson on actions on cosets, where the orbits of one subgroup on the cosets of another are found ([[grp.actions.coset-action]]); [[grp.sylow.conjugacy]].

**[[tech.compare-sizes-to-force-equality]]: an inclusion between finite sets of the same size is an equality.** Exercises 4, 6, 9 and 17(a). Where else: [[grp.cosets.product-formula]]; [[grp.sylow.normal-iff-unique]].

**[[tech.realise-inside-a-concrete-group]].** The witnesses of Exercise 3(b) (maps $x \mapsto ax + b$ modulo $7$), of Exercise 16 (maps of the grid) and of [[grp.actions.false-index-three-is-normal-in-an-infinite-group]] (maps of the integers). Where else: [[grp.zoo.c7-c3]]; [[grp.zoo.infinite-dihedral]].

**[[tech.search-the-small-groups-first]].** Exercise 10, where each possible image order is found in one of $C_4$, $D_4$, $A_4$, $S_4$. Where else: [[grp.zoo.counterexamples]].

**[[tech.work-in-a-quotient]].** Exercise 11(b), where $nx \in H$ becomes $n(x + H) = H$ in $\mathbb{Q}/H$, and Exercise 15(a), where $x^2 \in K$ is read off in $G/K$. Where else: [[grp.cosets.quotient-group]]; [[grp.cosets.quotient-by-centre-cyclic]].

**[[tech.lift-from-a-quotient]].** The proof of [[grp.actions.index-three]], where the subgroup $A_3$ of the image $S_3$ is pulled back, as the kernel of $\mathrm{sgn} \circ \psi$, to a subgroup of $G$ of index $2$. Where else: [[grp.homs.correspondence]].

**[[tech.act-on-itself-by-translation]].** Exercise 13(b): $G$ acting on itself by left multiplication, the action on the cosets of the trivial subgroup. Where else: [[grp.permutations.cayley]].

**[[tech.pair-off-with-an-involution]].** Exercise 13(a): pairing each element with its inverse gives an element of order $2$ in a group of even order. Where else: [[grp.actions.cauchy]].

**[[tech.pin-down-a-map-by-generator-images]].** Exercise 18(a): at most $(n!)^d$ homomorphisms from a group with $d$ generators to $S_n$. Where else: [[grp.homs.aut-of-cyclic]]; [[grp.free.von-dyck]].

**[[tech.test-against-infinite-groups]].** [[grp.actions.false-index-three-is-normal-in-an-infinite-group]], Exercises 11 and 16: the theorem on smallest prime index needs an order, and the infinite dihedral group and the group of Exercise 16 show what fails without one. Where else: [[grp.zoo.q-and-q-mod-z]].

Exercises 1, 2 and 8 (for finding the flaw) use none of these techniques; each says so in its solution and says what it does in their place.

## Connections

- **What the theorems use.** The $n!$ theorem is the action of $G$ on the cosets of $H$ ([[grp.actions.coset-action]]), read as a homomorphism to a symmetric group, followed by the first isomorphism theorem ([[grp.homs.first-isomorphism]]) and Lagrange's theorem in $S_n$ ([[grp.cosets.lagrange]]). The theorem on smallest prime index uses the $n!$ theorem in Proof A; Proof B uses only that orbits partition a set, the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]) and Lagrange's theorem for $H \le G$. The theorem on simple groups adds the sign homomorphism ([[grp.permutations.sign]]).
- **What it generalises.** For $H = \lbrace e \rbrace$ the $n!$ theorem is Cayley's theorem ([[grp.permutations.cayley]]): $G$ is isomorphic to a group of permutations of the set $G$. For $n = 2$ part 3 gives that a subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]), in any group; and the theorem on smallest prime index extends this to $p$ for finite groups, with $p$ the smallest prime dividing the order.
- **What sharpens what.** Poincaré's theorem ([[grp.cosets.poincare]]) bounds the index of the core by $n^n$, since there are at most $n$ conjugates of $H$; the $n!$ theorem gives that the index divides $n!$, and adds that it is a multiple of $n$.
- **What uses it.** A subgroup of index $p$ in a group of order a power of $p$ is normal (Exercise 4), half of [[grp.pgroups.maximal-subgroups]]. The criterion [[grp.actions.core-nontrivial-criterion]], applied to a Sylow subgroup of small index, rules out simple groups of many orders ([[grp.sylow.no-simple-below-60]], [[grp.classification.simple-up-to-200]]).
- **What it is easily confused with.** A subgroup of prime index need not be normal, unless the prime is the smallest dividing the order ([[grp.actions.false-prime-index-is-normal]]). A subgroup whose *order* is the smallest prime need not be normal; if it is normal, it is central, which is a theorem of the lesson on the class equation ([[grp.actions.class-equation]]). The theorem on smallest prime index does not produce a subgroup ([[grp.actions.false-smallest-prime-index-exists]]), and it needs $G$ finite or a substitute for finiteness ([[grp.actions.false-index-three-is-normal-in-an-infinite-group]], Exercises 15 and 16).
- **Two by-products.** A subgroup of index $3$ that is not normal forces a normal subgroup of index $2$ ([[grp.actions.index-three]]), which is what replaces finiteness in Exercise 15. Every $g$ has $g^{n!}$ in the core ([[grp.actions.power-lands-in-subgroup]]); for a normal subgroup $H$ Lagrange's theorem in $G/H$ gives the smaller exponent $n$.
- No connection was looked for outside group theory.

## Check record

**Round 1.** On 5 December 2026 one attacker, given only this file, read every unit, re-derived the proofs and solutions, and recomputed the concrete claims with its own scripts: the table of the opening pair, $A_4$ on the cosets of $V_4$, the copy of $D_4$ in $S_4$, the answers to Exercise 1, the witnesses of Exercise 10, and the signs of left translations in the groups of order $12$. It raised 10 objections: 2 errors, 2 unclear, 6 nits. Both errors were real, one in a remark under a statement and one in the answer to an exercise; no proof was found wrong. All 10 were accepted and fixed. None is open and no unit is disputed.

**The objections of round 1, and what was done about each.**

1. [[grp.actions.small-primes-missing-from-h]], error. The remark "$G$ need not be finite" was false: $H$ finite and $[G:H] = n$ finite make $G$ the union of $n$ finite cosets, so $|G| = n\,|H|$. The sentence "Proof A works from an intermediate statement that holds for infinite $G$ as well", after Proof B of [[grp.actions.smallest-prime-index]], invited the same misreading. Fixed: the remark now says that $G$ is finite, of order $n\,|H|$, and that what the theorem gains is that $n$ need not be the smallest prime dividing $|G|$, or a prime. The sentence after Proof B now says that part 3 of [[grp.actions.n-factorial]] holds for infinite $G$ but the squeeze after it needs $|H|$ finite, and that $G$ is finite in the generalisation. The statement itself, its two proofs and the units that cite it (Exercise 6 and the front matter) needed no change; the reason of the front-matter connection to [[grp.actions.smallest-prime-index]] was reworded to say that $G$ is finite in both theorems.
2. [[x.grp.actions.n-factorial.13]], part (d), error. The answer "Nothing" was false for some groups of order $12$. Rechecked: for $g$ of order $k$, $\lambda_g$ has $|G|/k$ cycles of length $k$ and sign $(-1)^{(k-1)|G|/k}$; for $|G| = 12$ this is $-1$ exactly when $4$ divides $k$. So in $C_{12}$ and in the dicyclic group $C_3 \rtimes C_4$ the argument does give a normal subgroup of index $2$. Fixed: the solution of (d) now derives the sign of $\lambda_g$, states that $\lambda_g$ is odd exactly when the order of $g$ is divisible by $4$, and treats the two cases: an element of order divisible by $4$ ($C_{12}$, $C_3 \rtimes C_4$) gives a normal subgroup of index $2$; otherwise ($A_4$, $D_6$, $C_2 \times C_6$) the argument gives nothing, though $D_6$ has such a subgroup and $A_4$ has none. The question is unchanged. The script now asserts the sign formula for every element of the five groups of order $12$, which elements give odd translations, the kernel of index $2$ in $C_{12}$ and $C_3 \rtimes C_4$, the subgroup of rotations in $D_6$ and the absence of a subgroup of order $6$ in $A_4$; the unit is now marked `script`.
3. [[grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points]], paragraph "Which generalises", unclear. "The two proofs meet in the second proof of part 3" is true only if Proof A takes part 3 from that second proof; from the first proof, part 3 comes by dividing by $n$ with no action of $H$. Fixed: "If part 3 is taken from its second proof, the two proofs meet".
4. The same paragraph, nit. "Each proof yields, with no change" was not so: the generalisation uses $|H|$ and $n$ where the proofs use $|G|$ and $p$. Fixed: "with only $p$ replaced by $n$ and $|G|$ by $|H|$".
5. The same unit, paragraph "Comparing the two proofs", nit. "Proof B needs only the orbit–stabiliser theorem" left out Lagrange's theorem and the partition into orbits, both in Proof B's own *Uses*. Fixed there and in the matching sentence of Connections.
6. The same unit, paragraph "What each shows", nit. The statement "$[H:N]$ divides $\gcd(|H|, (p-1)!)$" was written with $p$ but cited for Exercise 7, where the index is $4$. Fixed: it is now stated for any finite subgroup $H$ of finite index $n$, with $(n-1)!$.
7. [[grp.actions.core-nontrivial-criterion]], nit. The bullet "$|G| > n!$" is a special case of "$|G|$ does not divide $n!$". Fixed: merged into the first bullet as "for instance", with the reason; the paragraph of its proof that treats the cases was changed to match.
8. [[grp.actions.false-index-three-is-normal-in-an-infinite-group]], nit. The core and the isomorphism $G/N \cong S_3$ were stated without derivation. The attacker found them correct. Fixed: the unit now finds the core from the condition $\varepsilon j + k \equiv j$ modulo $3$ for $j = 0, 1, 2$, shows that the cosets of $N$ correspond to the six pairs ($\varepsilon$, $k$ modulo $3$), and concludes $G/N \cong S_3$ by part 2 of [[grp.actions.n-factorial]], in agreement with [[grp.actions.index-three]]. The script asserts the formula for $g^{-1}g'$ and the description of the cosets of $N$ on its window of elements.
9. Section "Techniques in this lesson", with [[x.grp.actions.n-factorial.01]] and [[grp.actions.index-three.proof-transitive-subgroups-of-s3]], nit. The entry for [[tech.combine-all-conjugates]] credited Exercises 1, 7 and 10, whose solutions do not tag it; the entry for [[tech.lift-from-a-quotient]] credited the proof on index three, whose *Packaging* did not list it. Each was tested against the move recorded in the registry. Exercises 1, 7 and 10 compute particular cores from the definition and do not turn a subgroup into a normal one, so the section no longer credits them and says why. The proof on index three does pull the subgroup $A_3$ of $G/N \cong S_3$ back to $G$, so its *Packaging* now lists [[tech.lift-from-a-quotient]].
10. This record, unclear. It said the script asserts "every stated answer, witness and computation" of Exercises 1, 3, 7, 8, 10, 14 and 16, but some answers are universal claims that no script over finitely many groups can assert. Fixed: the paragraph below now separates what the script asserts from what rests on the written proofs.

**Changed after round 1.** The text of seven units changed: [[grp.actions.core-nontrivial-criterion]], [[grp.actions.core-nontrivial-criterion.proof-an-embedding-would-force-divisibility]], [[grp.actions.small-primes-missing-from-h]], [[grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points]] (the three paragraphs after it), [[grp.actions.index-three.proof-transitive-subgroups-of-s3]], [[grp.actions.false-index-three-is-normal-in-an-infinite-group]] and [[x.grp.actions.n-factorial.13]]; so did the front matter and the sections "Techniques in this lesson" and "Connections".

**Round 2.** Later on 5 December 2026 a fresh attacker, not the one of round 1, was given this file and asked to examine the seven units changed in round 1 (which include the two with round-1 errors) and this Check record. It re-derived each proof in that scope and recomputed with its own script the signs of left translations in all five groups of order $12$ and, on a window of the infinite dihedral group, the formula for $g^{-1}g'$, the conjugate $aba^{-1}$ and the core. It found every round-1 fix present in the text and the recorded counts in agreement with the list, and no proof in its scope wrong. It raised 5 objections: 0 errors, 2 unclear, 3 nits. All 5 were checked against the text, found correct, and fixed. None is open and no unit is disputed. It had no objection to [[grp.actions.core-nontrivial-criterion]], [[grp.actions.false-index-three-is-normal-in-an-infinite-group]] or [[x.grp.actions.n-factorial.13]].

**The objections of round 2, and what was done about each.**

1. [[grp.actions.small-primes-missing-from-h]], the remark under the statement, and the same phrase in the paragraph "Which generalises" after [[grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points]], unclear. The words "$n$ need not be the smallest prime dividing $|G|$, or a prime at all" suggested a case that cannot occur, a prime $n$ that is not the smallest prime dividing $|G|$: if $n = p$ is prime and every prime dividing $|H|$ is at least $p$, then the primes dividing $|G| = p\,|H|$ are all at least $p$. So for a prime $n$ the theorem is exactly [[grp.actions.smallest-prime-index]], and the gain is only for composite $n$. Fixed: the remark now proves this and names the composite instance $n = 4$, $|H| = 35$; "Which generalises" now says that what is gained is that $n$ may be composite, and that nothing is gained for a prime $n$. Exercise 6 already said this correctly and is unchanged.
2. [[grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points]], paragraph "What each shows that the other hides", unclear. "$[H:N]$ divides $\gcd(|H|, (n-1)!)$ ... is the form used for the other theorems of this lesson" was false for most of them: the theorems on index three, on simple groups, on a power landing in the subgroup and on when the core cannot be trivial use part 2, and in three of them (index three, when the core cannot be trivial, a power landing in the subgroup) $H$ may be infinite. Fixed: the sentence now names the two places that use the gcd form, the second proof of [[grp.actions.small-primes-missing-from-h]] and [[grp.actions.eg-normal-by-core-arithmetic]], and says that the others use part 2.
3. [[grp.actions.index-three.proof-transitive-subgroups-of-s3]], nit. The homomorphism $\psi$ to $S_3$ was attributed to part 2 of [[grp.actions.n-factorial]], whose statement gives only an isomorphism of $G/N$ with a subgroup of $S_n$; $\psi$ is built in its proof. And "its kernel is a normal subgroup" used [[grp.homs.kernel-normal]], which was missing from *Uses*. Fixed: "By the proof of part 2", a citation of [[grp.homs.kernel-normal]] at that sentence, and both added to *Uses*.
4. [[grp.actions.core-nontrivial-criterion.proof-an-embedding-would-force-divisibility]], the paragraph on the two cases, nit. "A finite group of order greater than $n!$ is a case of the second" counted from the order of the preceding sentence, while the statement lists the cases the other way round, so that its second case is "$G$ is infinite". Fixed: the sentence now names the case, "a finite group whose order does not divide $n!$".
5. Section "Techniques in this lesson", the entry [[tech.compare-the-order-with-n-factorial]], nit. Its restatement of [[grp.actions.core-nontrivial-criterion]] left out that $H$ is proper; [[grp.actions.eg-bounds-and-hypotheses]] shows the hypothesis is needed ($G = H = C_5$). Fixed: the entry now begins "if $H$ is a proper subgroup of index $n$".

**Changed after round 2, and not re-examined.** The text of four units changed: [[grp.actions.small-primes-missing-from-h]] (the remark), [[grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points]] (the paragraphs "What each shows" and "Which generalises"), [[grp.actions.index-three.proof-transitive-subgroups-of-s3]] and [[grp.actions.core-nontrivial-criterion.proof-an-embedding-would-force-divisibility]]; so did the section "Techniques in this lesson" and the front matter. No attacker has read these changes. No concrete claim changed, so the script is unchanged. Every unit was examined by the first attacker and is marked `attacked`; the seven units in the scope of round 2 were examined a second time.

**Script.** `checks/n_factorial.py` builds every group it uses as a group of permutations and asserts the concrete claims of the units marked `script`:

- [[grp.actions.pair-twelve-elements-on-three-cosets]]: the three cosets of $V_4$ in $A_4$ and of $K$ in $D_6$, the permutation each element produces, the six-row table, the conjugates of $K$ and the two cores.
- [[grp.actions.eg-s4-on-cosets-of-d4]]: the eight elements of the copy of $D_4$, the conjugate that shows it is not normal, its core $V_4$ and the image of order $6$.
- [[grp.actions.eg-normal-by-core-arithmetic]]: the arithmetic for orders $140$ and $6$, and the subgroup of order $35$ of $D_{70}$, which is normal.
- [[grp.actions.eg-bounds-and-hypotheses]]: the cases $C_5$, $C_2$ and $S_3$; the family $S_n$ with the stabiliser of a point is asserted for $n = 3, 4, 5$ only.
- The seven false statements: each witness. For the infinite dihedral group the group law, the cosets of $H$, the conjugate $aba^{-1}$, the core and the image $S_3$ are asserted on the elements $x \mapsto \pm x + k$ with $-9 \le k \le 9$.
- [[x.grp.actions.n-factorial.13]], part (d): the sign of $\lambda_g$ for every element of $C_{12}$, $C_3 \rtimes C_4$, $C_2 \times C_6$, $D_6$ and $A_4$, the subgroups of index $2$ it gives, the rotations of $D_6$, and that $A_4$ has no subgroup of order $6$. Parts (a) to (c) are proofs; the script asserts them for six groups of order $2m$ with $m$ odd.
- Exercises 1, 3, 7, 8, 10, 14 and 16: every witness and every finite computation, and, for Exercise 1, every answer. The universal parts of the answers rest on the written proofs and not on the script: 3(a) and 3(c) (about every group of order $21$ and every infinite group), that $9$ and $27$ are the only values in Exercise 7, the list of possible values in 10(a), "what the correct steps prove" in Exercise 8, and the completeness of the lists in Exercise 14, of which the script checks the reduction to subgroups of $A_n$ and the subgroups found there. For Exercise 16 the group law (including associativity), the absence of elements of finite order up to the twelfth power, the cosets, the conjugate $f_{2,1}$, the core and the relation $w u w^{-1} = u^{-1}$ are asserted on the elements with $-4 \le k \le 4$ and $-3 \le m \le 3$.

It also asserts instances, which do not earn the mark `script`: the statements of [[grp.actions.n-factorial]] and [[grp.actions.smallest-prime-index]] (and the second proof of part 3) for every subgroup of twelve groups of order at most $120$; the order-lines proof of Exercise 9 for orders $6$, $10$ and $21$; Exercise 12 for $A_5$, $S_5$ and $n = 4$; Exercise 15 for $A_5$ and, in part (a), for the groups of the library; [[grp.actions.index-three]], [[grp.actions.power-lands-in-subgroup]] and [[grp.actions.small-primes-missing-from-h]] for every subgroup of the library; Exercise 17 for $n = 3, 4, 5$, and the count of $120$ for $n = 6$; Exercise 18 for small elementary abelian groups, $D_4$ and $S_3$.
