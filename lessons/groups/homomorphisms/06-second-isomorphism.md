---
id: lesson.grp.homs.second-isomorphism
title: "The second isomorphism theorem: the diamond"
cluster: grp.homs
state: draft
assumes:
  - id: grp.homs.first-isomorphism
    reason: "Proof A of the second isomorphism theorem applies the first isomorphism theorem to the restriction h -> hN of the projection G -> G/N to H; step (4) of the proof in Exercise 3 does the same, and the solution of Exercise 14 applies it to the shift map."
  - id: grp.homs.canonical-projection
    reason: "The projection pi: G -> G/N, a -> aN, is a surjective homomorphism with kernel N. The proposition on the image of a subgroup restricts it to H, the map from which Proof A starts, and its part 2 applies the image and preimage formulas to pi with kernel N."
  - id: grp.homs.image-preimage-formulas
    reason: "The proof that HN is the preimage of the image of H uses part 1 of the formulas: the preimage of f(X) is X ker f and also ker f X, which gives HN = NH."
  - id: grp.homs.kernel-image-subgroups
    reason: "In the proof of the proposition on the image of a subgroup (part 2), and in the solution of Exercise 12, the image of H under the projection is a subgroup of G/N because the image of a subgroup under a homomorphism is a subgroup."
  - id: grp.homs.injective-iff-trivial-kernel
    reason: "Both proofs of the corollary on complements conclude that a homomorphism is injective because its kernel is trivial."
  - id: grp.homs.preimage-of-subgroup
    reason: "HN is a subgroup because it is the preimage of a subgroup of G/N."
  - id: grp.homs.kernel-normal
    reason: "Proof A obtains that H cap N is normal in H because it is the kernel of a homomorphism defined on H."
  - id: grp.cosets.normal-subgroup
    reason: "Proof B and the direct proof on complements use hNh^{-1} = N for h in H to move an element of N past an element of H."
  - id: grp.cosets.quotient-group
    reason: "The quotients H/(H cap N) and HN/N, with the product (aN)(bN) = abN, are the groups the theorem compares."
  - id: grp.cosets.normality-is-relative
    reason: "N is normal in HN because it is normal in G and HN lies between N and G; this is what makes HN/N a group."
  - id: grp.cosets.normaliser
    reason: "Part 5 of the theorem, in which H only normalises N, is reduced to the normal case inside the normaliser of N."
  - id: grp.cosets.coset-equality
    reason: "The proof of the proposition on the image of a subgroup reads off its kernel from hN = N if and only if h lies in N; the well-definedness and injectivity checks of Proof B of the theorem and of Proof A of the index proposition, and the uniqueness step in Proof A of the corollary, rewrite hK = h'K as h^{-1}h' in K."
  - id: grp.cosets.lagrange
    reason: "Both proofs of the index proposition use |H|/|H cap K| = [H : H cap K]; the witness of the false statement that HN is always a subgroup uses that 4 does not divide 6; Exercises 7, 8, 9 and 13 use that the order of a subgroup of a finite group divides the order of the group; Exercises 12 and 14 use |H| = [H : H cap K] |H cap K| for a subgroup K."
  - id: grp.cosets.index-multiplicative
    reason: "Exercises 9 and 13 use that the index is multiplicative along a chain of subgroups."
  - id: grp.cosets.coset
    reason: "Proof A of the index proposition, and Proof B of the corollary for part 1, use that two left cosets of a subgroup are equal or disjoint."
  - id: grp.cosets.cosets-same-size
    reason: "Proof A of the index proposition counts HK as a union of cosets of K, each with |K| elements."
  - id: grp.cosets.product-fibres
    reason: "Proof B of the index proposition uses that each element of HK is the product of exactly |H cap K| pairs (h, k)."
  - id: grp.cosets.index-two-normal
    reason: "The dihedral example uses that the rotations, of index 2 in D_n, form a normal subgroup."
  - id: grp.cosets.dedekind-law
    reason: "The solution of Exercise 10 restates its argument as one application of Dedekind's modular law, and Exercise 16(d) contrasts that law with the distributive law."
  - id: grp.cosets.prime-order-cyclic
    reason: "Exercise 12 uses that a group of prime order has no subgroups other than the trivial one and itself."
  - id: grp.foundations.subgroups-of-cyclic
    reason: "The gcd and lcm example, and Exercise 16 through it, use that every subgroup of Z is cZ for a unique c >= 0."
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: "The opening pair shows V_4 normal in S_4 because conjugation preserves cycle type; Exercise 4 conjugates a transposition, and Exercise 7 conjugates r = (1 3 2 4) by s = (1 2), by relabelling entries."
  - id: grp.permutations.alternating-group
    reason: "The deductions in Exercises 8 and 12 use that A_n is normal of index 2 in S_n for n >= 2, being the kernel of the sign; the A_4 row of the S_4 table and Exercise 7 use that A_4, the even permutations of S_4, has order 12."
  - id: grp.homs.d3-is-s3
    reason: "Exercise 11 identifies the dihedral subgroup <r^2, s> of order 6 of D_6 with S_3."
  - id: grp.zoo.s4
    reason: "The opening pair, the main example and Exercises 4, 5 and 7 take place in S_4, with V_4 as the normal subgroup; the deduction in Exercise 9 concerns the subgroups of order 8 of S_4."
  - id: grp.zoo.v4
    reason: "V_4 is the normal subgroup in the S_4 examples, and its own three subgroups of order 2 are the witnesses in Exercises 10, 15 and 16."
  - id: grp.zoo.d4
    reason: "Exercise 2 works in D_4 with r = (1 2 3 4) and s = (2 4)."
  - id: grp.zoo.dn
    reason: "The dihedral example and Exercise 11 work in D_n and D_6, with s r s^{-1} = r^{-1}."
techniques: [tech.slide-across-the-diamond, tech.identify-a-quotient-by-a-surjection, tech.check-well-definedness, tech.multiply-by-a-normal-subgroup, tech.turn-coset-equality-into-membership, tech.count-two-ways, tech.squeeze-by-coprime-divisibility, tech.follow-a-sylow-into-subgroup-or-quotient, tech.apply-dedekind-modular-law, tech.lift-from-a-quotient, tech.test-against-infinite-groups, tech.tabulate-and-guess, tech.drop-a-hypothesis]
connections:
  - from: grp.homs.second-isomorphism
    rel: uses
    to: grp.homs.first-isomorphism
    reason: "Proof A applies the first isomorphism theorem to h -> hN on H, whose kernel is H cap N and whose image is HN/N."
  - from: grp.homs.complement-copies-quotient
    rel: specialises
    to: grp.homs.second-isomorphism
    reason: "It is the case H cap N = {e} of part 4, where H/(H cap N) is H itself."
  - from: grp.homs.diamond-indices
    rel: generalises
    to: grp.cosets.product-formula
    reason: "Part 2 of diamond-indices, for finite H and K, is the product formula |HK| = |H||K| / |H cap K|; part 1 holds for any two subgroups, finite or not."
  - from: grp.homs.diamond-indices
    rel: contrasts-with
    to: grp.homs.second-isomorphism
    reason: "The indices match on both pairs of opposite sides of the diamond, but a quotient group exists, and an isomorphism, on one pair only; the witness is H = <(1 2)> and N = A_3 in S_3."
  - from: grp.homs.butterfly
    rel: uses
    to: grp.homs.second-isomorphism
    reason: "The butterfly lemma is the second isomorphism theorem applied inside A*(A cap B), in the form of part 5 in which the subgroup only normalises the other."
  - from: grp.homs.complement-copies-quotient
    rel: illuminates
    to: grp.products.internal-semidirect-product
    reason: "When N is normal, H cap N = {e} and HN = G, the group G is the internal semidirect product of N by H, and the statement identifies the quotient G/N with the complement H."
checks:
  scripts: [checks/second_isomorphism.py]
  attack: {date: 2026-12-05, objections: 23, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 10 units changed in round 1, the units with a gap, Exercise 3 and the front matter"}
---

# The second isomorphism theorem: the diamond

Throughout, $G$ is a group with identity $e$. For subsets $X, Y$ of $G$ write $XY = \lbrace xy : x \in X,\ y \in Y \rbrace$. A subgroup $N$ is normal, written $N \trianglelefteq G$, when $gNg^{-1} = N$ for every $g \in G$ ([[grp.cosets.normal-subgroup]]); then the cosets of $N$ form the quotient group $G/N$ with product $(aN)(bN) = abN$ ([[grp.cosets.quotient-group]]), and $\pi : G \to G/N$, $\pi(a) = aN$, is a surjective homomorphism with kernel $N$ ([[grp.homs.canonical-projection]]). Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$.

The lesson takes a subgroup $H$ and a normal subgroup $N$ and asks what happens to $H$ when $G$ is divided by $N$. The answer is a picture with four corners, the diamond, and one isomorphism between two of its opposite sides.

## Two cases first

<!-- unit: kind=pair id=grp.homs.pair-s4-and-integers check=attacked,script -->
**Dividing by a normal subgroup, seen from a subgroup.**

*Case 1: $S_3$ inside $S_4$, modulo $V_4$.* In $S_4$ let $N = V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, which is normal because conjugation preserves cycle type ([[grp.permutations.conjugacy-is-cycle-type]]) and $V_4$ consists of the identity and all three permutations of type $2+2$. Let $H$ be the six permutations that fix the point $4$, a copy of $S_3$. The only element of $V_4$ that fixes $4$ is $e$, so $H \cap N = \lbrace e \rbrace$. The products $hn$ with $h \in H$ and $n \in N$ are all different: $hn = h'n'$ gives $h'^{-1}h = n'n^{-1} \in H \cap N$, so $h = h'$ and $n = n'$. There are $6 \cdot 4 = 24$ of them, so $HN = S_4$. Each of the six cosets of $V_4$ therefore contains exactly one element of $H$. For instance

$$(1\,2\,3\,4)\,V_4 = \lbrace (1\,2\,3\,4),\ (1\,3),\ (2\,4),\ (1\,4\,3\,2) \rbrace ,$$

and its one element fixing $4$ is $(1\,3)$. Sending each coset to its element of $H$ is a bijection $S_4/V_4 \to H$, and it respects products: the six cosets multiply exactly as the six permutations of $\lbrace 1, 2, 3 \rbrace$ do. So $S_4/V_4$ is a copy of $S_3$.

*Case 2: $4\mathbb{Z}$ in $\mathbb{Z}$, modulo $6\mathbb{Z}$.* Write $\mathbb{Z}$ additively, so that the product $HN$ is the sum $H + N$. Take $H = 4\mathbb{Z}$ and $N = 6\mathbb{Z}$. Then $4\mathbb{Z} + 6\mathbb{Z} = 2\mathbb{Z}$: every $4x + 6y$ is even, and $2 = 4 \cdot 2 + 6 \cdot (-1)$. And $4\mathbb{Z} \cap 6\mathbb{Z} = 12\mathbb{Z}$, the common multiples of $4$ and $6$. Now look at the two quotients

$$2\mathbb{Z}/6\mathbb{Z} = \lbrace 6\mathbb{Z},\ 2 + 6\mathbb{Z},\ 4 + 6\mathbb{Z} \rbrace, \qquad 4\mathbb{Z}/12\mathbb{Z} = \lbrace 12\mathbb{Z},\ 4 + 12\mathbb{Z},\ 8 + 12\mathbb{Z} \rbrace .$$

Both are cyclic of order $3$. Send $4k + 12\mathbb{Z}$ to $4k + 6\mathbb{Z}$: this gives $0 \mapsto 0$, $4 \mapsto 4$, $8 \mapsto 2$ (modulo $6$), a bijection that respects addition.

**Prompt.** In each case there is a subgroup $H$, a normal subgroup $N$, the subgroups $HN$ and $H \cap N$, and two quotient groups that turn out to be isomorphic. Which two quotients? What does the isomorphism do to an element $h$ of $H$, and why can it not tell apart two elements of $H$ that differ by an element of $H \cap N$?

<details>
<summary>What the two cases share</summary>

In both cases $HN/N$ is isomorphic to $H/(H \cap N)$, by the rule $h(H \cap N) \mapsto hN$. In Case 1, $HN = S_4$ and $H \cap N = \lbrace e \rbrace$, so the statement reads $S_4/V_4 \cong S_3$. In Case 2, it reads $2\mathbb{Z}/6\mathbb{Z} \cong 4\mathbb{Z}/12\mathbb{Z}$. The rule sends $h$ to the coset of $N$ that contains it. Two elements $h, h'$ of $H$ go to the same coset exactly when $h^{-1}h' \in N$, and since $h^{-1}h'$ already lies in $H$, that means $h^{-1}h' \in H \cap N$. So dividing $G$ by $N$ collapses inside $H$ exactly the part $H \cap N$ that $H$ shares with $N$, and the image of $H$ in $G/N$ is a copy of $H/(H \cap N)$. In Case 1 nothing is collapsed, because $H$ and $N$ meet only in $e$.

</details>

## Statements

The four subgroups in play form a diamond: $HN$ at the top, $H$ and $N$ on the two sides, $H \cap N$ at the bottom, each joined to the ones it contains.

```
              HN
            /    \
           H      N
            \    /
            H ∩ N
```

The theorem compares two **opposite** sides of the diamond: the side from $N$ up to $HN$ and the side from $H \cap N$ up to $H$. The other two sides, from $H$ up to $HN$ and from $H \cap N$ up to $N$, have the same index (when it is finite) but in general no quotient group at all: see [[grp.homs.false-diamond-other-side]].

<!-- unit: kind=theorem id=grp.homs.restriction-of-projection check=attacked -->
**Proposition (the image of a subgroup in a quotient).** Let $N \trianglelefteq G$, let $\pi : G \to G/N$ be the projection, and let $H \le G$. Let $\rho : H \to G/N$ be the restriction of $\pi$ to $H$, so $\rho(h) = hN$. Then:

1. $\rho$ is a homomorphism, and $\ker \rho = H \cap N$.
2. The preimage under $\pi$ of the image $\rho(H) = \lbrace hN : h \in H \rbrace$ is $HN$. So $HN$ is a subgroup of $G$ that contains $N$, and $HN = NH$.
3. $N \trianglelefteq HN$, and $\rho(H)$ is the whole of $HN/N$: every coset of $N$ contained in $HN$ is $hN$ for some $h \in H$.

<!-- unit: kind=theorem id=grp.homs.second-isomorphism check=attacked -->
**Theorem (the second isomorphism theorem).** Let $H \le G$ and $N \trianglelefteq G$. Then:

1. $HN = NH$, and it is a subgroup of $G$; it is the smallest subgroup of $G$ containing both $H$ and $N$.
2. $N \trianglelefteq HN$.
3. $H \cap N \trianglelefteq H$.
4. The rule $\varphi\big(h(H \cap N)\big) = hN$ defines a map $\varphi : H/(H \cap N) \to HN/N$, and $\varphi$ is an isomorphism:

$$\frac{HN}{N} \cong \frac{H}{H \cap N} .$$

5. Parts 1 to 4 remain true when $N$ is only assumed to be a subgroup of $G$ normalised by $H$, that is $hNh^{-1} = N$ for every $h \in H$ (equivalently, $H \le N_G(N)$).

Part 2 is what makes $HN/N$ a group, and part 3 what makes $H/(H \cap N)$ a group. Of the normality of $N$ in $G$, Proof B below uses only that conjugation by each element of $H$ maps $N$ onto itself, which is why part 5 holds. Proof A forms $G/N$, so it needs $N \trianglelefteq G$; it reaches part 5 by working inside the normaliser $N_G(N)$, in which $N$ is normal. Without the hypothesis that $H$ normalises $N$, the set $HN$ need not be a subgroup ([[grp.homs.false-product-of-subgroups-is-subgroup]]).

<!-- unit: kind=theorem id=grp.homs.complement-copies-quotient check=attacked -->
**Corollary (a subgroup that meets $K$ only in $e$ is a copy of its image).** Let $H \le G$ and $K \trianglelefteq G$ with $H \cap K = \lbrace e \rbrace$.

1. Every element of $HK$ can be written as $hk$ with $h \in H$ and $k \in K$ in exactly one way.
2. Each coset of $K$ contained in $HK$ contains exactly one element of $H$, and the map $\psi : HK/K \to H$ sending each such coset to its element of $H$ (on representatives, $\psi(hkK) = h$) is an isomorphism. So $HK/K \cong H$.
3. If moreover $HK = G$, then $G/K \cong H$.

The hypothesis $H \cap K = \lbrace e \rbrace$ cannot be dropped: [[grp.homs.false-hn-over-n-is-h]].

<!-- unit: kind=theorem id=grp.homs.diamond-indices check=attacked -->
**Proposition (matching cosets across the diamond).** Let $H$ and $K$ be any two subgroups of $G$; neither need be normal.

1. The rule $h(H \cap K) \mapsto hK$ is a well-defined bijection from the set of left cosets of $H \cap K$ in $H$ to the set of left cosets of $K$ that meet $H$. The set $HK$ is the union of these cosets of $K$.
2. So $HK$ is the union of $[H : H \cap K]$ distinct left cosets of $K$. If $H$ and $K$ are finite,

$$|HK| = \frac{|H|\,|K|}{|H \cap K|} .$$

3. If $HK$ is a subgroup (for instance when $K \trianglelefteq G$), then $[HK : K] = [H : H \cap K]$: the cosets of $K$ in $HK$ are in bijection with the cosets of $H \cap K$ in $H$.

Part 2 for finite subgroups is the product formula [[grp.cosets.product-formula]]. Part 3 is the shadow of the second isomorphism theorem that survives without normality: the two indices agree even when there is no quotient group to compare.

## Proofs

<!-- unit: kind=proof id=grp.homs.restriction-of-projection.proof-kernel-and-preimage of=grp.homs.restriction-of-projection check=attacked -->
**Proof of the proposition on the image of a subgroup: read off the kernel, then pull the image back.**

*Idea.* The map $h \mapsto hN$ is the projection with its domain cut down to $H$, so its kernel is the part of $N$ inside $H$. Pulling its image back to $G$ adds the whole kernel $N$ of the projection, which turns $H$ into $HN$.

1. For $h, h' \in H$, $\rho(hh') = hh'N = (hN)(h'N) = \rho(h)\rho(h')$ by the definition of the product in $G/N$, so $\rho$ is a homomorphism. Next, $\rho(h)$ is the identity $N$ of $G/N$ exactly when $hN = N$, that is when $h \in N$ ([[grp.cosets.coset-equality]]). Since $h$ ranges over $H$, $\ker \rho = H \cap N$.
2. The image $\rho(H)$ is the set $\pi(H)$. By part 1 of [[grp.homs.image-preimage-formulas]], applied to $\pi$, whose kernel is $N$ ([[grp.homs.canonical-projection]]), the preimage $\pi^{-1}(\pi(H))$ is $HN$, and also $NH$; so $HN = NH$. The set $\pi(H)$ is a subgroup of $G/N$, being the image of a subgroup under a homomorphism ([[grp.homs.kernel-image-subgroups]]). Its preimage is therefore a subgroup of $G$ that contains $\ker \pi = N$ ([[grp.homs.preimage-of-subgroup]]).
3. $N$ is normal in $G$ and $N \le HN \le G$, so $N \trianglelefteq HN$ ([[grp.cosets.normality-is-relative]]). The group $HN/N$ consists of the cosets $xN$ with $x \in HN$. Write $x = hn$ with $h \in H$ and $n \in N$; then $xN = h(nN) = hN = \rho(h)$. Conversely each $\rho(h) = hN$ is the coset of the element $h = he$ of $HN$. So $\rho(H)$ and $HN/N$ are the same set of cosets, multiplied by the same rule. $\blacksquare$

*Uses.* [[grp.cosets.coset-equality]], [[grp.homs.canonical-projection]], [[grp.homs.image-preimage-formulas]], [[grp.homs.kernel-image-subgroups]], [[grp.homs.preimage-of-subgroup]], [[grp.cosets.normality-is-relative]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.homs.second-isomorphism.proof-restrict-the-projection of=grp.homs.second-isomorphism check=attacked -->
**Proof A of the second isomorphism theorem: restrict the projection and apply the first isomorphism theorem.**

*Idea.* Do not define a map on the quotient $H/(H \cap N)$ at all. Define one on $H$, namely $h \mapsto hN$, which is a homomorphism because it is a restriction of the projection. Its kernel is $H \cap N$ and its image is $HN/N$; the first isomorphism theorem turns those two facts into the isomorphism.

Let $\rho : H \to G/N$, $\rho(h) = hN$.

*Part 1.* By part 2 of [[grp.homs.restriction-of-projection]], $HN = NH$ and it is a subgroup of $G$. It contains $H$ (take $n = e$) and $N$ (take $h = e$). Any subgroup that contains $H$ and $N$ contains every product $hn$, so it contains $HN$.

*Part 2.* This is part 3 of [[grp.homs.restriction-of-projection]].

*Part 3.* By part 1 of [[grp.homs.restriction-of-projection]], $H \cap N = \ker \rho$, and the kernel of a homomorphism is normal in its domain ([[grp.homs.kernel-normal]]).

*Part 4.* By [[grp.homs.first-isomorphism]] applied to $\rho$, the rule $h \ker\rho \mapsto \rho(h)$ is a well-defined isomorphism from $H/\ker\rho$ onto $\operatorname{im}\rho$. Here $\ker \rho = H \cap N$ (part 1 of [[grp.homs.restriction-of-projection]]), $\rho(h) = hN$, and $\operatorname{im}\rho = HN/N$ (part 3 of the same). So the rule is $h(H \cap N) \mapsto hN$, which is $\varphi$, and $\varphi$ is an isomorphism onto $HN/N$.

*Part 5.* Suppose only that $N \le G$ and $hNh^{-1} = N$ for every $h \in H$. Let $L = N_G(N) = \lbrace g \in G : gNg^{-1} = N \rbrace$, the normaliser of $N$. It is a subgroup of $G$ that contains $N$, and $N \trianglelefteq L$ ([[grp.cosets.normaliser]]). The hypothesis says exactly that $H \le L$. So parts 1 to 4 apply with $L$ in place of $G$. Their conclusions concern only the sets $HN$, $H \cap N$, their cosets and their products, which are the same sets whether they are formed in $L$ or in $G$; and a subgroup of $L$ is a subgroup of $G$. The one clause that mentions the ambient group, that $HN$ is the smallest subgroup containing $H$ and $N$, holds in $G$ by the argument of part 1. $\blacksquare$

*Uses.* [[grp.homs.restriction-of-projection]], [[grp.homs.kernel-normal]], [[grp.homs.first-isomorphism]], [[grp.cosets.normaliser]].
*Packaging.* Direct; part 5 by reduction to the normal case inside a smaller group.

<!-- unit: kind=proof id=grp.homs.second-isomorphism.proof-check-by-hand of=grp.homs.second-isomorphism check=attacked -->
**Proof B of the second isomorphism theorem: compute with products, and check the map on cosets by hand.**

*Idea.* Every argument moves an element of $N$ past an element of $H$, writing $nh = h(h^{-1}nh)$ with $h^{-1}nh \in N$. Then the map is defined on the cosets of $H \cap N$ and checked directly: well defined, a homomorphism, injective, onto. Only $hNh^{-1} = N$ for $h \in H$ is used, so the proof gives part 5 at the same time as parts 1 to 4.

Assume only that $N \le G$ and $hNh^{-1} = N$ for every $h \in H$; then also $h^{-1}Nh = N$, applying the hypothesis to $h^{-1} \in H$.

*Part 1.* First, $e = ee \in HN$. Let $h, h' \in H$ and $n, n' \in N$. Then

$$(hn)(h'n') = (hh')\,(h'^{-1} n h')\, n' ,$$

and $h'^{-1} n h' \in N$ by the hypothesis, so the product lies in $HN$. Also $(hn)^{-1} = n^{-1}h^{-1} = h^{-1}(h n^{-1} h^{-1})$, and $h n^{-1} h^{-1} \in N$, so the inverse lies in $HN$. Hence $HN$ is a subgroup. It equals $NH$, because $hn = (hnh^{-1})h \in NH$ and $nh = h(h^{-1}nh) \in HN$. A subgroup containing $H$ and $N$ contains every $hn$, so $HN$ is the smallest such subgroup.

*Part 2.* Let $x = hn \in HN$. Then $xNx^{-1} = h(nNn^{-1})h^{-1} = hNh^{-1} = N$, using $nNn^{-1} = N$ (as $n \in N$) and the hypothesis.

*Part 3.* $H \cap N$ is a subgroup, being an intersection of subgroups. For $h \in H$ and $x \in H \cap N$, the element $hxh^{-1}$ lies in $H$ because $H$ is closed under products and inverses, and lies in $N$ by the hypothesis. So $h(H \cap N)h^{-1} \subseteq H \cap N$ for every $h \in H$, which is normality in $H$.

*Part 4.* By parts 2 and 3 both quotients are groups. For $h, h' \in H$,

$$h(H \cap N) = h'(H \cap N) \iff h^{-1}h' \in H \cap N \iff h^{-1}h' \in N \iff hN = h'N .$$

The first and last steps are [[grp.cosets.coset-equality]]. The middle step holds because $h^{-1}h'$ lies in $H$ in any case. Reading the equivalence from left to right shows that $\varphi$ is well defined: equal cosets of $H \cap N$ give equal values. Reading it from right to left shows that $\varphi$ is injective. It is a homomorphism: $\varphi\big(h(H \cap N)\cdot h'(H \cap N)\big) = \varphi\big(hh'(H \cap N)\big) = hh'N = (hN)(h'N)$. It is onto: an element of $HN/N$ is $xN$ with $x = hn$, and $xN = hN = \varphi\big(h(H \cap N)\big)$. $\blacksquare$

*Uses.* [[grp.cosets.normal-subgroup]], [[grp.cosets.coset-equality]], [[grp.cosets.quotient-group]].
*Packaging.* Direct. Well-definedness and injectivity are the two directions of one chain of equivalences.

**Comparing the two proofs.** For parts 1 to 3 the ideas differ. Proof A gets each fact from a general statement about homomorphisms: $HN$ is a subgroup because it is a preimage, and $H \cap N$ is normal in $H$ because it is a kernel. Proof B computes with products, moving elements of $N$ past elements of $H$. For part 4 the two proofs share one idea. Proof B is Proof A with the proof of the first isomorphism theorem written out for this one map. The checks it makes by hand (well defined, injective) are the two directions of the equivalence $h(H \cap N) = h'(H \cap N) \iff hN = h'N$, and the first isomorphism theorem makes the same two checks once, for every homomorphism. What Proof A gains by defining its map on $H$ rather than on $H/(H \cap N)$ is that there is nothing to check for well-definedness: a map defined on elements needs no choice of representative. This is the habit of [[tech.identify-a-quotient-by-a-surjection]]. Proof B has two advantages. It shows exactly which hypothesis each step uses, and it proves part 5 directly, without passing to the normaliser. Proof A generalises unchanged to every setting with a first isomorphism theorem: for subspaces $U, W$ of a vector space it gives $(U + W)/W \cong U/(U \cap W)$, hence $\dim(U + W) + \dim(U \cap W) = \dim U + \dim W$, and for a subring and an ideal it gives the corresponding statement for rings. A third approach, counting, shows only that the two quotients have the same order when $H$ is finite ([[grp.homs.diamond-indices]]). Equal orders do not give an isomorphism, so counting proves the index statement and not the theorem.

<!-- unit: kind=proof id=grp.homs.complement-copies-quotient.proof-move-past-the-normal-factor of=grp.homs.complement-copies-quotient check=attacked -->
**Proof A of the corollary: define the map on the quotient and check it.**

*Idea.* A coset $hkK$ forgets $k$ and remembers $h$, and it remembers $h$ exactly because $H$ and $K$ share only $e$. To multiply two cosets, push the middle factor $k_0$ past $h_1$ using the normality of $K$.

*Part 1.* If $hk = h'k'$ with $h, h' \in H$ and $k, k' \in K$, then $h'^{-1}h = k'k^{-1}$. The left side lies in $H$ and the right side in $K$, so both equal $e$, since $H \cap K = \lbrace e \rbrace$. Hence $h = h'$ and $k = k'$.

*Part 2.* $HK$ is a subgroup and $K \trianglelefteq HK$ (parts 1 and 2 of [[grp.homs.second-isomorphism]]). A coset of $K$ in $HK$ is $xK$ with $x = hk$, and $xK = h(kK) = hK$, so it contains the element $h$ of $H$. If it contains $h, h' \in H$, then $hK = h'K$, so $h^{-1}h' \in H \cap K = \lbrace e \rbrace$ ([[grp.cosets.coset-equality]]) and $h = h'$. So each coset contains exactly one element of $H$; this makes $\psi$ a well-defined map, and $\psi(hkK) = h$.

$\psi$ is a homomorphism. Take two cosets $h_0k_0K$ and $h_1k_1K$. Their product is $h_0k_0h_1k_1K$. Since $K \trianglelefteq G$, the element $k_0' = h_1^{-1}k_0h_1$ lies in $K$, and $k_0h_1 = h_1k_0'$. So

$$h_0k_0h_1k_1 = (h_0h_1)(k_0'k_1), \qquad h_0h_1 \in H,\ \ k_0'k_1 \in K ,$$

and therefore $\psi(h_0k_0h_1k_1K) = h_0h_1 = \psi(h_0k_0K)\,\psi(h_1k_1K)$.

$\psi$ has trivial kernel: if $\psi(hkK) = e$ then $h = e$ and the coset is $kK = K$, the identity of $HK/K$. So $\psi$ is injective ([[grp.homs.injective-iff-trivial-kernel]]). It is onto, since $h = \psi(hK)$ for each $h \in H$.

*Part 3.* If $HK = G$ then $HK/K$ is $G/K$. $\blacksquare$

*Uses.* [[grp.homs.second-isomorphism]] (parts 1 and 2 only), [[grp.cosets.coset-equality]], [[grp.cosets.normal-subgroup]], [[grp.homs.injective-iff-trivial-kernel]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.homs.complement-copies-quotient.proof-from-the-diamond of=grp.homs.complement-copies-quotient check=attacked -->
**Proof B of the corollary: map $H$ into the quotient instead.**

*Idea.* The map $h \mapsto hK$ on $H$ needs no checking to be a homomorphism. Its kernel is $H \cap K = \lbrace e \rbrace$ and its image is $HK/K$. An injective homomorphism onto $HK/K$ is an isomorphism, and its inverse is $\psi$.

Let $\rho : H \to G/K$, $\rho(h) = hK$. By [[grp.homs.restriction-of-projection]], $\rho$ is a homomorphism with kernel $H \cap K = \lbrace e \rbrace$ and image $HK/K$. So $\rho$ is injective ([[grp.homs.injective-iff-trivial-kernel]]) and maps $H$ onto $HK/K$: it is an isomorphism $H \to HK/K$. Its inverse sends a coset $C$ of $K$ in $HK$ to the unique $h \in H$ with $hK = C$. An element $h'$ of $H$ lies in $C$ exactly when $h'K = C$: if $h' \in C$, then $h'K$ and $C$ are left cosets of $K$ that meet at $h'$, so they are equal ([[grp.cosets.coset]]), and if $h'K = C$ then $h' = h'e \in C$. Since $\rho$ is a bijection onto $HK/K$, $C$ therefore contains exactly one element of $H$, which is the first clause of part 2, and the inverse of $\rho$ sends $C$ to that element; that is $\psi$. The inverse of an isomorphism is an isomorphism, so $\psi$ is one. Part 1 is the case $H \cap K = \lbrace e \rbrace$ of part 1 of [[grp.homs.diamond-indices]]: there the rule $h\lbrace e \rbrace \mapsto hK$ is injective, so each coset $hK$ comes from a single coset $h\lbrace e \rbrace = \lbrace h \rbrace$. If $x = hk = h'k'$ with $h, h' \in H$ and $k, k' \in K$, then $x$ lies in both $hK$ and $h'K$, so these cosets are equal, being two left cosets of $K$ that meet ([[grp.cosets.coset]]); injectivity then gives $h = h'$, and $k = h^{-1}x = k'$. Part 3 follows as before. Equivalently, part 4 of [[grp.homs.second-isomorphism]] with $H \cap K = \lbrace e \rbrace$ gives $H/\lbrace e \rbrace \cong HK/K$, and $H/\lbrace e \rbrace$ is a copy of $H$ by $\lbrace h \rbrace \mapsto h$. $\blacksquare$

*Uses.* [[grp.homs.restriction-of-projection]], [[grp.homs.injective-iff-trivial-kernel]], [[grp.homs.diamond-indices]], [[grp.cosets.coset]]; for the closing remark, part 4 of [[grp.homs.second-isomorphism]].
*Packaging.* Direct.

**Comparing the two proofs.** The two proofs build mutually inverse maps, $\psi : HK/K \to H$ and $\rho : H \to HK/K$, and they use the hypotheses at different steps. In Proof A the map leaves a quotient. So it must be shown to be well defined, and that is where $H \cap K = \lbrace e \rbrace$ is used. The homomorphism property needs the normality of $K$, to move $k_0$ past $h_1$. In Proof B the map is defined on elements, so it is well defined with nothing to check, and it is a homomorphism because the projection is. The normality of $K$ was used once, to make $G/K$ a group, and $H \cap K = \lbrace e \rbrace$ is used to show injectivity. A map out of a quotient must be checked for well-definedness, while a map into a quotient that is onto and has the right kernel identifies the quotient without that check. This is the lesson of [[grp.homs.first-isomorphism]] in miniature. The ideas are the same as in the comparison above; Proof A is the hand-checked route and Proof B the route through a surjection.

<!-- unit: kind=proof id=grp.homs.diamond-indices.proof-match-cosets of=grp.homs.diamond-indices check=attacked -->
**Proof A of the index proposition: match the cosets.**

*Idea.* For two elements of $H$, lying in the same coset of $H \cap K$ is the same as lying in the same coset of $K$, because their quotient $h^{-1}h'$ is in $H$ already.

*Part 1.* For $h, h' \in H$,

$$h(H \cap K) = h'(H \cap K) \iff h^{-1}h' \in H \cap K \iff h^{-1}h' \in K \iff hK = h'K ,$$

by [[grp.cosets.coset-equality]] at both ends and because $h^{-1}h' \in H$ in the middle. From left to right this says that the rule $h(H \cap K) \mapsto hK$ is well defined. From right to left it says that the rule is injective. Every $hK$ meets $H$, at $h$. Conversely, if a coset $xK$ meets $H$, say at $h$, then $h \in xK$ gives $xK = hK$. So the rule is a bijection onto the cosets of $K$ that meet $H$. Finally $HK = \bigcup_{h \in H} hK$, the union of exactly these cosets.

*Part 2.* Distinct left cosets of $K$ are disjoint ([[grp.cosets.coset]]), and by part 1 there are $[H : H \cap K]$ of them in $HK$. When $K$ is finite each has $|K|$ elements ([[grp.cosets.cosets-same-size]]). So $|HK| = [H : H \cap K]\,|K| = |H|\,|K| / |H \cap K|$ when $H$ and $K$ are finite, using $[H : H \cap K] = |H| / |H \cap K|$ ([[grp.cosets.lagrange]]).

*Part 3.* If $HK$ is a subgroup, its left cosets of $K$ are the $xK$ with $x \in HK$. Each meets $H$: write $x = hk$, so that $xK = hK \ni h$. And every coset that meets $H$ lies in $HK$. So the cosets of $K$ in $HK$ are exactly the cosets of part 1, and $[HK : K] = [H : H \cap K]$. $\blacksquare$

*Uses.* [[grp.cosets.coset-equality]], [[grp.cosets.coset]], [[grp.cosets.cosets-same-size]], [[grp.cosets.lagrange]].
*Packaging.* Direct. The proof does not use the product formula, and its part 2 is a proof of it.

<!-- unit: kind=proof id=grp.homs.diamond-indices.proof-count-pairs of=grp.homs.diamond-indices check=attacked -->
**Proof B of parts 2 and 3, for finite subgroups: count the pairs.**

*Idea.* Multiplication sends the $|H|\,|K|$ pairs $(h, k)$ onto $HK$, and every element of $HK$ is hit by the same number of pairs, namely $|H \cap K|$.

Let $H$ and $K$ be finite. Consider the map $\mu : H \times K \to HK$, $\mu(h, k) = hk$; it is onto by the definition of $HK$. Fix $x = h_0k_0 \in HK$. For $y \in H \cap K$ the pair $(h_0y,\ y^{-1}k_0)$ lies in $H \times K$ and has product $h_0yy^{-1}k_0 = x$; distinct $y$ give distinct first entries $h_0y$. Conversely, if $hk = x = h_0k_0$, put $y = h_0^{-1}h$. Then $y \in H$, and $y = k_0k^{-1} \in K$, so $y \in H \cap K$, with $h = h_0y$ and $k = y^{-1}k_0$. So the pairs with product $x$ are exactly the $|H \cap K|$ pairs $(h_0y, y^{-1}k_0)$ ([[grp.cosets.product-fibres]]). Counting the pairs of $H \times K$ once directly and once by their products gives $|H|\,|K| = |HK|\,|H \cap K|$, which is part 2. If $HK$ is a subgroup, then $[HK : K] = |HK| / |K| = |H| / |H \cap K| = [H : H \cap K]$ by Lagrange's theorem ([[grp.cosets.lagrange]]), which is part 3. $\blacksquare$

*Uses.* [[grp.cosets.product-fibres]], [[grp.cosets.lagrange]].
*Packaging.* Direct; a double count.

**Comparing the two proofs.** These are different ideas. Proof A matches cosets one for one, so it works for infinite groups and gives an explicit bijection: the map that, when $K$ is normal, is the isomorphism of the second isomorphism theorem. Proof B counts the fibres of multiplication $H \times K \to HK$ and gives only sizes, so it needs $H$ and $K$ finite and says nothing about which coset corresponds to which. Proof B's count is the one to remember when $HK$ is not a subgroup and only its size matters; Proof A's bijection is the one that becomes a group isomorphism when $K$ is normal.

## Examples and false neighbours

<!-- unit: kind=example id=grp.homs.eg-s4-modulo-v4 check=attacked,script -->
**Example (several subgroups of $S_4$ seen modulo $V_4$).** Keep $N = V_4 \trianglelefteq S_4$ as in the opening pair, and let $H$ vary. The theorem predicts $|HV_4/V_4| = |H| / |H \cap V_4|$, and the table confirms it.

| $H$ | $\lvert H \rvert$ | $H \cap V_4$ | $HV_4$ | $HV_4/V_4$ |
|---|---|---|---|---|
| copy of $S_3$ fixing $4$ | $6$ | $\lbrace e \rbrace$ | $S_4$ | order $6$, a copy of $S_3$ |
| $\langle (1\,2\,3\,4) \rangle$ | $4$ | $\lbrace e, (1\,3)(2\,4) \rbrace$ | $D = \langle (1\,2\,3\,4), (1\,3) \rangle$, order $8$ | order $2$ |
| $A_4$ | $12$ | $V_4$ | $A_4$ | order $3$, cyclic |
| $D$ | $8$ | $V_4$ | $D$ | order $2$ |

Three points stand out. First, $H = \langle (1\,2\,3\,4) \rangle$ is cyclic of order $4$, and its image in $S_4/V_4$ has order only $2$, because its square $(1\,3)(2\,4)$ is collapsed. Second, when $H$ contains $V_4$ the theorem says only that $H/V_4 \cong H/V_4$. It is the third isomorphism theorem ([[grp.homs.third-isomorphism]]) that describes such subgroups inside $S_4/V_4$. Third, the first row and the trivial intersection of $\langle (1\,2) \rangle$ with $V_4$ show the two hypotheses of part 3 of [[grp.homs.complement-copies-quotient]] at work. Both $S_3$ and $\langle (1\,2) \rangle$ meet $V_4$ only in $e$, so each is isomorphic to its image. Only $S_3$ satisfies $HV_4 = S_4$, and only $S_3$ is a copy of the whole quotient $S_4/V_4$, which has order $6$, while $\langle (1\,2) \rangle$ has order $2$.

<!-- unit: kind=example id=grp.homs.eg-dihedral-quotients check=attacked,script -->
**Example (quotients of dihedral groups read off from a subgroup).** In $D_n$, of order $2n$, let $r$ be a rotation of order $n$ and $s$ a reflection, so that $srs^{-1} = r^{-1}$ and $D_n = \lbrace r^k, sr^k : 0 \le k < n \rbrace$ ([[grp.zoo.dn]]).

- The rotations $R = \langle r \rangle$ form a subgroup of index $2$, hence a normal one ([[grp.cosets.index-two-normal]]). The subgroup $\langle s \rangle = \lbrace e, s \rbrace$ meets $R$ only in $e$, and $\langle s \rangle R$ has $2 \cdot n = 2n$ elements, so it is $D_n$. By [[grp.homs.complement-copies-quotient]], $D_n/R \cong \langle s \rangle$, cyclic of order $2$.
- In $D_6$ (order $12$), let $N = \langle r^2 \rangle = \lbrace e, r^2, r^4 \rbrace$. It is normal, because conjugation by $s$ sends $r^2$ to $r^{-2} = r^4 \in N$ and conjugation by $r$ fixes it. Let $H = \lbrace e, r^3, s, r^3 s \rbrace$. The rotation $r^3$ commutes with $s$, since $sr^3s^{-1} = r^{-3} = r^3$, and $r^3, s, r^3 s$ all have order $2$. So $H$ is a subgroup, a copy of $V_4$. It meets $N$ only in $e$, and $|HN| = 4 \cdot 3 = 12$ by [[grp.homs.diamond-indices]], so $HN = D_6$. Hence $D_6/\langle r^2 \rangle \cong H \cong V_4$, with no multiplication table of cosets written down.

<!-- unit: kind=example id=grp.homs.eg-gcd-and-lcm check=attacked,script -->
**Example (the diamond in $\mathbb{Z}$ gives $\gcd \cdot \operatorname{lcm} = ab$).** Let $a, b$ be positive integers. Every subgroup of $\mathbb{Z}$ is $c\mathbb{Z}$ for a unique $c \ge 0$ ([[grp.foundations.subgroups-of-cyclic]]).

- $a\mathbb{Z} + b\mathbb{Z}$ is a subgroup, say $d\mathbb{Z}$ with $d > 0$. It contains $a$ and $b$, so $d$ divides both. Any common divisor of $a$ and $b$ divides every $ax + by$, in particular $d$. So $d = \gcd(a, b)$.
- $a\mathbb{Z} \cap b\mathbb{Z}$ is a subgroup, say $m\mathbb{Z}$ with $m > 0$ (it contains $ab$). Its elements are the common multiples of $a$ and $b$, and each of them is a multiple of $m$. So $m = \operatorname{lcm}(a, b)$.

Every subgroup of $\mathbb{Z}$ is normal, so the theorem applies with $H = a\mathbb{Z}$ and $N = b\mathbb{Z}$:

$$d\mathbb{Z}/b\mathbb{Z} \;\cong\; a\mathbb{Z}/m\mathbb{Z} .$$

The left side has $b/d$ elements (the cosets of $0, d, 2d, \dots, b - d$), and the right side has $m/a$. So $b/d = m/a$, that is

$$\gcd(a, b)\cdot \operatorname{lcm}(a, b) = ab ,$$

proved without factorising into primes. For $a = 12$, $b = 18$: $d = 6$, $m = 36$, and $18/6 = 3 = 36/12$.

<!-- unit: kind=example id=grp.homs.eg-quotients-are-not-fractions check=attacked,script -->
**Example (quotients are not fractions).** Written as

$$\frac{HN}{N} \cong \frac{H}{H \cap N}, \qquad \frac{HK}{K} \cong H \ \text{ when } H \cap K = \lbrace e \rbrace, \qquad \frac{G/N}{M/N} \cong \frac{G}{M} \ \text{ when } N \le M ,$$

the second and third isomorphism theorems ([[grp.homs.third-isomorphism]] is the third) look like rules for cancelling fractions. That is a fair way to remember them. But each cancellation needs hypotheses that fractions do not: normality, so that the quotients exist; a trivial intersection for the middle rule ([[grp.homs.false-hn-over-n-is-h]]); and containment for the third. Other rules of arithmetic do not carry over at all. Here are three that fail, all inside $C_4 \times C_2 = \langle a \rangle \times \langle b \rangle$, with $a$ of order $4$ and $b$ of order $2$. This group is abelian, so each of its subgroups is normal in every subgroup that contains it. In the first two, $G = C_4 \times C_2$.

1. *"Equal quotients have equal denominators": if $G/H \cong G/K$ then $H \cong K$.* False: $H = \langle a \rangle$ is cyclic of order $4$, while $K = \langle a^2, b \rangle$ has three elements of order $2$ and so is a copy of $V_4$. Both have index $2$, so both quotients have order $2$ and are isomorphic.
2. *"Equal denominators give equal quotients": if $H \cong K$ then $G/H \cong G/K$.* False: $\langle a^2 \rangle$ and $\langle b \rangle$ both have order $2$. In $G/\langle a^2 \rangle$ every element has order at most $2$, so it is a copy of $V_4$. In $G/\langle b \rangle$ the coset of $a$ has order $4$, so it is cyclic of order $4$.
3. *"Cross-multiplying": if $N \cong N'$ and $G/N \cong G'/N'$ then $G \cong G'$.* False: inside $C_4 \times C_2$ take $G = \langle a \rangle$, cyclic of order $4$, and $G' = \langle a^2, b \rangle$, the copy of $V_4$ from item 1, with $N = N' = \langle a^2 \rangle$. Both $G$ and $G'$ contain $N$, and both quotients have order $4/2 = 2$, so they are isomorphic; but $G \not\cong G'$, since $G$ has an element of order $4$ and $G'$ has none. A group is not determined by a normal subgroup and the quotient.

The other side of the diamond, $HN/H \cong N/(H \cap N)$, is a fourth tempting cancellation that fails: [[grp.homs.false-diamond-other-side]].

<!-- unit: kind=false-statement id=grp.homs.false-product-of-subgroups-is-subgroup check=attacked,script -->
**False: "for any two subgroups $H$ and $N$ of $G$, the set $HN$ is a subgroup", so that the second isomorphism theorem would need no normality.**

*Why it is tempting.* In an abelian group it is true, and $HN$ looks like the smallest subgroup containing $H$ and $N$. Part 1 of [[grp.homs.second-isomorphism]] even calls it that.

*Witness.* In $S_3$ let $H = \langle (1\,2) \rangle$ and $N = \langle (1\,3) \rangle$. Then

$$HN = \lbrace e,\ (1\,2),\ (1\,3),\ (1\,2)(1\,3) \rbrace = \lbrace e,\ (1\,2),\ (1\,3),\ (1\,3\,2) \rbrace ,$$

which has $4$ elements. Since $4$ does not divide $6$, it is not a subgroup ([[grp.cosets.lagrange]]); concretely, $(1\,3)(1\,2) = (1\,2\,3) \notin HN$. No smaller group is a witness, because groups of order less than $6$ are abelian. (This is the same witness as [[grp.cosets.false-product-is-subgroup]], read against the second isomorphism theorem.)

*Where the argument fails.* Part 1 of Proof B rewrites $(hn)(h'n') = (hh')(h'^{-1}nh')n'$ and needs $h'^{-1}nh' \in N$. With $h' = (1\,2)$ and $n = (1\,3)$ the conjugate is $(2\,3)$, which is not in $N$. What survives is [[grp.homs.diamond-indices]]: $HN$ is still the union of $[H : H \cap N] = 2$ cosets of $N$, namely $N$ and $(1\,2)N$.

<!-- unit: kind=false-statement id=grp.homs.false-hn-over-n-is-h check=attacked,script -->
**False: "for $H \le G$ and $N \trianglelefteq G$, $\ HN/N \cong H$."**

*Why it is tempting.* It is the corollary [[grp.homs.complement-copies-quotient]] with its hypothesis forgotten, and it is the fraction rule "cancel $N$".

*Witness.* Let $G = H = C_4 = \langle a \rangle$ and $N = \langle a^2 \rangle$, of order $2$. Then $HN = G$, and $HN/N$ has $4/2 = 2$ elements, while $H$ has $4$.

*Where the argument fails.* Proof A of the corollary sends each coset of $N$ in $HN$ to "its" element of $H$. Here the coset $N = \lbrace e, a^2 \rbrace$ contains two elements of $H$, so the rule does not define a map. The step "if $hN = h'N$ then $h = h'$" used $h^{-1}h' \in H \cap N = \lbrace e \rbrace$, and here $H \cap N = \langle a^2 \rangle$. What is true is $HN/N \cong H/(H \cap N) = C_4/\langle a^2 \rangle$. For finite groups, $HN/N \cong H$ forces $|H \cap N| = 1$ by counting; for infinite groups it does not (Exercise 14).

<!-- unit: kind=false-statement id=grp.homs.false-diamond-other-side check=attacked,script -->
**False: "for $H \le G$ and $N \trianglelefteq G$, also $HN/H \cong N/(H \cap N)$", the other pair of opposite sides of the diamond.**

*Why it is tempting.* The diamond looks symmetric, and the indices do match: by [[grp.homs.diamond-indices]] with the roles of the two subgroups exchanged, $HN = NH$ is the union of $[N : N \cap H]$ left cosets of $H$, so $[HN : H] = [N : H \cap N]$.

*Witness.* In $S_3$ let $H = \langle (1\,2) \rangle$ and $N = A_3 = \langle (1\,2\,3) \rangle$. Then $HN = S_3$ and $H \cap N = \lbrace e \rbrace$, and both indices are $3$. But $H$ is not normal in $S_3$, and the left cosets of $H$ cannot be multiplied: $(1\,3)H = (1\,2\,3)H = \lbrace (1\,3), (1\,2\,3) \rbrace$, yet multiplying on the right by $(1\,3)$ gives $(1\,3)(1\,3) = e$ and $(1\,2\,3)(1\,3) = (2\,3)$, which lie in the different cosets $H$ and $(2\,3)H$. So $HN/H$ is not a group, and there is nothing to be isomorphic to the group $N/(H \cap N)$ of order $3$.

*Where the argument fails.* Exchanging the roles of $H$ and $N$ in either proof needs $H$ to be normalised by $N$: Proof A projects onto $G/H$, and Proof B moves elements of $H$ past elements of $N$. Here $(1\,2\,3)(1\,2)(1\,2\,3)^{-1} = (2\,3) \notin H$. When both $H$ and $N$ are normal, the theorem applies on both pairs of opposite sides.

## Exercises

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $\mathbb{Z}$, let $H = 10\mathbb{Z}$ and $N = 15\mathbb{Z}$. Find $H + N$ and $H \cap N$, find the orders of $(H + N)/N$ and $H/(H \cap N)$, and write down where the isomorphism between them sends each element.

<details>
<summary>Solution</summary>

**Answer.** $H + N = 5\mathbb{Z}$ and $H \cap N = 30\mathbb{Z}$. Both quotients have order $3$. The isomorphism sends $30\mathbb{Z} \mapsto 15\mathbb{Z}$, $\ 10 + 30\mathbb{Z} \mapsto 10 + 15\mathbb{Z}$, $\ 20 + 30\mathbb{Z} \mapsto 20 + 15\mathbb{Z} = 5 + 15\mathbb{Z}$.

Every $10x + 15y$ is a multiple of $5$, and $5 = 10 \cdot (-1) + 15 \cdot 1$, so $10\mathbb{Z} + 15\mathbb{Z} = 5\mathbb{Z}$. The common multiples of $10$ and $15$ are the multiples of $30$, so $10\mathbb{Z} \cap 15\mathbb{Z} = 30\mathbb{Z}$. The cosets of $15\mathbb{Z}$ in $5\mathbb{Z}$ are those of $0, 5, 10$, and the cosets of $30\mathbb{Z}$ in $10\mathbb{Z}$ are those of $0, 10, 20$: three each. The isomorphism of [[grp.homs.second-isomorphism]] is $h + (H \cap N) \mapsto h + N$, which gives the list above. It is onto, and it respects addition modulo the two subgroups; for instance $(10 + 30\mathbb{Z}) + (20 + 30\mathbb{Z}) = 30\mathbb{Z}$ goes to $(10 + 15\mathbb{Z}) + (5 + 15\mathbb{Z}) = 15\mathbb{Z}$.

**Techniques.** None from the registry. The solution computes a sum and an intersection of subgroups of $\mathbb{Z}$ and reads the map off the statement of the theorem.

**Where else.** The same computation for general $a$ and $b$ is [[grp.homs.eg-gcd-and-lcm]]; the case $4$, $6$ is Case 2 of [[grp.homs.pair-s4-and-integers]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** In $D_4$, with $r = (1\,2\,3\,4)$, $s = (2\,4)$ and $N = \lbrace e, r^2 \rbrace$, take first $H = \langle s \rangle$ and then $H = \langle r \rangle$. In each case find $H \cap N$, the subgroup $HN$ and the order of $HN/N$, and say whether $HN/N$ is isomorphic to $H$.

<details>
<summary>Solution</summary>

**Answer.** For $H = \langle s \rangle$: $H \cap N = \lbrace e \rbrace$, $HN = \lbrace e, r^2, s, r^2 s \rbrace$ with $r^2 s = (1\,3)$, and $HN/N$ has order $2$; it is isomorphic to $H$. For $H = \langle r \rangle$: $H \cap N = N$, $HN = \langle r \rangle$, and $HN/N$ has order $2$; it is not isomorphic to $H$, which has order $4$.

$N$ is normal: $r^2$ commutes with $r$, and $sr^2s^{-1} = r^{-2} = r^2$, so $r^2$ commutes with both generators and hence with all of $D_4$. For $H = \langle s \rangle = \lbrace e, s \rbrace$, the element $s$ is not $r^2$, so $H \cap N = \lbrace e \rbrace$ and $HN = \lbrace e, s, r^2, r^2 s \rbrace$. Here $r^2 = (1\,3)(2\,4)$, and $r^2 s = (1\,3)(2\,4)(2\,4) = (1\,3)$. By [[grp.homs.complement-copies-quotient]], $HN/N \cong H$. For $H = \langle r \rangle$, $N \subseteq H$, so $HN = H$ and $H \cap N = N$, and $HN/N = \langle r \rangle/\lbrace e, r^2 \rbrace$ has $4/2 = 2$ elements. The theorem gives $H/(H \cap N) = \langle r \rangle/N$ on both sides, which is no information, as always when $N \le H$.

**Techniques.** None from the registry. The solution lists two small products and applies the corollary.

**Where else.** The second case is the witness pattern of [[grp.homs.false-hn-over-n-is-h]]; the first is an instance of [[grp.homs.complement-copies-quotient]] with $HN \ne G$, like the subgroup $\langle (1\,2) \rangle$ in [[grp.homs.eg-s4-modulo-v4]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Supply the missing step (2) of this proof of part 4 of the second isomorphism theorem, for $H \le G$ and $N \trianglelefteq G$. Take parts 1 and 2 as known: $HN$ is a subgroup of $G$, and $N \trianglelefteq HN$.

> Let $\rho : H \to G/N$ be $\rho(h) = hN$.
> (1) $\rho$ is a homomorphism, since $\rho(hh') = hh'N = (hN)(h'N)$.
> (2) ...
> (3) The image of $\rho$ is $HN/N$, because every coset of $N$ contained in $HN$ has the form $hnN = hN$ with $h \in H$.
> (4) By the first isomorphism theorem, $H/(H \cap N) \cong HN/N$, by $h(H \cap N) \mapsto hN$.

<details>
<summary>Solution</summary>

**Answer.** (2) $\ker \rho = H \cap N$: for $h \in H$, $\rho(h)$ is the identity $N$ of $G/N$ if and only if $hN = N$, that is if and only if $h \in N$; since $h$ is in $H$ already, this says $h \in H \cap N$.

The marking rule: the answer must state $\ker \rho = H \cap N$ and give the reason that $hN = N$ exactly when $h \in N$. The facts that $HN$ is a subgroup and that $N \trianglelefteq HN$ are given, and are not the missing step.

Step (4) needs exactly this: the first isomorphism theorem identifies $H/\ker\rho$ with $\operatorname{im}\rho$, so it needs the kernel, found in (2), and the image, found in (3). As a by-product, $H \cap N$ is normal in $H$, being a kernel.

**Techniques.** [[tech.turn-coset-equality-into-membership]]: $hN = N$ is rewritten as $h \in N$.

**Where else.** [[grp.homs.canonical-projection]], whose kernel is found the same way; [[grp.homs.kernel-normal]], which gives the normality of $H \cap N$ for free.

</details>

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.04 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 4.** True or false: if $N \trianglelefteq G$, $H \le G$ and $HN = G$, then $H \trianglelefteq G$.

<details>
<summary>Solution</summary>

**Answer.** False.

*Witness.* $G = S_4$, $N = V_4$, and $H$ the copy of $S_3$ fixing $4$. By the opening pair, $HN = S_4$. But $H$ is not normal: $(1\,4)(1\,2)(1\,4)^{-1} = (2\,4)$, which moves $4$ and so is not in $H$.

The theorem still gives $S_4/V_4 \cong H/(H \cap V_4) = H$. A subgroup can be isomorphic to a quotient of $G$ without being normal; what is normal here is $N$, and the isomorphism says nothing about how $G$ conjugates $H$.

**Techniques.** None from the registry. The witness is the opening pair, and one conjugate is computed with the rule that conjugating a cycle relabels its entries.

**Where else.** [[grp.cosets.false-factorisation-needs-normal-factor]], a factorisation of $S_4$ with neither factor normal; [[x.grp.homs.second-isomorphism.15]], where complements of one normal subgroup are compared.

</details>

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.05 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 5.** The following argument claims that $HN/N \cong H$ whenever $H \le G$ and $N \trianglelefteq G$. Exactly one step is wrong. Which one, and why? Give a witness in $S_4$ against the claim, and say what the argument proves once the error is repaired.

> (1) Every element of $HN$ is $hn$ with $h \in H$, $n \in N$, so every element of $HN/N$ is $hnN = hN$ for some $h \in H$.
> (2) So we may define $\psi : HN/N \to H$ by $\psi(hN) = h$.
> (3) $\psi$ is a homomorphism: $\psi\big((hN)(h'N)\big) = \psi(hh'N) = hh' = \psi(hN)\psi(h'N)$.
> (4) $\psi$ is onto, since $h = \psi(hN)$ for every $h \in H$.
> (5) $\psi$ is injective: if $\psi(hN) = \psi(h'N)$ then $h = h'$, so $hN = h'N$.

<details>
<summary>Solution</summary>

**Answer.** Step (2).

The rule names $h$ from the coset $hN$, but a coset of $N$ can contain several elements of $H$. If $hN = h'N$ with $h \ne h'$, the rule gives two values to one coset. That happens exactly when $h^{-1}h' \in H \cap N$ with $h \ne h'$, so the rule is well defined only when $H \cap N = \lbrace e \rbrace$. Steps (3) to (5) are correct calculations for a map that exists.

*Witness.* In $S_4$ take $H = \langle (1\,2\,3\,4) \rangle$ and $N = V_4$. The elements $e$ and $(1\,3)(2\,4) = (1\,2\,3\,4)^2$ both lie in $H$ and in the coset $N$, so (2) would have to send $N$ to both. Indeed $HN/N$ has order $2$ while $H$ has order $4$ ([[grp.homs.eg-s4-modulo-v4]]).

*Repair.* With the extra hypothesis $H \cap N = \lbrace e \rbrace$ the argument becomes Proof A of [[grp.homs.complement-copies-quotient]]. Without it, the correct statement is $HN/N \cong H/(H \cap N)$.

**Techniques.** [[tech.check-well-definedness]]: two representatives of one coset are taken and their images compared.

**Where else.** [[grp.homs.false-hn-over-n-is-h]]; the well-definedness check in Proof B of [[grp.homs.second-isomorphism]]; [[grp.homs.first-isomorphism]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.06 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 6.** Let $H$ and $N$ be subgroups of $G$ with $hNh^{-1} = N$ for every $h \in H$. Put the lines below in order to prove that $HN$ is a subgroup of $G$. Two lines do not belong. Give the order and name the two lines that do not belong.

- **A.** Let $x = hn$ and $y = h'n'$ be elements of $HN$, with $h, h' \in H$ and $n, n' \in N$.
- **B.** Then $xy = hnh'n' = (hh')(h'^{-1}nh')n'$.
- **C.** Since $h'^{-1} \in H$ normalises $N$, $h'^{-1}nh' \in N$; so $(h'^{-1}nh')n' \in N$ and $xy \in HN$.
- **D.** Also $x^{-1} = n^{-1}h^{-1} = h^{-1}(hn^{-1}h^{-1})$.
- **E.** Since $h$ normalises $N$, $hn^{-1}h^{-1} \in N$, so $x^{-1} \in HN$.
- **F.** So $HN$, which contains $e = ee$, is closed under products and inverses, and is a subgroup.
- **G.** Since $N$ is normalised by $H$, also $H$ is normalised by $N$, so $nh = hn$.
- **H.** Since $hn = nh$ for all $h \in H$ and $n \in N$, $xy = hh'nn'$.

<details>
<summary>Solution</summary>

**Answer.** Lines G and H do not belong. The other six may stand in any order with A first, F last, B before C and D before E; for instance A, B, C, D, E, F. These four conditions are the marking rule. They allow six orders, because the two steps B, C (products) and the two steps D, E (inverses) use none of each other's lines and may be interleaved: A, B, C, D, E, F; A, B, D, C, E, F; A, B, D, E, C, F; A, D, B, C, E, F; A, D, B, E, C, F; A, D, E, B, C, F.

A introduces the four elements used by B to E. B rewrites the product so that the factor of $N$ is conjugated by an element of $H$, and C uses the hypothesis on that conjugate. D and E do the same for the inverse. F concludes by the subgroup test. Line G is false: being normalised by $H$ does not make $N$ normalise $H$ (in $S_3$, $A_3$ is normalised by $\langle (1\,2) \rangle$ and does not normalise it), and in any case normalising does not mean commuting. Line H assumes that elements of $H$ and $N$ commute, which is not given; the whole point of B is to replace commuting by conjugating.

**Techniques.** [[tech.multiply-by-a-normal-subgroup]]: the product $HN$ is formed, and conjugation by $H$ is used to keep products inside it.

**Where else.** Proof B of [[grp.homs.second-isomorphism]]; [[grp.cosets.permutable-subgroups]]; [[grp.homs.butterfly]], where each product of the lemma is a subgroup for this reason.

</details>

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** In $S_4$ let $V = V_4$. For each of $H = \langle (1\,2) \rangle$, $\ \langle (1\,2\,3) \rangle$, $\ \langle (1\,2), (3\,4) \rangle$ and $\langle (1\,2\,3), (1\,2) \rangle$, find $|H \cap V|$, $|HV|$ and $|HV/V|$, and say which subgroup of $S_4$ the product $HV$ is.

<details>
<summary>Solution</summary>

**Answer.**

| $H$ | $\lvert H \cap V \rvert$ | $\lvert HV \rvert$ | $\lvert HV/V \rvert$ | $HV$ |
|---|---|---|---|---|
| $\langle (1\,2) \rangle$ | $1$ | $8$ | $2$ | the dihedral group $\langle (1\,3\,2\,4), (1\,2) \rangle$ of order $8$, the stabiliser of the partition $\lbrace\lbrace 1,2 \rbrace, \lbrace 3,4 \rbrace\rbrace$ |
| $\langle (1\,2\,3) \rangle$ | $1$ | $12$ | $3$ | $A_4$ |
| $\langle (1\,2), (3\,4) \rangle$ | $2$ | $8$ | $2$ | the same subgroup of order $8$ |
| $\langle (1\,2\,3), (1\,2) \rangle$ | $1$ | $24$ | $6$ | $S_4$ |

The marking rule: the three orders in each row, and for $HV$ any description that determines the subgroup: its elements, a set of generators, the partition it stabilises, or the names $A_4$ and $S_4$. "A dihedral group of order $8$" or "$D_4$" alone is not accepted for rows 1 and 3, since $S_4$ has three subgroups of order $8$ and each is dihedral.

$V$ consists of $e$ and the three products of two disjoint transpositions. The groups $\langle (1\,2) \rangle$, $\langle (1\,2\,3) \rangle$ and $\langle (1\,2\,3), (1\,2) \rangle$ (the six permutations fixing $4$) contain no such product, so they meet $V$ in $e$; $\langle (1\,2), (3\,4) \rangle = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$ meets it in $\lbrace e, (1\,2)(3\,4) \rbrace$. Then $|HV| = |H|\,|V| / |H \cap V|$ ([[grp.homs.diamond-indices]]) gives $8$, $12$, $8$, $24$, and $|HV/V| = |HV|/4$. For $\langle (1\,2\,3) \rangle$, $HV$ has order $12$ and consists of even permutations, so it is $A_4$. For $\langle (1\,2) \rangle$, $HV = V \cup (1\,2)V$, and

$$(1\,2)V = \lbrace (1\,2),\ (3\,4),\ (1\,3\,2\,4),\ (1\,4\,2\,3) \rbrace .$$

To name this subgroup, put $r = (1\,3\,2\,4)$ and $s = (1\,2)$, both in $HV$. Then $r^2 = (1\,2)(3\,4)$, $r$ has order $4$, and conjugating $r$ by $s$ relabels $1$ and $2$: $srs^{-1} = (2\,3\,1\,4) = (1\,4\,2\,3) = r^{-1}$. The subgroup $\langle r, s \rangle$ lies in $HV$, contains $\langle r \rangle$ of order $4$ and also $s \notin \langle r \rangle$, so its order is a multiple of $4$ greater than $4$ dividing $8$ ([[grp.cosets.lagrange]]): it is $HV$, a dihedral group of order $8$ with $srs^{-1} = r^{-1}$. Each of its eight elements maps the partition $\lbrace\lbrace 1,2 \rbrace, \lbrace 3,4 \rbrace\rbrace$ to itself: $e$, $(1\,2)$, $(3\,4)$ and $(1\,2)(3\,4)$ fix both pairs, and the other four exchange them. Conversely a permutation preserving the partition either fixes both pairs ($2 \cdot 2 = 4$ ways) or exchanges them ($2 \cdot 2 = 4$ ways), so there are exactly $8$ such permutations, and $HV$ is the stabiliser of the partition. (It is a conjugate of the subgroup $D$ of [[grp.homs.eg-s4-modulo-v4]], which stabilises $\lbrace\lbrace 1,3 \rbrace, \lbrace 2,4 \rbrace\rbrace$.) The set $(1\,2)V$ contains $(1\,2)$ and $(3\,4)$, so the third $H$ also lies in this subgroup of order $8$, and since $|HV| = 8$ again it is the same subgroup.

**Techniques.** [[tech.multiply-by-a-normal-subgroup]]: each $HV$ is a subgroup because $V$ is normal, and its order comes from $|H|$, $|V|$ and $|H \cap V|$.

**Where else.** [[grp.homs.eg-s4-modulo-v4]]; part 4 of [[grp.homs.image-preimage-formulas]], where $AK$ is a subgroup because it is a preimage.

</details>

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** Let $N \trianglelefteq G$ with $[G : N]$ finite, and let $H$ be a finite subgroup of $G$ whose order is coprime to $[G : N]$. Prove that $H \le N$. Deduce that every permutation of odd order in $S_n$ is even.

<details>
<summary>Solution</summary>

By [[grp.homs.second-isomorphism]], $HN/N \cong H/(H \cap N)$, so $|HN/N| = [H : H \cap N] = |H| / |H \cap N|$, which divides $|H|$ ([[grp.cosets.lagrange]] in $H$). On the other hand $HN/N$ is a subgroup of the finite group $G/N$, of order $[G : N]$, so $|HN/N|$ divides $[G : N]$ (Lagrange in $G/N$). A positive integer dividing two coprime integers is $1$. So $HN/N$ is trivial: $hN = N$ for every $h \in H$, that is $H \subseteq N$.

For the deduction, let $\sigma \in S_n$ have odd order and put $H = \langle \sigma \rangle$, of odd order. The alternating group $A_n$ is normal of index $2$ in $S_n$ for $n \ge 2$ ([[grp.permutations.alternating-group]]), and $2$ is coprime to $|H|$. So $\sigma \in A_n$. (For $n = 1$ every permutation is the identity, which is even.)

**Techniques.** [[tech.slide-across-the-diamond]]: the image of $H$ in $G/N$ is identified with $H/(H \cap N)$, so that one order is seen inside two groups at once. [[tech.squeeze-by-coprime-divisibility]]: that order divides $|H|$ and $[G : N]$.

**Where else.** [[x.grp.homs.second-isomorphism.09]], the same squeeze on the other side of the diamond; [[x.grp.homs.second-isomorphism.13]]; the fact that a homomorphism between finite groups of coprime orders sends everything to $e$, which follows from [[grp.homs.first-isomorphism]] by the same squeeze.

</details>

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.09 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 9.** Let $G$ be finite, $H \le G$ and $N \trianglelefteq G$, with $[G : H]$ coprime to $|N|$. Prove that $N \le H$. Deduce that every subgroup of order $8$ in $S_4$ contains $V_4$.

<details>
<summary>Solution</summary>

Since $N$ is normal, $HN$ is a subgroup ([[grp.homs.second-isomorphism]]), and $H \le HN \le G$. So $[G : H] = [G : HN]\,[HN : H]$ ([[grp.cosets.index-multiplicative]]), and $[HN : H]$ divides $[G : H]$.

On the other side, apply [[grp.homs.diamond-indices]] to the two subgroups $N$ and $H$, in that order. The set $NH$, which equals $HN$, is the union of $[N : N \cap H]$ left cosets of $H$, and since it is a subgroup, $[HN : H] = [N : N \cap H]$. This divides $|N|$ by [[grp.cosets.lagrange]].

So $[HN : H]$ divides both $[G : H]$ and $|N|$, which are coprime, and it is $1$. Hence $[N : N \cap H] = 1$, so $N = N \cap H$ and $N \le H$.

Note that only the index statement of the diamond was used. The quotient $HN/H$ need not be a group, because $H$ need not be normal ([[grp.homs.false-diamond-other-side]]).

For the deduction: a subgroup $P$ of order $8$ in $S_4$ has index $3$, which is coprime to $|V_4| = 4$, and $V_4 \trianglelefteq S_4$. So $V_4 \le P$, whichever subgroup of order $8$ $P$ is; the argument needs no list of them.

**Techniques.** [[tech.squeeze-by-coprime-divisibility]]: $[HN : H]$ divides two coprime numbers. [[tech.multiply-by-a-normal-subgroup]]: forming $HN$ is what places $H$ in a chain of subgroups whose indices can be compared.

**Where else.** [[x.grp.homs.second-isomorphism.08]]; [[grp.cosets.coprime-indices]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.10 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 10.** Let $N \trianglelefteq G$ and let $H, H' \le G$ satisfy $HN = H'N$ and $H \cap N = H' \cap N$. True or false: $H = H'$? Does the answer change if also $H \le H'$?

<details>
<summary>Solution</summary>

**Answer.** False in general; true when $H \le H'$.

*Witness.* $V_4 = \lbrace e, a, b, ab \rbrace$ (abelian, every subgroup normal), $N = \langle a \rangle$, $H = \langle b \rangle$, $H' = \langle ab \rangle$. Both $H$ and $H'$ meet $N$ only in $e$, and $HN = H'N = V_4$, since each product has $2 \cdot 2 = 4$ elements. But $H \ne H'$.

*With $H \le H'$.* Let $x \in H'$. Then $x \in H'N = HN$, so $x = hn$ with $h \in H$ and $n \in N$. Now $n = h^{-1}x$ lies in $H'$, because $h \in H \le H'$ and $x \in H'$, and it lies in $N$. So $n \in H' \cap N = H \cap N \subseteq H$, and $x = hn \in H$. Hence $H' \subseteq H$, and $H = H'$. In one line this is Dedekind's law ([[grp.cosets.dedekind-law]]): since $H \le H'$, $\ H' = HN \cap H' = H(N \cap H') = H(N \cap H) = H$.

The diamond with corners $HN$ and $H \cap N$ therefore does not determine $H$, but it does among subgroups ordered by inclusion. For finite groups the counting formula gives only $|H| = |H'|$, which the witness also satisfies.

**Techniques.** [[tech.apply-dedekind-modular-law]]: the factorisation $H'N = HN$ is intersected with $H'$, which contains $H$.

**Where else.** [[grp.cosets.dedekind-cancellation]], which is this statement for arbitrary subgroups in place of the normal $N$; [[grp.homs.butterfly]], whose proof computes an intersection the same way.

</details>

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.11 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 11.** In $D_6$, of order $12$, with $r$ of order $6$, $s$ a reflection and $srs^{-1} = r^{-1}$: find the centre $Z(D_6)$, and identify $D_6/Z(D_6)$ with a familiar group without writing a table of cosets.

<details>
<summary>Solution</summary>

**Answer.** $Z(D_6) = \lbrace e, r^3 \rbrace$, and $D_6/Z(D_6) \cong S_3$.

*The centre.* A rotation $r^k$ commutes with $r$, and it commutes with $s$ exactly when $sr^ks^{-1} = r^{-k}$ equals $r^k$, that is when $6$ divides $2k$, that is $k \in \lbrace 0, 3 \rbrace$. A reflection $sr^k$ does not commute with $r$: $r(sr^k) = s r^{-1} r^k = sr^{k-1}$ (using $rs = sr^{-1}$), while $(sr^k)r = sr^{k+1}$, and these differ because $r^2 \ne e$. So $Z = \lbrace e, r^3 \rbrace$.

*The quotient.* Let $H = \lbrace e, r^2, r^4, s, sr^2, sr^4 \rbrace = \langle r^2, s \rangle$. It is a subgroup of order $6$: the rotation $r^2$ has order $3$, and $s r^2 s^{-1} = r^{-2}$, so $H$ is a dihedral group of order $6$, a copy of $D_3 \cong S_3$ ([[grp.homs.d3-is-s3]]). It does not contain $r^3$, so $H \cap Z = \lbrace e \rbrace$, and $|HZ| = 6 \cdot 2 = 12$, so $HZ = D_6$. By part 3 of [[grp.homs.complement-copies-quotient]], $D_6/Z \cong H \cong S_3$.

**Techniques.** [[tech.slide-across-the-diamond]]: the quotient is identified with a subgroup that meets $Z$ only in $e$ and fills up $D_6$ with it.

**Where else.** [[grp.homs.eg-dihedral-quotients]]; the quotient by the centre as the group of inner automorphisms, [[grp.homs.inner-automorphisms]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.12 form=prove marking=judged level=3 check=attacked -->
**Exercise 12.** Let $N \trianglelefteq G$ with $[G : N] = p$ prime, and let $H \le G$ with $H \not\subseteq N$. Prove that $HN = G$ and $[H : H \cap N] = p$. Deduce that a subgroup of $S_n$ that contains an odd permutation has exactly as many even elements as odd ones.

<details>
<summary>Solution</summary>

The group $G/N$ has prime order $p$, so its only subgroups are $\lbrace N \rbrace$ and $G/N$ itself ([[grp.cosets.prime-order-cyclic]]). The set $HN/N$ is the image $\rho(H)$ of the homomorphism $\rho : H \to G/N$, $\rho(h) = hN$ (part 3 of [[grp.homs.restriction-of-projection]]), so it is a subgroup of $G/N$ ([[grp.homs.kernel-image-subgroups]]). It is not trivial: choose $h \in H$ with $h \notin N$; then $hN \ne N$ and $hN \in HN/N$. So $HN/N = G/N$.

Now $HN = G$: for $g \in G$, the coset $gN$ lies in $HN/N$, so $gN = xN$ for some $x \in HN$, and $g \in xN \subseteq HN$ because $HN$ is a subgroup containing $x$ and $N$. Finally, by [[grp.homs.second-isomorphism]] the cosets of $H \cap N$ in $H$ correspond to the elements of $HN/N = G/N$, so $[H : H \cap N] = p$.

For the deduction, $A_n$ is the kernel of the sign and has index $2$ in $S_n$ for $n \ge 2$ ([[grp.permutations.alternating-group]]). If $H \le S_n$ contains an odd permutation, then $H \not\subseteq A_n$, so $[H : H \cap A_n] = 2$. That means $|H \cap A_n| = |H|/2$: half the elements of $H$ are even, and the other half odd.

**Techniques.** [[tech.slide-across-the-diamond]]: the size of $H$ modulo $H \cap N$ is read off from its image in $G/N$. [[tech.lift-from-a-quotient]]: the equality $HN/N = G/N$ in the quotient is lifted to $HN = G$.

**Where else.** [[grp.homs.correspondence]], of which the lift is a special case; [[grp.permutations.alternating-group]]; [[x.grp.homs.second-isomorphism.08]], where the image of $H$ in $G/N$ is forced to be trivial instead of everything.

</details>

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $G$ be finite, $p$ a prime, and $|G| = p^a m$ with $p \nmid m$. Call a subgroup of $G$ of order $p^a$ a *Sylow $p$-subgroup* of $G$. Let $P$ be one, and let $N \trianglelefteq G$. Prove that $P \cap N$ is a Sylow $p$-subgroup of $N$ and that $PN/N$ is a Sylow $p$-subgroup of $G/N$. (Do not assume any theorem about Sylow subgroups.)

<details>
<summary>Solution</summary>

$PN$ is a subgroup, since $N$ is normal ([[grp.homs.second-isomorphism]]), and $P \le PN \le G$, so $[PN : P]$ divides $[G : P] = m$ ([[grp.cosets.index-multiplicative]]). Hence $[PN : P]$ is prime to $p$. Likewise $[G : PN]$ divides $m$ and is prime to $p$.

*In $N$.* The order of $P \cap N$ divides $|P| = p^a$ ([[grp.cosets.lagrange]]), so it is a power of $p$. Apply [[grp.homs.diamond-indices]] to $N$ and $P$: since $NP = PN$ is a subgroup, $[N : N \cap P] = [PN : P]$, which is prime to $p$. So $|N| = |P \cap N|\,[N : P \cap N]$ is a power of $p$ times a number prime to $p$. By unique factorisation, $|P \cap N|$ is the largest power of $p$ dividing $|N|$, so $P \cap N$ is a Sylow $p$-subgroup of $N$.

*In $G/N$.* By the second isomorphism theorem, $|PN/N| = [P : P \cap N]$, which divides $p^a$ and so is a power of $p$. Its index in $G/N$ is

$$\frac{|G/N|}{|PN/N|} = \frac{|G|/|N|}{|PN|/|N|} = [G : PN] ,$$

which is prime to $p$. So, as before, $|PN/N|$ is the largest power of $p$ dividing $|G/N|$, and $PN/N$ is a Sylow $p$-subgroup of $G/N$.

**Techniques.** [[tech.follow-a-sylow-into-subgroup-or-quotient]]: this exercise is that move, proved. [[tech.slide-across-the-diamond]]: one side of the diamond is used for $N$ and the opposite side for $G/N$.

**Where else.** [[grp.sylow.existence]], which guarantees that a $P$ exists; [[grp.sylow.frattini-argument]]; [[x.grp.homs.second-isomorphism.08]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.14 form=example-hunt marking=rule level=3 check=attacked -->
**Exercise 14.** Find a group $G$, a normal subgroup $K$ and a subgroup $H$ such that $H \cap K \ne \lbrace e \rbrace$ and yet $HK/K \cong H$, or show that none exists. What changes if $G$ is required to be finite?

<details>
<summary>Solution</summary>

**Answer.** No finite example exists; an infinite one does. The finite case is marked against the verdict "none exists" together with its one-line reason, the count $|HK/K| = |H|/|H \cap K| < |H|$; the verdict alone is not accepted. Many infinite examples are correct, so a reader's example is marked by checking its stated properties: $K$ is normal in $G$, $H \cap K \ne \lbrace e \rbrace$, and an explicit isomorphism $HK/K \to H$ (or a homomorphism from $HK$ onto $H$ with kernel $K$) is given. The example below is one of them.

*Finite groups.* By [[grp.homs.second-isomorphism]], $|HK/K| = |H| / |H \cap K|$. If $H \cap K \ne \lbrace e \rbrace$ this is less than $|H|$, and isomorphic groups have the same order. So no finite example exists.

*An infinite example.* Let $G$ be the set of sequences $x = (x_1, x_2, x_3, \dots)$ with each $x_i \in \mathbb{Z}/2\mathbb{Z}$ and only finitely many $x_i$ non-zero, added coordinatewise; it is an abelian group. Let $H = G$ and $K = \lbrace (t, 0, 0, \dots) : t \in \mathbb{Z}/2\mathbb{Z} \rbrace$, of order $2$. Then $H \cap K = K \ne \lbrace 0 \rbrace$ and $HK = G$. The shift $\sigma(x_1, x_2, x_3, \dots) = (x_2, x_3, \dots)$ is a homomorphism, because addition is coordinatewise. It is onto, because $y = \sigma(0, y_1, y_2, \dots)$, and its kernel is the set of sequences with $x_2 = x_3 = \dots = 0$, which is $K$. By [[grp.homs.first-isomorphism]], $G/K \cong G$, that is $HK/K \cong H$.

Dividing by a non-trivial subgroup can return a copy of the same group only when the group is infinite. Another example, for a prime $p$: the Prüfer group, the elements of $\mathbb{Q}/\mathbb{Z}$ whose order is a power of $p$ (for $\mathbb{Q}/\mathbb{Z}$ see [[grp.zoo.q-and-q-mod-z]]). The map $x \mapsto px$ sends it onto itself, since $k/p^j + \mathbb{Z} = p\,(k/p^{j+1} + \mathbb{Z})$, and its kernel is the subgroup $\lbrace k/p + \mathbb{Z} : 0 \le k < p \rbrace$ of order $p$. So, by the first isomorphism theorem, the Prüfer group divided by its subgroup of order $p$ is a copy of itself.

**Techniques.** [[tech.test-against-infinite-groups]]: a statement whose proof is a count is tested on an infinite group. [[tech.identify-a-quotient-by-a-surjection]]: $G/K$ is identified by the shift, not by listing cosets.

**Where else.** [[grp.homs.false-hn-over-n-is-h]]; [[grp.cosets.false-proper-subgroup-infinite-index]], another count that infinite groups escape.

</details>

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.15 form=prove marking=judged level=1 check=attacked,script -->
**Exercise 15.** Let $N \trianglelefteq G$, and let $H_1, H_2 \le G$ each satisfy $H_i \cap N = \lbrace e \rbrace$ and $H_i N = G$. Prove that $H_1 \cong H_2$. Must $H_1 = H_2$? Must $H_1$ and $H_2$ be conjugate in $G$? Settle the last two questions with examples in $S_3$ and in $V_4$.

<details>
<summary>Solution</summary>

By part 3 of [[grp.homs.complement-copies-quotient]], $H_1 \cong G/N$ and $H_2 \cong G/N$, so $H_1 \cong H_2$; explicitly, $h \in H_1$ goes to the unique element of $H_2$ in the coset $hN$.

They need not be equal. In $S_3$ with $N = A_3$, each of $\langle (1\,2) \rangle$, $\langle (1\,3) \rangle$ and $\langle (2\,3) \rangle$ meets $A_3$ only in $e$ and has product with it of order $2 \cdot 3 = 6$. In $S_3$ they are conjugate: $(1\,2\,3)\langle (1\,2) \rangle(1\,2\,3)^{-1} = \langle (2\,3) \rangle$.

They need not be conjugate either. In $V_4 = \lbrace e, a, b, ab \rbrace$ with $N = \langle a \rangle$, both $\langle b \rangle$ and $\langle ab \rangle$ meet $N$ only in $e$ and have product $V_4$ with it. Since $V_4$ is abelian, every subgroup is its own only conjugate, so these two are not conjugate.

**Techniques.** None from the registry. The corollary is applied twice, and two small groups are inspected.

**Where else.** [[grp.products.complement]], where such subgroups are called complements of $N$; [[grp.products.internal-semidirect-product]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.second-isomorphism.16 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 16.** (a) For positive integers $a, b$, show from subgroups of $\mathbb{Z}$, without factorising into primes, that $\gcd(a, b)\operatorname{lcm}(a, b) = ab$. (b) Compare $\gcd(a, b, c)\operatorname{lcm}(a, b, c)$ with $abc$ for a few triples. (c) Find and prove a formula for $\operatorname{lcm}(a, b, c)$ in terms of $abc$ and greatest common divisors. (d) Which property of the subgroups of $\mathbb{Z}$ did (c) need, and does every abelian group have it?

<details>
<summary>Solution</summary>

*(a)* This is [[grp.homs.eg-gcd-and-lcm]]. With $d = \gcd(a, b)$ and $m = \operatorname{lcm}(a, b)$, $a\mathbb{Z} + b\mathbb{Z} = d\mathbb{Z}$ and $a\mathbb{Z} \cap b\mathbb{Z} = m\mathbb{Z}$, and the theorem gives $d\mathbb{Z}/b\mathbb{Z} \cong a\mathbb{Z}/m\mathbb{Z}$, so $b/d = m/a$.

*(b)* For $(2, 2, 2)$: $\gcd \cdot \operatorname{lcm} = 2 \cdot 2 = 4$, while $abc = 8$. For $(4, 6, 10)$: $\gcd = 2$ and $\operatorname{lcm} = 60$, so the product is $120$, while $abc = 240$. The two-number identity does not survive.

*(c)* A tabulation over small triples suggests, and the argument below proves,

$$\operatorname{lcm}(a, b, c)\cdot \gcd(a, b)\gcd(b, c)\gcd(c, a) = abc\cdot \gcd(a, b, c) .$$

Proof. Let $L = \operatorname{lcm}(a, b)$, so $a\mathbb{Z} \cap b\mathbb{Z} = L\mathbb{Z}$ and $a\mathbb{Z} \cap b\mathbb{Z} \cap c\mathbb{Z} = L\mathbb{Z} \cap c\mathbb{Z}$; hence $\operatorname{lcm}(a, b, c) = \operatorname{lcm}(L, c) = Lc/\gcd(L, c)$ by (a). Next,

$$\gcd(L, c) = \gcd\big(\operatorname{lcm}(a, b), c\big) = \operatorname{lcm}\big(\gcd(a, c), \gcd(b, c)\big),$$

which is the distributive law discussed in (d). By (a) again, the right side is $\gcd(a, c)\gcd(b, c)/\gcd\big(\gcd(a, c), \gcd(b, c)\big) = \gcd(a, c)\gcd(b, c)/\gcd(a, b, c)$. Substituting this and $L = ab/\gcd(a, b)$ gives the formula. Check with $(4, 6, 10)$: $60 \cdot 2 \cdot 2 \cdot 2 = 480 = 240 \cdot 2$.

*(d)* In subgroup language the step is $(a\mathbb{Z} \cap b\mathbb{Z}) + c\mathbb{Z} = (a\mathbb{Z} + c\mathbb{Z}) \cap (b\mathbb{Z} + c\mathbb{Z})$: the subgroups of $\mathbb{Z}$ satisfy a distributive law. Here it is proved one prime at a time. The power of $p$ in a gcd is the minimum of the powers, and in an lcm the maximum, and $\min(\max(x, y), z) = \max(\min(x, z), \min(y, z))$ holds for any three numbers. So the proof given here for (c), unlike the proof of (a), uses factorisation into primes; this says nothing about whether the law itself could be proved without them. The law fails in other abelian groups. In $V_4 = \lbrace e, a, b, ab \rbrace$ with $A = \langle a \rangle$, $B = \langle b \rangle$, $C = \langle ab \rangle$, the left side $(A \cap B)C$ is $C$, while $(AC) \cap (BC) = V_4$. What every abelian group, indeed every group's normal subgroups, does satisfy is the weaker modular law of [[grp.cosets.dedekind-law]], which needs one subgroup to contain another. A reader might go on to ask which finite groups have a distributive lattice of subgroups; a theorem of Ore, not proved here, says that they are exactly the cyclic ones.

**Techniques.** [[tech.tabulate-and-guess]]: the formula of (c) is guessed from computed cases. [[tech.slide-across-the-diamond]]: part (a), and each use of it in (c).

**Where else.** [[grp.homs.eg-gcd-and-lcm]]; [[grp.order.modular-lattice]]; [[grp.cosets.false-distributive-law-for-products]].

</details>

## Techniques in this lesson

**[[tech.slide-across-the-diamond]]: pass between $H/(H \cap N)$ and $HN/N$.** This is the theorem used as a move. It identifies $D_6/\langle r^2 \rangle$ and $\mathbb{Z}$'s quotients in the examples ([[grp.homs.eg-dihedral-quotients]], [[grp.homs.eg-gcd-and-lcm]]), and it does the same in Exercise 11 ($D_6$ modulo its centre). In Exercises 8, 12 and 13 it reads the order of the image of $H$ in $G/N$ as an index inside $H$, and in Exercise 16 it gives the identity behind the lcm formula. Where else: [[grp.homs.butterfly]], which is two slides inside one group; [[grp.homs.third-isomorphism]] and [[grp.homs.correspondence]], where subgroups containing $N$ make the slide trivial and the correspondence takes over.

**[[tech.identify-a-quotient-by-a-surjection]]: define a homomorphism on the group, not on the quotient.** Proof A of [[grp.homs.second-isomorphism]] and Proof B of [[grp.homs.complement-copies-quotient]] map $H$ into $G/N$ and read off the kernel and the image, so no well-definedness check is needed. Exercise 14 identifies a quotient by the shift map. Where else: [[grp.homs.first-isomorphism]]; [[grp.homs.inner-automorphisms]], where $G/Z(G)$ is identified by conjugation.

**[[tech.check-well-definedness]]: take two representatives and compare the images.** Proof B of the theorem and Proof A of [[grp.homs.diamond-indices]] make the check, and in each it is the same chain of equivalences that also gives injectivity. Proof A of the corollary makes it differently: it shows that a coset contains at most one element of $H$, and proves injectivity separately, from the trivial kernel. Exercise 5 is a map that fails it. Where else: [[grp.homs.first-isomorphism]]; [[grp.cosets.quotient-group]].

**[[tech.multiply-by-a-normal-subgroup]]: form $HN$.** Proof B, part 1, shows why $HN$ is a subgroup; Exercise 6 orders that proof; Exercises 7 and 9 compute with $HN$. Where else: [[grp.cosets.subgroup-times-normal]]; [[grp.homs.image-preimage-formulas]], part 4.

**[[tech.turn-coset-equality-into-membership]]: rewrite $hN = h'N$ as $h^{-1}h' \in N$.** It is used in the proof of [[grp.homs.restriction-of-projection]] (the kernel), in Proof B and in Proof A of the index proposition (the chain of equivalences), and in Exercise 3. Where else: [[grp.cosets.coset-equality]]; [[grp.homs.canonical-projection]].

**[[tech.count-two-ways]]: count one set in two ways.** In Proof B of [[grp.homs.diamond-indices]] the pairs $(h, k)$ are counted directly and through their products. Where else: [[grp.actions.orbit-stabiliser]]; [[grp.cosets.product-formula]].

**[[tech.squeeze-by-coprime-divisibility]]: show that a number divides two coprime numbers.** Exercise 8 (the order of $HN/N$) and Exercise 9 (the index $[HN : H]$). Where else: [[grp.cosets.coprime-indices]]; Exercise 13, where the same coprimality pins down a power of $p$.

**[[tech.follow-a-sylow-into-subgroup-or-quotient]]: pass a Sylow subgroup to $N$ and to $G/N$.** Exercise 13 proves the move. Where else: [[grp.sylow.frattini-argument]]; [[grp.sylow.existence]].

**[[tech.apply-dedekind-modular-law]]: intersect a factorisation with a subgroup that contains one factor.** Exercise 10. Where else: [[grp.homs.butterfly]]; [[grp.cosets.dedekind-law]].

**[[tech.lift-from-a-quotient]]: settle the question in $G/N$ and take the preimage.** Exercise 12 lifts $HN/N = G/N$ to $HN = G$. Where else: [[grp.homs.correspondence]].

**[[tech.test-against-infinite-groups]]: try a counting statement on an infinite group.** Exercise 14, and the last sentence of [[grp.homs.false-hn-over-n-is-h]]. Where else: [[grp.cosets.false-proper-subgroup-infinite-index]].

**[[tech.tabulate-and-guess]]: compute cases, guess, then prove.** Exercise 16(c). Where else: [[grp.foundations.totient-sum]].

**[[tech.drop-a-hypothesis]]: remove one hypothesis and look for a witness.** The three false statements drop, in turn, normality of $N$ ([[grp.homs.false-product-of-subgroups-is-subgroup]]), the trivial intersection of the corollary ([[grp.homs.false-hn-over-n-is-h]]) and the normality that the "other side" would need ([[grp.homs.false-diamond-other-side]]); the example in $S_4$ drops $HK = G$ from part 3 of the corollary. Where else: [[grp.cosets.false-product-is-subgroup]]; [[grp.homs.kernel-normal]] and its false neighbours.

Exercises 1, 2, 4 and 15 use none of these techniques; each says so in its solution, with what it does instead.

## Connections

- **What the lesson uses.** The projection onto a quotient and the image and preimage formulas of [[grp.homs.canonical-projection]] and [[grp.homs.image-preimage-formulas]], the normality of kernels ([[grp.homs.kernel-normal]]), and, for Proof A, the first isomorphism theorem ([[grp.homs.first-isomorphism]]). From the cosets cluster it uses the criterion for equal cosets ([[grp.cosets.coset-equality]]), the fact that normality passes to intermediate subgroups ([[grp.cosets.normality-is-relative]]) and, for part 5, the normaliser ([[grp.cosets.normaliser]]). The proofs of the index proposition and the examples and exercises also take as known the facts listed with reasons in the front matter: that the image of a subgroup under a homomorphism is a subgroup, that a homomorphism with trivial kernel is injective, cosets and their sizes, Lagrange's theorem, the fibres of multiplication, index two, Dedekind's law, groups of prime order, the subgroups of $\mathbb{Z}$, conjugacy and the alternating group in $S_n$, and $D_3 \cong S_3$.
- **What it re-proves.** Parts 1 to 3 of the theorem are [[grp.cosets.subgroup-times-normal]], proved again here in two ways: as a preimage and a kernel, and by computing with products. Part 2 of [[grp.homs.diamond-indices]] is the product formula [[grp.cosets.product-formula]], proved by matching cosets without counting fibres. Exercise 13 proves the move [[tech.follow-a-sylow-into-subgroup-or-quotient]] from the second isomorphism theorem.
- **What uses it.** The butterfly lemma ([[grp.homs.butterfly]]) applies the theorem inside $A^\ast(A \cap B)$, in the form of part 5 where one subgroup only normalises the other. Statements that a property passes from a normal subgroup and its quotient to the group, and back to subgroups, use it to compare $H/(H \cap N)$ with a subgroup of $G/N$. The splitting of a group as a normal subgroup and a complement ([[grp.products.internal-semidirect-product]], [[grp.products.complement]]) starts from the corollary $G/N \cong H$.
- **What it generalises and what it specialises to.** For vector spaces the same proof gives $(U + W)/W \cong U/(U \cap W)$ and the dimension formula; for $\mathbb{Z}$ it gives $\gcd \cdot \operatorname{lcm} = ab$ ([[grp.homs.eg-gcd-and-lcm]]). The corollary [[grp.homs.complement-copies-quotient]] is the case of trivial intersection.
- **What it is easily confused with.** The other pair of opposite sides of the diamond, where the indices agree but no quotient group need exist ([[grp.homs.false-diamond-other-side]]); the cancellation $HN/N \cong H$ without trivial intersection ([[grp.homs.false-hn-over-n-is-h]]); and the general habit of treating quotients as fractions ([[grp.homs.eg-quotients-are-not-fractions]]). The third isomorphism theorem ([[grp.homs.third-isomorphism]]) is the other cancellation rule. It concerns subgroups containing $N$, where this theorem says nothing new (Exercise 2).
- No connection outside algebra was looked for beyond the arithmetic of gcd and lcm.

## Check record

**Written** on 4 December 2026.

**Attack, round 1 (5 December 2026).** An independent agent, given only this file, read all of it, front matter to Check record, and re-derived every proof (the proposition on the image of a subgroup, Proofs A and B of the theorem including part 5, both proofs of the corollary, both proofs of the index proposition) and every exercise solution, looking also for circularity, stated warrants and missing hypotheses. With throwaway scripts (permutations composed right to left) it recomputed the coset $(1\,2\,3\,4)V_4$, every row of the $S_4$ table and of the table in Exercise 7, the 30 subgroups of $S_4$ and their 900 ordered pairs, the products and conjugates in the three false statements and in Exercises 2 and 4, the centre of $D_6$ and the subgroups of $D_6$ used, the orders in the quotients of $C_4 \times C_2$, and the formula and the distributive identity of Exercise 16 for $a, b, c < 40$. It found no false mathematics and no wrong answer. Every unit then in the lesson was examined. It raised 14 objections (0 errors, 3 gaps, 3 unclear, 8 nits), about an order-lines answer set, statements the text makes about itself (the remark after the theorem, the front matter, the Techniques section, a pointer), and smaller points. All 14 were fixed; none was answered without a change, none is open, and no unit is disputed. Each objection was re-derived before the change. Every change answers an objection on the unit it changes, so the changed units stay `attacked` until the next round re-examines them.

1. **`x.grp.homs.second-isomorphism.06`, gap.** The solution allowed only the orders in which the pair B, C and the pair D, E are exchanged as blocks, but the only constraints are A first, F last, B before C and D before E, which allow six orders, interleavings included; a rule-marked answer would have rejected correct work. *Fixed:* the answer now states those four conditions as the marking rule and lists the six orders.
2. **`grp.homs.second-isomorphism`, the remark after the statement, unclear.** It said that the proofs use only that conjugation by elements of $H$ maps $N$ onto itself; Proof A forms $G/N$, so it needs $N \trianglelefteq G$, and reaches part 5 only through $N_G(N)$. *Fixed:* the remark now says this of Proof B, and that Proof A reaches part 5 by working inside the normaliser.
3. **Front matter, reason for [[grp.homs.first-isomorphism]], gap.** It said Proof B of the corollary applies the first isomorphism theorem, which it does not (it uses [[grp.homs.restriction-of-projection]] and [[grp.homs.injective-iff-trivial-kernel]]), and it omitted Exercise 14, which does. *Fixed:* the reason names Proof A of the theorem, step (4) of Exercise 3 and the shift map of Exercise 14.
4. **Front matter, `assumes`, gap.** Twelve units cited as warrants were not listed: [[grp.permutations.conjugacy-is-cycle-type]], [[grp.homs.kernel-image-subgroups]], [[grp.homs.injective-iff-trivial-kernel]], [[grp.cosets.coset]], [[grp.cosets.cosets-same-size]], [[grp.cosets.product-fibres]], [[grp.cosets.index-two-normal]], [[grp.foundations.subgroups-of-cyclic]], [[grp.permutations.alternating-group]], [[grp.cosets.prime-order-cyclic]], [[grp.cosets.dedekind-law]], [[grp.homs.d3-is-s3]]. *Fixed:* all are in `assumes`, each with the proof or exercise that uses it, and the Connections line "What the lesson uses" now mentions them (two of them only from round 2; see round-2 objection 8).
5. **Front matter, three reasons incomplete, nit.** The reason for [[grp.cosets.lagrange]] omitted Exercise 9, both proofs of [[grp.homs.diamond-indices]] and the witness of [[grp.homs.false-product-of-subgroups-is-subgroup]]; that for [[grp.zoo.s4]] omitted Exercise 9; that for [[grp.homs.image-preimage-formulas]] omitted the form $\ker f\,X$ that gives $HN = NH$. *Fixed:* all three extended.
6. **Techniques section, entry for [[tech.check-well-definedness]], unclear.** It said that in Proof A of the corollary the same equivalence gives well-definedness and injectivity; there, well-definedness comes from a coset containing at most one element of $H$, and injectivity from the trivial kernel. *Fixed:* the entry now says this of Proof B of the theorem and Proof A of the index proposition only, and describes Proof A of the corollary separately.
7. **`grp.homs.complement-copies-quotient.proof-from-the-diamond`, nit.** Its *Uses* line omitted part 4 of [[grp.homs.second-isomorphism]], used in the "Equivalently" sentence, and its derivation of part 1 skipped the uniqueness step. *Fixed:* the proof now says that $hk = h'k'$ puts $x$ in $hK \cap h'K$, so the cosets are equal ([[grp.cosets.coset]]), injectivity gives $h = h'$, and then $k = k'$; *Uses* adds [[grp.cosets.coset]] and part 4 of the theorem.
8. **`x.grp.homs.second-isomorphism.09`, nit.** "There are three such subgroups" was asserted without support, and is not needed. *Fixed:* the sentence is removed; the solution says the argument applies to whichever subgroup of order $8$ is taken. The script still lists the subgroups of order $8$ (there are three) and checks that each contains $V_4$.
9. **`x.grp.homs.second-isomorphism.16`, part (d), unclear.** "Part (c), unlike part (a), uses factorisation into primes" could be read as saying the distributive law needs unique factorisation. *Fixed:* it now says that the proof given here for (c) uses it, and that this says nothing about whether the law needs it.
10. **`grp.homs.eg-quotients-are-not-fractions`, item 3, nit.** The lead-in placed all three failures in $G = C_4 \times C_2$, but item 3 needs two groups and named $C_4$ and $V_4$ without placing them. *Fixed:* the lead-in says the failures are inside $C_4 \times C_2$ and that the first two take $G = C_4 \times C_2$; item 3 takes $G = \langle a \rangle$, $G' = \langle a^2, b \rangle$ and $N = N' = \langle a^2 \rangle$. The script asserts the new item 3.
11. **`x.grp.homs.second-isomorphism.07`, nit.** For two rows the subgroup $HV$ was described ("$V \cup (1\,2)V$") rather than named. *Fixed:* the table and solution name it as the dihedral group $\langle (1\,3\,2\,4), (1\,2) \rangle$ of order $8$, show $srs^{-1} = r^{-1}$ and $\langle r, s \rangle = HV$, show that it is the stabiliser of the partition $\lbrace\lbrace 1,2 \rbrace, \lbrace 3,4 \rbrace\rbrace$ by counting the $8$ permutations that preserve it, and note that it is conjugate to $D$ of [[grp.homs.eg-s4-modulo-v4]]. The word "Sylow" is avoided, since Sylow subgroups appear only in Exercise 13. The script asserts each new claim.
12. **`x.grp.homs.second-isomorphism.14`, nit.** The exercise is marked by rule, but many infinite examples are correct. *Fixed:* the answer now gives the marking rule: the verdict "none exists" for finite $G$, and for the infinite case a check of the stated properties of the reader's example ($K$ normal, $H \cap K \ne \lbrace e \rbrace$, an explicit isomorphism $HK/K \to H$ or a homomorphism from $HK$ onto $H$ with kernel $K$).
13. **`x.grp.homs.second-isomorphism.12`, nit.** "A finite subgroup of $S_n$": every subgroup of $S_n$ is finite. *Fixed:* "finite" is removed from the statement and the solution.
14. **`x.grp.homs.second-isomorphism.02`, "Where else", nit.** It called the first case a small case of [[grp.homs.eg-dihedral-quotients]], where $HN$ is always the whole dihedral group; here $HN$ has order $4$. *Fixed:* the pointer now calls it an instance of [[grp.homs.complement-copies-quotient]] with $HN \ne G$, like $\langle (1\,2) \rangle$ in [[grp.homs.eg-s4-modulo-v4]].

**Attack, round 2 (5 December 2026).** An independent agent, given only this file, examined the ten units changed in round 1, the units that had a gap objection, Exercise 3 and the front matter: the statement [[grp.homs.second-isomorphism]] with the remark after it, [[grp.homs.complement-copies-quotient.proof-from-the-diamond]], [[grp.homs.eg-quotients-are-not-fractions]], Exercises 2, 3, 6, 7, 9, 12, 14 and 16, the `assumes` list with its reasons, and this Check record. It re-derived every proof and solution in these units by hand, and with throwaway scripts (permutations composed right to left) recomputed the claims of Exercises 2, 6, 7 and 16 and of the example in $C_4 \times C_2$. It found no false mathematics and no wrong answer, and judged all 14 round-1 objections resolved. It raised 9 objections (0 errors, 1 gap, 1 unclear, 7 nits), about marking rules, warrants and statements the text makes about itself. All 9 were fixed; none was answered without a change, none is open, and no unit is disputed. Each objection was re-derived before the change. The units changed in this round are the theorem [[grp.homs.second-isomorphism]] (its remark), [[grp.homs.complement-copies-quotient.proof-from-the-diamond]] and Exercises 3, 7, 12 and 14; each was examined in this round and changed only to answer an objection on it, so each stays `attacked`, and no later round has re-examined the new wording.

1. **`x.grp.homs.second-isomorphism.07`, gap.** The exercise is rule-marked and asks which subgroup $HV$ is, but gave no rule separating answers that determine the subgroup from answers such as "$D_4$" or "a dihedral group of order $8$", which fit any of three subgroups of $S_4$. *Fixed:* the answer now gives the marking rule: the three orders in each row, and for $HV$ any description that determines it (elements, generators, the stabilised partition, or the names $A_4$ and $S_4$); "a dihedral group of order $8$" or "$D_4$" alone is not accepted for rows 1 and 3, since $S_4$ has three subgroups of order $8$, each dihedral. The script asserts that there are three and that each is a conjugate of the one named.
2. **`x.grp.homs.second-isomorphism.03`, unclear.** The exercise did not say what the proof proves or what it may assume, so "HN is a subgroup and $N \trianglelefteq HN$", which step (3) presupposes, was a reasonable answer for step (2); and the solution did not say whether the reason for the kernel was required. *Fixed:* the statement now calls it a proof of part 4 of the theorem and gives parts 1 and 2 as known; the solution states the marking rule: $\ker\rho = H \cap N$ with the reason that $hN = N$ exactly when $h \in N$.
3. **`x.grp.homs.second-isomorphism.14`, nit.** (a) The sentence on the Prüfer group made a claim whose only warrant was a pointer to a unit not in `assumes` and named after $\mathbb{Q}$ and $\mathbb{Q}/\mathbb{Z}$. (b) The marking rule marked the finite case against the verdict alone, though the exercise asks to show that none exists. *Fixed:* (a) the sentence now defines the Prüfer group as the elements of $\mathbb{Q}/\mathbb{Z}$ of $p$-power order, gives the map $x \mapsto px$, shows it is onto and has kernel of order $p$, and concludes by the first isomorphism theorem; [[grp.zoo.q-and-q-mod-z]] remains a pointer for $\mathbb{Q}/\mathbb{Z}$ only. (b) The finite case now requires the count $|HK/K| = |H|/|H \cap K| < |H|$ with the verdict.
4. **`x.grp.homs.second-isomorphism.12`, nit.** The solution cited [[grp.homs.restriction-of-projection]] for "$HN/N$ is a subgroup of $G/N$", which that proposition does not state. *Fixed:* it now cites part 3 of the proposition ($HN/N$ is the image $\rho(H)$) and [[grp.homs.kernel-image-subgroups]] (the image of a homomorphism is a subgroup); the reason for the latter in `assumes` now names Exercise 12.
5. **`grp.homs.complement-copies-quotient.proof-from-the-diamond`, nit.** The proof passed from "$hK = C$" to "$C$ contains $h$" without saying why $C$ contains exactly one element of $H$. *Fixed:* it now shows that $h' \in H$ lies in $C$ exactly when $h'K = C$ ([[grp.cosets.coset]]), so that, $\rho$ being a bijection onto $HK/K$, $C$ contains exactly one element of $H$; it notes that this is the first clause of part 2.
6. **`grp.homs.second-isomorphism`, the remark after the statement, nit.** In "Without it $HN$ need not be a subgroup" the nearest antecedent of "it" was the normaliser or Proof A. *Fixed:* "Without the hypothesis that $H$ normalises $N$, the set $HN$ need not be a subgroup".
7. **Front matter, five reasons, nit.** The reasons for [[grp.cosets.coset-equality]] (it claimed every injectivity check, while both proofs of the corollary use the trivial kernel), [[grp.homs.canonical-projection]] (it named a step the text cites to coset-equality, and omitted that $\pi$ is a surjective homomorphism with kernel $N$), [[grp.permutations.conjugacy-is-cycle-type]] (it omitted Exercise 7), [[grp.permutations.alternating-group]] (it omitted Exercise 7 and the $A_4$ row of the $S_4$ table) and [[grp.cosets.lagrange]] (Exercise 12 uses $|H| = [H : H \cap A_n]\,|H \cap A_n|$, not divisibility, and Exercise 14 was omitted) did not match the text. *Fixed:* all five reasons are reworded to match.
8. **Check record, round-1 objection 4, nit.** The record said the Connections line mentions all twelve added units, but it did not mention [[grp.homs.injective-iff-trivial-kernel]], nor plainly [[grp.homs.kernel-image-subgroups]]. *Fixed:* the Connections line now names both facts (images of subgroups are subgroups; trivial kernel means injective), and round-1 item 4 says so.
9. **Check record, the Marks paragraph, nit.** It listed Exercise 6 among units with no concrete claim, but Exercise 6 makes two: in $S_3$, $A_3$ is normalised by $\langle (1\,2) \rangle$ and does not normalise it, and exactly six orders are admissible. *Fixed:* the script now asserts both, and the Marks paragraph says why Exercise 6 is still not marked `script`.

**Script.** `checks/second_isomorphism.py` (plain Python, no libraries; permutations as tuples composed right to left, as in the text) asserts:

- the opening pair: in $S_4$, the copy of $S_3$ fixing $4$ meets $V_4$ only in $e$, $HV_4 = S_4$, each coset of $V_4$ contains one element of $H$, the coset of $(1\,2\,3\,4)$ is as listed, and the resulting bijection $S_4/V_4 \to S_3$ respects products; in $\mathbb{Z}$, $4\mathbb{Z} + 6\mathbb{Z} = 2\mathbb{Z}$, $4\mathbb{Z} \cap 6\mathbb{Z} = 12\mathbb{Z}$ on a window, and the map $4\mathbb{Z}/12\mathbb{Z} \to 2\mathbb{Z}/6\mathbb{Z}$;
- the four examples: every entry of the $S_4$ table and the remark on $\langle (1\,2) \rangle$; $D_n = \langle s \rangle\langle r \rangle$ for $3 \le n \le 10$ and the claims about $D_6$ and $\langle r^2 \rangle$; the sum and intersection of $a\mathbb{Z}$ and $b\mathbb{Z}$ and $\gcd \cdot \operatorname{lcm} = ab$ for $1 \le a, b \le 24$; the three failures of fraction rules inside $C_4 \times C_2$ (item 3 as rewritten in round 1);
- the witness of each of the three false statements, with the conjugates named in "where the argument fails";
- the answers to Exercises 1, 2, 4, 5, 7 (from round 1 also the naming of the subgroup of order $8$: its generators, the relation $srs^{-1} = r^{-1}$, the stabiliser of the partition and the conjugacy with $D$), 10, 11 and 15, the deduction in Exercise 9 (each subgroup of order $8$ of $S_4$ contains $V_4$; there are three), from round 2 the two concrete claims of Exercise 6 (the normalising in $S_3$ against line G, and the six admissible orders) and, for the marking rule of Exercise 7, that the three subgroups of order $8$ of $S_4$ are conjugate, and the numbers, the identities for $a, b, c \le 30$ and the $V_4$ witness of Exercise 16.

It also asserts instances only, which do not earn the mark `script`: parts 1 to 3 of [[grp.homs.diamond-indices]] for all $900$ ordered pairs of subgroups of $S_4$, Exercise 12 for four subgroups of $S_4$ containing an odd permutation, and Exercise 13 for the Sylow $2$- and $3$-subgroups of $S_4$ against $A_4$ and $V_4$.

**Marks.** Every unit was examined in round 1 and is marked `attacked`; round 2 re-examined the units it lists. A unit is also marked `script` where the script asserts every concrete claim in it; general arguments inside such units (for instance the proofs in Exercises 9, 10 and 15 and parts (a), (c) and (d) of Exercise 16) are not concrete claims and are not asserted. Units with no concrete claim, or whose claims are general, are not marked `script`: the statements and proofs, and Exercises 3, 8, 12, 13 and 14 (Exercise 14's Prüfer group is infinite, and its claims are proved in the text, not asserted). Exercise 6 is not marked `script` either: its two concrete claims are asserted (from round 2), but its answer, which lines belong and that the order makes a proof, is the answer to an order-lines exercise and not something a script asserts.
