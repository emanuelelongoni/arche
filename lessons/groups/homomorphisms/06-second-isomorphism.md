---
id: lesson.grp.homs.second-isomorphism
title: "The second isomorphism theorem: the diamond"
cluster: grp.homs
state: draft
assumes:
  - id: grp.homs.first-isomorphism
    reason: "Proof A of the second isomorphism theorem and Proof B of the statement on complements apply the first isomorphism theorem to the restriction of the projection G -> G/N to H."
  - id: grp.homs.canonical-projection
    reason: "The restriction of the projection a -> aN to H is the map from which Proof A starts; its kernel is read off from aN = N if and only if a lies in N."
  - id: grp.homs.image-preimage-formulas
    reason: "The proof that HN is the preimage of the image of H uses the formula: the preimage of f(X) is X ker f."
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
    reason: "Every well-definedness and injectivity check rewrites hK = h'K as h^{-1}h' in K."
  - id: grp.cosets.lagrange
    reason: "Exercises 8, 12 and 13 use that the order of a subgroup of a finite group divides the order of the group."
  - id: grp.cosets.index-multiplicative
    reason: "Exercises 9 and 13 use that the index is multiplicative along a chain of subgroups."
  - id: grp.zoo.s4
    reason: "The opening pair, the main example and Exercises 4, 5 and 7 take place in S_4, with V_4 as the normal subgroup."
  - id: grp.zoo.v4
    reason: "V_4 is the normal subgroup in the S_4 examples, and its own three subgroups of order 2 are the witnesses in Exercises 10, 15 and 16."
  - id: grp.zoo.d4
    reason: "Exercise 2 works in D_4 with r = (1 2 3 4) and s = (2 4)."
  - id: grp.zoo.dn
    reason: "The dihedral example and Exercise 11 work in D_n and D_6, with s r s^{-1} = r^{-1}."
techniques: [tech.slide-across-the-diamond, tech.identify-a-quotient-by-a-surjection, tech.check-well-definedness, tech.multiply-by-a-normal-subgroup, tech.turn-coset-equality-into-membership, tech.count-two-ways, tech.squeeze-by-coprime-divisibility, tech.follow-a-sylow-into-subgroup-or-quotient, tech.apply-dedekind-modular-law, tech.test-against-infinite-groups, tech.tabulate-and-guess, tech.drop-a-hypothesis]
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
  attack: {date: null, objections: 0, open: 0}
---

# The second isomorphism theorem: the diamond

Throughout, $G$ is a group with identity $e$. For subsets $X, Y$ of $G$ write $XY = \lbrace xy : x \in X,\ y \in Y \rbrace$. A subgroup $N$ is normal, written $N \trianglelefteq G$, when $gNg^{-1} = N$ for every $g \in G$ ([[grp.cosets.normal-subgroup]]); then the cosets of $N$ form the quotient group $G/N$ with product $(aN)(bN) = abN$ ([[grp.cosets.quotient-group]]), and $\pi : G \to G/N$, $\pi(a) = aN$, is a surjective homomorphism with kernel $N$ ([[grp.homs.canonical-projection]]). Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$.

The lesson takes a subgroup $H$ and a normal subgroup $N$ and asks what happens to $H$ when $G$ is divided by $N$. The answer is a picture with four corners, the diamond, and one isomorphism between two of its opposite sides.

## Two cases first

<!-- unit: kind=pair id=grp.homs.pair-s4-and-integers check=script -->
**Dividing by a normal subgroup, seen from a subgroup.**

*Case 1: $S_3$ inside $S_4$, modulo $V_4$.* In $S_4$ let $N = V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, which is normal because conjugation preserves cycle type and $V_4$ consists of the identity and all three permutations of type $2+2$. Let $H$ be the six permutations that fix the point $4$, a copy of $S_3$. The only element of $V_4$ that fixes $4$ is $e$, so $H \cap N = \lbrace e \rbrace$. The products $hn$ with $h \in H$ and $n \in N$ are all different: $hn = h'n'$ gives $h'^{-1}h = n'n^{-1} \in H \cap N$, so $h = h'$ and $n = n'$. There are $6 \cdot 4 = 24$ of them, so $HN = S_4$. Each of the six cosets of $V_4$ therefore contains exactly one element of $H$. For instance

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

<!-- unit: kind=theorem id=grp.homs.restriction-of-projection check=none -->
**Proposition (the image of a subgroup in a quotient).** Let $N \trianglelefteq G$, let $\pi : G \to G/N$ be the projection, and let $H \le G$. Let $\rho : H \to G/N$ be the restriction of $\pi$ to $H$, so $\rho(h) = hN$. Then:

1. $\rho$ is a homomorphism, and $\ker \rho = H \cap N$.
2. The preimage under $\pi$ of the image $\rho(H) = \lbrace hN : h \in H \rbrace$ is $HN$. So $HN$ is a subgroup of $G$ that contains $N$, and $HN = NH$.
3. $N \trianglelefteq HN$, and $\rho(H)$ is the whole of $HN/N$: every coset of $N$ contained in $HN$ is $hN$ for some $h \in H$.

<!-- unit: kind=theorem id=grp.homs.second-isomorphism check=none -->
**Theorem (the second isomorphism theorem).** Let $H \le G$ and $N \trianglelefteq G$. Then:

1. $HN = NH$, and it is a subgroup of $G$; it is the smallest subgroup of $G$ containing both $H$ and $N$.
2. $N \trianglelefteq HN$.
3. $H \cap N \trianglelefteq H$.
4. The rule $\varphi\big(h(H \cap N)\big) = hN$ defines a map $\varphi : H/(H \cap N) \to HN/N$, and $\varphi$ is an isomorphism:

$$\frac{HN}{N} \cong \frac{H}{H \cap N} .$$

5. Parts 1 to 4 remain true when $N$ is only assumed to be a subgroup of $G$ normalised by $H$, that is $hNh^{-1} = N$ for every $h \in H$ (equivalently, $H \le N_G(N)$).

Part 2 is what makes $HN/N$ a group, and part 3 what makes $H/(H \cap N)$ a group. Normality of $N$ in all of $G$ is used only through part 5's weaker form: conjugation by elements of $H$ preserves $N$. Without it $HN$ need not be a subgroup ([[grp.homs.false-product-of-subgroups-is-subgroup]]).

<!-- unit: kind=theorem id=grp.homs.complement-copies-quotient check=none -->
**Corollary (a subgroup that meets $K$ only in $e$ is a copy of its image).** Let $H \le G$ and $K \trianglelefteq G$ with $H \cap K = \lbrace e \rbrace$.

1. Every element of $HK$ can be written as $hk$ with $h \in H$ and $k \in K$ in exactly one way.
2. Each coset of $K$ contained in $HK$ contains exactly one element of $H$, and the map $\psi : HK/K \to H$ sending each such coset to its element of $H$ (on representatives, $\psi(hkK) = h$) is an isomorphism. So $HK/K \cong H$.
3. If moreover $HK = G$, then $G/K \cong H$.

The hypothesis $H \cap K = \lbrace e \rbrace$ cannot be dropped: [[grp.homs.false-hn-over-n-is-h]].

<!-- unit: kind=theorem id=grp.homs.diamond-indices check=none -->
**Proposition (matching cosets across the diamond).** Let $H$ and $K$ be any two subgroups of $G$; neither need be normal.

1. The rule $h(H \cap K) \mapsto hK$ is a well-defined bijection from the set of left cosets of $H \cap K$ in $H$ to the set of left cosets of $K$ that meet $H$. The set $HK$ is the union of these cosets of $K$.
2. So $HK$ is the union of $[H : H \cap K]$ distinct left cosets of $K$. If $H$ and $K$ are finite,

$$|HK| = \frac{|H|\,|K|}{|H \cap K|} .$$

3. If $HK$ is a subgroup (for instance when $K \trianglelefteq G$), then $[HK : K] = [H : H \cap K]$: the cosets of $K$ in $HK$ are in bijection with the cosets of $H \cap K$ in $H$.

Part 2 for finite subgroups is the product formula [[grp.cosets.product-formula]]. Part 3 is the shadow of the second isomorphism theorem that survives without normality: the two indices agree even when there is no quotient group to compare.
