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

## Proofs

<!-- unit: kind=proof id=grp.homs.restriction-of-projection.proof-kernel-and-preimage of=grp.homs.restriction-of-projection check=none -->
**Proof of the proposition on the image of a subgroup: read off the kernel, then pull the image back.**

*Idea.* The map $h \mapsto hN$ is the projection with its domain cut down to $H$, so its kernel is the part of $N$ inside $H$. Pulling its image back to $G$ adds the whole kernel $N$ of the projection, which turns $H$ into $HN$.

1. For $h, h' \in H$, $\rho(hh') = hh'N = (hN)(h'N) = \rho(h)\rho(h')$ by the definition of the product in $G/N$, so $\rho$ is a homomorphism. Next, $\rho(h)$ is the identity $N$ of $G/N$ exactly when $hN = N$, that is when $h \in N$ ([[grp.cosets.coset-equality]]). Since $h$ ranges over $H$, $\ker \rho = H \cap N$.
2. The image $\rho(H)$ is the set $\pi(H)$. By part 1 of [[grp.homs.image-preimage-formulas]], applied to $\pi$, whose kernel is $N$ ([[grp.homs.canonical-projection]]), the preimage $\pi^{-1}(\pi(H))$ is $HN$, and also $NH$; so $HN = NH$. The set $\pi(H)$ is a subgroup of $G/N$, being the image of a subgroup under a homomorphism ([[grp.homs.kernel-image-subgroups]]). Its preimage is therefore a subgroup of $G$ that contains $\ker \pi = N$ ([[grp.homs.preimage-of-subgroup]]).
3. $N$ is normal in $G$ and $N \le HN \le G$, so $N \trianglelefteq HN$ ([[grp.cosets.normality-is-relative]]). The group $HN/N$ consists of the cosets $xN$ with $x \in HN$. Write $x = hn$ with $h \in H$ and $n \in N$; then $xN = h(nN) = hN = \rho(h)$. Conversely each $\rho(h) = hN$ is the coset of the element $h = he$ of $HN$. So $\rho(H)$ and $HN/N$ are the same set of cosets, multiplied by the same rule. $\blacksquare$

*Uses.* [[grp.cosets.coset-equality]], [[grp.homs.canonical-projection]], [[grp.homs.image-preimage-formulas]], [[grp.homs.kernel-image-subgroups]], [[grp.homs.preimage-of-subgroup]], [[grp.cosets.normality-is-relative]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.homs.second-isomorphism.proof-restrict-the-projection of=grp.homs.second-isomorphism check=none -->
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

<!-- unit: kind=proof id=grp.homs.second-isomorphism.proof-check-by-hand of=grp.homs.second-isomorphism check=none -->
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

<!-- unit: kind=proof id=grp.homs.complement-copies-quotient.proof-move-past-the-normal-factor of=grp.homs.complement-copies-quotient check=none -->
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

<!-- unit: kind=proof id=grp.homs.complement-copies-quotient.proof-from-the-diamond of=grp.homs.complement-copies-quotient check=none -->
**Proof B of the corollary: map $H$ into the quotient instead.**

*Idea.* The map $h \mapsto hK$ on $H$ needs no checking to be a homomorphism. Its kernel is $H \cap K = \lbrace e \rbrace$ and its image is $HK/K$. An injective homomorphism onto $HK/K$ is an isomorphism, and its inverse is $\psi$.

Let $\rho : H \to G/K$, $\rho(h) = hK$. By [[grp.homs.restriction-of-projection]], $\rho$ is a homomorphism with kernel $H \cap K = \lbrace e \rbrace$ and image $HK/K$. So $\rho$ is injective ([[grp.homs.injective-iff-trivial-kernel]]) and maps $H$ onto $HK/K$: it is an isomorphism $H \to HK/K$. Its inverse sends a coset $C$ of $K$ in $HK$ to the unique $h \in H$ with $hK = C$, the element of $H$ that $C$ contains; that is $\psi$. The inverse of an isomorphism is an isomorphism, so $\psi$ is one. Part 1 is the case $H \cap K = \lbrace e \rbrace$ of part 1 of [[grp.homs.diamond-indices]]: each coset $hK$ comes from a single coset $h\lbrace e \rbrace = \lbrace h \rbrace$, and the $k$ in $x = hk$ is then $h^{-1}x$. Part 3 follows as before. Equivalently, part 4 of [[grp.homs.second-isomorphism]] with $H \cap K = \lbrace e \rbrace$ gives $H/\lbrace e \rbrace \cong HK/K$, and $H/\lbrace e \rbrace$ is a copy of $H$ by $\lbrace h \rbrace \mapsto h$. $\blacksquare$

*Uses.* [[grp.homs.restriction-of-projection]], [[grp.homs.injective-iff-trivial-kernel]], [[grp.homs.diamond-indices]].
*Packaging.* Direct.

**Comparing the two proofs.** The two proofs build mutually inverse maps, $\psi : HK/K \to H$ and $\rho : H \to HK/K$, and they use the hypotheses at different steps. In Proof A the map leaves a quotient. So it must be shown to be well defined, and that is where $H \cap K = \lbrace e \rbrace$ is used. The homomorphism property needs the normality of $K$, to move $k_0$ past $h_1$. In Proof B the map is defined on elements, so it is well defined with nothing to check, and it is a homomorphism because the projection is. The normality of $K$ was used once, to make $G/K$ a group, and $H \cap K = \lbrace e \rbrace$ is used to show injectivity. A map out of a quotient must be checked for well-definedness, while a map into a quotient that is onto and has the right kernel identifies the quotient without that check. This is the lesson of [[grp.homs.first-isomorphism]] in miniature. The ideas are the same as in the comparison above; Proof A is the hand-checked route and Proof B the route through a surjection.

<!-- unit: kind=proof id=grp.homs.diamond-indices.proof-match-cosets of=grp.homs.diamond-indices check=none -->
**Proof A of the index proposition: match the cosets.**

*Idea.* For two elements of $H$, lying in the same coset of $H \cap K$ is the same as lying in the same coset of $K$, because their quotient $h^{-1}h'$ is in $H$ already.

*Part 1.* For $h, h' \in H$,

$$h(H \cap K) = h'(H \cap K) \iff h^{-1}h' \in H \cap K \iff h^{-1}h' \in K \iff hK = h'K ,$$

by [[grp.cosets.coset-equality]] at both ends and because $h^{-1}h' \in H$ in the middle. From left to right this says that the rule $h(H \cap K) \mapsto hK$ is well defined. From right to left it says that the rule is injective. Every $hK$ meets $H$, at $h$. Conversely, if a coset $xK$ meets $H$, say at $h$, then $h \in xK$ gives $xK = hK$. So the rule is a bijection onto the cosets of $K$ that meet $H$. Finally $HK = \bigcup_{h \in H} hK$, the union of exactly these cosets.

*Part 2.* Distinct left cosets of $K$ are disjoint ([[grp.cosets.coset]]), and by part 1 there are $[H : H \cap K]$ of them in $HK$. When $K$ is finite each has $|K|$ elements ([[grp.cosets.cosets-same-size]]). So $|HK| = [H : H \cap K]\,|K| = |H|\,|K| / |H \cap K|$ when $H$ and $K$ are finite, using $[H : H \cap K] = |H| / |H \cap K|$ ([[grp.cosets.lagrange]]).

*Part 3.* If $HK$ is a subgroup, its left cosets of $K$ are the $xK$ with $x \in HK$. Each meets $H$: write $x = hk$, so that $xK = hK \ni h$. And every coset that meets $H$ lies in $HK$. So the cosets of $K$ in $HK$ are exactly the cosets of part 1, and $[HK : K] = [H : H \cap K]$. $\blacksquare$

*Uses.* [[grp.cosets.coset-equality]], [[grp.cosets.coset]], [[grp.cosets.cosets-same-size]], [[grp.cosets.lagrange]].
*Packaging.* Direct. The proof does not use the product formula, and its part 2 is a proof of it.

<!-- unit: kind=proof id=grp.homs.diamond-indices.proof-count-pairs of=grp.homs.diamond-indices check=none -->
**Proof B of parts 2 and 3, for finite subgroups: count the pairs.**

*Idea.* Multiplication sends the $|H|\,|K|$ pairs $(h, k)$ onto $HK$, and every element of $HK$ is hit by the same number of pairs, namely $|H \cap K|$.

Let $H$ and $K$ be finite. Consider the map $\mu : H \times K \to HK$, $\mu(h, k) = hk$; it is onto by the definition of $HK$. Fix $x = h_0k_0 \in HK$. For $y \in H \cap K$ the pair $(h_0y,\ y^{-1}k_0)$ lies in $H \times K$ and has product $h_0yy^{-1}k_0 = x$; distinct $y$ give distinct first entries $h_0y$. Conversely, if $hk = x = h_0k_0$, put $y = h_0^{-1}h$. Then $y \in H$, and $y = k_0k^{-1} \in K$, so $y \in H \cap K$, with $h = h_0y$ and $k = y^{-1}k_0$. So the pairs with product $x$ are exactly the $|H \cap K|$ pairs $(h_0y, y^{-1}k_0)$ ([[grp.cosets.product-fibres]]). Counting the pairs of $H \times K$ once directly and once by their products gives $|H|\,|K| = |HK|\,|H \cap K|$, which is part 2. If $HK$ is a subgroup, then $[HK : K] = |HK| / |K| = |H| / |H \cap K| = [H : H \cap K]$ by Lagrange's theorem ([[grp.cosets.lagrange]]), which is part 3. $\blacksquare$

*Uses.* [[grp.cosets.product-fibres]], [[grp.cosets.lagrange]].
*Packaging.* Direct; a double count.

**Comparing the two proofs.** These are different ideas. Proof A matches cosets one for one, so it works for infinite groups and gives an explicit bijection: the map that, when $K$ is normal, is the isomorphism of the second isomorphism theorem. Proof B counts the fibres of multiplication $H \times K \to HK$ and gives only sizes, so it needs $H$ and $K$ finite and says nothing about which coset corresponds to which. Proof B's count is the one to remember when $HK$ is not a subgroup and only its size matters; Proof A's bijection is the one that becomes a group isomorphism when $K$ is normal.

## Examples and false neighbours

<!-- unit: kind=example id=grp.homs.eg-s4-modulo-v4 check=script -->
**Example (several subgroups of $S_4$ seen modulo $V_4$).** Keep $N = V_4 \trianglelefteq S_4$ as in the opening pair, and let $H$ vary. The theorem predicts $|HV_4/V_4| = |H| / |H \cap V_4|$, and the table confirms it.

| $H$ | $\lvert H \rvert$ | $H \cap V_4$ | $HV_4$ | $HV_4/V_4$ |
|---|---|---|---|---|
| copy of $S_3$ fixing $4$ | $6$ | $\lbrace e \rbrace$ | $S_4$ | order $6$, a copy of $S_3$ |
| $\langle (1\,2\,3\,4) \rangle$ | $4$ | $\lbrace e, (1\,3)(2\,4) \rbrace$ | $D = \langle (1\,2\,3\,4), (1\,3) \rangle$, order $8$ | order $2$ |
| $A_4$ | $12$ | $V_4$ | $A_4$ | order $3$, cyclic |
| $D$ | $8$ | $V_4$ | $D$ | order $2$ |

Three points stand out. First, $H = \langle (1\,2\,3\,4) \rangle$ is cyclic of order $4$, and its image in $S_4/V_4$ has order only $2$, because its square $(1\,3)(2\,4)$ is collapsed. Second, when $H$ contains $V_4$ the theorem says only that $H/V_4 \cong H/V_4$. It is the third isomorphism theorem ([[grp.homs.third-isomorphism]]) that describes such subgroups inside $S_4/V_4$. Third, the first row and the trivial intersection of $\langle (1\,2) \rangle$ with $V_4$ show the two hypotheses of part 3 of [[grp.homs.complement-copies-quotient]] at work. Both $S_3$ and $\langle (1\,2) \rangle$ meet $V_4$ only in $e$, so each is isomorphic to its image. Only $S_3$ satisfies $HV_4 = S_4$, and only $S_3$ is a copy of the whole quotient $S_4/V_4$, which has order $6$, while $\langle (1\,2) \rangle$ has order $2$.

<!-- unit: kind=example id=grp.homs.eg-dihedral-quotients check=script -->
**Example (quotients of dihedral groups read off from a subgroup).** In $D_n$, of order $2n$, let $r$ be a rotation of order $n$ and $s$ a reflection, so that $srs^{-1} = r^{-1}$ and $D_n = \lbrace r^k, sr^k : 0 \le k < n \rbrace$ ([[grp.zoo.dn]]).

- The rotations $R = \langle r \rangle$ form a subgroup of index $2$, hence a normal one ([[grp.cosets.index-two-normal]]). The subgroup $\langle s \rangle = \lbrace e, s \rbrace$ meets $R$ only in $e$, and $\langle s \rangle R$ has $2 \cdot n = 2n$ elements, so it is $D_n$. By [[grp.homs.complement-copies-quotient]], $D_n/R \cong \langle s \rangle$, cyclic of order $2$.
- In $D_6$ (order $12$), let $N = \langle r^2 \rangle = \lbrace e, r^2, r^4 \rbrace$. It is normal, because conjugation by $s$ sends $r^2$ to $r^{-2} = r^4 \in N$ and conjugation by $r$ fixes it. Let $H = \lbrace e, r^3, s, r^3 s \rbrace$. The rotation $r^3$ commutes with $s$, since $sr^3s^{-1} = r^{-3} = r^3$, and $r^3, s, r^3 s$ all have order $2$. So $H$ is a subgroup, a copy of $V_4$. It meets $N$ only in $e$, and $|HN| = 4 \cdot 3 = 12$ by [[grp.homs.diamond-indices]], so $HN = D_6$. Hence $D_6/\langle r^2 \rangle \cong H \cong V_4$, with no multiplication table of cosets written down.

<!-- unit: kind=example id=grp.homs.eg-gcd-and-lcm check=script -->
**Example (the diamond in $\mathbb{Z}$ gives $\gcd \cdot \operatorname{lcm} = ab$).** Let $a, b$ be positive integers. Every subgroup of $\mathbb{Z}$ is $c\mathbb{Z}$ for a unique $c \ge 0$ ([[grp.foundations.subgroups-of-cyclic]]).

- $a\mathbb{Z} + b\mathbb{Z}$ is a subgroup, say $d\mathbb{Z}$ with $d > 0$. It contains $a$ and $b$, so $d$ divides both. Any common divisor of $a$ and $b$ divides every $ax + by$, in particular $d$. So $d = \gcd(a, b)$.
- $a\mathbb{Z} \cap b\mathbb{Z}$ is a subgroup, say $m\mathbb{Z}$ with $m > 0$ (it contains $ab$). Its elements are the common multiples of $a$ and $b$, and each of them is a multiple of $m$. So $m = \operatorname{lcm}(a, b)$.

Every subgroup of $\mathbb{Z}$ is normal, so the theorem applies with $H = a\mathbb{Z}$ and $N = b\mathbb{Z}$:

$$d\mathbb{Z}/b\mathbb{Z} \;\cong\; a\mathbb{Z}/m\mathbb{Z} .$$

The left side has $b/d$ elements (the cosets of $0, d, 2d, \dots, b - d$), and the right side has $m/a$. So $b/d = m/a$, that is

$$\gcd(a, b)\cdot \operatorname{lcm}(a, b) = ab ,$$

proved without factorising into primes. For $a = 12$, $b = 18$: $d = 6$, $m = 36$, and $18/6 = 3 = 36/12$.

<!-- unit: kind=example id=grp.homs.eg-quotients-are-not-fractions check=script -->
**Example (quotients are not fractions).** Written as

$$\frac{HN}{N} \cong \frac{H}{H \cap N}, \qquad \frac{HK}{K} \cong H \ \text{ when } H \cap K = \lbrace e \rbrace, \qquad \frac{G/N}{M/N} \cong \frac{G}{M} \ \text{ when } N \le M ,$$

the second and third isomorphism theorems ([[grp.homs.third-isomorphism]] is the third) look like rules for cancelling fractions. That is a fair way to remember them. But each cancellation needs hypotheses that fractions do not: normality, so that the quotients exist; a trivial intersection for the middle rule ([[grp.homs.false-hn-over-n-is-h]]); and containment for the third. Other rules of arithmetic do not carry over at all. Here are three that fail, all in $G = C_4 \times C_2 = \langle a \rangle \times \langle b \rangle$, with $a$ of order $4$, $b$ of order $2$, and $G$ abelian, so every subgroup is normal.

1. *"Equal quotients have equal denominators": if $G/H \cong G/K$ then $H \cong K$.* False: $H = \langle a \rangle$ is cyclic of order $4$, while $K = \langle a^2, b \rangle$ has three elements of order $2$ and so is a copy of $V_4$. Both have index $2$, so both quotients have order $2$ and are isomorphic.
2. *"Equal denominators give equal quotients": if $H \cong K$ then $G/H \cong G/K$.* False: $\langle a^2 \rangle$ and $\langle b \rangle$ both have order $2$. In $G/\langle a^2 \rangle$ every element has order at most $2$, so it is a copy of $V_4$. In $G/\langle b \rangle$ the coset of $a$ has order $4$, so it is cyclic of order $4$.
3. *"Cross-multiplying": if $N \cong N'$ and $G/N \cong G'/N'$ then $G \cong G'$.* False: $C_4$ and $V_4$ each have a subgroup of order $2$ with quotient of order $2$, and $C_4 \not\cong V_4$. A group is not determined by a normal subgroup and the quotient.

The other side of the diamond, $HN/H \cong N/(H \cap N)$, is a fourth tempting cancellation that fails: [[grp.homs.false-diamond-other-side]].

<!-- unit: kind=false-statement id=grp.homs.false-product-of-subgroups-is-subgroup check=script -->
**False: "for any two subgroups $H$ and $N$ of $G$, the set $HN$ is a subgroup", so that the second isomorphism theorem would need no normality.**

*Why it is tempting.* In an abelian group it is true, and $HN$ looks like the smallest subgroup containing $H$ and $N$. Part 1 of [[grp.homs.second-isomorphism]] even calls it that.

*Witness.* In $S_3$ let $H = \langle (1\,2) \rangle$ and $N = \langle (1\,3) \rangle$. Then

$$HN = \lbrace e,\ (1\,2),\ (1\,3),\ (1\,2)(1\,3) \rbrace = \lbrace e,\ (1\,2),\ (1\,3),\ (1\,3\,2) \rbrace ,$$

which has $4$ elements. Since $4$ does not divide $6$, it is not a subgroup ([[grp.cosets.lagrange]]); concretely, $(1\,3)(1\,2) = (1\,2\,3) \notin HN$. No smaller group is a witness, because groups of order less than $6$ are abelian. (This is the same witness as [[grp.cosets.false-product-is-subgroup]], read against the second isomorphism theorem.)

*Where the argument fails.* Part 1 of Proof B rewrites $(hn)(h'n') = (hh')(h'^{-1}nh')n'$ and needs $h'^{-1}nh' \in N$. With $h' = (1\,2)$ and $n = (1\,3)$ the conjugate is $(2\,3)$, which is not in $N$. What survives is [[grp.homs.diamond-indices]]: $HN$ is still the union of $[H : H \cap N] = 2$ cosets of $N$, namely $N$ and $(1\,2)N$.

<!-- unit: kind=false-statement id=grp.homs.false-hn-over-n-is-h check=script -->
**False: "for $H \le G$ and $N \trianglelefteq G$, $\ HN/N \cong H$."**

*Why it is tempting.* It is the corollary [[grp.homs.complement-copies-quotient]] with its hypothesis forgotten, and it is the fraction rule "cancel $N$".

*Witness.* Let $G = H = C_4 = \langle a \rangle$ and $N = \langle a^2 \rangle$, of order $2$. Then $HN = G$, and $HN/N$ has $4/2 = 2$ elements, while $H$ has $4$.

*Where the argument fails.* Proof A of the corollary sends each coset of $N$ in $HN$ to "its" element of $H$. Here the coset $N = \lbrace e, a^2 \rbrace$ contains two elements of $H$, so the rule does not define a map. The step "if $hN = h'N$ then $h = h'$" used $h^{-1}h' \in H \cap N = \lbrace e \rbrace$, and here $H \cap N = \langle a^2 \rangle$. What is true is $HN/N \cong H/(H \cap N) = C_4/\langle a^2 \rangle$. For finite groups, $HN/N \cong H$ forces $|H \cap N| = 1$ by counting; for infinite groups it does not (Exercise 14).

<!-- unit: kind=false-statement id=grp.homs.false-diamond-other-side check=script -->
**False: "for $H \le G$ and $N \trianglelefteq G$, also $HN/H \cong N/(H \cap N)$", the other pair of opposite sides of the diamond.**

*Why it is tempting.* The diamond looks symmetric, and the indices do match: by [[grp.homs.diamond-indices]] with the roles of the two subgroups exchanged, $HN = NH$ is the union of $[N : N \cap H]$ left cosets of $H$, so $[HN : H] = [N : H \cap N]$.

*Witness.* In $S_3$ let $H = \langle (1\,2) \rangle$ and $N = A_3 = \langle (1\,2\,3) \rangle$. Then $HN = S_3$ and $H \cap N = \lbrace e \rbrace$, and both indices are $3$. But $H$ is not normal in $S_3$, and the left cosets of $H$ cannot be multiplied: $(1\,3)H = (1\,2\,3)H = \lbrace (1\,3), (1\,2\,3) \rbrace$, yet multiplying on the right by $(1\,3)$ gives $(1\,3)(1\,3) = e$ and $(1\,2\,3)(1\,3) = (2\,3)$, which lie in the different cosets $H$ and $(2\,3)H$. So $HN/H$ is not a group, and there is nothing to be isomorphic to the group $N/(H \cap N)$ of order $3$.

*Where the argument fails.* Exchanging the roles of $H$ and $N$ in either proof needs $H$ to be normalised by $N$: Proof A projects onto $G/H$, and Proof B moves elements of $H$ past elements of $N$. Here $(1\,2\,3)(1\,2)(1\,2\,3)^{-1} = (2\,3) \notin H$. When both $H$ and $N$ are normal, the theorem applies on both pairs of opposite sides.
