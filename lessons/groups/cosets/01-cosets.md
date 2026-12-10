---
id: lesson.grp.cosets.cosets
title: Left and right cosets
cluster: grp.cosets
state: draft
assumes:
  - id: grp.foundations.group
    reason: Every proof multiplies by inverses and regroups products, using the axioms of a group; the proof of the factorisation through a transversal and the solution of Exercise 13(c) cancel a common factor.
  - id: grp.foundations.subgroup
    reason: Proof A of the partition uses exactly the three conditions defining a subgroup (identity, products, inverses) for the three properties of an equivalence relation; the characterisation of cosets uses the one-step subgroup test.
  - id: grp.foundations.inverse-of-product
    reason: The bijection between left and right cosets rests on (gh)^{-1} = h^{-1} g^{-1}, and the find-the-flaw exercise turns on getting this identity wrong.
  - id: grp.order.equivalence-and-partition
    reason: Proof A of the partition theorem obtains the partition as the set of classes of an equivalence relation.
  - id: grp.foundations.finite-subgroup-test
    reason: The solution of Exercise 10(c) uses that a finite non-empty subset closed under products is a subgroup; the false statement on translates of a submonoid uses it twice, to say why the statement is tempting and to show that a witness must be infinite.
  - id: grp.foundations.commuting-powers
    reason: The solution of Exercise 16 uses (xy)^n = x^n y^n for commuting x and y.
  - id: grp.foundations.conjugate-power
    reason: The example of cosets in D_4 and the solution of Exercise 17 turn s r s^{-1} = r^{-1} into s r^k s^{-1} = r^{-k}, that is, s r^k = r^{-k} s.
  - id: grp.zoo.d4
    reason: The solution of Exercise 15 takes the list of the ten subgroups of D_4 as known.
  - id: grp.homs.homomorphism
    reason: The example of matrices of a fixed determinant and the solution of Exercise 16 read a coset as the set of elements with a given image under a homomorphism; no proof on the default route uses it.
  - id: grp.actions.orbits-partition
    reason: The extra Proof C of the partition theorem treats the left cosets as the orbits of an action (grp.actions.action) and uses that orbits partition the set; Proofs A and B do not use it.
  - id: grp.actions.action
    reason: The extra Proof C of the partition theorem checks that h·g = g h^{-1} satisfies the axioms of a left action before taking its orbits; Proofs A and B do not use it.
  - id: grp.foundations.exponent-two-abelian
    reason: The remark in the false statement on gH = Hg that no group of order at most 5 gives a witness uses that a group in which every element squares to e is abelian, for the groups of order 4 without an element of order 4.
techniques: [tech.turn-coset-equality-into-membership, tech.check-well-definedness, tech.partition-and-compare-sizes, tech.fibres-are-cosets, tech.act-on-itself-by-translation, tech.search-the-small-groups-first, tech.drop-a-hypothesis, tech.tabulate-and-guess]
connections:
  - from: grp.cosets.coset
    rel: specialises
    to: grp.actions.orbits-partition
    reason: Let H act on G by h·g = g h^{-1}; the orbit of g is gH, so the partition of G into left cosets is the partition of a set into orbits (Proof C).
  - from: grp.cosets.lagrange
    rel: uses
    to: grp.cosets.coset
    reason: Lagrange's theorem combines the partition of G into left cosets with the fact that every coset has |H| elements.
  - from: grp.cosets.lagrange
    rel: uses
    to: grp.cosets.cosets-same-size
    reason: Each block of the partition into left cosets is shown to have |H| elements by the bijection h -> gh.
  - from: grp.cosets.index
    rel: uses
    to: grp.cosets.left-right-bijection
    reason: The index is defined as the number of left cosets, and the bijection gH -> H g^{-1} shows that counting right cosets gives the same number.
  - from: grp.cosets.coset-equality
    rel: same-idea-as
    to: grp.homs.first-isomorphism
    reason: For a homomorphism f with kernel K, f(a) = f(b) holds exactly when a^{-1} b lies in K, which by the criterion is aK = bK; so the fibres of f are the left cosets of K, and the first isomorphism theorem is built on this.
  - from: grp.cosets.left-right-bijection
    rel: contrasts-with
    to: grp.cosets.false-gh-to-hg-well-defined
    reason: Inversion carries gH onto H g^{-1} for every subgroup, whereas the rule gH -> Hg is a map exactly when Hg does not depend on which representative g of gH is used; for H = {e,(1 2)} in S_3 it does depend on it.
  - from: grp.cosets.normal-subgroup
    rel: uses
    to: grp.cosets.coset-equality
    reason: One of the equivalent descriptions of a normal subgroup N is that gN = Ng for every g; comparing the criteria aN = bN iff a^{-1}b in N and Na = Nb iff ab^{-1} in N is how the descriptions are related.
checks:
  scripts: [checks/cosets.py]
  attack: {date: 2026-12-05, objections: 16, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 11 changed units, the assumes and the Connections section"}
---

# Left and right cosets

Throughout, $G$ is a group with identity $e$, written multiplicatively, and $H$ is a subgroup of $G$, written $H \le G$ ([[grp.foundations.subgroup]]). The integers and the integers modulo $n$ are written additively, with cosets $a + H$. Permutations compose from right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$, so $(1\,3)(1\,2) = (1\,2\,3)$ and $(1\,2)(1\,3) = (1\,3\,2)$.

## Two cases first

<!-- unit: kind=pair id=grp.cosets.pair-residues-and-s3 check=attacked,script -->
**Two groups cut into pieces by a subgroup.**

*Case 1: the integers and the multiples of $3$.* Let $H = 3\mathbb{Z}$, the set of multiples of $3$, a subgroup of $\mathbb{Z}$ under addition. Shift $H$ by each integer $a$, writing $a + H = \lbrace a + h : h \in H \rbrace$. Only three different sets arise:

$$\begin{aligned} 0 + H &= \lbrace \dots, -6, -3, 0, 3, 6, \dots \rbrace, \\ 1 + H &= \lbrace \dots, -5, -2, 1, 4, 7, \dots \rbrace, \\ 2 + H &= \lbrace \dots, -4, -1, 2, 5, 8, \dots \rbrace . \end{aligned}$$

Every integer lies in exactly one of them, according to its remainder on division by $3$. Shifting by $a$ and shifting by $b$ give the same set exactly when $b - a$ is a multiple of $3$: for instance $1 + H = 4 + H = -2 + H$. Each set is a copy of $H$ moved along the line, matched with $H$ by $x \mapsto x + a$.

*Case 2: the permutations of three objects and one transposition.* Let $G = S_3$ and $H = \lbrace e, (1\,2) \rbrace$. Multiply $H$ by each element $g$ on the left, writing $gH = \lbrace gh : h \in H \rbrace$, and also on the right, writing $Hg = \lbrace hg : h \in H \rbrace$. Using $(1\,3)(1\,2) = (1\,2\,3)$, $(2\,3)(1\,2) = (1\,3\,2)$, $(1\,2)(1\,3) = (1\,3\,2)$ and $(1\,2)(2\,3) = (1\,2\,3)$:

| Multiplying $H$ by | on the left gives | on the right gives |
|---|---|---|
| $e$ or $(1\,2)$ | $\lbrace e, (1\,2) \rbrace$ | $\lbrace e, (1\,2) \rbrace$ |
| $(1\,3)$ | $\lbrace (1\,3), (1\,2\,3) \rbrace$ | $\lbrace (1\,3), (1\,3\,2) \rbrace$ |
| $(2\,3)$ | $\lbrace (2\,3), (1\,3\,2) \rbrace$ | $\lbrace (2\,3), (1\,2\,3) \rbrace$ |

The rest of each column repeats these: $(1\,2\,3)H = (1\,3)H$, $(1\,3\,2)H = (2\,3)H$, $H(1\,2\,3) = H(2\,3)$ and $H(1\,3\,2) = H(1\,3)$.

**Prompt.** In each case, do the sets obtained cover the group? Can two of them overlap without being equal? How large is each? In Case 2, compare the column of left products with the column of right products: are they the same family of sets? Is there a rule that turns one column into the other?

<details>
<summary>What the two cases share</summary>

In both cases the shifted copies of $H$ cover the group, two of them are either equal or disjoint, and each has as many elements as $H$. So the group is cut into pieces of equal size, and each piece is named by any one of its elements.

In Case 2 the left family and the right family are different: $\lbrace (1\,3), (1\,2\,3) \rbrace$ is a left piece and not a right piece. But both families cut $S_3$ into three pieces of size $2$, and a rule turns one into the other: replace every element of a left piece by its inverse. The inverse of $(1\,2\,3)$ is $(1\,3\,2)$, and transpositions are their own inverses, so $\lbrace (1\,3), (1\,2\,3) \rbrace$ becomes $\lbrace (1\,3), (1\,3\,2) \rbrace$ and $\lbrace (2\,3), (1\,3\,2) \rbrace$ becomes $\lbrace (2\,3), (1\,2\,3) \rbrace$. In Case 1 the group is abelian, $a + H = H + a$, and the question of sides does not arise.

</details>

## Statements

<!-- unit: kind=definition id=grp.cosets.set-product check=attacked -->
**Definition (products and inverses of subsets).** For subsets $S$ and $T$ of $G$ and an element $a \in G$, put

$$ST = \lbrace st : s \in S,\ t \in T \rbrace, \qquad aS = \lbrace as : s \in S \rbrace, \qquad Sa = \lbrace sa : s \in S \rbrace, \qquad S^{-1} = \lbrace s^{-1} : s \in S \rbrace .$$

So $aS = \lbrace a \rbrace S$ and $Sa = S \lbrace a \rbrace$. More generally, for subsets $S_1, \dots, S_n$, the set $S_1 S_2 \cdots S_n$ consists of all products $s_1 s_2 \cdots s_n$ with $s_i \in S_i$. If $S$ or $T$ is empty, so is $ST$. In additive notation these are $S + T$, $a + S$ and $-S$.

*A warning on notation.* The set $SS$ contains every product $st$ of two elements of $S$, equal or not, so it is in general larger than the set $\lbrace s^2 : s \in S \rbrace$ of squares ([[grp.cosets.false-squares-are-the-product-set]]). Some authors write $S^2$ for one and some for the other. This library does not write $S^k$ for a subset $S$ at all: it writes $SS$, $SSS$ and so on for set products, and $\lbrace s^k : s \in S \rbrace$ for the set of powers. Likewise $S^{-1}$ is the set of inverses, not an inverse for the product of sets: $S S^{-1}$ is usually not $\lbrace e \rbrace$.

<!-- unit: kind=theorem id=grp.cosets.set-product-laws check=attacked -->
**Proposition (rules for products of subsets).** Let $S, T, U$ be subsets of $G$ and $a, b \in G$.

1. *Associativity.* $(ST)U = S(TU)$; both equal the set of all products $stu$ with $s \in S$, $t \in T$, $u \in U$. In particular $(ab)S = a(bS)$, $(Sa)b = S(ab)$ and $(aS)b = a(Sb)$, so these may be written without brackets.
2. *Identity.* $eS = S = Se$.
3. *Inverses.* $(ST)^{-1} = T^{-1} S^{-1}$, and $(S^{-1})^{-1} = S$.
4. *Translation is invertible.* $a^{-1}(aS) = S$. Hence $aS = aT$ if and only if $S = T$, and $aS \subseteq aT$ if and only if $S \subseteq T$; the same holds with $a$ on the right.
5. *Subgroups absorb their elements.* If $H \le G$ and $h \in H$, then $hH = H = Hh$. Moreover $HH = H$ and $H^{-1} = H$.

<!-- unit: kind=theorem id=grp.cosets.coset check=attacked -->
**Definition and theorem (cosets).** Let $H \le G$ and $g \in G$. The *left coset* of $H$ containing $g$ is $gH = \lbrace gh : h \in H \rbrace$, and the *right coset* is $Hg = \lbrace hg : h \in H \rbrace$. An element $g$ is a *representative* of the coset $gH$ (of the coset $Hg$). Since $g = ge = eg$, each coset contains its representative.

The left cosets of $H$ partition $G$: every element of $G$ lies in some left coset, and two left cosets are either equal or disjoint. The same holds for the right cosets.

<!-- unit: kind=theorem id=grp.cosets.coset-equality check=attacked -->
**Proposition (when two cosets are equal).** Let $H \le G$ and $a, b \in G$. The following are equivalent:

(i) $aH = bH$; (ii) $a^{-1} b \in H$; (iii) $b \in aH$; (iv) $a \in bH$.

For right cosets the following are equivalent: $Ha = Hb$; $a b^{-1} \in H$; $b \in Ha$; $a \in Hb$.

In particular every element of a coset is a representative of it: if $b \in aH$ then $bH = aH$. Note that the inverse goes on the left for left cosets and on the right for right cosets.

<!-- unit: kind=theorem id=grp.cosets.cosets-same-size check=attacked -->
**Proposition (all cosets have the size of $H$).** Let $H \le G$ and $g \in G$. The map $h \mapsto gh$ is a bijection from $H$ to $gH$, and $h \mapsto hg$ is a bijection from $H$ to $Hg$. So every left coset and every right coset has as many elements as $H$; when $H$ is finite, $|gH| = |Hg| = |H|$.

<!-- unit: kind=definition id=grp.cosets.coset-space check=attacked -->
**Definition (the sets of cosets).** For $H \le G$:

- $G/H$ is the set of left cosets of $H$ in $G$, and $H\backslash G$ is the set of right cosets. These are sets whose elements are subsets of $G$. (When $H$ is normal, $G/H$ is also made into a group, in [[grp.cosets.quotient-group]]; here it is only a set.)
- The number of left cosets, $|G/H|$, is the *index* $[G:H]$ of $H$ in $G$; it may be infinite. It is studied in [[grp.cosets.index]]. By [[grp.cosets.left-right-bijection]] below, $|G/H| = |H\backslash G|$, so counting right cosets gives the same number. When $G$ is finite, $[G:H] = |G|/|H|$; that is Lagrange's theorem ([[grp.cosets.lagrange]]).
- For a non-empty subset $X$ of $G$, $X/H = \lbrace xH : x \in X \rbrace$ is the set of left cosets of $H$ that meet $X$, and $|X/H|$ is their number. If $X$ is a union of left cosets of $H$ (equivalently, $XH = X$), then $X/H$ is exactly the set of left cosets contained in $X$, and $X$ is the disjoint union of them. The typical case is a product set $X = KH$ for another subgroup $K$, which is a union of left cosets of $H$ whether or not it is a subgroup ([[grp.cosets.product-formula]]).

<!-- unit: kind=theorem id=grp.cosets.left-right-bijection check=attacked -->
**Proposition (left and right cosets correspond under inversion).** Let $H \le G$. For every $g \in G$,

$$(gH)^{-1} = H g^{-1} .$$

So the rule $C \mapsto C^{-1}$ is a bijection from $G/H$ to $H\backslash G$, sending $gH$ to $Hg^{-1}$. In particular $H$ has as many left cosets as right cosets, as cardinals, whether or not $G$ is finite.

<!-- unit: kind=definition id=grp.cosets.transversal check=attacked -->
**Definition and proposition (transversals).** A *left transversal* of $H$ in $G$ is a subset $T$ of $G$ containing exactly one element of each left coset of $H$. A *right transversal* contains exactly one element of each right coset. It is customary, though not required, to choose $e$ itself from the coset $H$, so that $e \in T$. For any left transversal $T$, listing the left cosets as $tH$ with $t$ running through $T$ lists each coset exactly once.

For a subset $T$ of $G$, the following are equivalent:

(i) $T$ is a left transversal of $H$;
(ii) every $g \in G$ can be written as $g = th$ with $t \in T$ and $h \in H$, in exactly one way.

The rule $t \mapsto tH$ is then a bijection from $T$ to $G/H$. Likewise $T$ is a right transversal exactly when every $g$ is $ht$ in exactly one way. A left transversal exists for every subgroup: choose one element from each left coset (for infinitely many cosets this choice uses the axiom of choice).

<!-- unit: kind=theorem id=grp.cosets.cosets-characterised check=attacked -->
**Proposition (which subsets are cosets).** Let $H \le G$ and $g \in G$.

1. The left coset $gH$ is a subgroup of $G$ if and only if $g \in H$, and then $gH = H$.
2. For a non-empty subset $S$ of $G$ the following are equivalent: (i) $S$ is a left coset of some subgroup; (ii) $S$ is a right coset of some subgroup; (iii) $a b^{-1} c \in S$ for all $a, b, c \in S$. In that case, for any $s \in S$, the only subgroup of which $S$ is a left coset is $s^{-1} S$, and $S = s(s^{-1}S)$; the only subgroup of which $S$ is a right coset is $S s^{-1}$, which equals $s (s^{-1} S) s^{-1}$.

So the cosets of subgroups, left or right, are exactly the non-empty subsets closed under $(a, b, c) \mapsto a b^{-1} c$. Every left coset of one subgroup is a right coset of a subgroup, possibly a different one, and every right coset of one subgroup is a left coset of a subgroup.

## Proofs

<!-- unit: kind=proof id=grp.cosets.set-product-laws.proof-unwind-the-definitions of=grp.cosets.set-product-laws check=attacked -->
**Proof of the rules for products of subsets.**

*Idea.* Each rule is the corresponding rule for elements, applied to every element of the sets at once.

*1.* An element of $(ST)U$ is $xu$ with $x \in ST$ and $u \in U$, and $x = st$ with $s \in S$, $t \in T$; so it is $(st)u$. An element of $S(TU)$ is $s(tu)$ with $s, t, u$ in $S, T, U$. By associativity in $G$, $(st)u = s(tu)$, so both sets are the set of all products $stu$. Taking $S = \lbrace a \rbrace$ and $T = \lbrace b \rbrace$ gives $(ab)U = a(bU)$; the other two special cases are taken in the same way.

*2.* $eS = \lbrace es : s \in S \rbrace = \lbrace s : s \in S \rbrace = S$, and likewise $Se = S$.

*3.* $(ST)^{-1} = \lbrace (st)^{-1} \rbrace = \lbrace t^{-1} s^{-1} \rbrace$, by the rule for the inverse of a product ([[grp.foundations.inverse-of-product]]), and this is $T^{-1} S^{-1}$. Also $(s^{-1})^{-1} = s$, so $(S^{-1})^{-1} = S$.

*4.* By 1 and 2, $a^{-1}(aS) = (a^{-1}a)S = eS = S$. If $aS = aT$, multiplying both sets by $a^{-1}$ on the left gives $S = T$. If $S \subseteq T$ then $aS \subseteq aT$, because each $as$ with $s \in S$ is $at$ with $t = s \in T$. Applying this to $a^{-1}$ turns $aS \subseteq aT$ into $S \subseteq T$. The case with $a$ on the right is the mirror image.

*5.* Let $h \in H$. Every element $hk$ of $hH$ lies in $H$, since $H$ is closed under products. Conversely every $k \in H$ is $h(h^{-1}k)$ with $h^{-1}k \in H$, since $H$ contains inverses and products, so $k \in hH$. Hence $hH = H$; the proof of $Hh = H$ is the mirror image. Next, $HH \subseteq H$ by closure, and $H = eH \subseteq HH$ because $e \in H$. Finally $H^{-1} \subseteq H$ because $H$ contains inverses, and every $k \in H$ is $(k^{-1})^{-1}$ with $k^{-1} \in H$, so $H \subseteq H^{-1}$. $\blacksquare$

*Uses.* [[grp.foundations.group]], [[grp.foundations.inverse-of-product]], [[grp.foundations.subgroup]].
*Packaging.* Direct; each identity of sets is shown by comparing elements.

<!-- unit: kind=proof id=grp.cosets.coset.proof-equivalence-relation of=grp.cosets.coset check=attacked -->
**Proof A that the cosets partition $G$: an equivalence relation.**

*Idea.* Call $a$ and $b$ related when $a^{-1} b \in H$. The three properties of an equivalence relation come one each from the three conditions defining a subgroup, and the class of $a$ is $aH$.

Define $a \sim b$ to mean $a^{-1} b \in H$.

*Reflexive.* $a^{-1} a = e \in H$, because a subgroup contains the identity. So $a \sim a$.

*Symmetric.* If $a^{-1} b \in H$, then its inverse $(a^{-1} b)^{-1} = b^{-1} a$ lies in $H$, because a subgroup contains inverses ([[grp.foundations.inverse-of-product]] gives the inverse). So $b \sim a$.

*Transitive.* If $a^{-1} b \in H$ and $b^{-1} c \in H$, their product $(a^{-1} b)(b^{-1} c) = a^{-1} c$ lies in $H$, because a subgroup is closed under products. So $a \sim c$.

*The classes.* The class of $a$ is $\lbrace b \in G : a^{-1} b \in H \rbrace$. For $b \in G$, $a^{-1} b = h$ with $h \in H$ holds exactly when $b = ah$ with $h \in H$, that is, when $b \in aH$. So the class of $a$ is $aH$.

The classes of an equivalence relation partition the set on which it is defined ([[grp.order.equivalence-and-partition]]), so the left cosets partition $G$. For right cosets, define $a \approx b$ to mean $b a^{-1} \in H$; the same three steps, with products taken in the other order, show that $\approx$ is an equivalence relation whose class of $a$ is $Ha$. $\blacksquare$

*Uses.* [[grp.foundations.subgroup]], [[grp.foundations.inverse-of-product]], [[grp.order.equivalence-and-partition]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.cosets.coset.proof-overlapping-cosets-coincide of=grp.cosets.coset check=attacked -->
**Proof B: two cosets that meet are equal.**

*Idea.* If $aH$ and $bH$ share an element, then $a$ is $b$ times an element of $H$, and that element is absorbed into $H$.

Every $g \in G$ lies in the left coset $gH$, because $g = ge$ and $e \in H$. So the left cosets cover $G$.

Suppose $aH$ and $bH$ have an element $x$ in common, say $x = ah = bk$ with $h, k \in H$. Multiplying $ah = bk$ on the right by $h^{-1}$ gives $a = b k h^{-1}$, and $k h^{-1} \in H$ because $H$ contains inverses and products. So

$$aH = (b\, k h^{-1}) H = b\, (k h^{-1} H) = bH,$$

by associativity of set products and because $H$ absorbs its own elements ([[grp.cosets.set-product-laws]], rules 1 and 5). So two left cosets are equal or disjoint. For right cosets, $x = ha = kb$ gives $a = h^{-1} k b$, and $Ha = H h^{-1} k\, b = Hb$ in the same way. $\blacksquare$

*Uses.* [[grp.cosets.set-product-laws]], [[grp.foundations.subgroup]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.cosets.coset.proof-orbits-of-right-multiplication of=grp.cosets.coset check=attacked -->
**Proof C (in the language of actions): the cosets are orbits.**

*Idea.* Let $H$ move the elements of $G$ by multiplying them on the right. The orbits of this action are the left cosets, and the orbits of any action partition the set acted on.

For $h \in H$ and $g \in G$ put $h \cdot g = g h^{-1}$. This is a left action of $H$ on the set $G$: $e \cdot g = g$, and

$$h_1 \cdot (h_2 \cdot g) = (g h_2^{-1}) h_1^{-1} = g (h_1 h_2)^{-1} = (h_1 h_2) \cdot g ,$$

using $(h_1 h_2)^{-1} = h_2^{-1} h_1^{-1}$. The inverse in the definition is there to make this hold: with $h \cdot g = gh$ the two sides would be $g h_2 h_1$ and $g h_1 h_2$. The orbit of $g$ is $\lbrace g h^{-1} : h \in H \rbrace = g H^{-1} = gH$, since $H^{-1} = H$ ([[grp.cosets.set-product-laws]], rule 5). The orbits of an action partition the set ([[grp.actions.orbits-partition]]), so the left cosets partition $G$. For right cosets, let $H$ act by $h \cdot g = hg$; the orbit of $g$ is $Hg$. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.actions.orbits-partition]], [[grp.cosets.set-product-laws]], [[grp.foundations.inverse-of-product]].
*Packaging.* Direct; a reduction to a theorem about actions.

**Comparing the three proofs.** All three rest on one computation: if $a$ and $b$ differ by an element of $H$ on the right, then so do $b$ and $a$, and differences compose. By the standard of this library they are one idea in three packagings, not three ideas.

- Proof A shows which property of $H$ is used where: the identity gives reflexivity, inverses give symmetry, closure under products gives transitivity. Drop one and the corresponding property fails; [[grp.cosets.false-translates-of-any-subset-partition]] and [[grp.cosets.false-translates-of-a-submonoid-partition]] show what then goes wrong. Proof A also produces the criterion $aH = bH \iff a^{-1} b \in H$ as a by-product, since both say that $a$ and $b$ lie in one class.
- Proof B is the shortest and names no relation. It hides the role of each axiom inside the single step $k h^{-1} \in H$.
- Proof C uses the most, the theory of actions, and generalises furthest: the orbits of any group acting on any set partition it. It explains why the right cosets arise from multiplying on the left and the left cosets from multiplying on the right.

<!-- unit: kind=proof id=grp.cosets.coset-equality.proof-absorb-into-h of=grp.cosets.coset-equality check=attacked -->
**Proof of the criterion for equal cosets.**

*Idea.* If $a^{-1} b = h$ lies in $H$, then $b = ah$, and $h$ disappears into $H$: $bH = a(hH) = aH$.

*(ii) implies (i).* Put $h = a^{-1} b \in H$. Then $b = ah$, so $bH = (ah)H = a(hH) = aH$, by rules 1 and 5 of [[grp.cosets.set-product-laws]].

*(i) implies (iii).* $b = be \in bH = aH$.

*(iii) implies (ii).* If $b = ah$ with $h \in H$, then $a^{-1} b = h \in H$.

*(ii) is equivalent to (iv).* $a^{-1} b \in H$ holds exactly when its inverse $b^{-1} a$ lies in $H$, because $H$ contains the inverse of each of its elements. By the equivalence of (ii) and (iii) with $a$ and $b$ exchanged, $b^{-1} a \in H$ holds exactly when $a \in bH$.

*Right cosets.* If $k = a b^{-1} \in H$ then $a = kb$, so $Ha = H(kb) = (Hk)b = Hb$. If $Ha = Hb$ then $b = eb \in Hb = Ha$. If $b = ha$ with $h \in H$ then $a b^{-1} = a a^{-1} h^{-1} = h^{-1} \in H$. Finally $a \in Hb$ means $a = kb$ for some $k \in H$, that is, $a b^{-1} \in H$. $\blacksquare$

*Uses.* [[grp.cosets.set-product-laws]], [[grp.foundations.subgroup]].
*Packaging.* Direct; a cycle of implications.

<!-- unit: kind=proof id=grp.cosets.cosets-same-size.proof-translation-is-a-bijection of=grp.cosets.cosets-same-size check=attacked -->
**Proof that every coset has the size of $H$.**

*Idea.* Multiplying by $g^{-1}$ undoes multiplying by $g$.

Let $\lambda \colon H \to gH$ be $\lambda(h) = gh$, and $\mu \colon gH \to H$ be $\mu(x) = g^{-1} x$. The map $\mu$ does land in $H$: every $x \in gH$ is $gh$ for some $h \in H$, and $g^{-1}(gh) = h$. For $h \in H$, $\mu(\lambda(h)) = g^{-1} g h = h$; for $x \in gH$, $\lambda(\mu(x)) = g g^{-1} x = x$. So $\lambda$ and $\mu$ are inverse to each other, and $\lambda$ is a bijection. For right cosets use $h \mapsto hg$ and $x \mapsto x g^{-1}$. $\blacksquare$

*Uses.* [[grp.foundations.group]].
*Packaging.* Direct: an explicit inverse.

<!-- unit: kind=proof id=grp.cosets.left-right-bijection.proof-inversion-swaps-sides of=grp.cosets.left-right-bijection check=attacked -->
**Proof A of the correspondence: inversion of sets.**

*Idea.* Inverting a product reverses its factors, so inverting every element of $gH$ produces $H^{-1} g^{-1} = H g^{-1}$. The rule is defined on sets, so there is no representative to worry about.

By rules 3 and 5 of [[grp.cosets.set-product-laws]],

$$(gH)^{-1} = H^{-1} g^{-1} = H g^{-1}, \qquad (Hg)^{-1} = g^{-1} H^{-1} = g^{-1} H .$$

So the rule $\iota(C) = C^{-1}$, applied to subsets of $G$, carries every left coset to a right coset and every right coset to a left coset. Since $(C^{-1})^{-1} = C$ (rule 3), the map $\iota$ from $G/H$ to $H\backslash G$ and the map $\iota$ from $H\backslash G$ to $G/H$ are inverse to each other. So both are bijections, and $|G/H| = |H\backslash G|$. The rule $\iota$ takes a set and returns a set; it never chooses a representative, so there is nothing to check for it to be well defined. $\blacksquare$

*Uses.* [[grp.cosets.set-product-laws]].
*Packaging.* Direct: a map that is its own inverse.

<!-- unit: kind=proof id=grp.cosets.left-right-bijection.proof-check-representatives of=grp.cosets.left-right-bijection check=attacked -->
**Proof B: define the map on representatives and check it.**

*Idea.* Try $aH \mapsto H a^{-1}$. Both "$aH = bH$" and "$H a^{-1} = H b^{-1}$" turn into the same membership, $a^{-1} b \in H$.

Define $\varphi(aH) = H a^{-1}$. By the criterion for left cosets and then the criterion for right cosets applied to the elements $a^{-1}$ and $b^{-1}$ ([[grp.cosets.coset-equality]]),

$$aH = bH \iff a^{-1} b \in H \iff a^{-1} (b^{-1})^{-1} \in H \iff H a^{-1} = H b^{-1} .$$

Read from left to right, this says that $\varphi$ is well defined: two names $a$, $b$ of one left coset give the same right coset. Read from right to left, it says that $\varphi$ is injective. Every right coset $Hc$ is $\varphi(c^{-1} H)$, so $\varphi$ is surjective. $\blacksquare$

*Uses.* [[grp.cosets.coset-equality]].
*Packaging.* Direct: a well-defined map, then injective and surjective.

**Comparing the two proofs.** Both rest on the reversal $(gh)^{-1} = h^{-1} g^{-1}$, so they are one idea: Proof B is the set identity of Proof A read off on representatives. Proof A is shorter, and it shows that the bijection is a natural operation on subsets that needs no choices. Proof B shows where the naive rule $aH \mapsto Ha$ breaks: for it, the chain would need $a^{-1} b \in H \iff a b^{-1} \in H$, and that fails in general ([[grp.cosets.false-gh-to-hg-well-defined]]). Proof B's pattern, "two names of one coset give the same output", is the check that every map defined on cosets needs, and the one that [[grp.cosets.quotient-group]] makes for multiplication.

<!-- unit: kind=proof id=grp.cosets.transversal.proof-one-representative-per-coset of=grp.cosets.transversal check=attacked -->
**Proof of the factorisation through a transversal.**

*Idea.* The coset containing $g$ picks out $t$; then $h = t^{-1} g$ is forced.

*(i) implies (ii).* Let $T$ be a left transversal and $g \in G$. The element $g$ lies in exactly one left coset $C$ ([[grp.cosets.coset]]), and $T$ contains exactly one element $t$ of $C$. Then $C = tH$, since $t \in C$ ([[grp.cosets.coset-equality]]), so $g = th$ for some $h \in H$. If also $g = t'h'$ with $t' \in T$ and $h' \in H$, then $g$ lies in $tH$ and in $t'H$, so these cosets are equal; then $t$ and $t'$ are elements of $T$ in one left coset, so $t = t'$, and cancelling $t$ from $th = th'$ gives $h = h'$.

*(ii) implies (i).* Let $C = gH$ be a left coset. Write $g = th$; then $t = g h^{-1} \in gH = C$, so $T$ meets $C$. If $t, t' \in T$ both lie in $C$, then $t' \in tH$, say $t' = t k$ with $k \in H$. Then $t'$ has the two factorisations $t' \cdot e$ and $t \cdot k$, so by uniqueness $t' = t$. So $T$ meets each left coset exactly once.

The map $t \mapsto tH$ from $T$ to $G/H$ is surjective because $T$ meets every coset, and injective because distinct elements of $T$ lie in distinct cosets. The statement for right transversals is the mirror image. $\blacksquare$

*Uses.* [[grp.cosets.coset]], [[grp.cosets.coset-equality]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.cosets.cosets-characterised.proof-translate-back-to-a-subgroup of=grp.cosets.cosets-characterised check=attacked -->
**Proof of the characterisation of cosets.**

*Idea.* Translate $S$ by $s^{-1}$ for one of its own elements $s$, so that it contains $e$; the condition $a b^{-1} c \in S$ then says exactly that the translate is a subgroup.

*1.* If $g \in H$ then $gH = H$ by rule 5 of [[grp.cosets.set-product-laws]], which is a subgroup. Conversely, if $gH$ is a subgroup it contains $e$. An element of a coset represents it ([[grp.cosets.coset-equality]]), so $gH = eH = H$, and then $g = ge \in gH = H$.

*2, (i) implies (iii).* Let $S = gK$ with $K \le G$, and let $a = g k_1$, $b = g k_2$, $c = g k_3$ with $k_i \in K$. Then, using $(g k_2)^{-1} = k_2^{-1} g^{-1}$ ([[grp.foundations.inverse-of-product]]),

$$a b^{-1} c = g k_1 k_2^{-1} g^{-1} g k_3 = g (k_1 k_2^{-1} k_3) \in gK = S ,$$

since $k_1 k_2^{-1} k_3 \in K$ because $K$ is a subgroup.

*2, (ii) implies (iii).* This is the mirror image. Let $S = Kg$ with $K \le G$, and let $a = k_1 g$, $b = k_2 g$, $c = k_3 g$ with $k_i \in K$. Then $b^{-1} = g^{-1} k_2^{-1}$, and

$$a b^{-1} c = k_1 g g^{-1} k_2^{-1} k_3 g = (k_1 k_2^{-1} k_3) g \in Kg = S .$$

*2, (iii) implies (i) and (ii).* Suppose $S$ is non-empty and $a b^{-1} c \in S$ for all $a, b, c \in S$. Fix $s \in S$ and put $K = s^{-1} S$. Then $e = s^{-1} s \in K$. Two elements of $K$ are $x = s^{-1} a$ and $y = s^{-1} b$ with $a, b \in S$, and

$$x y^{-1} = s^{-1} a b^{-1} s ;$$

the hypothesis with $c = s$ gives $a b^{-1} s \in S$, so $x y^{-1} \in s^{-1} S = K$. By the one-step subgroup test ([[grp.foundations.subgroup]]), $K$ is a subgroup, and $sK = s s^{-1} S = S$ by rules 1, 2 and 4. For the right coset put $L = S s^{-1}$. Then $e = s s^{-1} \in L$, and for $x = a s^{-1}$ and $y = b s^{-1}$ in $L$,

$$x y^{-1} = a s^{-1} s b^{-1} = a b^{-1} = (a b^{-1} s) s^{-1} \in S s^{-1} = L .$$

So $L$ is a subgroup, $Ls = S$, and $L = s (s^{-1} S) s^{-1}$ by rule 1.

The three implications together give the equivalence of (i), (ii) and (iii). In particular a left coset of a subgroup satisfies (iii) and so is a right coset of the subgroup $S s^{-1}$, and a right coset of a subgroup satisfies (iii) and so is a left coset of the subgroup $s^{-1} S$.

*2, the subgroup is unique and does not depend on $s$.* Suppose also $S = gK'$ with $K' \le G$. Then $s \in gK'$, so $gK' = sK'$, because an element of a coset represents it ([[grp.cosets.coset-equality]]). So $sK' = S = sK$, and multiplying on the left by $s^{-1}$ gives $K' = K = s^{-1} S$ (rule 4). In particular, taking $K'$ to be $t^{-1} S$ for another element $t \in S$ shows $t^{-1} S = s^{-1} S$, so the subgroup does not depend on which $s$ was fixed. The mirror-image argument shows that $L = S s^{-1}$ is the only subgroup of which $S$ is a right coset, so it too does not depend on $s$. $\blacksquare$

*Uses.* [[grp.cosets.set-product-laws]], [[grp.cosets.coset-equality]], [[grp.foundations.subgroup]], [[grp.foundations.inverse-of-product]].
*Packaging.* Direct; part 2 by a cycle of implications, (i) and (ii) each imply (iii), and (iii) implies both.

## Examples and false neighbours

<!-- unit: kind=example id=grp.cosets.eg-residue-classes check=attacked -->
**Example (residue classes).** Let $n \ge 0$ and let $n\mathbb{Z}$ be the subgroup of multiples of $n$ in the additive group $\mathbb{Z}$. Its cosets are the sets $a + n\mathbb{Z}$. In additive notation the criterion [[grp.cosets.coset-equality]] reads $a + n\mathbb{Z} = b + n\mathbb{Z}$ exactly when $-a + b \in n\mathbb{Z}$, that is, when $n$ divides $b - a$: the cosets are the residue classes modulo $n$. For $n \ge 1$, division with remainder writes every integer as $r + nq$ with $0 \le r < n$, in exactly one way, so $\lbrace 0, 1, \dots, n - 1 \rbrace$ is a transversal ([[grp.cosets.transversal]]) and there are exactly $n$ cosets. Since $\mathbb{Z}$ is abelian, $a + n\mathbb{Z} = n\mathbb{Z} + a$ and the distinction between left and right does not arise. For $n = 0$ the subgroup is $\lbrace 0 \rbrace$, each coset $\lbrace a \rbrace$ has one element, and the only transversal is $\mathbb{Z}$ itself.

<!-- unit: kind=example id=grp.cosets.eg-cosets-in-s3 check=attacked,script -->
**Example (all the cosets in $S_3$).** $S_3$ has four subgroups other than $\lbrace e \rbrace$ and $S_3$: three of order $2$, each generated by a transposition, and $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$. Their cosets are:

| Subgroup | Left cosets | Right cosets |
|---|---|---|
| $\lbrace e, (1\,2) \rbrace$ | $\lbrace e, (1\,2) \rbrace$, $\lbrace (1\,3), (1\,2\,3) \rbrace$, $\lbrace (2\,3), (1\,3\,2) \rbrace$ | $\lbrace e, (1\,2) \rbrace$, $\lbrace (1\,3), (1\,3\,2) \rbrace$, $\lbrace (2\,3), (1\,2\,3) \rbrace$ |
| $\lbrace e, (1\,3) \rbrace$ | $\lbrace e, (1\,3) \rbrace$, $\lbrace (1\,2), (1\,3\,2) \rbrace$, $\lbrace (2\,3), (1\,2\,3) \rbrace$ | $\lbrace e, (1\,3) \rbrace$, $\lbrace (1\,2), (1\,2\,3) \rbrace$, $\lbrace (2\,3), (1\,3\,2) \rbrace$ |
| $\lbrace e, (2\,3) \rbrace$ | $\lbrace e, (2\,3) \rbrace$, $\lbrace (1\,2), (1\,2\,3) \rbrace$, $\lbrace (1\,3), (1\,3\,2) \rbrace$ | $\lbrace e, (2\,3) \rbrace$, $\lbrace (1\,2), (1\,3\,2) \rbrace$, $\lbrace (1\,3), (1\,2\,3) \rbrace$ |
| $A_3$ | $A_3$, $\lbrace (1\,2), (1\,3), (2\,3) \rbrace$ | $A_3$, $\lbrace (1\,2), (1\,3), (2\,3) \rbrace$ |

Each row is found by multiplying the subgroup by a transposition, as in the pair at the start of this lesson; for instance, for $\lbrace e, (1\,3) \rbrace$, the left coset of $(1\,2)$ contains $(1\,2)(1\,3) = (1\,3\,2)$ and the right coset of $(1\,2)$ contains $(1\,3)(1\,2) = (1\,2\,3)$. For each subgroup of order $2$, the subgroup itself is the only set that is both a left and a right coset. For $A_3$ the two families agree: there are two left cosets, one of which is $A_3$, so the other is the complement of $A_3$, and the same holds on the right.

<!-- unit: kind=example id=grp.cosets.eg-cosets-in-d4 check=attacked,script -->
**Example (cosets in $D_4$).** Label the corners of a square $1, 2, 3, 4$ anticlockwise. Let $r = (1\,2\,3\,4)$, the quarter turn, and $s = (2\,4)$, the reflection in the diagonal through corners $1$ and $3$. The eight symmetries are $e, r, r^2, r^3, s, rs, r^2 s, r^3 s$, and $s r = r^3 s$ (equivalently $s r s^{-1} = r^{-1}$). Conjugating the $k$-th power, $s r^k s^{-1} = (s r s^{-1})^k = r^{-k}$ ([[grp.foundations.conjugate-power]]), so $s r^k = r^{-k} s$ for every integer $k$.

*The rotations.* $R = \lbrace e, r, r^2, r^3 \rbrace$ has two left cosets, $R$ and $sR = \lbrace s, rs, r^2 s, r^3 s \rbrace$, the four reflections. The right cosets are the same two sets.

*A reflection.* $H = \lbrace e, s \rbrace$ has the four left cosets $r^k H = \lbrace r^k, r^k s \rbrace$ for $k = 0, 1, 2, 3$. The right cosets are $H r^k = \lbrace r^k, s r^k \rbrace = \lbrace r^k, r^{-k} s \rbrace$:

$$H, \quad Hr = \lbrace r, r^3 s \rbrace, \quad H r^2 = \lbrace r^2, r^2 s \rbrace, \quad H r^3 = \lbrace r^3, r s \rbrace .$$

So $H$ and $r^2 H$ are both left and right cosets, while $rH = \lbrace r, rs \rbrace$ and $r^3 H = \lbrace r^3, r^3 s \rbrace$ are not right cosets. The reason is that $r^2$ commutes with $s$ and $r$ does not.

<!-- unit: kind=example id=grp.cosets.eg-geometric-cosets check=attacked -->
**Example (cosets you can draw).**

- In the plane $\mathbb{R}^2$ under addition, let $L$ be a line through the origin. The coset $v + L$ is the line through $v$ parallel to $L$, so the cosets of $L$ are the lines parallel to $L$, and they partition the plane. Any other line through the origin, not parallel to $L$, meets each of them once, so it is a transversal.
- In $\mathbb{R}$ under addition, the cosets of $\mathbb{Z}$ are the sets $x + \mathbb{Z}$, one for each $x$ in the interval $[0, 1)$, which is a transversal.
- In the group $\mathbb{C}^\times$ of non-zero complex numbers under multiplication, let $\mathbb{T}$ be the unit circle. For $z \ne 0$, every element of $z\mathbb{T}$ has modulus $|z|$, and every $w$ with $|w| = |z|$ is $z \cdot (w/z)$ with $|w/z| = 1$. So $z\mathbb{T}$ is the circle of radius $|z|$ about $0$.
- In $\mathbb{C}^\times$, let $\mathbb{R}_{>0}$ be the positive reals. The coset $z \mathbb{R}_{>0}$ is the set of positive multiples of $z$: the open ray from $0$ through $z$.

<!-- unit: kind=example id=grp.cosets.eg-matrices-of-fixed-determinant check=attacked -->
**Example (matrices of a given determinant).** Let $F$ be a field and $n \ge 1$. Write $GL_n(F)$ for the group of invertible $n \times n$ matrices over $F$ and $SL_n(F)$ for its subgroup of matrices of determinant $1$. For $A \in GL_n(F)$,

$$A \, SL_n(F) = \lbrace B \in GL_n(F) : \det B = \det A \rbrace = SL_n(F) \, A .$$

Indeed $\det(AM) = \det A \det M = \det A$ for $M \in SL_n(F)$; conversely, if $\det B = \det A$ then $\det(A^{-1} B) = 1$, so $B = A (A^{-1} B) \in A\, SL_n(F)$. The same argument with $BA^{-1}$ gives the right coset. So every left coset is the right coset with the same representative. Every non-zero $c \in F$ is the determinant of the diagonal matrix with entries $c, 1, \dots, 1$, so the cosets correspond to the non-zero values of the determinant, one coset for each value. This is a case of a general fact: the elements with a given image under a homomorphism ([[grp.homs.homomorphism]]), here $\det$, form a coset of its kernel.

<!-- unit: kind=example id=grp.cosets.eg-odd-integers check=attacked -->
**Non-example (a coset that is not a subgroup).** The odd integers form the coset $1 + 2\mathbb{Z}$ of $2\mathbb{Z}$. They are not a subgroup: they do not contain $0$, and the sum of two odd integers is even. This agrees with [[grp.cosets.cosets-characterised]], part 1, since $1 \notin 2\mathbb{Z}$. They do satisfy the condition of part 2, written additively: $a - b + c$ is odd whenever $a, b, c$ are odd.

<!-- unit: kind=false-statement id=grp.cosets.false-left-coset-is-right-coset check=attacked,script -->
**False: "$gH = Hg$ for every subgroup $H$ and every element $g$."**

*Why it is tempting.* It holds in every abelian group, so in every example drawn from numbers under addition or multiplication, and for many subgroups of non-abelian groups too, such as $A_3$ in $S_3$ and $SL_n(F)$ in $GL_n(F)$.

*Witness.* $G = S_3$, $H = \lbrace e, (1\,2) \rbrace$, $g = (1\,3)$: $gH = \lbrace (1\,3), (1\,2\,3) \rbrace$ and $Hg = \lbrace (1\,3), (1\,3\,2) \rbrace$. No smaller group gives a witness, because every group of order at most $5$ is abelian. This remark is not proved here: it rests on two results proved only in the next lesson, which do not depend on it. A group of prime order is cyclic ([[grp.cosets.prime-order-cyclic]]), and a group of order $4$ is cyclic if it has an element of order $4$, and otherwise every element satisfies $x^2 = e$ ([[grp.cosets.order-of-element-divides]]) and the group is abelian ([[grp.foundations.exponent-two-abelian]]).

*Where the argument fails.* To get $gH \subseteq Hg$ one needs, for each $h \in H$, some $h' \in H$ with $gh = h'g$, that is, $g h g^{-1} \in H$. Here $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3)$, which is not in $H$. The subgroups for which $gH = Hg$ for every $g$ are the normal subgroups ([[grp.cosets.normal-subgroup]]).

<!-- unit: kind=false-statement id=grp.cosets.false-gh-to-hg-well-defined check=attacked,script -->
**False: "the rule $gH \mapsto Hg$ defines a map from left cosets to right cosets."**

*Why it is tempting.* It looks simpler than the true bijection $gH \mapsto H g^{-1}$, and in an abelian group it is the identity map.

*Witness.* In $S_3$ with $H = \lbrace e, (1\,2) \rbrace$, the elements $(1\,3)$ and $(1\,2\,3)$ name the same left coset, $\lbrace (1\,3), (1\,2\,3) \rbrace$. The rule sends it to $H(1\,3) = \lbrace (1\,3), (1\,3\,2) \rbrace$ if the first name is used, and to $H(1\,2\,3) = \lbrace (1\,2\,3), (2\,3) \rbrace$ if the second is used.

*Where the argument fails.* $aH = bH$ means $a^{-1} b \in H$, while $Ha = Hb$ means $a b^{-1} \in H$ ([[grp.cosets.coset-equality]]). These are different conditions: here $a^{-1} b = (1\,3)(1\,2\,3) = (1\,2) \in H$ and $a b^{-1} = (1\,3)(1\,3\,2) = (2\,3) \notin H$. Inserting the inverse, $gH \mapsto Hg^{-1}$, turns the second condition into the first ([[grp.cosets.left-right-bijection.proof-check-representatives]]).

<!-- unit: kind=false-statement id=grp.cosets.false-left-transversal-is-right-transversal check=attacked,script -->
**False: "a left transversal of $H$ is also a right transversal."**

*Why it is tempting.* There are as many right cosets as left cosets, and in an abelian group the two families coincide.

*Witness.* In $S_3$ with $H = \lbrace e, (1\,2) \rbrace$, the set $T = \lbrace e, (1\,3), (1\,3\,2) \rbrace$ meets each left coset $H$, $\lbrace (1\,3), (1\,2\,3) \rbrace$, $\lbrace (2\,3), (1\,3\,2) \rbrace$ once. But $(1\,3)$ and $(1\,3\,2)$ both lie in the right coset $H(1\,3) = \lbrace (1\,3), (1\,3\,2) \rbrace$, and $T$ misses the right coset $\lbrace (2\,3), (1\,2\,3) \rbrace$.

*Where the argument fails.* Equal numbers of cosets do not make the two families equal. What is true is that inversion carries left cosets to right cosets ([[grp.cosets.left-right-bijection]]), so the set of inverses $T^{-1}$ of a left transversal is a right transversal; here $T^{-1} = \lbrace e, (1\,3), (1\,2\,3) \rbrace$. Some sets are left and right transversals at once, and for a finite group every subgroup has one (Exercise 19).

<!-- unit: kind=false-statement id=grp.cosets.false-same-coset-same-square check=attacked,script -->
**False: "if $aH = bH$, then $a^2 H = b^2 H$."**

*Why it is tempting.* "Same coset" feels like "equal up to $H$", and equal things have equal squares. In an abelian group it is true: $(a^2)^{-1} b^2 = (a^{-1} b)^2 \in H$.

*Witness.* $S_3$, $H = \lbrace e, (1\,2) \rbrace$, $a = (1\,3)$, $b = (1\,2\,3)$. Then $aH = bH = \lbrace (1\,3), (1\,2\,3) \rbrace$, but $a^2 = e$, so $a^2 H = H$, while $b^2 = (1\,3\,2) \notin H$, so $b^2 H \ne H$.

*Where the argument fails.* The condition to check is $(a^2)^{-1} b^2 = a^{-1} (a^{-1} b) b \in H$. The factor $a^{-1} b$ lies in $H$, but it sits between $a^{-1}$ and $b$, and nothing lets it be moved out. Here $a^{-1}(a^{-1}b)b = (1\,3\,2)$. Coset multiplication by representatives works only for normal subgroups ([[grp.cosets.coset-multiplication-well-defined]]).

<!-- unit: kind=false-statement id=grp.cosets.false-squares-are-the-product-set check=attacked,script -->
**False: "for a subset $S$ of a group, $SS = \lbrace s^2 : s \in S \rbrace$."**

*Why it is tempting.* Both are written $S^2$ by some authors, and for a single element $S = \lbrace a \rbrace$ both are $\lbrace a^2 \rbrace$.

*Witness.* In $S_3$ let $S = \lbrace (1\,2), (1\,3) \rbrace$. Every transposition squares to $e$, so the set of squares is $\lbrace e \rbrace$. But $SS$ also contains $(1\,2)(1\,3) = (1\,3\,2)$ and $(1\,3)(1\,2) = (1\,2\,3)$, so $SS = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$. Commutativity does not save it: in $\mathbb{Z}$ with $S = \lbrace 1, 2 \rbrace$, the doubles are $\lbrace 2, 4 \rbrace$ and $S + S = \lbrace 2, 3, 4 \rbrace$.

*Where the argument fails.* $SS$ contains the products $st$ with $s \ne t$ as well as the squares. Only the inclusion $\lbrace s^2 : s \in S \rbrace \subseteq SS$ holds in general.

<!-- unit: kind=false-statement id=grp.cosets.false-translates-of-any-subset-partition check=attacked,script -->
**False: "for any non-empty subset $S$ of $G$, two left translates $aS$ and $bS$ are equal or disjoint" (the hypothesis that $H$ is a subgroup, dropped).**

*Why it is tempting.* Two of the three facts about cosets survive for any subset: the translates $gS$ all have the size of $S$, because translation is a bijection, and if $e \in S$ they cover $G$.

*Witness.* $G = \mathbb{Z}$ and $S = \lbrace -1, 0, 1 \rbrace$. Then $1 + S = \lbrace 0, 1, 2 \rbrace$ meets $S$ in $\lbrace 0, 1 \rbrace$ and is not equal to $S$. This $S$ contains $0$ and the negative of each of its elements; what it lacks is closure under addition, since $1 + 1 = 2 \notin S$.

*Where the argument fails.* At the transitivity step of [[grp.cosets.coset.proof-equivalence-relation]]. The relation "$b - a \in S$" is reflexive and symmetric here, but $0$ is related to $1$ and $1$ to $2$ while $0$ is not related to $2$. In [[grp.cosets.coset.proof-overlapping-cosets-coincide]] the failing step is $kh^{-1} \in H$. Conversely, if the left translates of a set $S$ containing $e$ are pairwise equal or disjoint, then $S$ is a subgroup: for $s \in S$, the translates $sS$ and $S$ both contain $s$ (as $s = se$ and $s \in S$), so $sS = S$; this gives $s s' \in S$ for every $s' \in S$, and $e \in S = sS$ gives some $s'' \in S$ with $s s'' = e$, so $s^{-1} = s'' \in S$.

<!-- unit: kind=false-statement id=grp.cosets.false-translates-of-a-submonoid-partition check=attacked,script -->
**False: "if a subset $S$ of $G$ contains $e$ and is closed under products, its left translates are equal or disjoint" (the hypothesis that $H$ contains inverses, dropped).**

*Why it is tempting.* Closure under products is the condition that is checked most often, and in a finite group it implies closure under inverses ([[grp.foundations.finite-subgroup-test]]).

*Witness.* $G = \mathbb{Z}$ and $S = \mathbb{N} = \lbrace 0, 1, 2, \dots \rbrace$, which contains $0$ and is closed under addition. Its translate $1 + \mathbb{N} = \lbrace 1, 2, 3, \dots \rbrace$ is a proper part of $\mathbb{N}$: the two meet without being equal.

*Where the argument fails.* At the symmetry step of [[grp.cosets.coset.proof-equivalence-relation]]. The relation "$b - a \in \mathbb{N}$" is $a \le b$: reflexive and transitive, not symmetric. The translates are nested instead of disjoint. An infinite group is needed for a witness, by the finite subgroup test.

## Exercises

<!-- unit: kind=exercise id=x.grp.cosets.cosets.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** (a) In the group $\mathbb{Z}/12$ of integers modulo $12$ under addition, list the cosets of the subgroup generated by $8$.

(b) In the group $(\mathbb{Z}/15)^\times$ of units modulo $15$ under multiplication, check that $\lbrace 1, 4 \rbrace$ is a subgroup and list its cosets. Is $\lbrace 1, 2, 4, 8 \rbrace$ a transversal of it?

<details>
<summary>Solution</summary>

**Answer.** (a) $\lbrace 0, 4, 8 \rbrace$, $\lbrace 1, 5, 9 \rbrace$, $\lbrace 2, 6, 10 \rbrace$, $\lbrace 3, 7, 11 \rbrace$. (b) $\lbrace 1, 4 \rbrace$, $\lbrace 2, 8 \rbrace$, $\lbrace 7, 13 \rbrace$, $\lbrace 11, 14 \rbrace$; and no, $\lbrace 1, 2, 4, 8 \rbrace$ is not a transversal.

(a) The multiples of $8$ modulo $12$ are $8$, $16 \equiv 4$ and $24 \equiv 0$, after which they repeat, so the subgroup is $H = \lbrace 0, 4, 8 \rbrace$. Its cosets $a + H$ for $a = 0, 1, 2, 3$ are the four sets listed. They are disjoint and together contain all $12$ residues, so by [[grp.cosets.coset]] there are no others. The group is abelian, so left and right cosets agree.

(b) The units modulo $15$ are the residues coprime to $15$: $1, 2, 4, 7, 8, 11, 13, 14$. Since $4 \cdot 4 = 16 \equiv 1$, the set $\lbrace 1, 4 \rbrace$ is closed under products and contains the inverse of each element, so it is a subgroup. Its cosets are $2 \lbrace 1, 4 \rbrace = \lbrace 2, 8 \rbrace$, $7 \lbrace 1, 4 \rbrace = \lbrace 7, 28 \rbrace = \lbrace 7, 13 \rbrace$ and $11 \lbrace 1, 4 \rbrace = \lbrace 11, 44 \rbrace = \lbrace 11, 14 \rbrace$, with the subgroup itself; these four cover the eight units. The set $\lbrace 1, 2, 4, 8 \rbrace$ contains two elements, $1$ and $4$, of one coset, and none of $\lbrace 7, 13 \rbrace$, so it is not a transversal.

**Techniques.** None from the registry. Each coset is computed from the definition, and the count of elements shows that the list is complete.

**Where else.** [[grp.cosets.eg-residue-classes]] is the same computation in $\mathbb{Z}$. The unit groups are described in [[grp.zoo.units-mod-n]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$ and $K = \lbrace e, (1\,3) \rbrace$.

(a) List the elements of the product set $KH$.
(b) Show that $KH$ is a union of left cosets of $H$. Find $KH/H$ and $|KH/H|$, and check that $|KH| = |KH/H| \cdot |H|$.
(c) Is $KH$ a subgroup?
(d) List $HK$. Is it a union of left cosets of $H$? How many left cosets of $H$ meet it?

<details>
<summary>Solution</summary>

**Answer.** (a) $KH = \lbrace e, (1\,2), (1\,3), (1\,2\,3) \rbrace$. (b) $KH/H = \lbrace H, (1\,3)H \rbrace$, so $|KH/H| = 2$ and $4 = 2 \cdot 2$. (c) No. (d) $HK = \lbrace e, (1\,2), (1\,3), (1\,3\,2) \rbrace$; it is not a union of left cosets of $H$, and three left cosets of $H$ meet it.

(a) The products $kh$ with $k \in K$ and $h \in H$ are $e$, $(1\,2)$, $(1\,3)$ and $(1\,3)(1\,2) = (1\,2\,3)$.

(b) By the definition of the set product, $KH$ is the union of the sets $kH$ for $k \in K$, so $KH = eH \cup (1\,3)H = \lbrace e, (1\,2) \rbrace \cup \lbrace (1\,3), (1\,2\,3) \rbrace$. So $KH/H$ consists of the two left cosets $H$ and $(1\,3)H$. They are disjoint and each has $|H| = 2$ elements ([[grp.cosets.cosets-same-size]]), so $|KH| = 2 \cdot 2 = 4$.

(c) $(1\,2)$ and $(1\,3)$ lie in $KH$, but their product $(1\,2)(1\,3) = (1\,3\,2)$ does not. So $KH$ is not closed under products.

(d) The products $hk$ are $e$, $(1\,3)$, $(1\,2)$ and $(1\,2)(1\,3) = (1\,3\,2)$. The left coset $(1\,3)H = \lbrace (1\,3), (1\,2\,3) \rbrace$ meets $HK$ in $(1\,3)$ but is not contained in it, so $HK$ is not a union of left cosets of $H$. The left cosets meeting $HK$ are $H$, $(1\,3)H$ and $(1\,3\,2)H = \lbrace (1\,3\,2), (2\,3) \rbrace$, so $HK/H$ has three elements although $|HK| = 4$. The set $HK$ is a union of right cosets of $H$ instead: $HK = H \cup H(1\,3)$.

**Techniques.** [[tech.partition-and-compare-sizes]]: in (b) the set $KH$ is split into disjoint left cosets, all of size $|H|$, and counted.

**Where else.** The count $|KH| = |KH/H| \cdot |H|$ for two finite subgroups leads to [[grp.cosets.product-formula]]; when $KH$ is a subgroup is settled in [[grp.cosets.product-is-subgroup]]; the same splitting into equal blocks proves [[grp.cosets.lagrange]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** Let $H \le G$ and $a, b, c \in G$, and suppose $aH = bH$. True or false? Give a proof or a witness for each.

(a) $H a^{-1} = H b^{-1}$.
(b) $a^{-1} H = b^{-1} H$.
(c) $caH = cbH$.
(d) $acH = bcH$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False.

(a) $aH = bH$ gives $a^{-1} b \in H$ ([[grp.cosets.coset-equality]]). The criterion for right cosets, applied to the elements $a^{-1}$ and $b^{-1}$, says $H a^{-1} = H b^{-1}$ exactly when $a^{-1} (b^{-1})^{-1} = a^{-1} b$ lies in $H$. So it holds.

(c) $caH = c(aH) = c(bH) = cbH$ by rule 1 of [[grp.cosets.set-product-laws]]. Alternatively, $(ca)^{-1}(cb) = a^{-1} c^{-1} c b = a^{-1} b \in H$.

For (b) and (d), look for a witness in the smallest non-abelian group, $S_3$, with $H = \lbrace e, (1\,2) \rbrace$, whose left cosets are $H$, $\lbrace (1\,3), (1\,2\,3) \rbrace$ and $\lbrace (2\,3), (1\,3\,2) \rbrace$.

(b) Take $a = (1\,3)$ and $b = (1\,2\,3)$, so $aH = bH$. Then $a^{-1} = (1\,3)$ and $b^{-1} = (1\,3\,2)$ lie in different left cosets: $a^{-1} H = \lbrace (1\,3), (1\,2\,3) \rbrace$ and $b^{-1} H = \lbrace (1\,3\,2), (2\,3) \rbrace$. In terms of the criterion: the condition for (b) is $(a^{-1})^{-1} b^{-1} = a b^{-1} \in H$, which is the right-coset condition, not the left one.

(d) Take $a = e$, $b = (1\,2)$ and $c = (1\,3)$. Then $aH = bH = H$, but $acH = (1\,3)H = \lbrace (1\,3), (1\,2\,3) \rbrace$ and $bcH = (1\,2)(1\,3)H = (1\,3\,2)H = \lbrace (1\,3\,2), (2\,3) \rbrace$. In terms of the criterion: $(ac)^{-1}(bc) = c^{-1} (a^{-1} b) c$, a conjugate of an element of $H$, which need not lie in $H$.

**Techniques.** [[tech.turn-coset-equality-into-membership]] in every part, and [[tech.search-the-small-groups-first]] for the witnesses in (b) and (d).

**Where else.** Statement (a) is the well-definedness of [[grp.cosets.left-right-bijection]]. Statement (d) holds for every $c$ exactly when $H$ is normal, the condition under which cosets can be multiplied ([[grp.cosets.coset-multiplication-well-defined]]). Compare [[grp.cosets.false-same-coset-same-square]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.04 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 4.** Supply the missing step in this proof that a left coset $aH$ of a subgroup $H$ is a subgroup only if $a \in H$.

> Suppose $aH$ is a subgroup of $G$. Every subgroup contains the identity, so $e \in aH$, and therefore $e = ah$ for some $h \in H$. $\underline{\qquad\qquad}$ Hence $a \in H$.

<details>
<summary>Solution</summary>

**Answer.** Multiplying $e = ah$ on the right by $h^{-1}$ gives $a = h^{-1}$, and $h^{-1} \in H$ because a subgroup contains the inverse of each of its elements.

Both facts are needed: the equation to solve for $a$, and the reason why the solution lies in $H$. For the converse, if $a \in H$ then $aH = H$ by rule 5 of [[grp.cosets.set-product-laws]], which is a subgroup. So $aH$ is a subgroup exactly when $a \in H$, and then it is $H$ itself: a subgroup has only one coset that is a subgroup.

**Techniques.** None from the registry. The step solves an equation in the group and uses that $H$ contains inverses.

**Where else.** [[grp.cosets.cosets-characterised.proof-translate-back-to-a-subgroup]] proves the same statement from the criterion for equal cosets instead. [[grp.cosets.eg-odd-integers]] is an instance.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.05 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 5.** In $S_3$ let $S = \lbrace (1\,2), (1\,3) \rbrace$. Find the set of squares $\lbrace s^2 : s \in S \rbrace$, the product set $SS$, the product set $SSS$, and the set of cubes $\lbrace s^3 : s \in S \rbrace$. Is $SS$ a subgroup?

<details>
<summary>Solution</summary>

**Answer.** Squares: $\lbrace e \rbrace$. $SS = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace = A_3$, a subgroup. $SSS = \lbrace (1\,2), (1\,3), (2\,3) \rbrace$. Cubes: $\lbrace (1\,2), (1\,3) \rbrace = S$.

A transposition $t$ satisfies $t^2 = e$ and so $t^3 = t$; this gives the squares and the cubes. The set $SS$ consists of $(1\,2)(1\,2) = e$, $(1\,3)(1\,3) = e$, $(1\,2)(1\,3) = (1\,3\,2)$ and $(1\,3)(1\,2) = (1\,2\,3)$. It is $A_3$, the subgroup generated by $(1\,2\,3)$. Then $SSS = S(SS)$ consists of the products of $(1\,2)$ or $(1\,3)$ with an element of $A_3$:

$$(1\,2)(1\,2\,3) = (2\,3), \quad (1\,2)(1\,3\,2) = (1\,3), \quad (1\,3)(1\,2\,3) = (1\,2), \quad (1\,3)(1\,3\,2) = (2\,3),$$

together with $(1\,2)$ and $(1\,3)$ themselves. So $SSS$ is the set of all three transpositions. In both cases the set product is strictly larger than the set of powers.

**Techniques.** None from the registry. Every product is computed from the definition of the set product.

**Where else.** [[grp.cosets.false-squares-are-the-product-set]] is the general warning. That $SS$ is a subgroup here is no accident: products of two transpositions are even permutations, studied in [[grp.permutations.alternating-group]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** (a) In the quaternion group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$, with $i^2 = j^2 = k^2 = -1$, $ij = k$, $jk = i$, $ki = j$, $ji = -k$, $kj = -i$, $ik = -j$, list the left and the right cosets of the subgroup $\langle i \rangle = \lbrace 1, i, -1, -i \rbrace$.

(b) In $A_4$, let $H$ be the subgroup generated by $(1\,2\,3)$. List the left cosets and the right cosets of $H$. Which left cosets of $H$ are also right cosets of $H$?

<details>
<summary>Solution</summary>

**Answer.** (a) Left and right cosets agree: $\langle i \rangle$ and $\lbrace j, -j, k, -k \rbrace$. (b) The left cosets are $H$ and

$$\begin{aligned} (1\,2)(3\,4) H &= \lbrace (1\,2)(3\,4), (2\,4\,3), (1\,4\,3) \rbrace, \\ (1\,3)(2\,4) H &= \lbrace (1\,3)(2\,4), (1\,4\,2), (2\,3\,4) \rbrace, \\ (1\,4)(2\,3) H &= \lbrace (1\,4)(2\,3), (1\,3\,4), (1\,2\,4) \rbrace ; \end{aligned}$$

the right cosets are $H$ and

$$\begin{aligned} H (1\,2)(3\,4) &= \lbrace (1\,2)(3\,4), (1\,3\,4), (2\,3\,4) \rbrace, \\ H (1\,3)(2\,4) &= \lbrace (1\,3)(2\,4), (1\,2\,4), (2\,4\,3) \rbrace, \\ H (1\,4)(2\,3) &= \lbrace (1\,4)(2\,3), (1\,4\,2), (1\,4\,3) \rbrace . \end{aligned}$$

Only $H$ itself is both a left and a right coset.

(a) $j \langle i \rangle = \lbrace j, ji, -j, -ji \rbrace = \lbrace j, -k, -j, k \rbrace$ and $\langle i \rangle j = \lbrace j, ij, -j, -ij \rbrace = \lbrace j, k, -j, -k \rbrace$, the same set. The subgroup has $4$ elements and $Q_8$ has $8$, so these two cosets, $\langle i \rangle$ and $\lbrace \pm j, \pm k \rbrace$, are all of them on each side.

(b) $H = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$. The three products of two disjoint transpositions are not in $H$ and lie in different left cosets: for two of them, $x$ and $y$, the element $x^{-1} y = xy$ is the third, which is not in $H$. So they represent three distinct left cosets, and with $H$ these are four cosets of size $3$ covering the $12$ elements of $A_4$. For instance $(1\,2)(3\,4)(1\,2\,3) = (2\,4\,3)$ and $(1\,2)(3\,4)(1\,3\,2) = (1\,4\,3)$. The right cosets are found in the same way, with the factors in the other order: $(1\,2\,3)(1\,2)(3\,4) = (1\,3\,4)$ and $(1\,3\,2)(1\,2)(3\,4) = (2\,3\,4)$.

If a left coset $gH$ equals a right coset $Hk$, then $g \in Hk$, so $Hk = Hg$ by [[grp.cosets.coset-equality]]; so $gH$ is a right coset exactly when $gH = Hg$. Each of the three cosets above contains its representative $g$, a product of two transpositions, and comparing the lists shows $gH \ne Hg$ in all three cases: for instance $(2\,4\,3) \in (1\,2)(3\,4)H$ but $(2\,4\,3) \notin H(1\,2)(3\,4)$. So only $H$ is both.

The set $\lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, a copy of $V_4$, meets every left coset and every right coset exactly once: it is a left and a right transversal at the same time.

**Techniques.** [[tech.turn-coset-equality-into-membership]]: the representatives are shown to give distinct cosets by testing whether $x^{-1} y \in H$.

**Where else.** Which left cosets are also right cosets is answered in general by Exercise 18. The subgroups of $Q_8$ all have the property seen in (a) ([[grp.zoo.q8]], [[grp.cosets.dedekind-group]]). $A_4$ and its subgroups are in [[grp.zoo.a4]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.07 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 7.** In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$. Find:

(a) a left transversal of $H$ that contains $e$ and is not a right transversal;
(b) a left transversal of $H$ that is also a right transversal and is a subgroup of $S_3$;
(c) a set that is both a left and a right transversal and does not contain $e$;
(d) the number of left transversals of $H$, and the number of them that are also right transversals.

<details>
<summary>Solution</summary>

**Answer.** (a) $\lbrace e, (1\,3), (1\,3\,2) \rbrace$. (b) $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$. (c) $\lbrace (1\,2), (1\,2\,3), (1\,3\,2) \rbrace$. (d) $8$ and $4$.

The left cosets are $L_1 = H$, $L_2 = \lbrace (1\,3), (1\,2\,3) \rbrace$, $L_3 = \lbrace (2\,3), (1\,3\,2) \rbrace$, and the right cosets are $R_1 = H$, $R_2 = \lbrace (1\,3), (1\,3\,2) \rbrace$, $R_3 = \lbrace (2\,3), (1\,2\,3) \rbrace$ ([[grp.cosets.eg-cosets-in-s3]]). A left transversal takes one element from each $L_i$.

(a) $e \in L_1$, $(1\,3) \in L_2$, $(1\,3\,2) \in L_3$; but $(1\,3)$ and $(1\,3\,2)$ both lie in $R_2$. This is [[grp.cosets.false-left-transversal-is-right-transversal]].

(b) $e \in L_1 \cap R_1$, $(1\,2\,3) \in L_2 \cap R_3$, $(1\,3\,2) \in L_3 \cap R_2$, so $A_3$ meets each left and each right coset once, and it is a subgroup.

(c) $(1\,2) \in L_1 \cap R_1$, and the other two elements are as in (b).

(d) There are $2$ choices in each of the three left cosets, so $2^3 = 8$ left transversals. Every element of $L_1 = R_1$ serves for $R_1$. For the other two, the element chosen from $L_2$ and the element chosen from $L_3$ must lie in different right cosets among $R_2$, $R_3$. Choosing $(1\,3) \in R_2$ from $L_2$ forces $(2\,3) \in R_3$ from $L_3$; choosing $(1\,2\,3) \in R_3$ forces $(1\,3\,2) \in R_2$. That gives $2 \times 2 = 4$ sets that are transversals on both sides.

**Techniques.** None from the registry. Each candidate is checked against the two lists of cosets, and (d) counts the choices directly.

**Where else.** For every subgroup of a finite group a set that is a transversal on both sides exists: Exercise 19. A subgroup that meets each coset of $H$ once, as $A_3$ does here, is a complement of $H$ ([[grp.products.complement]]).

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** Let $H \le G$, and write $a \equiv b$ when $b^{-1} a \in H$. The lines below, put in the right order, prove that $a \equiv b$ holds exactly when $aH = bH$, and deduce that $\equiv$ is an equivalence relation. One line does not belong. Give the order and name the line that does not belong.

- **A.** Conversely, suppose $aH = bH$. Then $a = ae \in aH = bH$, so $a = bk$ for some $k \in H$.
- **B.** Multiplying the equation $h = b^{-1} a$ on the left by $b$ gives $a = bh$.
- **C.** So $a \equiv b$ holds exactly when $aH = bH$. Equality of sets is reflexive, symmetric and transitive, hence so is $\equiv$.
- **D.** Multiplying the equation $h = b^{-1} a$ on the right by $b$ gives $a = hb$.
- **E.** Let $a, b \in G$, and suppose first that $a \equiv b$, that is, $h = b^{-1} a$ lies in $H$.
- **F.** Hence $aH = (bh)H = b(hH) = bH$, because $hH = H$ when $h \in H$.
- **G.** Multiplying $a = bk$ on the left by $b^{-1}$ gives $b^{-1} a = k$, which lies in $H$; that is, $a \equiv b$.

<details>
<summary>Solution</summary>

**Answer.** E, B, F, A, G, C. Line D does not belong.

E introduces $a$, $b$ and $h$, so it comes first. B starts from the equation $h = b^{-1} a$ of E and produces $a = bh$, which F uses. A opens the converse, so it follows the forward direction; G starts from the equation $a = bk$ of A; C draws the conclusion from both directions. Line D is wrong: multiplying $h = b^{-1} a$ on the right by $b$ gives $hb = b^{-1} a b$, which is not $a$ unless $a$ and $b$ commute.

The relation $a \equiv b$ here is the relation $b \sim a$ of [[grp.cosets.coset.proof-equivalence-relation]], with the two letters exchanged; that proof checks the three properties one by one, while this one inherits them from equality.

**Techniques.** [[tech.turn-coset-equality-into-membership]]: the whole proof is the passage between $aH = bH$ and $b^{-1} a \in H$.

**Where else.** The same passage, with the kernel of a homomorphism in place of $H$, shows that $f(a) = f(b)$ exactly when $a$ and $b$ lie in one coset of the kernel ([[grp.homs.first-isomorphism]]); for right cosets see [[grp.cosets.coset-equality]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** The following argument claims that for every subgroup $H$ of every group $G$, the rule $aH \mapsto Ha$ is a well-defined map from left cosets to right cosets. Exactly one step is wrong. Which, and why?

> Suppose $aH = bH$.
> (1) By the criterion for equal left cosets, $a^{-1} b \in H$.
> (2) A subgroup contains the inverse of each of its elements, so $(a^{-1} b)^{-1} \in H$.
> (3) The inverse of a product is the product of the inverses, so $(a^{-1} b)^{-1} = a b^{-1}$.
> (4) Hence $a b^{-1} \in H$.
> (5) By the criterion for equal right cosets, $Ha = Hb$.
> So the right coset assigned to a left coset does not depend on the representative chosen.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

The inverse of a product is the product of the inverses *in the reverse order*: $(a^{-1} b)^{-1} = b^{-1} (a^{-1})^{-1} = b^{-1} a$ ([[grp.foundations.inverse-of-product]]). Step (3) keeps the order, and the element $a b^{-1}$ it produces is a different element in general. Steps (1), (2), (4) and (5) are correct as written. With step (3) corrected, the argument proves only $b^{-1} a \in H$, which is the statement $aH = bH$ again ([[grp.cosets.coset-equality]], (ii) and (iv)), and says nothing about $Ha$ and $Hb$.

The conclusion is false: in $S_3$ with $H = \lbrace e, (1\,2) \rbrace$, the elements $a = (1\,3)$ and $b = (1\,2\,3)$ satisfy $aH = bH$, but $Ha = \lbrace (1\,3), (1\,3\,2) \rbrace \ne \lbrace (1\,2\,3), (2\,3) \rbrace = Hb$. Here $a^{-1} b = (1\,2)$ and $a b^{-1} = (2\,3)$. In an abelian group step (3) is correct, and so is the claim.

**Techniques.** [[tech.check-well-definedness]]: the solution tests the rule on two representatives of one coset, $(1\,3)$ and $(1\,2\,3)$, and finds two different outputs.

**Where else.** [[grp.cosets.false-gh-to-hg-well-defined]] records the same failure; the corrected rule $aH \mapsto H a^{-1}$ is [[grp.cosets.left-right-bijection]]. The same order-reversal is behind [[grp.foundations.false-inverse-of-product-same-order]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.10 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 10.** True or false? Give a proof or a witness for each.

(a) For $H \le G$, the classes of the relation "$a b^{-1} \in H$" are the left cosets of $H$.
(b) A non-empty subset $S$ of a group with $SS = S$ is a subgroup.
(c) A finite non-empty subset $S$ of a group with $SS = S$ is a subgroup.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True.

(a) By [[grp.cosets.coset-equality]], $a b^{-1} \in H$ holds exactly when $Ha = Hb$, so the classes are the right cosets. They differ from the left cosets as soon as some right coset is not a left coset. Trying the smallest non-abelian group: in $S_3$ with $H = \lbrace e, (1\,2) \rbrace$, the class of $(1\,3)$ is $H(1\,3) = \lbrace (1\,3), (1\,3\,2) \rbrace$, and the left coset containing $(1\,3)$ is $\lbrace (1\,3), (1\,2\,3) \rbrace$.

(b) In $\mathbb{Z}$ under addition, let $S = \mathbb{N} = \lbrace 0, 1, 2, \dots \rbrace$. A sum of two non-negative integers is non-negative, so $S + S \subseteq S$, and every $s \in S$ is $s + 0$, so $S \subseteq S + S$. Thus $S + S = S$. But $-1 \notin S$, so $S$ does not contain the inverse of $1$ and is not a subgroup.

(c) $SS = S$ gives in particular $SS \subseteq S$: the product of two elements of $S$ lies in $S$. A finite non-empty subset of a group closed under products is a subgroup ([[grp.foundations.finite-subgroup-test]]). The witness in (b) shows that the hypothesis "finite" cannot be dropped.

**Techniques.** [[tech.search-the-small-groups-first]] for the witness in (a); [[tech.drop-a-hypothesis]] in (b) and (c), where the witness shows that finiteness is needed.

**Where else.** The witness in (b) is the same set as in [[grp.cosets.false-translates-of-a-submonoid-partition]], and the failure of closure alone to give a subgroup in an infinite group is [[grp.foundations.false-closed-subset-is-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.11 form=compute marking=rule level=2 check=attacked -->
**Exercise 11.** In the group $\mathbb{C}^\times$ of non-zero complex numbers under multiplication, let $\mathbb{T} = \lbrace z : |z| = 1 \rbrace$ and $\mathbb{R}_{>0}$ be the positive reals.

(a) Describe the cosets of $\mathbb{T}$ and the cosets of $\mathbb{R}_{>0}$ geometrically.
(b) Show that each coset of $\mathbb{T}$ meets each coset of $\mathbb{R}_{>0}$ in exactly one point.
(c) Find a transversal of $\mathbb{T}$ that is a subgroup, and a transversal of $\mathbb{R}_{>0}$ that is a subgroup.

<details>
<summary>Solution</summary>

**Answer.** (a) The cosets of $\mathbb{T}$ are the circles about $0$ of positive radius; the cosets of $\mathbb{R}_{>0}$ are the open rays from $0$. (c) $\mathbb{R}_{>0}$ is a transversal of $\mathbb{T}$, and $\mathbb{T}$ is a transversal of $\mathbb{R}_{>0}$.

(a) This is [[grp.cosets.eg-geometric-cosets]]: $z\mathbb{T}$ is the circle of radius $|z|$ about $0$, because $|zw| = |z||w|$, and $z\mathbb{R}_{>0}$ is the set of positive multiples of $z$, the open ray from $0$ through $z$. The group is abelian, so left and right cosets agree.

(b) Take the circle of radius $\rho > 0$ and the ray through $z \ne 0$. A point of the ray is $tz$ with $t > 0$, and it lies on the circle exactly when $t|z| = \rho$, that is, $t = \rho/|z|$. So the circle and the ray meet in the single point $\rho z / |z|$.

(c) Take the ray through $1$, which is $\mathbb{R}_{>0}$ itself: by (b) it meets every circle about $0$ once, so it is a transversal of $\mathbb{T}$. Take the circle of radius $1$, which is $\mathbb{T}$ itself: it meets every ray once, so it is a transversal of $\mathbb{R}_{>0}$. Both are subgroups. By [[grp.cosets.transversal]], every $w \ne 0$ is $t u$ with $t > 0$ and $|u| = 1$ in exactly one way, namely $t = |w|$ and $u = w/|w|$: the polar form.

**Techniques.** None from the registry. The cosets are read off from the definition, and (b) solves one equation in $t$.

**Where else.** Two subgroups each of which is a transversal of the other, meeting only in the identity, give a decomposition of the group as a product; here $\mathbb{C}^\times$ is the internal direct product of $\mathbb{R}_{>0}$ and $\mathbb{T}$ ([[grp.products.internal-direct-product]]). The circle group is [[grp.zoo.circle]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.12 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 12.** Let $H$ and $K$ be subgroups of $G$, and $a, b \in G$. Prove:

(a) if $aH \subseteq bK$, then $H \subseteq K$;
(b) if $aH = bK$, then $H = K$; so a subset of $G$ is a left coset of at most one subgroup;
(c) $aH \cap aK = a(H \cap K)$;
(d) $a H a^{-1}$ is a subgroup of $G$, and $aH = (a H a^{-1}) a$.

Then find, in $S_3$ with $H = \lbrace e, (1\,2) \rbrace$, a left coset of $H$ that is a right coset of a subgroup other than $H$.

<details>
<summary>Solution</summary>

(a) $a = ae \in aH \subseteq bK$, so $a \in bK$, and then $aK = bK$ because an element of a coset represents it ([[grp.cosets.coset-equality]]). So $aH \subseteq aK$. Multiplying both sides on the left by $a^{-1}$ preserves the inclusion, so $H \subseteq K$ (rule 4 of [[grp.cosets.set-product-laws]]).

(b) Apply (a) to $aH \subseteq bK$ and to $bK \subseteq aH$.

(c) For $x \in G$: $x \in aH$ exactly when $a^{-1} x \in H$, and $x \in aK$ exactly when $a^{-1} x \in K$. So $x \in aH \cap aK$ exactly when $a^{-1} x \in H \cap K$, that is, when $x \in a(H \cap K)$. ($H \cap K$ is a subgroup, but the argument does not need it.)

(d) $e = a e a^{-1} \in a H a^{-1}$. For two elements $a h a^{-1}$ and $a k a^{-1}$, with $h, k \in H$,

$$(a h a^{-1})(a k a^{-1})^{-1} = a h a^{-1} a k^{-1} a^{-1} = a (h k^{-1}) a^{-1} \in a H a^{-1},$$

using $(a k a^{-1})^{-1} = a k^{-1} a^{-1}$ and $h k^{-1} \in H$. By the one-step subgroup test, $a H a^{-1}$ is a subgroup. By rules 1 and 2 of [[grp.cosets.set-product-laws]], $(a H a^{-1}) a = a H (a^{-1} a) = aH$.

*In $S_3$.* Take $a = (1\,3)$. Conjugating $(1\,2)$ by $(1\,3)$ gives $(1\,3)(1\,2)(1\,3) = (2\,3)$, so $a H a^{-1} = \lbrace e, (2\,3) \rbrace$, and by (d)

$$(1\,3) H = \lbrace (1\,3), (1\,2\,3) \rbrace = \lbrace e, (2\,3) \rbrace (1\,3),$$

which can be checked directly: $(2\,3)(1\,3) = (1\,2\,3)$. This set is not a right coset of $H$: the right cosets of $H$ are $H$, $\lbrace (1\,3), (1\,3\,2) \rbrace$ and $\lbrace (2\,3), (1\,2\,3) \rbrace$. By the mirror image of (b), it is a right coset of $\lbrace e, (2\,3) \rbrace$ only.

**Techniques.** [[tech.turn-coset-equality-into-membership]] in (a) and (c), where membership in a coset $aH$ is rewritten as $a^{-1} x \in H$.

**Where else.** Part (d) is the start of conjugation of subgroups ([[grp.cosets.conjugate-subgroup]], [[grp.cosets.conjugate-of-coset]]). Part (c) is the case $b = a$ of the statement that two cosets of $H$ and $K$ meet in a coset of $H \cap K$ or not at all ([[grp.cosets.intersection-of-cosets]]). Part (b) is why [[grp.cosets.cosets-characterised]] can speak of *the* subgroup of which $S$ is a left coset.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.13 form=prove marking=judged level=2 check=attacked -->
**Exercise 13.** Let $S$, $T$, $U$ be subsets of $G$ and $a \in G$. Prove:

(a) $S(T \cup U) = ST \cup SU$ and $(T \cup U)S = TS \cup US$;
(b) $S(T \cap U) \subseteq ST \cap SU$ and $(T \cap U)S \subseteq TS \cap US$;
(c) $a(T \cap U) = aT \cap aU$.

<details>
<summary>Solution</summary>

(a) An element of $S(T \cup U)$ is $sv$ with $s \in S$ and $v \in T$ or $v \in U$; in the first case it lies in $ST$ and in the second in $SU$. Conversely an element of $ST$ is $st$ with $t \in T \subseteq T \cup U$, so it lies in $S(T \cup U)$, and likewise for $SU$. The statement with $S$ on the right is the mirror image.

(b) An element of $S(T \cap U)$ is $sv$ with $v$ in both $T$ and $U$, so it lies in both $ST$ and $SU$. The mirror image is the same.

(c) The inclusion $\subseteq$ is (b) with $S = \lbrace a \rbrace$. Conversely, let $x \in aT \cap aU$, say $x = at = au$ with $t \in T$ and $u \in U$. Cancelling $a$ gives $t = u$, which lies in $T \cap U$, so $x \in a(T \cap U)$.

The reverse inclusion in (b) fails in general because an element of $ST \cap SU$ may be written as $st$ and as $s'u$ with $s \ne s'$, and then nothing forces $t = u$; with only one element available on the left, as in (c), cancellation forces it. Exercise 14 asks for witnesses.

**Techniques.** None from the registry. Each identity is proved by comparing elements, and (c) uses cancellation.

**Where else.** Part (c) says that left translation preserves intersections, so it carries disjoint cosets to disjoint cosets; together with $a(gH) = (ag)H$, this shows that $x \mapsto ax$ permutes the left cosets of $H$, which is the action of $G$ on $G/H$ ([[grp.actions.coset-action]]). Set products of subgroups are the subject of [[grp.cosets.product-formula]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.14 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 14.** (a) Find finite subsets $S$, $T$, $U$ of $\mathbb{Z}$ with $T \cap U$ non-empty and $S + (T \cap U) \ne (S + T) \cap (S + U)$.

(b) In $S_3$ with $H = \lbrace e, (1\,2) \rbrace$, find subsets $T$ and $U$ with $T \cap U$ non-empty and $H(T \cap U) \ne HT \cap HU$.

(c) Find every non-empty subset $S$ of a group $G$ such that $S(T \cap U) = ST \cap SU$ for all subsets $T$ and $U$ of $G$, including those with $T \cap U$ empty.

<details>
<summary>Solution</summary>

**Answer.** (a) $S = \lbrace 0, 1 \rbrace$, $T = \lbrace 0, 2 \rbrace$, $U = \lbrace 0, 1 \rbrace$. (b) $T = \lbrace e, (1\,3) \rbrace$, $U = \lbrace (1\,2), (1\,3) \rbrace$. (c) Exactly the sets with one element.

(a) $T \cap U = \lbrace 0 \rbrace$, so $S + (T \cap U) = \lbrace 0, 1 \rbrace$. But $S + T = \lbrace 0, 1, 2, 3 \rbrace$ and $S + U = \lbrace 0, 1, 2 \rbrace$, whose intersection $\lbrace 0, 1, 2 \rbrace$ also contains $2 = 0 + 2 = 1 + 1$.

(b) $T \cap U = \lbrace (1\,3) \rbrace$, so $H(T \cap U) = H(1\,3) = \lbrace (1\,3), (1\,3\,2) \rbrace$. But $HT = H \cup H(1\,3)$ and $HU = H(1\,2) \cup H(1\,3) = H \cup H(1\,3)$, so $HT \cap HU = \lbrace e, (1\,2), (1\,3), (1\,3\,2) \rbrace$, which also contains $e$ and $(1\,2)$. The point: $e$ lies in $HT$ via $e \in T$ and in $HU$ via $(1\,2) \in U$, two different elements of $T \cup U$ in the same right coset.

(c) If $S = \lbrace a \rbrace$, equality holds by Exercise 13(c). If $S$ has two different elements $s$ and $s'$, put $T = \lbrace e \rbrace$ and $U = \lbrace s'^{-1} s \rbrace$. Then $T \cap U$ is empty because $s'^{-1} s \ne e$, so $S(T \cap U)$ is empty; but $s = s e \in ST$ and $s = s' (s'^{-1} s) \in SU$. So equality fails for every $S$ with at least two elements. The empty intersection is essential here: if only $T$ and $U$ with $T \cap U$ non-empty were allowed, $S = G$ would also qualify, since $GX = G$ for every non-empty subset $X$ (each $g \in G$ is $(gx^{-1})x$ for any $x \in X$), so both sides would be $G$.

**Techniques.** None from the registry. Each witness is found by making two different products land on the same element.

**Where else.** The same phenomenon, two factorisations of one element, is what the product formula counts ([[grp.cosets.product-fibres]]). The distributive law fails for products of subgroups as well ([[grp.cosets.false-distributive-law-for-products]]).

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.15 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 15.** Find every subgroup $H$ of $S_3$ such that $gH = Hg$ for every $g \in S_3$. Then do the same for $D_4$, the group of the eight symmetries of a square.

<details>
<summary>Solution</summary>

**Answer.** In $S_3$: $\lbrace e \rbrace$, $A_3$ and $S_3$. In $D_4$, with $r$ a quarter turn and $s$ a reflection: $\lbrace e \rbrace$, $\lbrace e, r^2 \rbrace$, $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$, $\lbrace e, r^2, rs, r^3 s \rbrace$ and $D_4$; six of the ten subgroups.

Three observations do most of the work.

1. If $H = \lbrace e \rbrace$ or $H = G$, then $gH = \lbrace g \rbrace = Hg$, or $gH = G = Hg$.
2. If every element of $H$ commutes with every element of $G$, then $gh = hg$ for all $h$, so $gH = Hg$.
3. If $H$ has exactly two left cosets, then by [[grp.cosets.left-right-bijection]] it has exactly two right cosets. One coset on each side is $H$, and the cosets on each side partition $G$, so the other is the complement $G \setminus H$ on both sides. So $gH = H = Hg$ for $g \in H$, and $gH = G \setminus H = Hg$ for $g \notin H$.

*$S_3$.* Its subgroups are $\lbrace e \rbrace$, the three subgroups of order $2$ generated by transpositions, $A_3$ and $S_3$. By 1 the first and last qualify, and by 3 so does $A_3$, which has two left cosets. Each subgroup of order $2$ fails, by the table in [[grp.cosets.eg-cosets-in-s3]]; for instance $(1\,3)\lbrace e, (1\,2) \rbrace \ne \lbrace e, (1\,2) \rbrace (1\,3)$.

*$D_4$.* Its ten subgroups ([[grp.zoo.d4]]) are $\lbrace e \rbrace$; $\lbrace e, r^2 \rbrace$; the four subgroups $\lbrace e, r^k s \rbrace$ generated by a reflection; the three subgroups of order $4$, namely $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$; and $D_4$. The first and last qualify by 1. The element $r^2$ commutes with $r$ and with $s$, hence with everything, so $\lbrace e, r^2 \rbrace$ qualifies by 2. Each subgroup of order $4$ has two left cosets, so qualifies by 3. For the four reflection subgroups use $s r = r^3 s$: then $r \cdot r^k s = r^{k+1} s$ while $r^k s \cdot r = r^{k-1} s$, and these differ because $r^2 \ne e$. So $r \lbrace e, r^k s \rbrace = \lbrace r, r^{k+1} s \rbrace$ and $\lbrace e, r^k s \rbrace r = \lbrace r, r^{k-1} s \rbrace$ are different, and none of the four qualifies.

**Techniques.** None from the registry. The subgroups are tested one family at a time, with observation 3 settling all those with two cosets.

**Where else.** The subgroups found are the normal subgroups ([[grp.cosets.normal-subgroup]]); observation 3 is [[grp.cosets.index-two-normal]]; the same test for one reflection subgroup in every $D_n$ is Exercise 17.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.16 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 16.** (a) Let $A$ be an abelian group, $n \ge 1$ and $c \in A$. Put $A[n] = \lbrace x \in A : x^n = e \rbrace$. Show that $A[n]$ is a subgroup, and that the set of solutions of $x^n = c$ in $A$ is either empty or a coset of $A[n]$.

(b) Find all solutions of $4x = 4$ in $\mathbb{Z}/12$, and the coset they form.

(c) Show that in $S_3$ the set of solutions of $x^2 = e$ is not a coset of any subgroup.

<details>
<summary>Solution</summary>

(a) In any group $(y^{-1})^n = (y^n)^{-1}$, since $y^n (y^{-1})^n = e$ by cancelling the factors $y y^{-1}$ from the middle outwards. Since $A$ is abelian, also $(xy)^n = x^n y^n$ for all $x, y \in A$ ([[grp.foundations.commuting-powers]]). So $e \in A[n]$, and if $x, y \in A[n]$ then $(x y^{-1})^n = x^n (y^n)^{-1} = e$. By the one-step test, $A[n]$ is a subgroup. Now suppose some $x_0$ satisfies $x_0^n = c$. For any $x \in A$,

$$x^n = c \iff x^n = x_0^n \iff (x_0^{-1} x)^n = e \iff x_0^{-1} x \in A[n] \iff x \in x_0 A[n],$$

where the second step uses $(x_0^{-1} x)^n = x_0^{-n} x^n$, and the last is [[grp.cosets.coset-equality]]. So the solutions form the coset $x_0 A[n]$. Put another way: $x \mapsto x^n$ is a homomorphism from $A$ to itself, $A[n]$ is its kernel, and the solutions of $x^n = c$ are the elements with image $c$.

(b) In additive notation, $A[4] = \lbrace x : 4x \equiv 0 \pmod{12} \rbrace = \lbrace 0, 3, 6, 9 \rbrace$, and $x_0 = 1$ is a solution of $4x \equiv 4$. So the solutions are $1 + \lbrace 0, 3, 6, 9 \rbrace = \lbrace 1, 4, 7, 10 \rbrace$; checking, $4 \cdot 4 = 16 \equiv 4$, $4 \cdot 7 = 28 \equiv 4$ and $4 \cdot 10 = 40 \equiv 4$.

(c) The solutions of $x^2 = e$ in $S_3$ are $X = \lbrace e, (1\,2), (1\,3), (2\,3) \rbrace$. Suppose $X = gK$ for a subgroup $K$. Since $e \in X$ and an element of a coset represents it, $X = eK = K$, so $X$ would be a subgroup. Likewise, if $X = Kg$ for a subgroup $K$, then $e \in X$ gives $X = Ke = K$, and again $X$ would be a subgroup. But $(1\,2)(1\,3) = (1\,3\,2) \notin X$, so $X$ is not a subgroup. So $X$ is neither a left nor a right coset of any subgroup.

In (a), the step that fails here without commutativity is the proof that $A[n]$ is a subgroup: in $S_3$, with $x = (1\,2)$ and $y = (1\,3)$, both of square $e$, the element $x y^{-1} = (1\,3\,2)$ has square $(1\,2\,3) \ne e$, so $(x y^{-1})^2 \ne x^2 (y^2)^{-1}$. The chain of equivalences in (a) still holds for this instance, because $c = e$ allows $x_0 = e$, and then the step $(x_0^{-1} x)^2 = x_0^{-2} x^2$ reads $x^2 = x^2$. So the solution set is the set $X$ playing the role of $A[2]$, and it fails to be a coset only because it is not a subgroup. In other non-abelian instances, with $x_0 \ne e$, the step $(x_0^{-1} x)^n = x_0^{-n} x^n$ can fail as well: in $S_3$, with $x_0 = (1\,3\,2)$ and $x = (1\,2)$, we have $x_0^{-1} x = (1\,2\,3)(1\,2) = (1\,3)$, so $(x_0^{-1} x)^2 = e$, while $x_0^{-2} x^2 = (1\,3\,2)$.

**Techniques.** [[tech.fibres-are-cosets]]: the solution set of $x^n = c$ is a fibre of the homomorphism $x \mapsto x^n$, so it is a coset of the kernel $A[n]$.

**Where else.** [[grp.cosets.eg-matrices-of-fixed-determinant]] is a fibre of the determinant; the solutions of a system of linear equations form a translate of the solutions of the homogeneous system; the general statement is part of [[grp.homs.first-isomorphism]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.17 form=explore marking=judged level=3 check=attacked -->
**Exercise 17.** Let $n \ge 3$ and let $D_n$ be the group of symmetries of a regular $n$-gon, of order $2n$, with $r$ a rotation by $2\pi/n$ and $s$ a reflection, so that $s r s^{-1} = r^{-1}$. Let $H = \lbrace e, s \rbrace$.

(a) For $n = 3, 4, 5, 6$, find which left cosets of $H$ are also right cosets of $H$.
(b) State a conjecture for general $n$, and prove it.
(c) For each $n$, how many elements $g$ satisfy $gH = Hg$?

<details>
<summary>Solution</summary>

**Answer.** Only $H$ when $n$ is odd; $H$ and $r^{n/2} H$ when $n$ is even. The elements with $gH = Hg$ are $e$ and $s$ when $n$ is odd, and $e$, $s$, $r^{n/2}$, $r^{n/2} s$ when $n$ is even.

*Setting up.* The elements of $D_n$ are $r^k$ and $r^k s$ for $0 \le k < n$. Conjugating $r$ by $s$ gives $r^{-1}$, so conjugating $r^k$ by $s$ gives $r^{-k}$ ([[grp.foundations.conjugate-power]]); that is, $s r^k = r^{-k} s$. The left cosets of $H$ are $r^k H = \lbrace r^k, r^k s \rbrace$, for $0 \le k < n$; each element $r^k s$ lies in $r^k H$, so there are no others. The right coset containing $r^k$ is $H r^k = \lbrace r^k, s r^k \rbrace = \lbrace r^k, r^{-k} s \rbrace$.

*A reduction.* If the left coset $r^k H$ equals some right coset $Hx$, then $r^k \in Hx$, so $Hx = H r^k$ ([[grp.cosets.coset-equality]]). So $r^k H$ is a right coset exactly when $r^k H = H r^k$, that is, when $r^k s = r^{-k} s$, that is, when $r^{2k} = e$, that is, when $n$ divides $2k$.

*(a), as a table.*

| $n$ | values of $k$ in $0, \dots, n - 1$ with $n$ dividing $2k$ | left cosets that are right cosets |
|---|---|---|
| $3$ | $0$ | $H$ |
| $4$ | $0, 2$ | $H$, $r^2 H$ |
| $5$ | $0$ | $H$ |
| $6$ | $0, 3$ | $H$, $r^3 H$ |

*(b).* Conjecture: for odd $n$ only $H$; for even $n$, $H$ and $r^{n/2} H$. Proof: for $0 \le k < n$ we have $0 \le 2k < 2n$, so $n$ divides $2k$ exactly when $2k = 0$ or $2k = n$; the second is possible only when $n$ is even. Together with the reduction, this proves the conjecture.

*(c).* The elements $g$ with $gH = Hg$ are the elements of the cosets found. Indeed, if $g \in r^k H$ and $r^k H = H r^k$, then $gH = r^k H$ because $g$ represents its coset, and $r^k H = H r^k = Hg$, the last because $g \in H r^k$ ([[grp.cosets.coset-equality]]); so $gH = Hg$. Conversely, if $gH = Hg$, then $gH$ is a right coset, so it is one of the cosets found, and $g$ lies in it. The elements are therefore $e$, $s$, and for even $n$ also $r^{n/2}$ and $r^{n/2} s$. So $2$ elements for odd $n$ and $4$ for even $n$. Geometrically, $r^{n/2}$ is the half turn, which exists only for even $n$ and commutes with every symmetry.

**Techniques.** [[tech.tabulate-and-guess]]: the small cases are tabulated, a pattern is read off, and the conjecture is then proved.

**Where else.** Exercise 18 explains the count $|\lbrace g : gH = Hg \rbrace / H|$ in general. [[grp.cosets.eg-cosets-in-d4]] is the case $n = 4$. The dihedral groups are listed in [[grp.zoo.dn]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.18 form=prove marking=judged level=3 check=attacked -->
**Exercise 18.** Let $H \le G$ and let $N = \lbrace g \in G : g H g^{-1} = H \rbrace$.

(a) Show that a left coset $gH$ is also a right coset of $H$ if and only if $g \in N$.
(b) Show that $N$ is a subgroup of $G$ containing $H$.
(c) Deduce that the left cosets of $H$ that are also right cosets of $H$ are exactly the left cosets of $H$ contained in $N$, so that there are $|N/H|$ of them.

<details>
<summary>Solution</summary>

(a) If $gH = Hk$ for some $k$, then $g = ge \in gH = Hk$, so $Hk = Hg$ ([[grp.cosets.coset-equality]]) and $gH = Hg$. Conversely, if $gH = Hg$ then $gH$ is a right coset. So $gH$ is a right coset exactly when $gH = Hg$. Multiplying the sets on the right by $g^{-1}$ turns $gH = Hg$ into $g H g^{-1} = H$, and multiplying by $g$ turns it back (rule 4 of [[grp.cosets.set-product-laws]]). So $gH$ is a right coset exactly when $g \in N$.

(b) $e H e^{-1} = H$, so $e \in N$. If $g, k \in N$, then, by associativity of set products and $(gk)^{-1} = k^{-1} g^{-1}$,

$$(gk) H (gk)^{-1} = g (k H k^{-1}) g^{-1} = g H g^{-1} = H,$$

so $gk \in N$. If $g \in N$, multiply both sides of $g H g^{-1} = H$ on the left by $g^{-1}$ and on the right by $g$: $H = g^{-1} H g$, so $g^{-1} \in N$. So $N$ is a subgroup. If $h \in H$, then $h H h^{-1} = H h^{-1} = H$ by rule 5, so $H \subseteq N$.

(c) By (a), the left cosets that are also right cosets are the cosets $gH$ with $g \in N$. Each such coset lies in $N$, since $gh \in N$ for $h \in H \subseteq N$ by (b). Conversely, if a left coset $gH$ lies in $N$, then $g = ge \in N$. So these cosets are exactly the left cosets of $H$ contained in $N$, which are the elements of $N/H$, and there are $|N/H|$ of them.

For $H = \lbrace e, s \rbrace$ in $D_n$, Exercise 17 found $N = \lbrace e, s \rbrace$ for odd $n$ and $N = \lbrace e, s, r^{n/2}, r^{n/2} s \rbrace$ for even $n$, so $|N/H|$ is $1$ or $2$, as counted there.

**Techniques.** None from the registry. The proof compares sets by multiplying both sides by an element, and checks the subgroup conditions directly.

**Where else.** $N$ is the normaliser of $H$ ([[grp.cosets.normaliser]]); $N = G$ exactly when $H$ is normal ([[grp.cosets.normal-subgroup]]). When $H$ is finite, $|N/H|$ is also the number of cosets $gH$ fixed by every element of $H$ acting on $G/H$ by left multiplication, a count used in [[grp.sylow.counting]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.19 form=prove marking=judged level=4 check=attacked -->
**Exercise 19.** Let $G$ be a finite group and $H \le G$. Show that some subset of $G$ is at once a left transversal and a right transversal of $H$.

<details>
<summary>Solution</summary>

*Idea.* Group the cosets into blocks, each block containing as many left cosets as right cosets, with every left coset of a block meeting every right coset of the same block. Then pair the left and right cosets of each block in any way, and pick one element from each pair's intersection.

*The blocks.* For $g, g' \in G$ write $g \approx g'$ when $g' = h g k$ for some $h, k \in H$. This is an equivalence relation: $g = e g e$; if $g' = h g k$ then $g = h^{-1} g' k^{-1}$; and if $g' = h g k$ and $g'' = h' g' k'$ then $g'' = (h' h) g (k k')$. The class of $g$ is the set product $D = H g H$. It is a union of left cosets of $H$, because $DH = H g H H = H g H = D$ (rule 5 of [[grp.cosets.set-product-laws]]), so $xH \subseteq D$ for every $x \in D$; likewise $HD = D$ makes it a union of right cosets.

*Left and right cosets in one block meet.* Let $xH$ and $Hy$ be a left and a right coset contained in $D$, with $x = h_1 g k_1$ and $y = h_2 g k_2$. Then $xH = h_1 g H$, since $k_1 H = H$, and $Hy = H g k_2$, since $H h_2 = H$. The element $h_1 g k_2$ lies in both.

*Equal numbers.* $D$ is the disjoint union of the left cosets of $H$ it contains, each with $|H|$ elements ([[grp.cosets.coset]], [[grp.cosets.cosets-same-size]]), so it contains $|D|/|H|$ left cosets. By the same argument it contains $|D|/|H|$ right cosets.

*The transversal.* For each class $D$, list its left cosets $L_1, \dots, L_m$ and its right cosets $R_1, \dots, R_m$, and choose $t_i \in L_i \cap R_i$, which is possible because the two meet. Let $T$ be the set of all the elements chosen, over all classes. Every left coset of $H$ lies in exactly one class, the class of any of its elements, and is one of the $L_i$ there; it contains the chosen $t_i$, and no other chosen element, because the other $L_j$ of that class are disjoint from it and the other classes are disjoint from that class. So $T$ is a left transversal, and in the same way a right transversal.

*What was used.* Finiteness entered only in the count $|D|/|H|$. That count needs only $H$ finite, since then $D = HgH$ has at most $|H|^2$ elements; so the proof works for a finite subgroup of any group (choosing elements in infinitely many classes uses the axiom of choice). Whether a common transversal exists for every subgroup of finite index in an infinite group is not settled here. Another proof applies Hall's marriage theorem to the left and the right cosets, joined when they meet: any $k$ left cosets cover $k|H|$ elements, which no fewer than $k$ right cosets can cover.

For $H = \lbrace e, (1\,2) \rbrace$ in $S_3$ the classes are $H$ and the rest of $S_3$, and the construction gives exactly the four sets counted in Exercise 7(d): $2$ choices of an element of $H$, times $2$ pairings of the left cosets $\lbrace (1\,3), (1\,2\,3) \rbrace$ and $\lbrace (2\,3), (1\,3\,2) \rbrace$ with the right cosets $\lbrace (1\,3), (1\,3\,2) \rbrace$ and $\lbrace (2\,3), (1\,2\,3) \rbrace$, each pair meeting in one element. One of them is $\lbrace e, (1\,3), (2\,3) \rbrace$.

**Techniques.** [[tech.partition-and-compare-sizes]]: each class is split into left cosets, and again into right cosets, all of size $|H|$, and the two numbers of pieces are compared.

**Where else.** The classes $HgH$ are double cosets, studied for their own sake later in this cluster; each is the union of one orbit of $H$ acting by left multiplication on $G/H$ ([[grp.actions.coset-action]]). Exercise 6(b) and Exercise 7(b) found common transversals that are subgroups; that need not happen in general ([[grp.products.complement]]).

</details>

<!-- unit: kind=exercise id=x.grp.cosets.cosets.20 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 20.** In $D_4$, with $r = (1\,2\,3\,4)$ and $s = (2\,4)$ as in [[grp.cosets.eg-cosets-in-d4]], let $H = \lbrace e, s \rbrace$ and $K = \lbrace e, r^2, s, r^2 s \rbrace$.

(a) For each of the pairs $r, rs$ and $r, r^3 s$, decide whether the two elements lie in the same left coset of $H$, and whether they lie in the same right coset of $H$.
(b) List the left cosets of $K$. Show that each is a union of left cosets of $H$, and find $|aK/H|$ for each left coset $aK$.

<details>
<summary>Solution</summary>

**Answer.** (a) $r$ and $rs$: same left coset, different right cosets. $r$ and $r^3 s$: different left cosets, same right coset. (b) The left cosets of $K$ are $K = H \cup r^2 H$ and $rK = \lbrace r, r^3, rs, r^3 s \rbrace = rH \cup r^3 H$; $|aK/H| = 2$ for both.

(a) Use $s r^k = r^{-k} s$ and the criteria of [[grp.cosets.coset-equality]]. For $a = r$, $b = rs$: $a^{-1} b = r^{-1} r s = s \in H$, so $aH = bH$; and $b^{-1} = s r^{-1}$, so $a b^{-1} = r s r^{-1} = r \cdot r s = r^2 s \notin H$, so $Ha \ne Hb$. For $a = r$, $b = r^3 s$: $a^{-1} b = r^{-1} r^3 s = r^2 s \notin H$, so $aH \ne bH$; and $b^{-1} = s r^{-3} = s r$, so $a b^{-1} = r s r = r \cdot r^{-1} s = s \in H$, so $Ha = Hb$. This agrees with the lists in [[grp.cosets.eg-cosets-in-d4]]: $rH = \lbrace r, rs \rbrace$ and $Hr = \lbrace r, r^3 s \rbrace$.

(b) $K$ is a subgroup of order $4$ in a group of order $8$, so it has two left cosets: $K$ and the coset of any element outside it, $rK = \lbrace r, r^3, rs, r^3 s \rbrace$. For any $a$, the set $aK$ is the union of the sets $akH$ for $k \in K$, because $kH \subseteq K$ for $k \in K$ and $k \in kH$. So $K = H \cup r^2 H$, with $r^2 H = \lbrace r^2, r^2 s \rbrace$, and $rK = rH \cup r^3 H$, with $rH = \lbrace r, rs \rbrace$ and $r^3 H = \lbrace r^3, r^3 s \rbrace$. In both cases $|aK/H| = 2$. In general, for $H \le K$, the rule $kH \mapsto akH$ is a bijection from $K/H$ to $aK/H$, since translation by $a$ is injective on subsets (rule 4 of [[grp.cosets.set-product-laws]]); so every left coset of $K$ contains the same number $|K/H|$ of left cosets of $H$.

**Techniques.** [[tech.turn-coset-equality-into-membership]] in (a), where each question about cosets becomes a test of membership in $H$.

**Where else.** Part (b) in general is the first step of the tower law ([[grp.cosets.index-multiplicative.proof-refine-the-partition]]). Part (a) shows that "same left coset" and "same right coset" are different relations, as in [[grp.cosets.false-gh-to-hg-well-defined]].

</details>

## Techniques in this lesson

**[[tech.turn-coset-equality-into-membership]]: replace $aH = bH$ by $a^{-1} b \in H$.** An equation between cosets becomes a statement about one element of $H$, which can be tested. Used here in the criterion [[grp.cosets.coset-equality]] itself, in Proof B of [[grp.cosets.left-right-bijection]], and in Exercises 3, 6, 8, 12 and 20. Where else: [[grp.cosets.quotient-group]], where multiplication of cosets is checked by it; [[grp.cosets.index]]; [[grp.actions.coset-action]].

**[[tech.check-well-definedness]]: when a rule names its input by a representative, try two representatives.** Used here in Proof B of [[grp.cosets.left-right-bijection]], where the check succeeds, and in Exercise 9 and [[grp.cosets.false-gh-to-hg-well-defined]], where it fails. Where else: the multiplication of cosets in [[grp.cosets.quotient-group]]; the sign of a permutation ([[grp.permutations.sign]]); the induced map in [[grp.homs.first-isomorphism]].

**[[tech.partition-and-compare-sizes]]: split a set into blocks of equal size and count the blocks.** Used here in Exercise 2, where $KH$ is split into left cosets of $H$, and in Exercise 19, where a double coset is split into left cosets and again into right cosets. The partition theorem [[grp.cosets.coset]] together with [[grp.cosets.cosets-same-size]] is the supply of blocks. Where else: [[grp.cosets.lagrange]]; [[grp.cosets.index-multiplicative]]; [[grp.cosets.product-formula]].

**[[tech.fibres-are-cosets]]: the elements with a given image form a coset of the kernel.** Used here in [[grp.cosets.eg-matrices-of-fixed-determinant]] and in Exercise 16, for the solutions of $x^n = c$. Where else: [[grp.actions.orbit-stabiliser]], with a stabiliser in place of a kernel; [[grp.homs.first-isomorphism]].

**[[tech.act-on-itself-by-translation]]: let a subgroup act on the group by multiplication.** Used here in [[grp.cosets.coset.proof-orbits-of-right-multiplication]]: multiplying on the left gives the right cosets as orbits, and multiplying on the right, with an inverse to make it a left action, gives the left cosets. Where else: Cayley's theorem ([[grp.permutations.cayley]]); the proof of [[grp.cosets.lagrange]] by a free action; Wielandt's proof of [[grp.sylow.existence]].

**[[tech.search-the-small-groups-first]]: look for a witness in the smallest non-abelian group first.** Used here in Exercises 3 and 10, and behind every witness in the false statements, all of which live in $S_3$ or in $\mathbb{Z}$. Where else: [[grp.zoo.counterexamples]]; [[grp.permutations.a4-no-subgroup-of-order-6]].

**[[tech.drop-a-hypothesis]]: remove one hypothesis and look for a witness.** Used here in [[grp.cosets.false-translates-of-any-subset-partition]] and [[grp.cosets.false-translates-of-a-submonoid-partition]], where the subgroup is replaced by a set missing closure or inverses, and in Exercise 10, where finiteness is dropped. Where else: [[grp.actions.false-monoid-orbit-stabiliser]]; [[grp.cosets.lagrange]]; [[grp.actions.smallest-prime-index]].

**[[tech.tabulate-and-guess]]: tabulate small cases, conjecture, prove.** Used here in Exercise 17. Where else: [[grp.foundations.totient-sum]]; [[grp.pgroups.counting-subgroups]].

**A move not in the registry: translate by an element.** Multiplying a subset by one fixed element is a bijection of $G$, so it can be used to move a set to one that contains $e$, or to compare two sets of the same shape. Used here in [[grp.cosets.cosets-same-size.proof-translation-is-a-bijection]], in [[grp.cosets.cosets-characterised.proof-translate-back-to-a-subgroup]] (translate $S$ by $s^{-1}$ to make it a subgroup), and in Exercises 12(a) and 13(c). It is proposed to the registry under the name "translate by an element"; until it is accepted it has no id to cite.

Exercises 1, 4, 5, 7, 11, 13, 14, 15 and 18 use none of the registered techniques. Each says so in its solution, with what it does instead.

## Connections

- **What the lesson uses.** The statements and the default proofs use only the axioms of a group and of a subgroup, the rule $(gh)^{-1} = h^{-1} g^{-1}$, and the fact that the classes of an equivalence relation partition a set ([[grp.order.equivalence-and-partition]]). Proof A of the partition shows exactly where each of the three subgroup conditions enters. Proof C, some examples and false statements, and some exercises also use the other items listed in `assumes`: actions and the partition into orbits (Proof C), the finite subgroup test (Exercise 10(c) and the false statement on submonoids), powers of commuting elements (Exercise 16), powers of a conjugate (the example of $D_4$ and Exercise 17), the subgroups of $D_4$ (Exercise 15), homomorphisms (the example of the determinant and Exercise 16), and a group of exponent $2$ being abelian (the remark on small groups in the false statement on $gH = Hg$).
- **What uses it.** Lagrange's theorem ([[grp.cosets.lagrange]]) is the partition into cosets combined with the equal sizes of the cosets. The index ([[grp.cosets.index]]) is the number of left cosets, and the bijection [[grp.cosets.left-right-bijection]] makes it independent of the side. The product formula ([[grp.cosets.product-formula]]) counts the left cosets of one subgroup inside a product set, using the notation $X/H$ set up here. Normal subgroups ([[grp.cosets.normal-subgroup]]) are those for which the left and the right cosets agree, and quotient groups ([[grp.cosets.quotient-group]]) multiply cosets by representatives, which needs the check that fails in [[grp.cosets.false-same-coset-same-square]].
- **What it specialises.** The partition into left cosets is the partition into orbits for the action $h \cdot g = g h^{-1}$ of $H$ on $G$ ([[grp.actions.orbits-partition]]; Proof C).
- **What it is the same idea as.** The criterion $aH = bH \iff a^{-1} b \in H$ is, when $H$ is the kernel of a homomorphism $f$, the statement that $f(a) = f(b)$ exactly when $a^{-1} b$ lies in the kernel. So the fibres of a homomorphism are cosets of its kernel ([[grp.homs.first-isomorphism]]; [[grp.cosets.eg-matrices-of-fixed-determinant]]; Exercise 16).
- **What it is easily confused with.** A left coset with the right coset of the same representative ([[grp.cosets.false-left-coset-is-right-coset]]); the bijection $gH \mapsto H g^{-1}$ with the rule $gH \mapsto Hg$, which is not a map in general ([[grp.cosets.false-gh-to-hg-well-defined]]); a left transversal with a right transversal ([[grp.cosets.false-left-transversal-is-right-transversal]]); the product set $SS$ with the set of squares ([[grp.cosets.false-squares-are-the-product-set]]); translates of an arbitrary subset with cosets of a subgroup (the two hypothesis-dropping false statements).
- No connection was looked for outside group theory beyond the geometric examples.

## Check record

**Attack, round 1 (5 December 2026).** A second agent, given only the text, read the whole lesson, re-derived the proofs and solutions and tried to break them. It examined every unit, so every unit is now marked `attacked`. It raised thirteen objections (1 error, 4 gap, 2 unclear, 6 nit). The writer re-derived each one; all thirteen were accepted and fixed, none is open, and no unit is disputed.

1. [[x.grp.cosets.cosets.16]], error. Part (c) said that the step of (a) failing without commutativity is $(x_0^{-1} x)^n = x_0^{-n} x^n$; but here $c = e$, so $x_0 = e$ and that step reads $x^2 = x^2$. What fails is that $A[2]$ is a subgroup. *Fixed:* (c) now names the failing step as the proof that $A[n]$ is a subgroup, with $x = (1\,2)$, $y = (1\,3)$ and $(x y^{-1})^2 = (1\,2\,3) \ne e$; it explains why the chain of equivalences still holds when $x_0 = e$, and gives a separate instance ($x_0 = (1\,3\,2)$, $x = (1\,2)$) where the other step fails. The script asserts both computations.
2. [[x.grp.cosets.cosets.16]], gap. (c) asks to show that $X$ is not a coset of any subgroup, and only left cosets were ruled out. *Fixed:* added the case $X = Kg$, which gives $X = Ke = K$; the script checks that $X$ is neither a left nor a right coset of any subgroup of $S_3$.
3. [[x.grp.cosets.cosets.14]], unclear. (a) and (b) require $T \cap U$ non-empty, while the solution of (c) needs $T \cap U$ empty; a reader carrying the restriction over gets a different answer. *Fixed:* (c) now says "including those with $T \cap U$ empty", and the solution adds that under the restriction $S = G$ would also qualify, since $GX = G$ for non-empty $X$. The script checks this in $S_3$ over all pairs of subsets.
4. [[grp.cosets.cosets-characterised]] and [[grp.cosets.cosets-characterised.proof-translate-back-to-a-subgroup]], gap. The statement says "the subgroup is $s^{-1}S$" for any $s \in S$, claiming uniqueness and independence of $s$, which the proof did not show. *Fixed:* the proof gains a paragraph: if $S = gK'$ then $s \in gK'$, so $sK' = S = sK$ and $K' = s^{-1} S$; the same with another element $t$ gives independence of $s$, and the mirror image covers the right coset.
5. [[x.grp.cosets.cosets.17]], gap. (c) asserted that the elements with $gH = Hg$ are the elements of the cosets found, testing only the representatives $r^k$. *Fixed:* added both directions: $g \in r^k H = H r^k$ gives $gH = r^k H = H r^k = Hg$, and $gH = Hg$ makes $gH$ a right coset, hence one of those found.
6. [[grp.cosets.transversal]], unclear. "then" made listing each coset once sound like a consequence of $e \in T$. *Fixed:* reworded so that it is stated for every left transversal.
7. Front matter, connection from [[grp.cosets.left-right-bijection]] to [[grp.cosets.false-gh-to-hg-well-defined]], unclear. What matters is dependence on the choice of representative, not on $g$. *Fixed:* the reason now says "only when $Hg$ does not depend on which representative $g$ of $gH$ is used".
8. [[x.grp.cosets.cosets.13]], nit. Where else credited part (c) with carrying the partition into cosets to itself, citing [[grp.cosets.cosets-same-size]], which does not use it. *Fixed:* it now says that (c) makes translation preserve intersections, so disjoint cosets go to disjoint cosets, and with $a(gH) = (ag)H$ this shows that $x \mapsto ax$ permutes $G/H$ ([[grp.actions.coset-action]]); the reference to [[grp.cosets.cosets-same-size]] is dropped.
9. [[grp.cosets.eg-residue-classes]], nit. It opened with $n \ge 1$ and ended with $n = 0$. *Fixed:* it now opens with $n \ge 0$, uses division with remainder for $n \ge 1$ only, and treats $n = 0$ separately.
10. [[x.grp.cosets.cosets.16]], nit. (a) attributed $(y^{-1})^n = (y^n)^{-1}$ to commutativity, though it holds in every group. *Fixed:* reworded, with the reason.
11. [[x.grp.cosets.cosets.19]], nit. The set $\lbrace e, (1\,3), (2\,3) \rbrace$ was said to be "found in Exercise 7", but it is not among the answers to 7(a)–(c). *Fixed:* the writer verified that the construction gives exactly the four sets counted in 7(d) ($2$ choices in $H$ times $2$ pairings of the other left and right cosets, each pair meeting in one element), and the text now says so. The script enumerates the construction for this instance and compares with the four sets of 7(d).
12. [[grp.cosets.coset.proof-orbits-of-right-multiplication]] and [[grp.cosets.false-left-coset-is-right-coset]], nit. Proof C cites [[grp.actions.action]], and the remark on groups of order at most $5$ cites [[grp.foundations.exponent-two-abelian]], neither in `assumes`; the remark also rests on results of the next lesson. *Fixed:* both ids (anchors in `lessons/blueprint/clusters.yaml`) are added to `assumes` with reasons, and the remark now says that it is not proved here and rests on two results proved only in the next lesson. Proof C's Uses also lists [[grp.foundations.inverse-of-product]], which it uses.
13. Connections, "What the lesson uses", nit. It claimed only the group and subgroup axioms, the inverse of a product and the partition by classes, though other items are used. *Fixed:* the bullet now confines that claim to the statements and default proofs, and lists where the other items of `assumes` are used.

*Changed in substance:* [[x.grp.cosets.cosets.16]], [[x.grp.cosets.cosets.14]], [[grp.cosets.cosets-characterised.proof-translate-back-to-a-subgroup]], [[x.grp.cosets.cosets.17]], [[x.grp.cosets.cosets.19]], [[x.grp.cosets.cosets.13]], [[grp.cosets.false-left-coset-is-right-coset]], the front matter (`assumes`), and the Connections section. *Changed in wording only:* [[grp.cosets.transversal]], [[grp.cosets.eg-residue-classes]], [[grp.cosets.coset.proof-orbits-of-right-multiplication]] (its Uses line), and the reason of one connection in the front matter. No unit was added and no id changed.

**Attack, round 2 (5 December 2026).** A second agent, given only the text, re-read the units changed in round 1: [[x.grp.cosets.cosets.13]], [[x.grp.cosets.cosets.14]], [[x.grp.cosets.cosets.16]], [[x.grp.cosets.cosets.17]], [[x.grp.cosets.cosets.19]], [[grp.cosets.cosets-characterised]] with [[grp.cosets.cosets-characterised.proof-translate-back-to-a-subgroup]], [[grp.cosets.false-left-coset-is-right-coset]], [[grp.cosets.transversal]], [[grp.cosets.eg-residue-classes]] and [[grp.cosets.coset.proof-orbits-of-right-multiplication]], together with the front matter `assumes` and the Connections section. All these units were already marked `attacked`. It raised three objections (1 gap, 1 unclear, 1 nit), numbered on from round 1. The writer re-derived each one; all three were accepted and fixed, none is open, and no unit is disputed.

14. Front matter, connection from [[grp.cosets.left-right-bijection]] to [[grp.cosets.false-gh-to-hg-well-defined]], unclear. The reason ended "and in $S_3$ it does", but whether $Hg$ depends on the representative is decided by the subgroup, not by $S_3$ alone (for $H = A_3$, $\lbrace e \rbrace$ or $S_3$ it does not); and "only when" undersold "exactly when". *Fixed:* the reason now says the rule is a map exactly when $Hg$ does not depend on the representative, and that for $H = \lbrace e, (1\,2) \rbrace$ in $S_3$ it does depend on it. In the same spirit the Connections section now calls the rule "not a map in general".
15. [[grp.cosets.cosets-characterised]] and [[grp.cosets.cosets-characterised.proof-translate-back-to-a-subgroup]], gap. The summary claimed that the cosets of subgroups, which include right cosets, are exactly the subsets satisfying the condition, but the proof never showed that a right coset $Kg$ satisfies it; so "every right coset is a left coset" was not proved either. *Fixed:* part 2 of the statement is now an equivalence of three conditions: (i) a left coset of some subgroup, (ii) a right coset of some subgroup, (iii) $a b^{-1} c \in S$ for all $a, b, c \in S$, with the uniqueness of each subgroup stated. The proof adds the mirror computation $(k_1 g)(k_2 g)^{-1}(k_3 g) = (k_1 k_2^{-1} k_3) g \in Kg$ for (ii) implies (iii), cites [[grp.foundations.inverse-of-product]] in both computations, and ends with a sentence drawing both conversions (left to right and right to left) from the cycle of implications. The summary sentence now states both conversions. The script checks part 2 on every non-empty subset of $S_3$ and of $D_4$ (the three conditions agree, and the subgroups are $s^{-1} S$ and $S s^{-1}$ and are unique); since the statement is general, the unit is not marked `script`.
16. Front matter `assumes`, nit. The reason for [[grp.foundations.finite-subgroup-test]] named only Exercise 10(c), but [[grp.cosets.false-translates-of-a-submonoid-partition]] uses it twice; the reason for [[grp.foundations.conjugate-power]] named only Exercise 17, but [[grp.cosets.eg-cosets-in-d4]] uses $s r^k = r^{-k} s$ without citing it. *Fixed:* both reasons now list these uses; the $D_4$ example derives $s r^k s^{-1} = (s r s^{-1})^k = r^{-k}$ and cites [[grp.foundations.conjugate-power]]; the Connections section's list of where the items of `assumes` are used names the $D_4$ example too.

*Changed in substance:* [[grp.cosets.cosets-characterised]] (part 2 is now a three-way equivalence that includes right cosets) and [[grp.cosets.cosets-characterised.proof-translate-back-to-a-subgroup]] (the mirror computation and the closing sentence). *Changed in wording only:* [[grp.cosets.eg-cosets-in-d4]] (the reason and citation for $s r^k = r^{-k} s$, already asserted by the script), the front matter (the reason of one connection and of two entries of `assumes`), and the Connections section (two phrases). No unit was added and no id changed.

**Script.** `checks/cosets.py` uses plain Python and composes permutations from right to left, as the lesson does. It asserts every concrete claim of the following units, and these are marked `script`: the pair [[grp.cosets.pair-residues-and-s3]] (the residue classes modulo $3$ on a window of integers, and every left and right coset of $\lbrace e, (1\,2) \rbrace$ in $S_3$, with the inversion between them); the examples [[grp.cosets.eg-cosets-in-s3]] (the whole table) and [[grp.cosets.eg-cosets-in-d4]] (the model of $D_4$ by permutations, $s r = r^3 s$, and both families of cosets of $\langle r \rangle$ and of $\lbrace e, s \rbrace$); the witnesses of all seven false statements (the two about $\mathbb{Z}$ on a finite window of integers); and the answers to Exercises 1, 2, 3, 5, 6, 7, 9, 10, 12 (the example in $S_3$), 14, 15, 16 and 20. Every permutation product written in the lesson is recomputed by the script.

The script also checks instances that do not earn the mark `script`, because the units claim more than the instances: the rule of Exercise 17 for $n = 3, \dots, 12$; the count of Exercise 18 for every subgroup of $S_4$ and of $D_4$; and the construction of Exercise 19 for every subgroup of $S_4$, of $A_4$ and of $D_4$. The script also checks, for Exercise 19, every run of the construction for $\lbrace e, (1\,2) \rbrace$ in $S_3$, and for Exercise 14(c), the remark on $S = G$ over all pairs of subsets of $S_3$. Since round 2 it also checks part 2 of [[grp.cosets.cosets-characterised]] on every non-empty subset of $S_3$ and of $D_4$, which likewise does not earn the mark. The statements, the proofs, the examples [[grp.cosets.eg-residue-classes]], [[grp.cosets.eg-geometric-cosets]], [[grp.cosets.eg-matrices-of-fixed-determinant]] and [[grp.cosets.eg-odd-integers]], and Exercises 4, 8, 11, 13, 17, 18 and 19 are not marked `script`; like every unit, they are marked `attacked`.

**Independent mathematics review, 10 December 2026.** Re-derived the arguments for coset partitions, translation, inversion and transversals, and the criterion that characterises cosets among subsets. SageMath reproduced the left and right cosets in $S_3$, $D_4$, $Q_8$ and $A_4$, the residue classes modulo 12, and the determinant fibres of $GL_2(\mathbb F_3)$. The lesson's computation script also passed.
