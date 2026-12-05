---
id: lesson.grp.pgroups.order-p-squared
title: Groups of order p² are abelian
cluster: grp.pgroups
state: draft
assumes:
  - id: grp.pgroups.centre-nontrivial
    reason: Proofs A and B of the main theorem start from a non-trivial centre, and so does the part of the centraliser proposition about groups of order p^3. Proof C does not use it.
  - id: grp.cosets.lagrange
    reason: Every proof limits the orders of subgroups and elements of a group of order p^2 to 1, p and p^2, and the centraliser proposition turns strict inclusions into proper divisibility.
  - id: grp.cosets.centre
    reason: Proof A uses that Z(G) is a subgroup and is normal, so that G/Z(G) is a group.
  - id: grp.cosets.centraliser
    reason: The centraliser proposition, and Proof B through it, use that C_G(x) is a subgroup of G.
  - id: grp.cosets.quotient-group
    reason: Proof A forms the quotient group G/Z(G) and computes its order.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: Proof A concludes that G is abelian because G/Z(G) is cyclic. Exercise 3 asks for the missing step of its proof.
  - id: grp.actions.smallest-prime-index
    reason: Proof C shows that a subgroup of order p, which has index p, is normal in a group of order p^2.
  - id: grp.cosets.product-formula
    reason: Proof C and the first proof of the classification count the set HK as |H||K|/|H ∩ K|.
  - id: grp.products.internal-direct-product
    reason: Proof C and the first proof of the classification recognise a group of order p^2 without elements of order p^2 as the direct product of two subgroups of order p.
  - id: grp.foundations.cyclic-classification
    reason: Both proofs of the classification identify a group of order p^2 that has an element of order p^2 with C_(p^2), and Proof C and the first proof of the classification identify each subgroup of order p with C_p.
  - id: grp.foundations.order-of-power
    reason: Both proofs of the classification and the pair use that g^k has order n / gcd(n, k) when g has order n.
  - id: grp.actions.class-equation
    reason: The centraliser proposition turns the order of a centraliser into the size of a conjugacy class.
  - id: grp.cosets.normal-subgroup
    reason: Proof C uses that a normal subgroup contains every conjugate of its elements, to place a commutator in H and in K.
  - id: grp.actions.orbit-stabiliser
    reason: Exercise 14(c) turns a trivial stabiliser into an orbit of p^2 points.
  - id: grp.homs.correspondence
    reason: Exercise 17(c) counts the subgroups of order p^2 containing the centre through the subgroups of G/Z(G).
  - id: grp.permutations.order-from-cycle-type
    reason: Exercise 4(d) uses that the order of a permutation is the least common multiple of its cycle lengths.
  - id: grp.sylow.order-pq
    reason: Exercise 16 uses it for the groups of order 15 and for the non-abelian groups C_p x| C_q.
  - id: grp.sylow.counting
    reason: Exercise 16 counts the Sylow subgroups of a group of order 45.
  - id: grp.cosets.index-two-normal
    reason: Proof C remarks that for p = 2 its normality step is this fact, the case p = 2 of grp.actions.smallest-prime-index.
techniques: [tech.rule-out-cyclic-central-quotient, tech.work-in-a-quotient, tech.squeeze-a-centraliser, tech.use-the-smallest-prime-divisor, tech.recognise-a-product-from-inside, tech.split-cases-by-largest-element-order, tech.separate-existence-completeness-distinctness, tech.distinguish-by-an-invariant, tech.count-elements-by-order, tech.do-linear-algebra-over-fp, tech.orbit-sizes-divide-the-order, tech.class-equation, tech.turn-coset-equality-into-membership, tech.pin-down-a-map-by-generator-images, tech.search-the-small-groups-first, tech.compare-the-order-with-n-factorial, tech.count-by-successive-choices, tech.tabulate-and-guess, tech.lift-from-a-quotient]
connections:
  - from: grp.pgroups.order-p-squared
    rel: uses
    to: grp.cosets.quotient-by-centre-cyclic
    reason: Proof A rules out a centre of order p because the quotient by it would be cyclic of order p.
  - from: grp.pgroups.order-p-squared
    rel: uses
    to: grp.pgroups.centre-nontrivial
    reason: Proofs A and B both need a centre of order at least p; Proof C avoids it.
  - from: grp.pgroups.centre-index-at-least-p-squared
    rel: generalises
    to: grp.pgroups.order-p-squared
    reason: If a group of order p^2 were non-abelian its centre would have index at least p^2, so it would be trivial, against grp.pgroups.centre-nontrivial.
  - from: grp.pgroups.order-p-squared.proof-centraliser-too-big
    rel: same-idea-as
    to: grp.pgroups.centre-index-at-least-p-squared.proof-centraliser-of-outside-element
    reason: Both place C_G(x) strictly between Z(G) and G for x outside the centre and find no room for it.
  - from: grp.pgroups.order-p-squared-classification
    rel: specialises
    to: grp.abelian.finite-structure
    reason: Once G is known to be abelian, the two groups of order p^2 are the two abelian groups of order p^2 that the structure theorem lists.
  - from: grp.pgroups.subgroups-of-order-p-squared-group
    rel: specialises
    to: grp.pgroups.elementary-abelian-subgroup-count
    reason: The p + 1 subgroups of order p of C_p x C_p are the case n = 2, k = 1 of the Gaussian binomial count, (p^2 - 1)/(p - 1).
  - from: grp.pgroups.subgroups-of-order-p-squared-group
    rel: illuminates
    to: grp.pgroups.unique-subgroup-of-order-p
    reason: Part 3 is the smallest case of the theorem that a p-group with a unique subgroup of order p is cyclic or generalised quaternion; at order p^2 the quaternion case cannot occur.
  - from: grp.pgroups.non-abelian-order-p-cubed-shape
    rel: uses
    to: grp.pgroups.order-p-squared-classification
    reason: G/Z(G) has order p^2 and is not cyclic, so it is C_p x C_p (Exercise 12).
  - from: grp.pgroups.order-p-squared
    rel: contrasts-with
    to: grp.sylow.order-pq
    reason: An order with two prime factors forces commutativity when the primes are equal; when they differ, S_3 shows it need not, and grp.sylow.order-pq says exactly when it does.
checks:
  scripts: [checks/order_p_squared.py]
  attack: {date: 2026-12-05, objections: 16, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 8 units round 1 changed or found an error or gap in, the front matter, the Techniques entries and the Check record"}
---

# Groups of order p² are abelian

Throughout, $p$ is a prime. Groups are written multiplicatively with identity $e$, except that $C_n$ is often written additively as the integers modulo $n$, and $C_p \times C_p$ as pairs of integers modulo $p$ added componentwise; each place where that is done says so. $Z(G)$ is the centre of $G$ and $C_G(x)$ the centraliser of $x$.

## Two cases first

<!-- unit: kind=pair id=grp.pgroups.pair-c9-and-c3-by-c3 check=attacked,script -->
**Two groups of order nine.**

*Case 1: the cyclic group of order $9$.* Let $C_9 = \langle g \rangle$ with $g$ of order $9$. The element $g^k$ has order $9 / \gcd(9, k)$ ([[grp.foundations.order-of-power]]). So $g^3$ and $g^6$ have order $3$, the six powers $g^k$ with $k$ not divisible by $3$ have order $9$, and $e$ has order $1$. The only subgroup of order $3$ is $\lbrace e, g^3, g^6 \rbrace$, since a subgroup of order $3$ consists of $e$ and two elements of order $3$, and there are only two. Any two powers of $g$ commute: $g^i g^j = g^{i+j} = g^j g^i$.

*Case 2: the group $C_3 \times C_3$.* Write its elements as pairs $(a, b)$ of integers modulo $3$, added componentwise. Every pair satisfies $(a, b) + (a, b) + (a, b) = (3a, 3b) = (0, 0)$, so all eight elements other than $(0, 0)$ have order $3$. They fall into four subgroups of order $3$, each holding two of them:

$$\langle (1,0) \rangle,\quad \langle (0,1) \rangle,\quad \langle (1,1) \rangle,\quad \langle (1,2) \rangle .$$

Addition of pairs is commutative, so this group is abelian too.

The same comparison one prime lower: $C_4$ has one element of order $2$, and $C_2 \times C_2 = V_4$ has three.

**Prompt.** What do the two groups of order $9$ share, and what tells them apart? Then try to write down a third group of order $9$ that is not abelian: suppose $G$ has order $9$ and $a, b \in G$ with $ab \ne ba$. What can the centre of $G$ be, and what does that say about the centraliser of $a$?

<details>
<summary>What the two cases share</summary>

Both are abelian, and in both the centre is the whole group. They are told apart by the number of elements of order $3$: two in $C_9$ and eight in $C_3 \times C_3$. An isomorphism carries elements of order $3$ to elements of order $3$, so the two groups are not isomorphic.

The attempt at a third group fails, and the reason is the subject of this lesson. If $G$ has order $9$ and $a$ does not commute with $b$, then $a \notin Z(G)$. The centre is a subgroup, so its order divides $9$ ([[grp.cosets.lagrange]]); it is not trivial ([[grp.pgroups.centre-nontrivial]]); and it is not $G$, because $a$ is not in it. So $\lvert Z(G) \rvert = 3$. The centraliser $C_G(a)$ is a subgroup containing all of $Z(G)$ and also $a$, so it has more than $3$ elements; its order divides $9$, so it is $9$, and $a$ commutes with every element of $G$, including $b$. That contradicts $ab \ne ba$. So every group of order $9$ is abelian, and the classification below shows that $C_9$ and $C_3 \times C_3$ are the only two.

</details>

## Statements

<!-- unit: kind=theorem id=grp.pgroups.order-p-squared check=attacked -->
**Theorem (groups of order $p^2$ are abelian).** Let $p$ be a prime and let $G$ be a group of order $p^2$. Then $G$ is abelian.

Every proof below uses that $p$ is prime, through Lagrange's theorem: the subgroups of $G$, and the orders of its elements, can only have the sizes $1$, $p$ and $p^2$. The exponent $2$ matters too: groups of order $p^3$ need not be abelian ([[grp.pgroups.false-order-p-cubed-abelian]]).

<!-- unit: kind=theorem id=grp.pgroups.order-p-squared-classification check=attacked -->
**Theorem (the two groups of order $p^2$).** Let $p$ be a prime. Every group of order $p^2$ is isomorphic to exactly one of

$$C_{p^2} \qquad\text{and}\qquad C_p \times C_p .$$

A group $G$ of order $p^2$ is isomorphic to $C_{p^2}$ exactly when it has an element of order $p^2$, and exactly when it has $p - 1$ elements of order $p$. Otherwise every element of $G$ other than $e$ has order $p$, and there are $p^2 - 1$ of them.

<!-- unit: kind=theorem id=grp.pgroups.centraliser-sandwich check=attacked -->
**Proposition (a centraliser lies strictly between the centre and the group).** Let $G$ be any group and let $x \in G$ be an element that is not in $Z(G)$. Then

$$Z(G) \subsetneq C_G(x) \subsetneq G .$$

If $G$ is finite, $\lvert Z(G) \rvert$ is a proper divisor of $\lvert C_G(x) \rvert$ and $\lvert C_G(x) \rvert$ is a proper divisor of $\lvert G \rvert$ (a proper divisor of $n$ is a divisor other than $n$); in particular $\lvert C_G(x) \rvert \ge 2 \lvert Z(G) \rvert$.

If $G$ is a non-abelian group of order $p^3$, then $\lvert Z(G) \rvert = p$, and every element outside $Z(G)$ has a centraliser of order $p^2$ and a conjugacy class of $p$ elements.

<!-- unit: kind=theorem id=grp.pgroups.subgroups-of-order-p-squared-group check=attacked -->
**Proposition (the subgroups of the groups of order $p^2$).** Let $p$ be a prime.

1. $C_{p^2}$ has exactly $p - 1$ elements of order $p$ and exactly one subgroup of order $p$. It has $3$ subgroups in all.
2. $C_p \times C_p$ has exactly $p^2 - 1$ elements of order $p$ and exactly $p + 1$ subgroups of order $p$. It has $p + 3$ subgroups in all.
3. A group of order $p^2$ with exactly one subgroup of order $p$ is cyclic.

## Proofs

<!-- unit: kind=proof id=grp.pgroups.centraliser-sandwich.proof-one-element-in-one-out of=grp.pgroups.centraliser-sandwich check=attacked -->
**Proof of the centraliser proposition.**

*Idea.* The element $x$ itself is in $C_G(x)$ but not in $Z(G)$; an element that fails to commute with $x$ is in $G$ but not in $C_G(x)$.

Every element of $Z(G)$ commutes with every element of $G$, in particular with $x$, so $Z(G) \subseteq C_G(x)$. The element $x$ commutes with itself, so $x \in C_G(x)$, and $x \notin Z(G)$ by hypothesis; so the first inclusion is strict. Since $x \notin Z(G)$, some $g \in G$ satisfies $gx \ne xg$; this $g$ is not in $C_G(x)$, so the second inclusion is strict.

Now let $G$ be finite. $Z(G)$ and $C_G(x)$ are subgroups of $G$ ([[grp.cosets.centre]], [[grp.cosets.centraliser]]), and $Z(G)$ is a subgroup of $C_G(x)$ because it is a subgroup of $G$ contained in $C_G(x)$. By Lagrange's theorem ([[grp.cosets.lagrange]]) applied to $Z(G) \le C_G(x)$ and to $C_G(x) \le G$, each order divides the next, and the divisors are proper because the inclusions are strict. In particular $\lvert C_G(x) \rvert = [C_G(x) : Z(G)] \cdot \lvert Z(G) \rvert$ with $[C_G(x) : Z(G)] \ge 2$.

Let $G$ be non-abelian of order $p^3$. The divisors of $p^3$ are $1, p, p^2, p^3$. The centre is not trivial ([[grp.pgroups.centre-nontrivial]]), so $\lvert Z(G) \rvert \ge p$. Since $G$ is not abelian some $x$ lies outside $Z(G)$, and for each such $x$ the orders satisfy

$$p \le \lvert Z(G) \rvert < \lvert C_G(x) \rvert < p^3 ,$$

all three being powers of $p$. So $\lvert C_G(x) \rvert$ is a power of $p$ larger than $\lvert Z(G) \rvert \ge p$ and smaller than $p^3$, which leaves only $\lvert C_G(x) \rvert = p^2$; and then $\lvert Z(G) \rvert$ is a power of $p$ that is at least $p$ and smaller than $p^2$, so $\lvert Z(G) \rvert = p$. The conjugacy class of $x$ has $[G : C_G(x)] = p^3 / p^2 = p$ elements ([[grp.actions.class-equation]]). $\blacksquare$

*Uses.* [[grp.cosets.centre]], [[grp.cosets.centraliser]], [[grp.cosets.lagrange]]; for groups of order $p^3$ also [[grp.pgroups.centre-nontrivial]] and [[grp.actions.class-equation]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.pgroups.order-p-squared.proof-quotient-by-centre-cyclic of=grp.pgroups.order-p-squared check=attacked -->
**Proof A of the theorem: the quotient by the centre would be cyclic.**

*Idea.* The centre has order $p$ or $p^2$. If it had order $p$, the quotient by it would have prime order, hence be cyclic, and a cyclic quotient by the centre forces the group to be abelian, which would make the centre everything.

Let $Z = Z(G)$. It is a subgroup of $G$ ([[grp.cosets.centre]]), so $\lvert Z \rvert$ is $1$, $p$ or $p^2$ by Lagrange's theorem. It is not $1$, because a group of order $p^2$ is a non-trivial $p$-group and so has non-trivial centre ([[grp.pgroups.centre-nontrivial]]).

Suppose $\lvert Z \rvert = p$. The subgroup $Z$ is normal: for $z \in Z$ and $g \in G$, $g z g^{-1} = z g g^{-1} = z$. So $G/Z$ is a group ([[grp.cosets.quotient-group]]) of order $p^2 / p = p$. A group of prime order $p$ is cyclic: an element other than the identity generates a subgroup whose order divides $p$ and is more than $1$, so is $p$, and that subgroup is the whole group. So $G/Z$ is cyclic, and by [[grp.cosets.quotient-by-centre-cyclic]] $G$ is abelian. But then every element is central, $Z = G$, and $\lvert Z \rvert = p^2 \ne p$. This contradiction shows $\lvert Z \rvert \ne p$.

So $\lvert Z \rvert = p^2$, which means $Z = G$: every element of $G$ commutes with every other. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.cosets.centre]], [[grp.pgroups.centre-nontrivial]], [[grp.cosets.quotient-group]], [[grp.cosets.quotient-by-centre-cyclic]]. It does not use [[grp.pgroups.centre-index-at-least-p-squared]], whose case $n = 2$ is this theorem.
*Packaging.* A case split on $\lvert Z(G) \rvert$, with the middle case refuted by contradiction.

<!-- unit: kind=proof id=grp.pgroups.order-p-squared.proof-centraliser-too-big of=grp.pgroups.order-p-squared check=attacked -->
**Proof B of the theorem: no room for a centraliser.**

*Idea.* An element outside the centre would have a centraliser strictly between the centre and the group. With the centre of order at least $p$ and the group of order $p^2$, there is no room between them.

Suppose $G$ is not abelian, and choose $x \in G$ outside $Z(G)$. By [[grp.pgroups.centraliser-sandwich]], $\lvert Z(G) \rvert$ is a proper divisor of $\lvert C_G(x) \rvert$, which is a proper divisor of $p^2$. The divisors of $p^2$ are $1$, $p$ and $p^2$, so $\lvert C_G(x) \rvert = p$ and then $\lvert Z(G) \rvert = 1$. But the centre of a non-trivial $p$-group is not trivial ([[grp.pgroups.centre-nontrivial]]). This contradiction shows that $G$ is abelian. $\blacksquare$

*Uses.* [[grp.pgroups.centraliser-sandwich]] (and through it [[grp.cosets.lagrange]]), [[grp.pgroups.centre-nontrivial]].
*Packaging.* Contradiction.

<!-- unit: kind=proof id=grp.pgroups.order-p-squared.proof-two-normal-subgroups-of-order-p of=grp.pgroups.order-p-squared check=attacked -->
**Proof C of the theorem: two normal subgroups of order $p$.**

*Idea.* If no element has order $p^2$, take two different subgroups of order $p$. Each has index $p$, the smallest prime dividing $p^2$, so each is normal; they meet only in $e$, so their elements commute with one another, and together they fill $G$.

By Lagrange's theorem the order of every element of $G$ is $1$, $p$ or $p^2$.

*Case 1: some $g \in G$ has order $p^2$.* Then $\langle g \rangle$ has $p^2$ elements, so it is $G$, and any two elements $g^i, g^j$ commute because $g^i g^j = g^{i+j} = g^j g^i$.

*Case 2: no element has order $p^2$.* Then every element other than $e$ has order $p$. Choose $x \ne e$ and put $H = \langle x \rangle$, a subgroup of order $p$. Since $p < p^2$ there is $y \in G$ outside $H$; put $K = \langle y \rangle$, also of order $p$. The intersection $H \cap K$ is a subgroup of $K$, so its order divides $p$; it is not all of $K$, because $y \in K$ and $y \notin H$; so $H \cap K = \lbrace e \rbrace$.

Both $H$ and $K$ have index $p$ in $G$, and $p$ is the smallest (indeed the only) prime dividing $\lvert G \rvert = p^2$, so both are normal by [[grp.actions.smallest-prime-index]]. (For $p = 2$ this is the fact that a subgroup of index $2$ is normal, [[grp.cosets.index-two-normal]].)

The elements of $H$ commute with those of $K$. Let $h \in H$ and $k \in K$. The element $h k h^{-1} k^{-1}$ equals $h \cdot (k h^{-1} k^{-1})$, a product of two elements of $H$ since $H$ is normal, and it equals $(h k h^{-1}) \cdot k^{-1}$, a product of two elements of $K$ since $K$ is normal. So it lies in $H \cap K = \lbrace e \rbrace$, and $hk = kh$.

By the product formula ([[grp.cosets.product-formula]]) the set $HK$ has $\lvert H \rvert \lvert K \rvert / \lvert H \cap K \rvert = p^2$ elements, so $HK = G$. Two elements of $G$ can therefore be written $hk$ and $h'k'$ with $h, h' \in H$ and $k, k' \in K$. Using that elements of $H$ commute with elements of $K$, and that $H$ and $K$ are cyclic and so abelian,

$$(hk)(h'k') = h h' k k' = h' h k' k = (h'k')(hk) .$$

So $G$ is abelian. In this case [[grp.products.internal-direct-product]] gives more: $G$ is isomorphic to $H \times K \cong C_p \times C_p$. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.actions.smallest-prime-index]], [[grp.cosets.normal-subgroup]], [[grp.cosets.product-formula]]; [[grp.products.internal-direct-product]] and [[grp.foundations.cyclic-classification]] (a group of order $p$ is $C_p$) only for the isomorphism type. It uses neither the centre nor any count of conjugacy classes.
*Packaging.* A case split on the largest order of an element; each case direct.

**Comparing the three proofs.** Proofs A and B both rest on [[grp.pgroups.centre-nontrivial]], which is the class equation in disguise; they differ in what they do with it, so they count as two ideas. Proof A works in the quotient $G/Z(G)$ and needs the lemma on cyclic quotients ([[grp.cosets.quotient-by-centre-cyclic]]). Proof B works with one element and its centraliser and needs only Lagrange's theorem. Both generalise in the same direction, to "the centre of a non-abelian group never has prime index" and so to [[grp.pgroups.centre-index-at-least-p-squared]]: Proof A because a quotient of prime order is cyclic, Proof B because a subgroup of prime index has nothing strictly between it and the whole group. Proof B also gives the finer information of the centraliser proposition, which is what settles the class sizes of a non-abelian group of order $p^3$.

Proof C has a different skeleton. It never mentions the centre or conjugacy classes, and it proves at the same time that $G$ is isomorphic to $C_{p^2}$ or to $C_p \times C_p$ (though not that these two differ). It uses the normality of subgroups of the smallest prime index ([[grp.actions.smallest-prime-index]]), which is where the equality of the two primes enters: in a group of order $pq$ with $p < q$, a subgroup of order $q$ has index $p$ and is normal, but a subgroup of order $p$ has index $q$ and need not be ([[grp.pgroups.false-order-two-primes-abelian]]). Proof C does not extend to order $p^3$, where subgroups of order $p$ have index $p^2$.

<!-- unit: kind=proof id=grp.pgroups.order-p-squared-classification.proof-split-by-largest-element-order of=grp.pgroups.order-p-squared-classification check=attacked -->
**First proof of the classification: split by the largest element order.**

*Idea.* An element of order $p^2$ makes $G$ cyclic. Otherwise two subgroups of order $p$ that meet only in $e$ make $G$ a direct product. The groups on the list are told apart by whether they have an element of order $p^2$.

*Existence.* $C_{p^2}$, the integers modulo $p^2$ under addition, and $C_p \times C_p$, pairs of integers modulo $p$ added componentwise, are groups of order $p^2$.

*Every group of order $p^2$ is one of them.* Let $\lvert G \rvert = p^2$. If some $g \in G$ has order $p^2$ then $G = \langle g \rangle$ is cyclic of order $p^2$, and so $G \cong C_{p^2}$ ([[grp.foundations.cyclic-classification]]). If not, choose $H = \langle x \rangle$ and $K = \langle y \rangle$ of order $p$ with $y \notin H$, as in Case 2 of Proof C; then $H \cap K = \lbrace e \rbrace$ and $HK = G$ by the same count. Here $G$ is abelian by [[grp.pgroups.order-p-squared]], so $H$ and $K$ are normal without further argument, and [[grp.products.internal-direct-product]] gives $G \cong H \times K \cong C_p \times C_p$.

*No group is both.* $C_{p^2}$ has an element of order $p^2$, namely $1$. In $C_p \times C_p$ every element satisfies $p \cdot (a, b) = (pa, pb) = (0, 0)$, so no element has order $p^2$. An isomorphism preserves the order of each element, so the two groups are not isomorphic. The same argument shows that $G \cong C_{p^2}$ exactly when $G$ has an element of order $p^2$.

*The count of elements of order $p$.* In $C_{p^2}$, written additively, the element $k$ has order $p^2 / \gcd(p^2, k)$ ([[grp.foundations.order-of-power]]), which is $p$ exactly when $p$ divides $k$ and $k \ne 0$; there are $p - 1$ such $k$ modulo $p^2$, namely $p, 2p, \dots, (p-1)p$. In $C_p \times C_p$ every element other than $(0, 0)$ has order $p$, by the computation above, so there are $p^2 - 1$. Since $p - 1 \ne p^2 - 1$, a group of order $p^2$ is isomorphic to $C_{p^2}$ exactly when it has $p - 1$ elements of order $p$, and otherwise it is $C_p \times C_p$, in which every element other than $e$ has order $p$. $\blacksquare$

*Uses.* [[grp.pgroups.order-p-squared]], [[grp.cosets.lagrange]], [[grp.cosets.product-formula]], [[grp.products.internal-direct-product]], [[grp.foundations.cyclic-classification]], [[grp.foundations.order-of-power]].
*Packaging.* Existence, completeness by two cases, distinctness by an invariant. The completeness step has the same skeleton as Proof C of the theorem.

<!-- unit: kind=proof id=grp.pgroups.order-p-squared-classification.proof-distinct-by-elements-of-order-p of=grp.pgroups.order-p-squared-classification check=attacked -->
**Second proof of the classification: count the solutions of $x^p = e$.**

*Idea.* In an abelian group the solutions of $x^p = e$ form a subgroup. Its order, $p$ or $p^2$, decides which group $G$ is, and the number of elements of order $p$ tells the two groups apart.

Let $\lvert G \rvert = p^2$. By [[grp.pgroups.order-p-squared]], $G$ is abelian. Let $\Omega = \lbrace x \in G : x^p = e \rbrace$.

*$\Omega$ is a subgroup.* It contains $e$. If $x, y \in \Omega$ then, because $G$ is abelian, $(x y^{-1})^p = x^p (y^p)^{-1} = e$, so $x y^{-1} \in \Omega$.

*$\Omega$ is not trivial.* Choose $x \ne e$. Its order is $p$ or $p^2$. If it is $p$ then $x \in \Omega$. If it is $p^2$ then $x^p$ has order $p^2 / \gcd(p^2, p) = p$ ([[grp.foundations.order-of-power]]), so $x^p \in \Omega$ and $x^p \ne e$. By Lagrange's theorem, $\lvert \Omega \rvert$ is $p$ or $p^2$.

*If $\lvert \Omega \rvert = p$.* The $p^2 - p$ elements outside $\Omega$ do not satisfy $x^p = e$, so their order is neither $1$ nor $p$, and is $p^2$. Any one of them generates $G$, and $G \cong C_{p^2}$ by [[grp.foundations.cyclic-classification]].

*If $\lvert \Omega \rvert = p^2$.* Every element satisfies $x^p = e$. Write $G$ additively. For an integer $k$ the element $kx$ depends only on $k$ modulo $p$, because $px = 0$, so this defines a product of an element of the field $\mathbb{F}_p$ (the integers modulo $p$) with an element of $G$. The laws of a vector space, $(k + l)x = kx + lx$, $k(x + y) = kx + ky$, $(kl)x = k(lx)$ and $1x = x$, are the laws of exponents in an abelian group. A vector space of dimension $d$ over $\mathbb{F}_p$ has $p^d$ elements, so $G$ has dimension $2$. If $u, v$ is a basis, the map $(a, b) \mapsto au + bv$ from $C_p \times C_p$ to $G$ is a bijection, and it is additive, so it is an isomorphism. (This is the case $n = 2$ of [[grp.pgroups.elementary-abelian]].)

*Distinctness, and the count.* The elements of order $p$ are the elements of $\Omega$ other than $e$. In $C_{p^2}$, written additively, $px \equiv 0$ modulo $p^2$ exactly when $p$ divides $x$, so $\Omega = \lbrace 0, p, 2p, \dots, (p-1)p \rbrace$ and there are $p - 1$ elements of order $p$. In $C_p \times C_p$ every element is in $\Omega$, so there are $p^2 - 1$. Since $p^2 - 1 > p - 1$ and an isomorphism carries elements of order $p$ to elements of order $p$, the two groups are not isomorphic. $\blacksquare$

*Uses.* [[grp.pgroups.order-p-squared]], [[grp.cosets.lagrange]], [[grp.foundations.order-of-power]], [[grp.foundations.cyclic-classification]].
*Packaging.* A case split on $\lvert \Omega \rvert$; distinctness by counting.

**Comparing the two proofs of the classification.** Both need the theorem that $G$ is abelian; the first only to know that $H$ and $K$ are normal, which Proof C of the theorem gets without it. The first builds $G$ from two chosen elements and distinguishes by one element of order $p^2$. The second looks at a whole subgroup, $\Omega$, and treats the non-cyclic case as linear algebra. The second generalises further: for an abelian $p$-group, $\Omega$ and the vector-space structure on it are the start of [[grp.pgroups.elementary-abelian]] and of the count of elements of order $p$ in [[grp.abelian.finite-structure]]. The first generalises to [[grp.pgroups.order-p-cubed]], where the cases are again split by the largest order of an element.

<!-- unit: kind=proof id=grp.pgroups.subgroups-of-order-p-squared-group.proof-count-elements-of-order-p of=grp.pgroups.subgroups-of-order-p-squared-group check=attacked -->
**Proof of the proposition on subgroups.**

*Idea.* A subgroup of order $p$ consists of $e$ and $p - 1$ elements of order $p$, and two different subgroups of order $p$ share only $e$. So the subgroups of order $p$ split the elements of order $p$ into blocks of $p - 1$.

Let $G$ be a finite group. A subgroup of order $p$ is cyclic, generated by each of its $p - 1$ elements other than $e$, each of order $p$ (by Lagrange's theorem and the argument for groups of prime order in Proof A). Conversely, each element of order $p$ generates a subgroup of order $p$. Two different subgroups of order $p$ meet in a subgroup whose order divides $p$ and is less than $p$, so they meet only in $e$. Hence every element of order $p$ lies in exactly one subgroup of order $p$, and

$$\#\lbrace \text{subgroups of order } p \rbrace = \frac{\#\lbrace \text{elements of order } p \rbrace}{p - 1} .$$

1. The second proof of the classification found $p - 1$ elements of order $p$ in $C_{p^2}$, so there is one subgroup of order $p$. Every subgroup has order $1$, $p$ or $p^2$, and there is exactly one of order $1$ and one of order $p^2$, so $C_{p^2}$ has $3$ subgroups.
2. In $C_p \times C_p$ every element other than the identity has order $p$, so there are $(p^2 - 1)/(p - 1) = p + 1$ subgroups of order $p$, and with $\lbrace e \rbrace$ and the whole group, $p + 3$ subgroups.
3. Let $G$ have order $p^2$ and exactly one subgroup $P$ of order $p$. Suppose $G$ is not cyclic. Then no element has order $p^2$, so every element other than $e$ has order $p$ and lies in a subgroup of order $p$, which must be $P$. That puts $p^2 - 1$ elements into a set with only $p - 1$ elements other than $e$, which is impossible since $p^2 - 1 > p - 1$. So $G$ is cyclic. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]]; for part 1, the count of $\Omega$ in [[grp.pgroups.order-p-squared-classification.proof-distinct-by-elements-of-order-p]]. Part 3 does not use the classification.
*Packaging.* A count; part 3 by contradiction.

## Examples and false neighbours

<!-- unit: kind=example id=grp.pgroups.eg-order-p-squared-small-orders check=attacked,script -->
**Example (the groups of order 4, 9 and 25).** By the classification there are exactly two groups of each of these orders. The number of elements of each order, and the number of subgroups of order $p$, are:

| Group | order $1$ | order $p$ | order $p^2$ | subgroups of order $p$ |
|---|---|---|---|---|
| $C_4$ | 1 | 1 | 2 | 1 |
| $V_4 = C_2 \times C_2$ | 1 | 3 | 0 | 3 |
| $C_9$ | 1 | 2 | 6 | 1 |
| $C_3 \times C_3$ | 1 | 8 | 0 | 4 |
| $C_{25}$ | 1 | 4 | 20 | 1 |
| $C_5 \times C_5$ | 1 | 24 | 0 | 6 |

The subgroups of $C_{p^2}$ form a chain of three: $\lbrace e \rbrace$, the subgroup of order $p$, the whole group. The subgroups of $C_p \times C_p$ form a diamond: $\lbrace e \rbrace$ at the bottom, the whole group at the top, and $p + 1$ subgroups of order $p$ between them, none containing another.

<!-- unit: kind=example id=grp.pgroups.eg-order-p-squared-lines-in-the-plane check=attacked,script -->
**Example (subgroups of order $p$ as lines).** Write $C_p \times C_p$ additively as the plane $\mathbb{F}_p^2$ over the field with $p$ elements. A subgroup is closed under addition, and multiplying by $k \in \mathbb{F}_p$ is adding a vector to itself $k$ times, so the subgroups are exactly the subspaces. The subgroups of order $p$ are the lines through the origin. Each non-zero vector lies on exactly one line, and each line has $p - 1$ non-zero vectors, so there are $(p^2 - 1)/(p - 1) = p + 1$ lines. For $p = 3$ they are the lines spanned by $(1, 0)$, $(0, 1)$, $(1, 1)$ and $(1, 2)$, the four subgroups listed in the pair.

<!-- unit: kind=example id=grp.pgroups.eg-order-p-squared-d4-central-quotient check=attacked,script -->
**Non-example (the dihedral group of order 8).** Let $D_4 = \langle r, s \rangle$ with $r^4 = s^2 = e$ and $s r s^{-1} = r^{-1}$, the symmetries of a square. Its order is $8 = 2^3$, not $p^2$, and it is not abelian: $sr = r^{-1} s$, which is not $rs$ because $r^{-1} \ne r$. Its centre is $\lbrace e, r^2 \rbrace$. The quotient $D_4 / Z(D_4)$ has order $4$, so it is $C_4$ or $V_4$ by the classification. It is not $C_4$: every element of $D_4$ squares into the centre ($r^2$ is central, and $(r^k s)^2 = r^k s r^k s = r^k r^{-k} s s = e$), so every element of the quotient has order at most $2$. So $D_4 / Z(D_4) \cong V_4$, a group of order $p^2$ that is not cyclic, as [[grp.cosets.quotient-by-centre-cyclic]] requires of a non-abelian group. The centraliser of $s$ is $\lbrace e, r^2, s, r^2 s \rbrace$, of order $4$, strictly between the centre (order $2$) and the group (order $8$), as [[grp.pgroups.centraliser-sandwich]] says.

<!-- unit: kind=false-statement id=grp.pgroups.false-order-p-cubed-abelian check=attacked,script -->
**False: "a group of order $p^3$ is abelian."**

*Why it is tempting.* Groups of order $p$ and $p^2$ are abelian, and a group of order $p^3$ also has non-trivial centre.

*Witness.* For $p = 2$: $D_4$ (above) and $Q_8$. For every prime $p$: the group of upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_p$ ([[grp.zoo.heisenberg-p]]). Writing $(a, b, c)$ for the matrix with $a$ and $b$ just above the diagonal and $c$ in the top right corner, the product is $(a, b, c)(a', b', c') = (a + a', b + b', c + c' + ab')$. Then $(1, 0, 0)(0, 1, 0) = (1, 1, 1)$ and $(0, 1, 0)(1, 0, 0) = (1, 1, 0)$, which differ. For $p = 3$ this group has order $27$, centre $\lbrace (0, 0, c) \rbrace$ of order $3$, and every element other than the identity has order $3$; so even "exponent $p$" does not force commutativity when $p$ is odd ([[grp.pgroups.false-exponent-p-abelian]]), although every group of exponent $2$ is abelian ([[grp.foundations.exponent-two-abelian]]).

*Where the argument fails.* In Proof A the centre now has order $p$, $p^2$ or $p^3$. The case $p^2$ is still refuted, since the quotient would have order $p$. But a centre of order $p$ leaves a quotient of order $p^2$, which may be $C_p \times C_p$, and the lemma on cyclic quotients says nothing. In Proof B a centraliser of order $p^2$ fits strictly between a centre of order $p$ and a group of order $p^3$. In Proof C a subgroup of order $p$ has index $p^2$, not $p$, so it need not be normal.

<!-- unit: kind=false-statement id=grp.pgroups.false-abelian-central-quotient check=attacked,script -->
**False: "if $G/Z(G)$ is abelian then $G$ is abelian."**

*Why it is tempting.* It looks like the lemma [[grp.cosets.quotient-by-centre-cyclic]] with a weaker hypothesis, and in the proof of that lemma only commuting seems to matter.

*Witness.* $D_4$: its central quotient is $V_4$, which is abelian, and $D_4$ is not. Concretely $rs \ne sr$, while $rsZ = srZ$ because $rs = sr \cdot r^2$ and $r^2 \in Z(D_4)$.

*Where the argument fails.* The proof of the lemma writes every element as $g^i z$ with one fixed $g$ and $z$ central, and powers of one element commute. When $G/Z(G)$ needs two generators $g_1 Z$ and $g_2 Z$, the elements of $G$ are words in $g_1, g_2$ times central elements, and nothing makes $g_1 g_2 = g_2 g_1$: the equation $g_1 g_2 Z = g_2 g_1 Z$ only says that $(g_2 g_1)^{-1} g_1 g_2$ lies in $Z(G)$. Exercise 7 is this argument with its one wrong step.

<!-- unit: kind=false-statement id=grp.pgroups.false-order-p-squared-cyclic check=attacked,script -->
**False: "a group of order $p^2$ is cyclic."**

*Why it is tempting.* A group of prime order is cyclic, and a group of order $p^2$ is abelian, so it seems close to that case.

*Witness.* $V_4 = C_2 \times C_2$, and $C_p \times C_p$ for every $p$, in which every element other than the identity has order $p$.

*Where the argument fails.* For a group of prime order, any element $x \ne e$ generates a subgroup of order dividing $p$ and larger than $1$, which must be everything. For order $p^2$ the same reasoning allows $\lvert \langle x \rangle \rvert = p$, and Lagrange's theorem says nothing that rules it out.

<!-- unit: kind=false-statement id=grp.pgroups.false-order-two-primes-abelian check=attacked,script -->
**False: "a group whose order is a product of two primes is abelian."**

*Why it is tempting.* $p^2$ is a product of two primes, and many orders $pq$ (for instance $15$ and $35$) have only abelian groups.

*Witness.* $S_3$, of order $6 = 2 \cdot 3$: $(1\,2)(2\,3) = (1\,2\,3)$ while $(2\,3)(1\,2) = (1\,3\,2)$.

*Where the argument fails.* In Proofs A and B, at the centre: the class sizes of $S_3$ are $1$, $2$ and $3$, which are not all multiples of one prime, so nothing forces the centre to be non-trivial, and it is trivial. In Proof C, at normality: the subgroup $\langle (1\,2\,3) \rangle$ has index $2$ and is normal, but the subgroup $\langle (1\,2) \rangle$ has index $3$, which is not the smallest prime dividing $6$, and it is not normal: conjugating $(1\,2)$ by $(1\,3)$ gives $(2\,3)$. Which orders $pq$ force commutativity is settled in [[grp.sylow.order-pq]].

<!-- unit: kind=false-statement id=grp.pgroups.false-square-order-abelian check=attacked,script -->
**False: "a group whose order is the square of a whole number is abelian."** (The hypothesis that $p$ is prime, dropped.)

*Why it is tempting.* The orders $1$, $4$ and $9$, the first three squares, have only abelian groups.

*Witness.* The dihedral group $D_8$ of order $16 = 4^2$, with centre of order $2$. Order $16$ is the smallest witness, since $1$, $4$ and $9$ are $1$ or squares of primes. A starker one is $S_3 \times S_3$ of order $36 = 6^2$, whose centre is trivial.

*Where the argument fails.* Proof A says that $\lvert Z(G) \rvert$ is $1$, $p$ or $p^2$; with $16$ in place of $p^2$ it may be $2$, $4$ or $8$, and in $D_8$ it is $2$, leaving a quotient of order $8$ (isomorphic to $D_4$) that is not cyclic. For order $36$ the first step fails too: the group is not of prime power order, so its centre may be trivial.

## Exercises

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each of $C_9$, $C_3 \times C_3$, $C_{25}$ and $C_5 \times C_5$, find how many elements it has of each order. Then say how many groups of order $9$, and how many of order $25$, there are up to isomorphism.

<details>
<summary>Solution</summary>

**Answer.** $C_9$: one element of order $1$, two of order $3$, six of order $9$. $C_3 \times C_3$: one of order $1$, eight of order $3$. $C_{25}$: one of order $1$, four of order $5$, twenty of order $25$. $C_5 \times C_5$: one of order $1$, twenty-four of order $5$. There are two groups of order $9$ and two of order $25$.

Write $C_{p^2}$ additively as the integers modulo $p^2$. The element $k$ has order $p^2 / \gcd(p^2, k)$ ([[grp.foundations.order-of-power]]): this is $1$ for $k = 0$, $p$ when $p$ divides $k$ and $k \ne 0$ (there are $p - 1$ such $k$), and $p^2$ for the other $p^2 - p$ values. With $p = 3$ and $p = 5$ this gives the counts for $C_9$ and $C_{25}$. In $C_p \times C_p$ every element satisfies $p \cdot (a, b) = (0, 0)$, so each of the $p^2 - 1$ elements other than $(0,0)$ has order $p$.

By [[grp.pgroups.order-p-squared-classification]] every group of order $p^2$ is isomorphic to $C_{p^2}$ or to $C_p \times C_p$, and the counts just found differ, so these two are not isomorphic. So there are exactly two groups of each order.

**Techniques.** [[tech.count-elements-by-order]], [[tech.distinguish-by-an-invariant]].

**Where else.** The count of elements of each order in a cyclic group is [[grp.foundations.totient-sum]]; distinguishing groups by these counts is how the five groups of order $8$ are told apart ([[grp.classification.order-8]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.02 form=prove marking=judged level=1 check=attacked -->
**Exercise 2.** Let $G$ be a group of order $p^2$, with $p$ prime. Use only the following three facts, together with Lagrange's theorem for the subgroup $Z(G)$:

(i) every element of $G$ lies in one conjugacy class and in no other;
(ii) the size of any conjugacy class is a divisor of the order of $G$;
(iii) $Z(G)$ consists of the elements that are conjugate to nothing but themselves.

Show that $\lvert Z(G) \rvert$ is $p$ or $p^2$.

<details>
<summary>Solution</summary>

By (ii) each class has $1$, $p$ or $p^2$ elements. The class of $e$ is $\lbrace e \rbrace$, since $g e g^{-1} = e$ for every $g$. A class with $p^2$ elements would be all of $G$ and would contain $e$; by (i) it would then equal the class $\lbrace e \rbrace$, which has one element. So no class has $p^2$ elements, and every class has $1$ or $p$ elements.

By (iii) the classes with one element are the sets $\lbrace z \rbrace$ with $z \in Z(G)$, so there are $\lvert Z(G) \rvert$ of them. Let $m$ be the number of classes with $p$ elements. Counting the elements of $G$ class by class, which (i) allows,

$$p^2 = \lvert Z(G) \rvert + m p .$$

So $p$ divides $\lvert Z(G) \rvert$. Since $e \in Z(G)$, $\lvert Z(G) \rvert \ge 1$, and so $\lvert Z(G) \rvert \ge p$.

The three facts alone stop here: they allow $\lvert Z(G) \rvert = 2p$, for instance, when $p \ge 3$. Lagrange's theorem for the subgroup $Z(G)$ finishes: $\lvert Z(G) \rvert$ divides $p^2$, and the divisors of $p^2$ that are at least $p$ are $p$ and $p^2$.

(The theorem of this lesson says more: $\lvert Z(G) \rvert = p^2$.)

**Techniques.** [[tech.class-equation]], [[tech.orbit-sizes-divide-the-order]].

**Where else.** [[grp.pgroups.centre-nontrivial]] is the same count for a group of order $p^n$; [[grp.pgroups.class-sizes-powers-of-p]]; [[grp.actions.fixed-point-congruence]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Here is a proof that if $Z = Z(G)$ and $G/Z$ is cyclic then $G$ is abelian, with one step missing. Supply step (3).

(1) Choose $g \in G$ with $G/Z = \langle gZ \rangle$, and let $a, b \in G$.
(2) The cosets $aZ$ and $bZ$ are powers of $gZ$: say $aZ = (gZ)^i$ and $bZ = (gZ)^j$ for integers $i, j$.
(3) ...
(4) Then $ab = g^i z g^j w = g^i g^j z w = g^{i+j} zw$, because $z$ commutes with $g^j$.
(5) In the same way $ba = g^j w g^i z = g^{j+i} w z = g^{i+j} zw$, because $w$ commutes with $g^i$ and $z$ commutes with $w$.
(6) So $ab = ba$, and $G$ is abelian.

<details>
<summary>Solution</summary>

**Answer.** (3) Since $(gZ)^i = g^i Z$, the element $a$ lies in its own coset $aZ = g^i Z$, so $a = g^i z$ for some $z \in Z$; likewise $b = g^j w$ for some $w \in Z$.

The equality $(gZ)^i = g^i Z$ is the rule for multiplying cosets, $(xZ)(yZ) = xyZ$, applied $\lvert i \rvert$ times (for negative $i$, together with $(gZ)^{-1} = g^{-1}Z$). And $a = ae \in aZ$. Step (3) is where an equality of cosets becomes a statement about elements: $aZ = g^i Z$ means $(g^i)^{-1} a \in Z$, which is the same as $a = g^i z$ with $z \in Z$. Steps (4) and (5) need the names $z$ and $w$ that step (3) introduces.

**Techniques.** [[tech.turn-coset-equality-into-membership]].

**Where else.** The proof that a coset is determined by any of its elements ([[grp.cosets.coset]]); [[grp.cosets.quotient-by-centre-cyclic]], whose proof this is; Exercise 7, where the same rewriting exposes a wrong step.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.04 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 4.** True or false? Give a proof or a witness for each.

(a) Every group of order $p^2$ has an element of order $p^2$.
(b) Every group of order $p^2$ has exactly $p + 1$ subgroups other than the trivial subgroup and itself.
(c) Every group of order $p^2$ has a subgroup of order $p$.
(d) For every prime $p$, every group of order $p^2$ is isomorphic to a subgroup of the symmetric group $S_{2p}$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True. (d) False.

(a) $V_4 = C_2 \times C_2$ has order $4$ and every element other than the identity has order $2$.

(b) $C_4 = \lbrace 0, 1, 2, 3 \rbrace$ under addition modulo $4$ has exactly one subgroup other than $\lbrace 0 \rbrace$ and itself, namely $\lbrace 0, 2 \rbrace$: a subgroup of order $2$ consists of $0$ and an element of order $2$, and $2$ is the only one. The count $p + 1$ holds for $C_p \times C_p$ only ([[grp.pgroups.subgroups-of-order-p-squared-group]]).

(c) Let $\lvert G \rvert = p^2$ and choose $x \ne e$. Its order is $p$ or $p^2$. If it is $p$, then $\langle x \rangle$ has order $p$. If it is $p^2$, then $x^p$ has order $p$ and $\langle x^p \rangle$ has order $p$.

(d) Take $p = 3$ and $G = C_9$. A subgroup of $S_6$ isomorphic to $C_9$ would contain a permutation of order $9$. The order of a permutation is the least common multiple of the lengths of its disjoint cycles, and these lengths add up to $6$. For $9$ to divide a least common multiple, $9$ must divide one of the numbers, since the power of $3$ dividing the least common multiple is the largest power of $3$ dividing any one of them. No cycle length is $9$ or more. So $S_6$ has no element of order $9$. (For $p = 2$ the statement holds: $\langle (1\,2\,3\,4) \rangle \cong C_4$ and $\lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace \cong V_4$ lie in $S_4$.)

**Techniques.** None from the registry. Parts (a), (b) and (d) are settled by one small witness each, and part (c) by taking a power of an element.

**Where else.** The order of a permutation from its cycle lengths is [[grp.permutations.order-from-cycle-type]]; the least degree of a faithful action of a group of order $p^2$ is Exercise 14; the general converse of Lagrange's theorem fails ([[grp.pgroups.false-converse-of-lagrange]]), but for $p$-groups it holds ([[grp.pgroups.subgroups-of-every-order]]), and (c) is its first case.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.05 form=prove marking=judged level=2 check=attacked -->
**Exercise 5.** Let $G$ be a group of order $p^2$, with $p$ prime. Prove that $G$ is abelian. You may use Lagrange's theorem, the fact that a non-trivial finite $p$-group has non-trivial centre, and the construction of the quotient group $G/N$ by a normal subgroup $N$, with $(gN)(hN) = ghN$ and $\lvert G/N \rvert = \lvert G \rvert / \lvert N \rvert$; prove every other fact about groups that your argument needs.

<details>
<summary>Solution</summary>

Let $Z = Z(G)$.

*$Z$ is a normal subgroup.* It contains $e$. If $z, w \in Z$ and $g \in G$, then $(z w^{-1}) g = z g w^{-1} = g z w^{-1}$, using that $w^{-1}$ commutes with $g$ (from $wg = gw$, multiply by $w^{-1}$ on both sides) and that $z$ does; so $z w^{-1} \in Z$. For $g \in G$ and $z \in Z$, $g z g^{-1} = z g g^{-1} = z$, so $Z$ is normal and $G/Z$ is a group of order $p^2 / \lvert Z \rvert$.

*$\lvert Z \rvert$ is $p$ or $p^2$.* By Lagrange's theorem $\lvert Z \rvert$ divides $p^2$, and it is not $1$ because $G$ is a non-trivial $p$-group.

*If $\lvert Z \rvert = p$, then $G/Z$ is cyclic.* It has order $p$. Take a coset $gZ$ other than $Z$; the subgroup it generates has order dividing $p$ and larger than $1$, so it is all of $G/Z$.

*If $G/Z = \langle gZ \rangle$, then $G$ is abelian.* For $a, b \in G$, the cosets $aZ$ and $bZ$ are powers of $gZ$, and by the rule $(gZ)(hZ) = ghZ$ applied repeatedly (with $(gZ)^{-1} = g^{-1}Z$ for negative powers) $(gZ)^i = g^i Z$; so $aZ = g^i Z$ and $bZ = g^j Z$ for some integers $i, j$. Since $a = ae \in aZ = g^i Z$, there is $z \in Z$ with $a = g^i z$; likewise $b = g^j w$ with $w \in Z$. Then, since $z$ and $w$ commute with everything,

$$ab = g^i z g^j w = g^{i+j} zw = g^{j+i} wz = g^j w g^i z = ba .$$

*Conclusion.* If $\lvert Z \rvert = p$, the last two steps make $G$ abelian, so $Z = G$ and $\lvert Z \rvert = p^2$, a contradiction. Hence $\lvert Z \rvert = p^2$, so $Z = G$ and $G$ is abelian.

A route without quotients is also open, as in [[grp.pgroups.order-p-squared.proof-centraliser-too-big]]: for $x \notin Z$, the centraliser $C_G(x)$ is a subgroup (it contains $e$, and if $a, b$ commute with $x$ so does $ab^{-1}$) that contains $Z$ and $x$, so its order is more than $\lvert Z \rvert \ge p$ and divides $p^2$; it is $G$, and $x \in Z$ after all.

**Techniques.** [[tech.rule-out-cyclic-central-quotient]], [[tech.work-in-a-quotient]].

**Where else.** [[grp.pgroups.centre-index-at-least-p-squared]]; [[grp.pgroups.non-abelian-order-p-cubed-shape]]; [[grp.homs.inner-automorphisms]], where $G/Z(G)$ appears as the group of inner automorphisms, which is therefore never cyclic and non-trivial.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** (a) List all the subgroups of $C_9$ and all the subgroups of $C_3 \times C_3$. (b) How many subgroups do $C_{25}$ and $C_5 \times C_5$ have?

<details>
<summary>Solution</summary>

**Answer.** (a) Writing $C_9$ as the integers modulo $9$: $\lbrace 0 \rbrace$, $\lbrace 0, 3, 6 \rbrace$ and $C_9$. Writing $C_3 \times C_3$ as pairs modulo $3$: $\lbrace (0,0) \rbrace$, the four subgroups $\langle (1,0) \rangle$, $\langle (0,1) \rangle$, $\langle (1,1) \rangle$, $\langle (1,2) \rangle$ of order $3$, and the whole group; six in all. (b) $C_{25}$ has $3$ and $C_5 \times C_5$ has $8$.

A subgroup has order $1$, $p$ or $p^2$ by Lagrange's theorem, and there is exactly one subgroup of order $1$ and one of order $p^2$. A subgroup of order $p$ is $\lbrace e \rbrace$ together with $p - 1$ elements of order $p$, and two different ones share only $e$, so the number of subgroups of order $p$ is the number of elements of order $p$ divided by $p - 1$.

In $C_9$ the elements of order $3$ are $3$ and $6$, which gives one subgroup of order $3$. In $C_3 \times C_3$ all eight non-zero pairs have order $3$, giving $8/2 = 4$ subgroups; each is $\lbrace (0,0), u, 2u \rbrace$ for a non-zero $u$, and the four listed are different because no listed generator is a multiple of another. In $C_{25}$ there are $4$ elements of order $5$ and so $4/4 = 1$ subgroup of order $5$, giving $3$ subgroups. In $C_5 \times C_5$ there are $24$ elements of order $5$ and so $24/4 = 6$ subgroups of order $5$, giving $1 + 6 + 1 = 8$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** [[grp.pgroups.elementary-abelian-subgroup-count]] counts the subgroups of every order in $C_p^n$; [[grp.foundations.subgroups-of-cyclic]] gives one subgroup of each order dividing $n$ in $C_n$; [[grp.pgroups.counting-subgroups]] shows that the number of subgroups of order $p$ in a $p$-group is always $1$ modulo $p$, as $1$ and $p + 1$ are.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.07 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 7.** Here is a "proof" that a finite group $G$ whose quotient $G/Z(G)$ is abelian must be abelian. Exactly one step is wrong. Which, and why?

(1) Let $Z = Z(G)$, and choose $g_1, \dots, g_k \in G$ such that the cosets $g_1 Z, \dots, g_k Z$ generate $G/Z$.
(2) Every coset is a product of the $g_i Z$ and their inverses, so every element of $G$ is a product of elements $g_i^{\pm 1}$ followed by an element of $Z$.
(3) Since $G/Z$ is abelian, $g_i Z \cdot g_j Z = g_j Z \cdot g_i Z$ for all $i, j$.
(4) Hence $g_i g_j = g_j g_i$ for all $i, j$.
(5) Elements of $Z$ commute with everything, and the $g_i$ and their inverses commute with one another, so any two elements written as in (2) commute.
(6) So $G$ is abelian.

<details>
<summary>Solution</summary>

**Answer.** Step (4). Step (3) says $g_i g_j Z = g_j g_i Z$, and an equality of cosets says only that $(g_j g_i)^{-1} g_i g_j \in Z$, that is $g_i g_j = g_j g_i z$ for some $z \in Z$. Nothing makes $z = e$.

The conclusion is false, so some step must fail, and $D_4$ shows which. Its centre is $Z = \lbrace e, r^2 \rbrace$ and $D_4 / Z$ is generated by $rZ$ and $sZ$. These cosets commute, since $rs = sr \cdot r^2$ and $r^2 \in Z$; but $rs \ne sr$. The other steps are correct: (2) holds because each element $a$ lies in its coset $aZ$, which is a product of the $g_i^{\pm 1} Z$; and (5) is correct reasoning from (4).

When $G/Z$ is cyclic one generator suffices, step (4) asks only that $g_1$ commute with itself, and the argument becomes the correct proof of [[grp.cosets.quotient-by-centre-cyclic]].

**Techniques.** [[tech.turn-coset-equality-into-membership]].

**Where else.** [[grp.pgroups.false-abelian-central-quotient]]; Exercise 3; [[grp.pgroups.central-quotient-of-order-p-squared]], which says what a central quotient $C_p \times C_p$ does force.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** Count the homomorphisms

(a) from $C_3 \times C_3$ to $C_3$; (b) from $C_9$ to $C_3 \times C_3$; (c) from $C_3 \times C_3$ to $C_9$; (d) from $C_9$ to $C_9$.

How many of those in (b) are injective, and how many of those in (c) are surjective? Answer the same questions for $p = 2$, with $C_4$, $V_4$ and $C_2$ in place of $C_9$, $C_3 \times C_3$ and $C_3$.

<details>
<summary>Solution</summary>

**Answer.** Each of (a) to (d) has $9$ homomorphisms. None in (b) is injective and none in (c) is surjective. For $p = 2$ each has $4$, again with none injective in (b) and none surjective in (c).

Write all four groups additively. A homomorphism from a cyclic group $\langle g \rangle$ of order $n$ is determined by the image $y$ of $g$, since $kg \mapsto ky$; and a choice of $y$ gives a well-defined homomorphism exactly when $ny = 0$ (the rule $kg \mapsto ky$ is well defined exactly when $k \equiv l$ modulo $n$ implies $ky = ly$). A homomorphism from $C_p \times C_p$, generated by $u = (1, 0)$ and $v = (0, 1)$, is determined by the images $y_1, y_2$ of $u$ and $v$, since $(a, b) \mapsto a y_1 + b y_2$. When the target is abelian, a choice gives a homomorphism exactly when $p y_1 = p y_2 = 0$.

(a) Every element $y$ of $C_3$ has $3y = 0$, so there are $3 \times 3 = 9$ choices of $(y_1, y_2)$.
(b) Every element of $C_3 \times C_3$ has $9y = 0$, so there are $9$ choices of $y$.
(c) The elements of $C_9$ with $3y = 0$ are $0, 3, 6$, so there are $3 \times 3 = 9$ choices.
(d) Every element of $C_9$ has $9y = 0$: $9$ choices.

In (b) the image is the subgroup generated by $y$, which has at most $3$ elements, so no homomorphism is injective. In (c) the image lies in $\lbrace 0, 3, 6 \rbrace$, so none is surjective. For $p = 2$ the same reasoning gives $2 \times 2$, $4$, $2 \times 2$ and $4$. For every prime $p$ the same reasoning gives $p^2$ in each case.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]].

**Where else.** [[grp.homs.aut-of-cyclic]], where the homomorphisms from $C_n$ to itself are counted the same way; [[grp.pgroups.homomorphism-onto-c-p]]; Exercise 15, where the bijective ones among the maps from $C_p \times C_p$ to itself are counted.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.09 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 9.** For each property, find a group with it, or show that none exists.

(a) $G/Z(G) \cong C_5$.
(b) $G/Z(G) \cong C_2 \times C_2$.
(c) $G/Z(G) \cong C_3 \times C_3$.
(d) $G/Z(G) \cong C_4$.
(e) $G$ has order $16$ and its centre has order $4$.

<details>
<summary>Solution</summary>

**Answer.** (a) None. (b) $D_4$ (or $Q_8$). (c) The Heisenberg group of order $27$. (d) None. (e) $C_2 \times D_4$.

(a) and (d). If $G/Z(G)$ is cyclic then $G$ is abelian ([[grp.cosets.quotient-by-centre-cyclic]]), so $Z(G) = G$ and $G/Z(G)$ is trivial. So $G/Z(G)$ is never a non-trivial cyclic group.

(b) For $D_4$ the centre is $\lbrace e, r^2 \rbrace$ and the quotient is $V_4$, as in [[grp.pgroups.eg-order-p-squared-d4-central-quotient]].

(c) Let $G$ be the upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_3$, with product $(a, b, c)(a', b', c') = (a + a', b + b', c + c' + ab')$. An element $(a, b, c)$ commutes with every $(a', b', c')$ exactly when $ab' = a'b$ for all $a', b'$; taking $(a', b') = (1, 0)$ and $(0, 1)$ gives $b = 0$ and $a = 0$. So $Z(G) = \lbrace (0, 0, c) \rbrace$ has order $3$ and $G/Z(G)$ has order $9$. It is not cyclic, by the argument of (a), since $G$ is not abelian ($(1,0,0)$ and $(0,1,0)$ do not commute). By [[grp.pgroups.order-p-squared-classification]] it is $C_3 \times C_3$.

(e) The centre of a direct product is the product of the centres: $(a, x)$ commutes with every $(b, y)$ exactly when $a$ commutes with every $b$ and $x$ with every $y$. So $Z(C_2 \times D_4) = C_2 \times \lbrace e, r^2 \rbrace$, of order $4$, and the group has order $2 \times 8 = 16$.

**Techniques.** [[tech.rule-out-cyclic-central-quotient]], [[tech.search-the-small-groups-first]].

**Where else.** [[grp.pgroups.false-centre-of-order-p]], whose witness is the group of (e); [[grp.homs.inner-automorphisms]]: no group has a non-trivial cyclic group of inner automorphisms; [[grp.pgroups.non-abelian-order-p-cubed-shape]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.10 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 10.** The lines below, put in the right order, prove that a group $G$ of order $p^2$ is abelian without using its centre. Two lines do not belong. Give the order of the lines that belong.

A. By Lagrange's theorem every element of $G$ other than $e$ then has order $p$.
B. Choose $x \ne e$ and put $H = \langle x \rangle$, a subgroup of order $p$.
C. $H \cap K$ is a subgroup of $K$ that does not contain $y$, so by Lagrange's theorem it is $\lbrace e \rbrace$.
D. Since $G$ is abelian, the subgroups $H$ and $K$ are normal.
E. Choose $y \in G$ outside $H$ and put $K = \langle y \rangle$, another subgroup of order $p$.
F. If some element of $G$ has order $p^2$ then $G$ is cyclic, hence abelian; so suppose from now on that no element has order $p^2$.
G. $H$ and $K$ have index $p$, the smallest prime dividing $p^2$, so both are normal; with the two lines before, $G$ is the internal direct product of $H$ and $K$, which is isomorphic to $C_p \times C_p$ and abelian.
H. Since $H \cap K = \lbrace e \rbrace$, the product formula gives $\lvert HK \rvert = p \cdot p = p^2$, so $HK = G$.
I. Two cyclic subgroups always meet only in the identity, so $H \cap K = \lbrace e \rbrace$.

<details>
<summary>Solution</summary>

**Answer.** F, A, B, E, C, H, G. Lines D and I do not belong.

Each line uses the one before it: A needs the assumption made in F; B needs elements of order $p$ (A); E needs $H$ (B); C needs $y$ and $K$ (E); H needs $H \cap K = \lbrace e \rbrace$ (C); G uses C and H ("the two lines before") and finishes. This is Case 2 of [[grp.pgroups.order-p-squared.proof-two-normal-subgroups-of-order-p]], with Case 1 in line F.

Line D assumes what is to be proved. Line I is false: in $C_4$ the cyclic subgroups $\langle 1 \rangle$ and $\langle 2 \rangle$ share the element $2$. The reason $H \cap K$ is trivial here is the one in C: $y$ is in $K$ but not in $H$, and $K$ has prime order.

**Techniques.** [[tech.use-the-smallest-prime-divisor]], [[tech.recognise-a-product-from-inside]].

**Where else.** [[grp.sylow.order-pq]], where a subgroup of index the smallest prime is again normal; [[grp.classification.order-up-to-7]]; [[grp.products.internal-direct-product]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.11 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 11.** True or false? Give a proof or a witness for each.

(a) In every finite group $G$, every element outside $Z(G)$ has a centraliser of order at least $2 \lvert Z(G) \rvert$.
(b) In every group of order $p^3$, every element outside the centre has a conjugacy class of exactly $p$ elements.
(c) In every group of order $p^4$, every element outside the centre has a centraliser of order $p^3$.
(d) In every group of order $p^4$ whose centre has order $p^2$, every element outside the centre has a centraliser of order $p^3$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False. (d) True.

(a) Let $x \notin Z(G)$. The centraliser $C_G(x)$ contains $Z(G)$ and also $x$, which is not in $Z(G)$. So $Z(G)$ is a proper subgroup of $C_G(x)$, its index is at least $2$, and $\lvert C_G(x) \rvert = [C_G(x) : Z(G)] \cdot \lvert Z(G) \rvert \ge 2 \lvert Z(G) \rvert$.

(b) If $G$ is abelian there is nothing outside the centre. Otherwise, by [[grp.pgroups.centraliser-sandwich]], $\lvert Z(G) \rvert = p$ and each element outside the centre has a centraliser of order $p^2$, so its class has $p^3 / p^2 = p$ elements.

(c) Let $G = D_8$, the symmetries of a regular octagon, of order $16 = 2^4$, with $r$ of order $8$ and $s r s^{-1} = r^{-1}$. The element $s$ commutes with $r^k$ exactly when $r^{-k} = r^k$, that is $k \in \lbrace 0, 4 \rbrace$; and with $r^k s$ exactly when $s r^k s = r^k s s$, that is $r^{-k} = r^k$ again. So $C_G(s) = \lbrace e, r^4, s, r^4 s \rbrace$ has order $4 = p^2$, not $p^3$. The element $s$ is not central, since it does not commute with $r$.

(d) Let $x \notin Z(G)$. The order of $C_G(x)$ is a power of $p$, a proper multiple of $p^2$ and a proper divisor of $p^4$ ([[grp.pgroups.centraliser-sandwich]]), so it is $p^3$. An instance is $C_2 \times D_4$, of order $16$ with centre of order $4$, where every element outside the centre has a centraliser of order $8$.

**Techniques.** [[tech.squeeze-a-centraliser]].

**Where else.** [[grp.pgroups.order-p-squared.proof-centraliser-too-big]]; [[grp.pgroups.centre-index-at-least-p-squared]]; [[grp.pgroups.class-sizes-powers-of-p]], which bounds the size of a non-central class in a group of order $p^n$ by $p^{n-2}$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $G$ be a non-abelian group of order $p^3$. Prove that $Z(G)$ has order $p$ and that $G/Z(G) \cong C_p \times C_p$.

<details>
<summary>Solution</summary>

Let $Z = Z(G)$. It is not trivial ([[grp.pgroups.centre-nontrivial]]) and not $G$, since $G$ is not abelian, so by Lagrange's theorem $\lvert Z \rvert$ is $p$ or $p^2$.

If $\lvert Z \rvert = p^2$ then $G/Z$ has order $p$, so it is cyclic, and $G$ is abelian by [[grp.cosets.quotient-by-centre-cyclic]], a contradiction. So $\lvert Z \rvert = p$, and $G/Z$ has order $p^2$.

$G/Z$ is not cyclic, by the same lemma. By [[grp.pgroups.order-p-squared-classification]] a group of order $p^2$ that is not cyclic is isomorphic to $C_p \times C_p$.

(The first part also follows from [[grp.pgroups.centraliser-sandwich]].)

**Techniques.** [[tech.rule-out-cyclic-central-quotient]].

**Where else.** [[grp.pgroups.non-abelian-order-p-cubed-shape]] and [[grp.pgroups.order-p-cubed]], which start here; [[grp.pgroups.central-quotient-of-order-p-squared]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.13 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 13.** Let $G$ be a group of order $p^4$. Prove that $\lvert Z(G) \rvert$ is $p$, $p^2$ or $p^4$. For $p = 2$, give a group of order $16$ for each of the three possibilities.

<details>
<summary>Solution</summary>

By Lagrange's theorem $\lvert Z(G) \rvert$ is $1$, $p$, $p^2$, $p^3$ or $p^4$. It is not $1$ by [[grp.pgroups.centre-nontrivial]]. If it were $p^3$, then $G/Z(G)$ would have order $p$ and so be cyclic, making $G$ abelian ([[grp.cosets.quotient-by-centre-cyclic]]) and $Z(G) = G$ of order $p^4$, a contradiction. This is the case $n = 4$ of [[grp.pgroups.centre-index-at-least-p-squared]]. So $\lvert Z(G) \rvert$ is $p$, $p^2$ or $p^4$.

For $p = 2$:

- $C_{16}$ is abelian, with centre of order $16$.
- $C_2 \times D_4$ has centre $C_2 \times \lbrace e, r^2 \rbrace$ of order $4$ (Exercise 9(e)).
- $D_8$, of order $16$, has centre $\lbrace e, r^4 \rbrace$ of order $2$. The power $r^k$ is central exactly when it commutes with $s$, that is when $r^{-k} = r^k$, which means $k \in \lbrace 0, 4 \rbrace$. No element $r^k s$ is central: $r \cdot r^k s = r^{k+1} s$ while $r^k s \cdot r = r^{k-1} s$, and these differ because $r^2 \ne e$.

**Techniques.** [[tech.rule-out-cyclic-central-quotient]].

**Where else.** Exercise 12; [[grp.pgroups.order-16-invariants]], where the centre is one of the invariants that separate the fourteen groups of order $16$; [[grp.pgroups.false-centre-of-order-p]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $p$ be a prime.

(a) Prove that no group of order $p^2$ acts faithfully on a set with fewer than $2p$ elements.
(b) Prove that $C_p \times C_p$ acts faithfully on a set with $2p$ elements.
(c) Prove that $C_{p^2}$ acts faithfully on no set with fewer than $p^2$ elements.

For which primes do the bounds in (a) and (c) agree?

<details>
<summary>Solution</summary>

(a) An action of $G$ on a set $X$ with $n$ elements is a homomorphism from $G$ to the group of permutations of $X$, which has $n!$ elements, and the action is faithful when this homomorphism is injective. Then its image is a subgroup of order $p^2$, so $p^2$ divides $n!$ by Lagrange's theorem. Suppose $n < 2p$. Among $1, 2, \dots, n$ the only possible multiple of $p$ is $p$ itself, since $2p > n$; and $p$ is divisible by $p$ but not by $p^2$. So $p$ divides $n!$ at most once, and $p^2$ does not divide $n!$. So no faithful action on fewer than $2p$ points exists.

(b) Write $C_p \times C_p$ as pairs $(a, b)$ of integers modulo $p$, and let $X$ consist of the $2p$ symbols $(i, 0)$ and $(i, 1)$ with $i$ an integer modulo $p$. Let $(a, b) \cdot (i, 0) = (i + a, 0)$ and $(a, b) \cdot (i, 1) = (i + b, 1)$. The identity moves no point, and acting by $(a, b)$ and then by $(a', b')$ is acting by $(a + a', b + b')$, so this is an action. If $(a, b)$ moves no point then $i + a = i$ and $i + b = i$, so $a = b = 0$: the action is faithful.

(c) Let $G = \langle g \rangle$ of order $p^2$ act faithfully on a set $X$. The set $X$ is not empty, since on the empty set every element acts as the identity and $G \ne \lbrace e \rbrace$. The kernel of the action, the set of elements that fix every point, is the intersection of the stabilisers $G_x$ over all points $x \in X$. The subgroups of $G$ are $\lbrace e \rbrace$, $\langle g^p \rangle$ and $G$: by [[grp.pgroups.subgroups-of-order-p-squared-group]] (part 1) $G$ has exactly three subgroups, one of each order $1$, $p$ and $p^2$, and $\langle g^p \rangle$ is the one of order $p$, because $g^p$ has order $p^2 / \gcd(p^2, p) = p$ ([[grp.foundations.order-of-power]]). Each contains the one before, so an intersection of a non-empty family of them equals the smallest one among them. The kernel is trivial, so some point $x$ has $G_x = \lbrace e \rbrace$, and its orbit has $[G : G_x] = p^2$ points ([[grp.actions.orbit-stabiliser]]). So $X$ has at least $p^2$ elements. The action of $G$ on itself by translation shows $p^2$ is attained. The argument used only that the subgroups of $G$ form a chain, not that $G$ is abelian; the same argument fails for $C_p \times C_p$, whose $p + 1$ subgroups of order $p$ meet only in $e$, and that is what (b) exploits.

The bounds agree exactly when $2p = p^2$, that is $p = 2$: both groups of order $4$ act faithfully on $4$ points and on no fewer. For $p \ge 3$, $p^2 > 2p$, and the cyclic group needs more points than the non-cyclic one.

**Techniques.** [[tech.compare-the-order-with-n-factorial]].

**Where else.** [[grp.permutations.cayley]], which gives a faithful action on $\lvert G \rvert$ points; [[grp.permutations.false-cayley-degree-is-least]]; [[grp.actions.n-factorial]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** (a) Prove that for any two elements $u, u'$ of $C_p \times C_p$, neither of them the identity, some automorphism of $C_p \times C_p$ carries $u$ to $u'$. (b) Prove that $C_p \times C_p$ has exactly $(p^2 - 1)(p^2 - p)$ automorphisms, and evaluate this for $p = 2$ and $p = 3$. (c) How many automorphisms has $C_{p^2}$, and into how many orbits do they divide its elements other than the identity?

<details>
<summary>Solution</summary>

Write $V = C_p \times C_p$ additively. As in [[grp.pgroups.eg-order-p-squared-lines-in-the-plane]], $V$ is the plane $\mathbb{F}_p^2$, and a map $f: V \to V$ that preserves addition also satisfies $f(kx) = k f(x)$, because $kx$ is $x$ added to itself $k$ times. So the automorphisms of $V$ are the invertible linear maps of the plane.

(b) A linear map is determined by the images $f(e_1), f(e_2)$ of $e_1 = (1, 0)$ and $e_2 = (0, 1)$, and every pair of images occurs. The map is invertible exactly when $f(e_1), f(e_2)$ is a basis. Count the ordered bases: $f(e_1)$ can be any of the $p^2 - 1$ non-zero vectors, and then $f(e_2)$ any of the $p^2 - p$ vectors outside the line through $f(e_1)$. So there are $(p^2 - 1)(p^2 - p)$ automorphisms: $3 \times 2 = 6$ for $p = 2$ and $8 \times 6 = 48$ for $p = 3$.

(a) Given $u \ne 0$, choose $v$ outside the line through $u$; then $u, v$ is a basis. Likewise choose a basis $u', v'$. The linear map with $u \mapsto u'$ and $v \mapsto v'$ carries a basis to a basis, so it is an automorphism, and it carries $u$ to $u'$.

(c) Write $C_{p^2}$ as the integers modulo $p^2$. An endomorphism is $x \mapsto kx$ for some $k$ (the image of $1$ determines it), and it is an automorphism exactly when $k$ is prime to $p$, that is when $1 \mapsto k$ is a generator. There are $p^2 - p = p(p - 1)$ such $k$. An automorphism preserves orders, so it cannot carry an element of order $p$ to one of order $p^2$; there are at least two orbits. There are exactly two: the generators form one orbit, since $1 \mapsto k$ for each unit $k$; and the elements of order $p$, which are $jp$ with $j$ prime to $p$, form one orbit, since $x \mapsto jx$ carries $p$ to $jp$.

For $p = 2$, (b) gives $6$: the automorphisms of $V_4$ permute its three elements of order $2$ in all $6$ ways. $C_4$ has only $2$ automorphisms.

**Techniques.** [[tech.do-linear-algebra-over-fp]], [[tech.count-by-successive-choices]], [[tech.pin-down-a-map-by-generator-images]].

**Where else.** [[grp.pgroups.elementary-abelian-automorphisms]] and [[grp.linear.order-of-gl]], the same count in dimension $n$; [[grp.homs.aut-of-cyclic]] for part (c); [[grp.zoo.gl2-f3]], the group of order $48$ in part (b).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.16 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 16.** (a) Find every $n$ with $1 \le n \le 30$ such that every group of order $n$ is abelian. (b) Describe the list by a rule, and give a reason for each $n$ that is not on it. (c) Test your rule on $n = 45$ and $n = 75$.

<details>
<summary>Solution</summary>

**Answer to (a).** $n = 1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29$.

*Why these.* A group of order $1$ or of prime order is cyclic. A group of order $4$, $9$ or $25$ is abelian by [[grp.pgroups.order-p-squared]]. For $n = 15 = 3 \cdot 5$: $5$ is not $1$ modulo $3$, so every group of order $15$ is cyclic by [[grp.sylow.order-pq]].

*Why not the others.* If $d$ divides $n$ and $H$ is a non-abelian group of order $d$, then $H \times C_{n/d}$ is a non-abelian group of order $n$. Non-abelian groups exist for $d = 6, 10, 14, 22, 26$ (the dihedral groups $D_3$, $D_5$, $D_7$, $D_{11}$, $D_{13}$), $d = 8$ ($D_4$), $d = 21$ (the group $C_7 \rtimes C_3$ in which a generator of $C_3$ acts on $C_7$ by $x \mapsto 2x$, which works because $2^3 = 8 \equiv 1$ modulo $7$) and $d = 27$ (the Heisenberg group). Every $n \le 30$ off the list is divisible by one of these: $12, 18, 24, 30$ by $6$; $16$ by $8$; $20$ by $10$; $28$ by $14$; and the rest are on the list of $d$.

**(b) A rule.** The list for $n \le 30$ consists of $1$, the primes, the squares of primes, and $15$. A first guess: *$n$ is not divisible by the cube of a prime, and there are no primes $p, q$ dividing $n$ with $q$ dividing $p - 1$.* Each condition is needed: a cube $p^3$ dividing $n$ gives a non-abelian group of order $p^3$ ([[grp.pgroups.false-order-p-cubed-abelian]]); if $q$ divides $p - 1$ there is a non-abelian group $C_p \rtimes C_q$ ([[grp.sylow.order-pq]]). This guess fits every $n \le 30$.

**(c) The tests.** For $n = 45 = 3^2 \cdot 5$ the guess says every group is abelian, and that is true. Let $G$ have order $45$. The number of Sylow $5$-subgroups divides $9$ and is $1$ modulo $5$, so it is $1$; the number of Sylow $3$-subgroups divides $5$ and is $1$ modulo $3$, so it is $1$ ([[grp.sylow.counting]]). Both Sylow subgroups are normal and meet only in $e$, so $G$ is their direct product. The Sylow $3$-subgroup has order $9$ and is abelian by the theorem of this lesson, and the Sylow $5$-subgroup is cyclic, so $G$ is abelian.

For $n = 75 = 3 \cdot 5^2$ the guess also says abelian, and it is wrong. The matrix

$$A = \begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$$

over $\mathbb{F}_5$ satisfies $A^2 + A + I = 0$, so $A^3 = I$ with $A \ne I$. Letting a generator of $C_3$ act on $C_5 \times C_5 = \mathbb{F}_5^2$ by $A$ gives a semidirect product of order $75$ that is not abelian. What went wrong is that $3$ divides $5^2 - 1 = 24$ without dividing $5 - 1$: the group $C_5 \times C_5$ has an automorphism of order $3$ although $C_5$ and $C_{25}$ have none.

*The corrected rule,* stated here and not proved: every group of order $n$ is abelian exactly when $n$ is not divisible by the cube of a prime and there are no primes $p, q$ dividing $n$ such that either $q$ divides $p - 1$, or $p^2$ divides $n$ and $q$ divides $p^2 - 1$. Equivalently: $n$ is cube-free, and for all primes $p, q$ dividing $n$, $q$ does not divide $p^a - 1$, where $p^a$ is the exact power of $p$ dividing $n$. It gives the same list up to $30$, says yes for $45$ and no for $75$. A reader might go on to find the analogous rule for "every group of order $n$ is cyclic", which needs $n$ square-free as well.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.search-the-small-groups-first]].

**Where else.** [[grp.classification.order-up-to-15]]; [[grp.sylow.order-p2q]], where the automorphisms of $C_p \times C_p$ of order $q$ appear again; [[grp.sylow.order-pq]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-squared.17 form=prove marking=judged level=4 check=attacked -->
**Exercise 17.** Let $G$ be a non-abelian group of order $p^3$. Prove:

(a) $G$ has exactly $p^2 + p - 1$ conjugacy classes;
(b) every subgroup of $G$ of order $p^2$ is abelian, is normal, and contains $Z(G)$;
(c) $G$ has exactly $p + 1$ subgroups of order $p^2$;
(d) each element outside $Z(G)$ lies in exactly one subgroup of order $p^2$, namely its centraliser.

Check (a) and (c) on $D_4$.

<details>
<summary>Solution</summary>

By [[grp.pgroups.centraliser-sandwich]], $\lvert Z(G) \rvert = p$, and each element outside $Z(G)$ has a centraliser of order $p^2$ and a class of $p$ elements.

(a) The $p$ central elements form $p$ classes of one element each. The other $p^3 - p$ elements fall into classes of $p$ elements, so there are $(p^3 - p)/p = p^2 - 1$ of these. In all there are $p + p^2 - 1$ classes.

(b) Let $M \le G$ have order $p^2$. It is abelian by [[grp.pgroups.order-p-squared]]. It has index $p$, the smallest prime dividing $p^3$, so it is normal ([[grp.actions.smallest-prime-index]]). Suppose $Z(G) \not\le M$. Then $Z(G) \cap M$ is a proper subgroup of $Z(G)$, which has order $p$, so $Z(G) \cap M = \lbrace e \rbrace$. The product formula gives $\lvert Z(G) M \rvert = p \cdot p^2 = p^3$, so every element of $G$ is $zm$ with $z \in Z(G)$ and $m \in M$. Two such elements commute: $(zm)(z'm') = z z' m m' = z' z m' m = (z'm')(zm)$, using that $z, z'$ are central and $M$ is abelian. So $G$ would be abelian, a contradiction. Hence $Z(G) \le M$.

(c) By (b), the subgroups of order $p^2$ are the subgroups of order $p^2$ that contain $Z(G)$. By the correspondence theorem ([[grp.homs.correspondence]]) these correspond to the subgroups of order $p^2 / p = p$ of $G/Z(G)$. By Exercise 12, $G/Z(G) \cong C_p \times C_p$, which has $p + 1$ subgroups of order $p$ ([[grp.pgroups.subgroups-of-order-p-squared-group]]).

(d) Let $x \notin Z(G)$. Its centraliser has order $p^2$ and contains $x$, so $x$ lies in at least one subgroup of order $p^2$. If $x \in M$ with $\lvert M \rvert = p^2$, then $M$ is abelian by (b), so every element of $M$ commutes with $x$, and $M \le C_G(x)$; the two have the same order, so $M = C_G(x)$. So $x$ lies in exactly one.

As a check of the count: the $p + 1$ subgroups of order $p^2$ each contain $Z(G)$ and $p^2 - p$ other elements, and by (d) these other elements are different for different subgroups, so they account for $p + (p + 1)(p^2 - p) = p^3$ elements, all of $G$.

*$D_4$.* With $p = 2$, (a) predicts $5$ classes: $\lbrace e \rbrace$, $\lbrace r^2 \rbrace$, $\lbrace r, r^3 \rbrace$, $\lbrace s, r^2 s \rbrace$, $\lbrace rs, r^3 s \rbrace$. (c) predicts $3$ subgroups of order $4$: $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$.

**Techniques.** [[tech.squeeze-a-centraliser]], [[tech.lift-from-a-quotient]], [[tech.use-the-smallest-prime-divisor]].

**Where else.** [[grp.pgroups.non-abelian-order-p-cubed-shape]], which collects these facts; [[grp.pgroups.class-number-congruence]], whose bound is attained here; [[grp.pgroups.maximal-subgroup-count]], which counts maximal subgroups in any $p$-group.

</details>

## Techniques in this lesson

**[[tech.rule-out-cyclic-central-quotient]]: a quotient by the centre is never cyclic and non-trivial.** Used in Proof A, and in Exercises 5, 9, 12 and 13. Where else: [[grp.pgroups.order-p-cubed]]; [[grp.classification.order-8]]; [[grp.homs.inner-automorphisms]].

**[[tech.work-in-a-quotient]]: pass to $G/N$ so that what lies in $N$ becomes invisible.** Used in Proof A and Exercise 5, where the question about $G$ becomes a question about a group of order $p$. Where else: [[grp.cosets.quotient-by-centre-cyclic]]; [[grp.nilpotent.central-series]].

**[[tech.squeeze-a-centraliser]] (proposed in this cluster): place $C_G(x)$ strictly between $Z(G)$ and $G$, and see whether the orders leave room.** Used in the proof of [[grp.pgroups.centraliser-sandwich]], in Proof B, and in Exercises 11 and 17. Where else: [[grp.pgroups.centre-index-at-least-p-squared.proof-centraliser-of-outside-element]]; [[grp.pgroups.central-quotient-of-order-p-squared]].

**[[tech.use-the-smallest-prime-divisor]]: a subgroup whose index is the smallest prime dividing the order is normal.** Used in Proof C and Exercises 10 and 17(b). Where else: [[grp.sylow.order-pq]]; [[grp.cosets.index-two-normal]].

**[[tech.recognise-a-product-from-inside]]: two normal subgroups meeting only in $e$ whose product is $G$.** Used in Proof C, the first proof of the classification, and Exercise 10. Where else: [[grp.sylow.order-pq]]; [[grp.abelian.primary-decomposition]].

**[[tech.split-cases-by-largest-element-order]]: is there an element of the largest possible order?** Used in Proof C and the first proof of the classification. Where else: [[grp.classification.order-8]]; [[grp.pgroups.order-p-cubed]].

**[[tech.separate-existence-completeness-distinctness]] and [[tech.distinguish-by-an-invariant]].** The first proof of the classification is set out in the three parts, and both proofs distinguish the two groups by element orders; Exercise 1 uses the invariant. Where else: [[grp.classification.order-8]]; [[grp.abelian.finite-structure]].

**[[tech.count-elements-by-order]]: sort the elements by order.** Used in both proofs of the classification, the proof of the proposition on subgroups, and Exercises 1 and 6. Where else: [[grp.foundations.cyclic-by-counting]]; [[grp.homs.aut-of-cyclic]].

**[[tech.do-linear-algebra-over-fp]]: an abelian group of exponent $p$ is a vector space.** Used in the second proof of the classification, the example of lines in the plane, and Exercise 15. Where else: [[grp.pgroups.elementary-abelian]]; [[grp.pgroups.burnside-basis]].

**[[tech.class-equation]] (proposed in this cluster) and [[tech.orbit-sizes-divide-the-order]]: write $\lvert G \rvert$ as $\lvert Z(G) \rvert$ plus the sizes of the other classes, and read it modulo $p$.** Used in Exercise 2, where the conjugacy classes are the orbits of conjugation. Where else: [[grp.pgroups.centre-nontrivial]]; [[grp.actions.fixed-point-congruence]].

**[[tech.turn-coset-equality-into-membership]].** Used in Exercises 3 and 7. Where else: [[grp.cosets.coset]]; [[grp.actions.transporter-is-coset]].

**[[tech.pin-down-a-map-by-generator-images]].** Used in Exercises 8 and 15. Where else: [[grp.homs.aut-of-cyclic]]; [[grp.zoo.q8]].

**[[tech.search-the-small-groups-first]].** Used in Exercises 9 and 16. Where else: [[grp.zoo.counterexamples]].

**[[tech.compare-the-order-with-n-factorial]].** Used in Exercise 14(a): a group whose order does not divide $n!$ has no faithful action on $n$ points. Where else: [[grp.actions.n-factorial]]; [[grp.sylow.simple-of-order-60]].

**[[tech.count-by-successive-choices]].** Used in Exercise 15, counting ordered bases. Where else: [[grp.linear.order-of-gl]].

**[[tech.tabulate-and-guess]].** Used in Exercise 16. Where else: [[grp.classification.order-up-to-15]]; [[grp.pgroups.counting-subgroups]].

**[[tech.lift-from-a-quotient]].** Used in Exercise 17(c), where subgroups of order $p^2$ containing the centre are counted in $G/Z(G)$. Where else: [[grp.homs.correspondence]]; [[grp.pgroups.subgroups-of-every-order]].

Exercise 4 uses none of these; its solution says what it uses instead.

## Connections

- **What the theorem uses.** Proofs A and B use that the centre of a $p$-group is not trivial ([[grp.pgroups.centre-nontrivial]]); Proof A also uses the lemma that a cyclic central quotient forces commutativity ([[grp.cosets.quotient-by-centre-cyclic]]). Proof C uses instead the normality of subgroups of the smallest prime index ([[grp.actions.smallest-prime-index]]) and the recognition of an internal direct product ([[grp.products.internal-direct-product]]).
- **What it generalises to.** [[grp.pgroups.centre-index-at-least-p-squared]]: the centre of a non-abelian $p$-group has index at least $p^2$. With [[grp.pgroups.centre-nontrivial]] this contains the theorem. It is deliberately not used in any proof here.
- **What uses it.** The shape of the non-abelian groups of order $p^3$ ([[grp.pgroups.non-abelian-order-p-cubed-shape]]): their central quotient has order $p^2$ and is not cyclic, so by the classification it is $C_p \times C_p$ (Exercise 12). The classification of the groups of order $p^3$ ([[grp.pgroups.order-p-cubed]]) and of order $p^2 q$ ([[grp.sylow.order-p2q]]), where a Sylow subgroup of order $p^2$ is known to be abelian and to be one of two groups.
- **What it specialises.** The classification is the case of order $p^2$ of the structure of finite abelian groups ([[grp.abelian.finite-structure]]), once commutativity is known. The count of $p + 1$ subgroups of order $p$ in $C_p \times C_p$ is the case $n = 2$, $k = 1$ of [[grp.pgroups.elementary-abelian-subgroup-count]]. Part 3 of the proposition on subgroups is the smallest case of [[grp.pgroups.unique-subgroup-of-order-p]], where no generalised quaternion group can yet occur.
- **What it is easily confused with.** Order $p^3$ ([[grp.pgroups.false-order-p-cubed-abelian]]); an abelian rather than cyclic central quotient ([[grp.pgroups.false-abelian-central-quotient]]); order $pq$ with $p \ne q$, where the answer depends on whether $q$ is $1$ modulo $p$ ([[grp.pgroups.false-order-two-primes-abelian]], [[grp.sylow.order-pq]]); and orders that are squares of composite numbers ([[grp.pgroups.false-square-order-abelian]]).
- **Same idea elsewhere.** Proof B is the same idea as the proof [[grp.pgroups.centre-index-at-least-p-squared.proof-centraliser-of-outside-element]]: an element outside the centre has a centraliser with nowhere to fit.

## Check record

**Attack, round 1 (2026-12-04).** A second agent, given only the text, re-derived every proof and solution and examined all 37 units, which are now marked `attacked`. It recomputed the concrete claims by its own script and found them correct: the pair, the tables for orders $4$, $9$, $25$, the lines of $\mathbb{F}_3^2$, $D_4$ and its central quotient, the Heisenberg group of order $27$, $S_3$, $D_8$, $S_6$, the homomorphism counts, $\lvert GL_2(\mathbb{F}_3) \rvert = 48$, the list and the Sylow counts of Exercise 16, and the counts of Exercise 17. It raised eleven objections; none is open and no unit is disputed.

1. `grp.pgroups.order-p-squared-classification.proof-split-by-largest-element-order` (gap): the proof never counts the elements of order $p$, so it does not prove the "$p - 1$ elements of order $p$" criterion of the theorem. Fixed: a paragraph counting $p - 1$ in $C_{p^2}$ and $p^2 - 1$ in $C_p \times C_p$ now closes the proof.
2. `x.grp.pgroups.order-p-squared.08` (unclear): for $p = 2$ the substitution left the target $C_3$ of (a) in place, so (a) read literally has $1$ homomorphism, not $4$. Fixed: the statement now replaces $C_3$ by $C_2$ as well.
3. `x.grp.pgroups.order-p-squared.05` (gap): the solution used the quotient construction and $(gZ)^i = g^i Z$, $a = g^i z$ without proof, though the exercise allowed only Lagrange's theorem and a non-trivial centre. Fixed: the exercise now also allows the quotient construction, the solution derives $(gZ)^i = g^i Z$ and $a = g^i z$ from it, and a quotient-free route through a centraliser is sketched.
4. `x.grp.pgroups.order-p-squared.14` (unclear): in (c) the step "equal stabilisers along an orbit, since $G$ is abelian" was idle; only the chain of subgroups matters. Fixed: the step and the `assumes` entry `grp.actions.stabilisers-conjugate` removed; a remark says that only the chain is used, and the non-emptiness of $X$ is now stated.
5. `x.grp.pgroups.order-p-squared.15` (nit): ungrammatical hypothesis in (a). Fixed: "neither of them the identity".
6. `grp.pgroups.order-p-squared.proof-two-normal-subgroups-of-order-p` (nit): it cites `grp.cosets.index-two-normal`, missing from `assumes`, and its Uses omit `grp.cosets.normal-subgroup`. Fixed: both added.
7. Comparison after Proof C (nit, not a unit): "proves the classification at the same time" overstated it, since Proof C does not show the two groups differ. Fixed: reworded.
8. `x.grp.pgroups.order-p-squared.13` (nit): the `assumes` reason for `grp.pgroups.centre-index-at-least-p-squared` said Exercise 13 uses it, but the solution proves the case $n = 4$ directly. Fixed: the reason now says so.
9. `x.grp.pgroups.order-p-squared.16` (nit): the corrected rule could be parsed with the "or" at the wrong level. Fixed: "either ... or ..." and an equivalent form with $p^a$, the exact power of $p$ dividing $n$; the script checks that the worded rule agrees with that form for $n < 2000$.
10. `x.grp.pgroups.order-p-squared.16` (nit): an inline matrix with `\\` may lose its row break in Markdown. Fixed: the matrix is now displayed mathematics.
11. Check record (nit, not a unit): the front matter and this section disagreed about whether the lesson had been attacked. Fixed: both now record this round.

**Attack, round 2 (2026-12-05).** A second agent, given only the text, examined the eight units that round 1 changed or found an error or gap in ([[grp.pgroups.order-p-squared-classification.proof-split-by-largest-element-order]], [[grp.pgroups.order-p-squared.proof-two-normal-subgroups-of-order-p]], `x.grp.pgroups.order-p-squared.05`, `.08`, `.13`, `.14`, `.15` and `.16`), the paragraph comparing the three proofs after Proof C, the front matter, the Techniques entries and this record. It found no error and no gap, and the round-1 fixes hold. Its own scripts confirmed the counts of elements of order $p$ in $C_{p^2}$ and $C_p \times C_p$ for $p \le 11$; Exercise 8 by brute force for $p = 2, 3, 5$ (with one homomorphism from $V_4$ to $C_3$, the reading that round 1 removed); Exercise 14 ($p^2$ divides $n!$ exactly when $n \ge 2p$, for $p \le 13$; the chain of subgroups of $C_{p^2}$; the faithful action on $2p$ points); Exercise 15 ($6$ and $48$ automorphisms, and those of $C_{p^2}$); Exercise 16 (the list up to $30$, that the worded rule agrees with its form with $p^a$ for $n < 5000$, that the first guess first fails at $75$, that the corrected rule matches the known answers up to $99$, the matrix over $\mathbb{F}_5$, and the Sylow counts for $45$); and Exercise 13 (the centres of $D_8$ and $C_2 \times D_4$). It re-derived Proof C and the solution of Exercise 5 line by line. It raised five objections, one unclear point and four nits; all are fixed, none is open and no unit is disputed. The units changed in this round are `x.grp.pgroups.order-p-squared.14`, `x.grp.pgroups.order-p-squared.08` and [[grp.pgroups.order-p-squared.proof-two-normal-subgroups-of-order-p]] (its *Uses* line only), with the front matter and the Techniques section. No concrete claim changed, so the script is unchanged.

12. `x.grp.pgroups.order-p-squared.14` (nit): part (c) cited `grp.foundations.subgroups-of-cyclic`, which is not in `assumes`. Fixed: part (c) now gets the three subgroups of $C_{p^2}$ from part 1 of [[grp.pgroups.subgroups-of-order-p-squared-group]], and identifies the one of order $p$ as $\langle g^p \rangle$ by [[grp.foundations.order-of-power]], which is in `assumes`.
13. Techniques entry [[tech.count-elements-by-order]] (nit, not a unit): it still said the move is used in the second proof of the classification only, although round 1 added a count of elements of order $p$ to the first. Fixed: "both proofs of the classification".
14. `x.grp.pgroups.order-p-squared.08` (unclear, minor): the statement asks four counts and two questions on injective and surjective maps, then said "the same four questions" for $p = 2$, while the solution answers all six. Fixed: "the same questions".
15. Front matter, `assumes` entry `grp.pgroups.centre-index-at-least-p-squared` (nit, not a unit): its reason began "Not used by any proof here", but `assumes` lists only what the lesson's route takes as known (FORMAT section 4). Fixed: the entry is removed; the relation stays as the `generalises` connection, and the text still says that no proof uses it.
16. `grp.pgroups.order-p-squared.proof-two-normal-subgroups-of-order-p` (nit): its last line, $G \cong H \times K \cong C_p \times C_p$, also uses that a group of order $p$ is $C_p$, which the *Uses* line omitted. Fixed: [[grp.foundations.cyclic-classification]] added to the *Uses* line (for the isomorphism type only), and its `assumes` reason now mentions this use.

**Script.** `checks/order_p_squared.py` (plain Python, under a second to run) builds each group as a list of elements with a multiplication and asserts:

- the pair: the element orders and subgroups of order $3$ of $C_9$ and $C_3 \times C_3$, the element orders of $C_4$ and $V_4$, and that all four are abelian;
- the examples: the table of element orders and subgroups for orders $4$, $9$, $25$; the four lines of $\mathbb{F}_3^2$ as the subgroups of order $3$; the centre of $D_4$, its central quotient (order $4$, exponent $2$) and the centraliser of $s$;
- the false statements: that $D_4$, $Q_8$ and the Heisenberg group of order $27$ are not abelian, with the two products $(1,1,1)$ and $(1,1,0)$, the centre (as a set) and the central quotient of the last, and its element orders; the coset computation $rsZ = srZ$ in $D_4$; the element orders of $V_4$ and $C_3 \times C_3$; the products $(1\,2)(2\,3)$ and $(2\,3)(1\,2)$ and the conjugate of $(1\,2)$ by $(1\,3)$, composed right to left, the class sizes of $S_3$ and which of its subgroups of order $2$ and $3$ are normal; the centre of $D_8$, its central quotient (non-abelian of order $8$ with five elements of order $2$, as in $D_4$), and the trivial centre of $S_3 \times S_3$;
- the answers of Exercises 1, 4, 6, 7, 8, 9, 11, 13 and 16: element-order counts, the witnesses in Exercises 4 and 11 (including that $S_6$ has no element of order $9$ and the centraliser of $s$ in $D_8$), the lists and counts of subgroups, the homomorphism counts for $p = 2$ and $p = 3$ (by brute force over all maps where that is small) with the claims on injective and surjective ones, the central quotients of $D_4$, $Q_8$, the Heisenberg group of order $27$ and $C_2 \times D_4$, and the centres of $C_{16}$, $C_2 \times D_4$ and $D_8$ (the last two as sets); for Exercise 16, the list up to $30$, the non-abelian witnesses of orders $6, 8, 10, 14, 21, 22, 26, 27$ and that they cover every $n \le 30$ off the list, $2^3 \equiv 1$ modulo $7$, the Sylow counts for $45$, the identities $A^2 + A + I = 0$ and $A^3 = I$ over $\mathbb{F}_5$, that the group of order $75$ is not abelian, that the first guess first fails at $75$, and that the corrected rule as worded agrees with its form with $p^a$ and gives the list, yes for $45$ and no for $75$.

It also asserts instances of general statements, which do not earn the mark `script`: the element and subgroup counts of the classification and of the proposition on subgroups for $p = 2, 3, 5, 7$; the centraliser proposition in $D_4$, $Q_8$, $D_8$, $C_2 \times D_4$, $S_3$, the Heisenberg groups of orders $27$ and $125$ and $C_9 \rtimes C_3$; Exercise 12 in six groups of order $p^3$ for $p = 2, 3, 5$; the divisibility facts of Exercise 14 for $p = 2, 3, 5, 7$, and the faithful actions of $C_3 \times C_3$ on $6$ points and $V_4$ on $4$; the automorphism counts and orbits of Exercise 15 for $p = 2, 3, 5$; and all four parts of Exercise 17 in $D_4$, $Q_8$, the Heisenberg groups of orders $27$ and $125$, and $C_9 \rtimes C_3$.

No unit is marked `check=none`; the units marked `attacked` without `script` have been checked by the attacker's re-derivation only.
