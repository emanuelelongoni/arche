---
id: lesson.grp.foundations.group-axioms
title: "Groups: the definition and the first examples"
cluster: grp.foundations
state: draft
assumes: []
techniques: [tech.transport-structure-along-an-isomorphism, tech.compare-sizes-to-force-equality, tech.realise-inside-a-concrete-group, tech.drop-a-hypothesis, tech.look-at-the-smallest-case, tech.tabulate-and-guess]
connections:
  - from: grp.foundations.units-mod-n-form-a-group
    rel: uses
    to: grp.foundations.units-of-a-monoid
    reason: Both proofs show which residues are invertible and then obtain the group structure from the theorem that the invertible elements of a monoid form a group.
  - from: grp.foundations.eg-bijections-of-a-set
    rel: specialises
    to: grp.foundations.units-of-a-monoid
    reason: The bijections of a set are the invertible elements of the monoid of all maps from the set to itself under composition.
  - from: grp.foundations.eg-invertible-matrices
    rel: specialises
    to: grp.foundations.units-of-a-monoid
    reason: GL_n(R) is the set of invertible elements of the monoid of n by n real matrices under multiplication.
  - from: grp.foundations.eg-circle-operation
    rel: uses
    to: grp.foundations.transport-of-structure
    reason: The second verification carries multiplication of non-zero reals across the bijection t -> t - 1 and reads off every axiom from the theorem.
  - from: grp.foundations.subgroup
    rel: uses
    to: grp.foundations.group
    reason: The subgroup test asks for closure under the three operations of formulation (b) of the definition, the binary operation, the identity and inversion.
  - from: grp.foundations.transport-of-structure
    rel: contrasts-with
    to: grp.permutations.cayley
    reason: Transport makes a bare set into a group by a bijection from a group onto it; Cayley's theorem goes the other way and finds a given group inside the group of bijections of its own set.
  - from: grp.foundations.eg-symmetric-difference
    rel: illuminates
    to: grp.foundations.exponent-two-abelian
    reason: In the subsets of a set under symmetric difference every element is its own inverse, and the group is abelian, as that theorem says every such group must be.
  - from: grp.zoo.units-mod-n
    rel: uses
    to: grp.foundations.units-mod-n-form-a-group
    reason: The zoo entry studies the structure of the groups whose existence and order this theorem establishes.
  - from: grp.homs.aut-of-cyclic
    rel: uses
    to: grp.foundations.units-mod-n-form-a-group
    reason: The automorphisms of the residues mod n under addition are matched with the invertible residues, and the group structure on the latter is the one constructed here.
checks:
  scripts: [checks/group_axioms.py]
  attack: {date: 2026-12-05, objections: 19, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 7 units changed in round 1"}
---

# Groups: the definition and the first examples

This lesson defines a group and builds the first stock of examples. It takes from lesson 1 of this cluster the language of binary operations and monoids. In particular it uses these planned units of lesson 1, named here in plain text because that lesson is written separately: `grp.foundations.monoid` (a set with an associative binary operation and a two-sided neutral element), `grp.foundations.neutral-element-unique` (a monoid has only one two-sided neutral element), `grp.foundations.inverse-in-a-monoid-unique` (in a monoid an element has at most one two-sided inverse, and a product of invertible elements is invertible) and `grp.foundations.generalised-associativity` (in an associative operation a product of several factors does not depend on the brackets, so from here on brackets are dropped). Three further units of lesson 1 are cited in single places: `grp.foundations.powers-in-a-monoid` (the laws of powers in a monoid, in Exercise 16), `grp.foundations.eg-maps-of-a-set-under-composition` (the maps of a set to itself form a monoid under composition, in the example on bijections) and `grp.foundations.eg-subsets-of-a-monoid` (the subsets of a monoid form a monoid under the product of subsets, in Exercise 8).

Facts of arithmetic are stated where they are used: division with remainder, the greatest common divisor $\gcd(a, n)$, the unique factorisation of integers into primes, and Bézout's identity, which says that for integers $a$ and $n$, not both zero, there are integers $u, v$ with $ua + vn = \gcd(a, n)$.

## Two cases first

<!-- unit: kind=pair id=grp.foundations.pair-two-equations check=attacked,script -->
**Two equations, solved the same way.**

*Case 1: fractions.* In the non-zero rational numbers, solve $\frac{3}{4} x = \frac{5}{2}$. Multiply both sides on the left by $\frac{4}{3}$, the number that undoes $\frac{3}{4}$:

$$x = 1 \cdot x = \left(\tfrac{4}{3} \cdot \tfrac{3}{4}\right) x = \tfrac{4}{3} \left(\tfrac{3}{4} x\right) = \tfrac{4}{3} \cdot \tfrac{5}{2} = \tfrac{10}{3} .$$

So the only possible solution is $\frac{10}{3}$, and it is one: $\frac{3}{4} \cdot \frac{10}{3} = \frac{5}{2}$.

*Case 2: rearrangements.* Let $f$ and $g$ be the bijections of the set $\lbrace 1, 2, 3 \rbrace$ given in cycle notation by $f = (1\,2\,3)$ and $g = (1\,2)$; so $f$ sends $1 \mapsto 2 \mapsto 3 \mapsto 1$ and $g$ swaps $1$ and $2$. Maps compose right to left: $(f \circ x)(i) = f(x(i))$. Find every bijection $x$ with $f \circ x = g$. The map that undoes $f$ is $f^{-1} = (1\,3\,2)$. Compose on the left with it:

$$x = \mathrm{id} \circ x = (f^{-1} \circ f) \circ x = f^{-1} \circ (f \circ x) = f^{-1} \circ g .$$

Following each point, first through $g$ and then through $f^{-1}$: $1 \mapsto 2 \mapsto 1$, $2 \mapsto 1 \mapsto 3$, $3 \mapsto 3 \mapsto 2$. So the only possible solution is $x = (2\,3)$, and it is one: $f \circ (2\,3)$ sends $1 \mapsto 1 \mapsto 2$, $2 \mapsto 3 \mapsto 1$ and $3 \mapsto 2 \mapsto 3$, which is $(1\,2) = g$.

The other equation, $x \circ f = g$, is solved by composing with $f^{-1}$ on the right, and its only solution is $x = g \circ f^{-1} = (1\,3)$, which is not $(2\,3)$.

**Prompt.** In each case, list every fact about multiplication of fractions, or about composition of maps, that the displayed calculation used. Are the two lists the same? Why does Case 2 have two different equations where Case 1 has one?

<details>
<summary>What the two cases share</summary>

Both calculations used exactly four facts. (1) The operation can be regrouped: $\left(\frac{4}{3} \cdot \frac{3}{4}\right) x = \frac{4}{3} \left(\frac{3}{4} x\right)$, and $(f^{-1} \circ f) \circ x = f^{-1} \circ (f \circ x)$. (2) There is an element that changes nothing, $1$ or the identity map. (3) The element on the left has a partner that multiplies with it to give that neutral element, $\frac{4}{3}$ or $f^{-1}$. (4) The operation is defined for every pair of elements of the set and stays inside it. Nothing else about numbers or maps was used, so the same four lines find the only possible solution of $ax = b$ in any system with these four properties. Those four properties, with (2) and (3) asked for on both sides, are the definition of a group, below.

The four lines show only that any solution must be $a^{-1}b$. To see that it is one, the check $a(a^{-1}b) = (aa^{-1})b = eb = b$ uses the partner on the other side, $aa^{-1} = e$, which the displayed calculation never used; the two cases made this check by computing. Case 1 has a further property that the calculation did not use: fractions commute, so $\frac{4}{3} \cdot \frac{3}{4} = \frac{3}{4} \cdot \frac{4}{3}$, the two sides of the partner are the same, and $\frac{3}{4} x = x \cdot \frac{3}{4}$, so there is only one equation. Maps do not commute. So $f^{-1} \circ f = \mathrm{id}$ and $f \circ f^{-1} = \mathrm{id}$ are two separate facts, the first needed to find the only possible solution and the second to confirm it; and the solutions $(2\,3)$ and $(1\,3)$ of the two equations differ. Those are the two reasons why the definition asks for the neutral element and the partner to work on both sides.

</details>

## Statements

<!-- unit: kind=definition id=grp.foundations.group check=attacked -->
**Definition (group).** The definition has three standard formulations, and they define the same thing.

*(a) One operation and three laws.* A *group* is a set $G$ together with a binary operation on $G$, that is a map $G \times G \to G$, written $(a, b) \mapsto ab$, such that:

- (G1) *associativity:* $(ab)c = a(bc)$ for all $a, b, c \in G$;
- (G2) *identity:* there is an element $e \in G$ with $ea = a$ and $ae = a$ for every $a \in G$;
- (G3) *inverses:* for each $a \in G$ there is an element $b \in G$ with $ab = e$ and $ba = e$.

*(b) Three operations.* A *group* is a set $G$ with three operations: a binary operation $(a, b) \mapsto ab$, a nullary operation, which is the choice of one element $e$, and a unary operation $a \mapsto a^{-1}$ from $G$ to $G$, such that for all $a, b, c \in G$:

$$(ab)c = a(bc), \qquad ea = a = ae, \qquad a a^{-1} = e = a^{-1} a .$$

These three are called the *group operations*. Each law is now an equation that holds for all elements, with no "there exists".

*(c) A monoid.* A *group* is a monoid (`grp.foundations.monoid`) in which every element is invertible, that is, has a two-sided inverse.

The element $e$ is the *identity* (or *neutral element*) of $G$, and $a^{-1}$ is the *inverse* of $a$.

*Why the three agree.* Formulation (b) gives (a) by forgetting that $e$ and $a \mapsto a^{-1}$ were named. Formulation (a) is (c) word for word: (G1) and (G2) say that $G$ is a monoid, and (G3) says that every element is invertible. From (c) back to (b): a monoid has only one two-sided neutral element (`grp.foundations.neutral-element-unique`), and an element of a monoid has only one two-sided inverse (`grp.foundations.inverse-in-a-monoid-unique`). So the identity and the map $a \mapsto a^{-1}$ are determined by the binary operation alone; naming them adds no information and needs no choice.

*Remarks.*

- A group is not empty, because (G2) puts $e$ in it.
- Both sides are asked for in (G2) and (G3). If the operation is commutative one side gives the other, but in general it does not (Case 2 above). Lesson 3 shows which one-sided versions are enough (`grp.foundations.one-sided-axioms`) and that mixing the sides, a left identity with right inverses, is not enough (`grp.foundations.false-left-identity-with-right-inverses`).
- Formulation (b) is the one to use for substructures. A subset of $G$ that contains $e$ and is closed under the product and under $a \mapsto a^{-1}$ is again a group under the restricted operation, because the three laws hold for all elements of $G$ and so for those of the subset. This is the subgroup test, [[grp.foundations.subgroup]]. A subset closed under the binary operation alone need not be a group: the positive integers under addition are closed and contain no identity (`grp.foundations.false-closed-subset-keeps-the-neutral-element`).

<!-- unit: kind=definition id=grp.foundations.abelian-group check=attacked -->
**Definition (commuting elements, abelian group).** Two elements $a, b$ of a group *commute* if $ab = ba$. A family of elements *commutes* if every two of its members commute. A group is *abelian*, or *commutative*, if every two of its elements commute, that is, if its operation is commutative. A group that is not abelian is *non-abelian*. The name honours Niels Henrik Abel.

<!-- unit: kind=definition id=grp.foundations.order-of-group check=attacked -->
**Definition (finite and infinite groups, order, trivial group).** A group is *finite* if its underlying set is finite, and *infinite* otherwise. The *order* of a finite group $G$, written $|G|$, is its number of elements. A group with exactly one element is a *trivial group*; any other group is *non-trivial*. Since a group contains $e$, its order is at least $1$.

<!-- unit: kind=definition id=grp.foundations.additive-and-multiplicative-notation check=attacked -->
**Definition (multiplicative and additive notation).** A group can be written in either of two notations. They differ only in the symbols.

| | multiplicative | additive |
|---|---|---|
| operation | $ab$, also $a \cdot b$ | $a + b$ |
| identity | $e$, also $1$ | $0$ |
| inverse of $a$ | $a^{-1}$ | $-a$ |
| repeated operation | powers $a^n$ | multiples $na$ |
| (G3) reads | $a a^{-1} = e = a^{-1} a$ | $a + (-a) = 0 = (-a) + a$ |

In additive notation $a - b$ means $a + (-b)$. By convention additive notation is used only for abelian groups, so a group written additively is understood to be abelian; one then speaks of an *additive group*, and of a *multiplicative group* when the multiplicative notation is used. Operations that already have a name keep their own symbol: $\circ$ for composition of maps, $+$ and $\cdot$ for the operations on residues mod $n$ (no new symbol is needed, since they are computed from those of the integers), $\triangle$ for symmetric difference, and $\ast$ for an operation defined in an example. A notation is not a property of the group: the positive real numbers under multiplication form a multiplicative group, and the same group could be written with $+$ for its product if one wished, at the cost of confusion with ordinary addition.

In this library groups are multiplicative with identity $e$ unless a unit says otherwise.

<!-- unit: kind=theorem id=grp.foundations.units-of-a-monoid check=attacked -->
**Theorem (the invertible elements of a monoid form a group).** Let $M$ be a monoid with neutral element $e$, and let $M^\times$ be the set of invertible elements of $M$. Then $e \in M^\times$; if $a, b \in M^\times$ then $ab \in M^\times$; and if $a \in M^\times$ then its inverse lies in $M^\times$. With the operation of $M$ restricted to it, $M^\times$ is a group, the *group of units* of $M$. If the operation of $M$ is commutative, $M^\times$ is abelian.

<!-- unit: kind=theorem id=grp.foundations.units-mod-n-form-a-group check=attacked -->
**Theorem (the invertible residues mod $n$).** Let $n \ge 1$ and let $\mathbb{Z}/n$ be the set of residue classes of integers mod $n$, a commutative monoid under multiplication of classes with neutral element $[1]$ ([[grp.foundations.eg-residues-under-addition]]). Then:

1. A class $[a]$ is invertible in this monoid if and only if $\gcd(a, n) = 1$. (The condition depends only on the class, because $a + kn$ and $a$ have the same common divisors with $n$.)
2. The invertible classes form an abelian group $(\mathbb{Z}/n)^\times$ under multiplication of classes.
3. The order of $(\mathbb{Z}/n)^\times$ is $\varphi(n)$, the number of integers $a$ with $1 \le a \le n$ and $\gcd(a, n) = 1$.

The function $\varphi$ is Euler's totient function; it is studied in lesson 11 of this cluster (`grp.foundations.totient`, `grp.foundations.totient-formula`). For $n = 1$ the monoid $\mathbb{Z}/1$ has the single class $[0] = [1]$, and $\varphi(1) = 1$ because $\gcd(1, 1) = 1$.

<!-- unit: kind=theorem id=grp.foundations.transport-of-structure check=attacked -->
**Theorem (transport of structure).** Let $G$ be a group, $X$ a set and $f : G \to X$ a bijection, with inverse $f^{-1} : X \to G$. Define a binary operation on $X$ by

$$x \ast y = f\big(f^{-1}(x)\, f^{-1}(y)\big) .$$

Then:

1. $(X, \ast)$ is a group, with identity $f(e)$; the inverse of $x$ is $f\big(f^{-1}(x)^{-1}\big)$.
2. $f(ab) = f(a) \ast f(b)$ for all $a, b \in G$.
3. $(X, \ast)$ is abelian if and only if $G$ is.
4. $\ast$ is the only binary operation on $X$ for which statement 2 holds.

Consequently every non-empty finite set carries a group structure, and any chosen element of it can be made the identity.

Statement 2 says that $f$ is an isomorphism from $G$ to $(X, \ast)$ in the sense of [[grp.homs.homomorphism]]; isomorphisms are taken up in lesson 7 of this cluster. For infinite sets the last sentence changes character: that every non-empty set carries a group structure is known to be equivalent to the axiom of choice. That is stated here without proof and is not used.

## Proofs

<!-- unit: kind=proof id=grp.foundations.units-of-a-monoid.proof-invertibles-are-closed of=grp.foundations.units-of-a-monoid check=attacked -->
**Proof that the units of a monoid form a group.**

*Idea.* Check that the three things a group needs, the identity, products and inverses, stay among the invertible elements; the laws are then inherited from $M$.

*The identity.* $ee = e$, so $e$ is invertible, with inverse $e$.

*Products.* Let $a, b \in M^\times$, with inverses $a'$ and $b'$. Brackets may be dropped and regrouped by generalised associativity (`grp.foundations.generalised-associativity`). Then

$$(ab)(b'a') = a(bb')a' = aea' = aa' = e, \qquad (b'a')(ab) = b'(a'a)b = b'eb = b'b = e .$$

So $ab$ is invertible, with inverse $b'a'$.

*Inverses.* Let $a \in M^\times$ with inverse $a'$. The equations $aa' = e = a'a$ that make $a'$ an inverse of $a$ also make $a$ an inverse of $a'$. So $a' \in M^\times$.

By *Products*, the operation of $M$ sends $M^\times \times M^\times$ into $M^\times$, so it restricts to a binary operation on $M^\times$. It is associative on $M^\times$ because it is associative on all of $M$. The element $e$ lies in $M^\times$ and satisfies $ea = a = ae$ for every $a$ in $M$, in particular in $M^\times$. Each $a \in M^\times$ has an inverse $a'$, which lies in $M^\times$ by *Inverses*. So $M^\times$ satisfies (G1), (G2) and (G3) of formulation (a) of [[grp.foundations.group]]. If $ab = ba$ for all $a, b \in M$, the same holds in $M^\times$. $\blacksquare$

*Uses.* `grp.foundations.monoid`, `grp.foundations.generalised-associativity`, [[grp.foundations.group]]. The computation under *Products* is the second half of `grp.foundations.inverse-in-a-monoid-unique`, repeated here so that the proof can be read alone.
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.foundations.units-mod-n-form-a-group.proof-bezout of=grp.foundations.units-mod-n-form-a-group check=attacked -->
**Proof A: an inverse is a Bézout equation.**

*Idea.* "$[u]$ is an inverse of $[a]$" and "$ua + vn = 1$ for some integer $v$" say the same thing, so invertibility is decided by the greatest common divisor.

*If $\gcd(a, n) = 1$ then $[a]$ is invertible.* By Bézout's identity there are integers $u, v$ with $ua + vn = 1$. Then $ua - 1 = -vn$ is a multiple of $n$, so $[u][a] = [ua] = [1]$. Multiplication of classes is commutative, so $[a][u] = [1]$ as well, and $[u]$ is an inverse of $[a]$.

*If $[a]$ is invertible then $\gcd(a, n) = 1$.* Suppose $[a][b] = [1]$. Then $[ab] = [1]$, so $ab - 1 = qn$ for some integer $q$. Let $d$ be a positive common divisor of $a$ and $n$. Then $d$ divides $ab$ and $qn$, hence their difference $ab - qn = 1$, so $d = 1$. So $\gcd(a, n) = 1$.

This proves statement 1. Multiplication makes $\mathbb{Z}/n$ a commutative monoid, so by [[grp.foundations.units-of-a-monoid]] its invertible elements form an abelian group under multiplication of classes, which is statement 2. For statement 3: the $n$ integers $1, 2, \dots, n$ leave the $n$ different remainders $1, 2, \dots, n-1, 0$ on division by $n$, so the classes $[1], \dots, [n]$ are the $n$ classes of $\mathbb{Z}/n$, each listed once. By statement 1 the invertible ones are those $[a]$ with $\gcd(a, n) = 1$, and there are $\varphi(n)$ of them. $\blacksquare$

*Uses.* Bézout's identity, [[grp.foundations.eg-residues-under-addition]], [[grp.foundations.units-of-a-monoid]].
*Packaging.* Direct, one direction at a time.

<!-- unit: kind=proof id=grp.foundations.units-mod-n-form-a-group.proof-injective-multiplication of=grp.foundations.units-mod-n-form-a-group check=attacked -->
**Proof B: multiplication by a coprime residue is a bijection.**

*Idea.* When $\gcd(a, n) = 1$, multiplying by $[a]$ never sends two classes to the same class. A map from a finite set to itself that is injective is onto, so it reaches $[1]$. No inverse is ever written down.

Fix $a$ and let $\mu : \mathbb{Z}/n \to \mathbb{Z}/n$ be the map $[x] \mapsto [a][x] = [ax]$.

*If $\gcd(a, n) = 1$ then $[a]$ is invertible.* Suppose $[ax] = [ay]$. Then $n$ divides $ax - ay = a(x - y)$. A fact of arithmetic, which follows from the unique factorisation of integers into primes: if $n$ divides a product $am$ and $\gcd(a, n) = 1$, then $n$ divides $m$. (If $m = 0$ or $n = 1$ there is nothing to prove. Otherwise $m \ne 0$ and $n \ge 2$, so $a \ne 0$, since $\gcd(0, n) = n$; hence $am \ne 0$. Let $p^k$ be a prime power dividing $n$. It divides $am$, so $p$ occurs at least $k$ times in the prime factorisation of $|am| = |a| \cdot |m|$, which by uniqueness is the factorisation of $|a|$ followed by that of $|m|$. The prime $p$ divides $n$, so it does not divide $a$, and all these factors $p$ come from $|m|$. Hence for every prime $p$ the exponent of $p$ in $|m|$ is at least its exponent in $n$, and therefore $n$ divides $m$.) So $n$ divides $x - y$ and $[x] = [y]$: the map $\mu$ is injective. Its image therefore has as many elements as $\mathbb{Z}/n$, namely $n$, and is a subset of $\mathbb{Z}/n$, so it is all of $\mathbb{Z}/n$. In particular $[a][u] = [1]$ for some $u$, and $[u][a] = [1]$ by commutativity.

*If $\gcd(a, n) = d > 1$ then $[a]$ is not invertible.* Then $n/d$ is an integer with $0 < n/d < n$, so $[n/d] \ne [0]$; and $a \cdot \frac{n}{d} = \frac{a}{d} \cdot n$ is a multiple of $n$, so $\mu([n/d]) = [0] = \mu([0])$. So $\mu$ is not injective. If $[a]$ had an inverse $[u]$, then $[ax] = [ay]$ would give $[x] = [u][a][x] = [u][a][y] = [y]$, so $\mu$ would be injective. Hence $[a]$ has no inverse.

Statements 2 and 3 follow from statement 1 exactly as in Proof A. $\blacksquare$

*Uses.* Unique factorisation of integers into primes, through the fact on divisors of a product; [[grp.foundations.eg-residues-under-addition]], [[grp.foundations.units-of-a-monoid]].
*Packaging.* Direct for the first half; the second half shows that an invertible $[a]$ would make $\mu$ injective, and exhibits two classes that $\mu$ identifies.

**Comparing the two proofs.** They use different ideas. Proof A finds the inverse: Bézout's identity hands over $u$, and the proof works the same way for residues of integers mod $n$, for residues of polynomials over a field modulo a polynomial, and for residues modulo an element in any ring where Bézout's identity holds. (It does not give inverses in those rings themselves: $2$ has none in the integers, nor $x$ among the polynomials.) Proof B never finds the inverse: it proves that multiplication by $[a]$ is injective and lets the finiteness of $\mathbb{Z}/n$ do the rest ([[tech.compare-sizes-to-force-equality]]). That second idea needs only cancellation and finiteness, so it proves in the same words that in a finite commutative monoid every element $a$ that can be cancelled (that is, $ax = ay$ implies $x = y$) is invertible. In particular, in a finite commutative ring with no zero divisors every non-zero element can be cancelled and so is invertible, which is how one shows that a finite integral domain is a field. It also shows the inverse is unique in a way Proof A hides: since $\mu$ is a bijection, exactly one $[u]$ has $[a][u] = [1]$. At the level of arithmetic the difference is smaller than it looks, because the fact on divisors of a product used in Proof B is usually itself proved from Bézout's identity or from unique factorisation. Proof A generalises to residues in rings with a Bézout identity, which may be infinite (for instance real polynomials modulo $x^2 + 1$); Proof B generalises to finite structures with cancellation.

<!-- unit: kind=proof id=grp.foundations.transport-of-structure.proof-pull-each-axiom-back of=grp.foundations.transport-of-structure check=attacked -->
**Proof of transport of structure.**

*Idea.* Computing in $X$ is computing in $G$ after translating with $f^{-1}$, and translating back with $f$. Each law for $\ast$ is the image under $f$ of the same law in $G$.

Applying $f^{-1}$ to the definition of $\ast$, and using $f^{-1}(f(g)) = g$ for every $g \in G$, gives the rule

$$f^{-1}(x \ast y) = f^{-1}(x)\, f^{-1}(y) \quad \text{for all } x, y \in X. \qquad (\dagger)$$

*$\ast$ is a binary operation on $X$.* For $x, y \in X$ the elements $f^{-1}(x), f^{-1}(y)$ lie in $G$, their product lies in $G$, and $f$ of it lies in $X$.

*(G1).* Let $x, y, z \in X$, and put $a = f^{-1}(x)$, $b = f^{-1}(y)$, $c = f^{-1}(z)$. By $(\dagger)$, $f^{-1}(x \ast y) = ab$, so by the definition of $\ast$, $(x \ast y) \ast z = f\big((ab)c\big)$. In the same way $f^{-1}(y \ast z) = bc$ and $x \ast (y \ast z) = f\big(a(bc)\big)$. Since $(ab)c = a(bc)$ in $G$, the two agree.

*(G2).* Put $\varepsilon = f(e)$. For $x \in X$ with $a = f^{-1}(x)$, rule $(\dagger)$ gives $f^{-1}(\varepsilon \ast x) = ea = a = f^{-1}(x)$, and $f^{-1}$ is injective, so $\varepsilon \ast x = x$. Likewise $x \ast \varepsilon = x$.

*(G3).* For $x \in X$ with $a = f^{-1}(x)$, put $x' = f(a^{-1})$. Then $f^{-1}(x \ast x') = a a^{-1} = e = f^{-1}(\varepsilon)$, so $x \ast x' = \varepsilon$; likewise $x' \ast x = \varepsilon$. This proves statement 1.

*Statement 2.* For $a, b \in G$, the definition with $x = f(a)$ and $y = f(b)$ gives $f(a) \ast f(b) = f\big(f^{-1}(f(a))\, f^{-1}(f(b))\big) = f(ab)$.

*Statement 3.* For $x = f(a)$ and $y = f(b)$, statement 2 gives $x \ast y = f(ab)$ and $y \ast x = f(ba)$, and $f$ is injective, so $x \ast y = y \ast x$ exactly when $ab = ba$. As $x$ and $y$ run over $X$, the elements $a$ and $b$ run over all of $G$, because $f$ is a bijection.

*Statement 4.* Suppose $\star$ is a binary operation on $X$ with $f(a) \star f(b) = f(ab)$ for all $a, b$. For $x, y \in X$, take $a = f^{-1}(x)$, $b = f^{-1}(y)$: then $x \star y = f(a) \star f(b) = f(ab) = x \ast y$.

*The consequence.* Let $X$ be a finite set with $n \ge 1$ elements and $x_0 \in X$. List $X$ as $x_0, x_1, \dots, x_{n-1}$. The residues $\mathbb{Z}/n$ form a group under addition ([[grp.foundations.eg-residues-under-addition]]), and $[i] \mapsto x_i$ for $0 \le i \le n - 1$ is a bijection from $\mathbb{Z}/n$ to $X$. Transporting addition along it makes $X$ a group with identity the image of $[0]$, which is $x_0$. $\blacksquare$

*Where the bijection was used.* The whole construction rests on $f^{-1}$ being a map from $X$ to $G$. If $f$ is not onto, $f^{-1}(x)$ is undefined for $x$ outside the image and $x \ast y$ has no value; if $f$ is not injective, $f^{-1}(x)$ is ambiguous. Statement 3 also used that $f$ is onto.

*Uses.* [[grp.foundations.group]], and for the consequence [[grp.foundations.eg-residues-under-addition]].
*Packaging.* Direct: each axiom checked in turn.

## Examples and false neighbours

**How to build a group from nothing.** Every example below follows the same procedure, and the steps are marked in the first few.

1. *The set.* Say exactly which elements there are.
2. *The operation.* Give a rule for combining two elements, and check that it is a binary operation on that set: defined for every ordered pair, with its value in the set. This is where closure is checked.
3. *Associativity.* Check (G1) for all triples.
4. *Identity.* Find an element $e$ with $ea = a = ae$ for all $a$.
5. *Inverses.* For each $a$, find an element $b$ in the set with $ab = e = ba$.

Two shortcuts recur. If the set is the set of invertible elements of a known monoid, steps 2 to 5 are done by [[grp.foundations.units-of-a-monoid]]. If the operation is carried across a bijection from a known group, they are done by [[grp.foundations.transport-of-structure]].

<!-- unit: kind=example id=grp.foundations.eg-number-systems check=attacked -->
**Example (the number systems).** Write $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{R}$, $\mathbb{C}$ for the integers, rationals, reals and complex numbers.

*Under addition, all four are groups.* (1) The set is one of the four. (2) The sum of two integers is an integer, and likewise for the other three, so addition is a binary operation on each. (3) Addition is associative. (4) $0$ lies in each set and $0 + a = a = a + 0$. (5) $-a$ lies in the same set as $a$, and $a + (-a) = 0 = (-a) + a$. All four groups are abelian and infinite.

*Under multiplication, none of the four is a group.* Steps 2 to 4 succeed, with identity $1$, so each is a monoid. Step 5 fails at $0$: $0 \cdot b = 0 \ne 1$ for every $b$. In $\mathbb{Z}$ it fails at $2$ as well, since $2b = 1$ has no integer solution. In the language of formulation (b), $a \mapsto a^{-1}$ is only a *partial* operation on these sets: on $\mathbb{Q}$, $\mathbb{R}$ and $\mathbb{C}$ it is defined at every $a \ne 0$, and on $\mathbb{Z}$ only at $1$ and $-1$.

*The non-zero numbers under multiplication are groups.* Write $\mathbb{Q}^\times$, $\mathbb{R}^\times$, $\mathbb{C}^\times$ for the non-zero elements. (2) A product of two non-zero numbers is not zero, so multiplication is a binary operation on each. (3) It is associative. (4) $1$ is non-zero. (5) For $a \ne 0$ the number $1/a$ is non-zero, lies in the same system (the reciprocal of a non-zero rational is rational), and $a \cdot \frac{1}{a} = 1 = \frac{1}{a} \cdot a$. These are the unit groups of the monoids $\mathbb{Q}$, $\mathbb{R}$, $\mathbb{C}$ under multiplication, as [[grp.foundations.units-of-a-monoid]] predicts. They are abelian and infinite.

*The positive reals are a group under multiplication, the negative reals are not.* A product of positive reals is positive, $1$ is positive, and $1/a$ is positive when $a$ is, so the positive reals pass every step. The negative reals fail step 2: $(-1)(-1) = 1$ is not negative, so multiplication is not a binary operation on them. They also fail step 4, since $1$ is not negative.

<!-- unit: kind=example id=grp.foundations.eg-integers-under-multiplication check=attacked -->
**Example (the non-zero integers under multiplication).** The non-zero integers under multiplication form a monoid: a product of non-zero integers is non-zero, multiplication is associative, and $1$ is neutral. Its invertible elements are $1$ and $-1$ only. Indeed, if $ab = 1$ with $a, b$ non-zero integers, then $|a| \cdot |b| = 1$ with $|a|, |b| \ge 1$, which forces $|a| = 1$; and $1 \cdot 1 = 1 = (-1)(-1)$ shows that both are invertible. By [[grp.foundations.units-of-a-monoid]], the set with elements $1$ and $-1$ is a group under multiplication, of order $2$. The whole monoid is not a group, since $2$ has no inverse. The same holds for $\mathbb{Z}$ under multiplication with $0$ included: $0$ is not invertible either, and the unit group is again the set with elements $1$ and $-1$.

<!-- unit: kind=example id=grp.foundations.eg-trivial-group check=attacked -->
**Example (the trivial group).** (1) The set has one element, $e$. (2) There is exactly one map from $\lbrace e \rbrace \times \lbrace e \rbrace$ to $\lbrace e \rbrace$, namely $ee = e$. (3) Both $(ee)e$ and $e(ee)$ equal $e$. (4) $e$ is neutral. (5) $e$ is its own inverse. So a one-element set with its only operation is a group, of order $1$. It turns up in many guises: the set with the single element $0$ under addition, the set with the single element $1$ under multiplication, $\mathbb{Z}/1$, the unit group of $\mathbb{Z}/2$ (whose only invertible class is $[1]$), and the bijections of a one-point set. Since every group contains an identity, there is no smaller group: the empty set is not a group.

<!-- unit: kind=example id=grp.foundations.eg-residues-under-addition check=attacked,script -->
**Example (residues mod $n$).** Fix an integer $n \ge 1$. The *residue class* of an integer $a$ mod $n$ is the set $[a] = \lbrace a + kn : k \in \mathbb{Z} \rbrace$, and $[a] = [b]$ exactly when $n$ divides $a - b$. Division with remainder writes every integer as $qn + r$ with $0 \le r \le n - 1$, so every class is one of $[0], [1], \dots, [n-1]$. These $n$ classes are different, because the difference of two of the numbers $0, \dots, n-1$ lies strictly between $-n$ and $n$ and is divisible by $n$ only if it is $0$. The set of the $n$ classes is written $\mathbb{Z}/n$.

*The operations.* Define $[a] + [b] = [a + b]$ and $[a][b] = [ab]$. The rule names the classes by chosen integers, so it must be checked that other choices give the same answer. If $[a'] = [a]$ and $[b'] = [b]$, say $a' = a + kn$ and $b' = b + ln$, then

$$a' + b' = (a + b) + (k + l)n, \qquad a'b' = ab + (al + kb + kln)n ,$$

so $[a' + b'] = [a + b]$ and $[a'b'] = [ab]$. Both operations are well defined.

*The laws.* Every law of the integers that is an equation between sums and products passes to classes, because each side of the equation for classes is the class of the corresponding side for integers. So both operations on $\mathbb{Z}/n$ are associative and commutative, $[0]$ is neutral for addition, $[1]$ is neutral for multiplication, and $[a] + [-a] = [0]$. Hence $\mathbb{Z}/n$ is an abelian group of order $n$ under addition, and a commutative monoid under multiplication. The second is not a group when $n \ge 2$, because $[0][b] = [0] \ne [1]$.

For $n = 4$, writing $i$ for $[i]$, the addition table is:

| $+$ | $0$ | $1$ | $2$ | $3$ |
|---|---|---|---|---|
| $0$ | $0$ | $1$ | $2$ | $3$ |
| $1$ | $1$ | $2$ | $3$ | $0$ |
| $2$ | $2$ | $3$ | $0$ | $1$ |
| $3$ | $3$ | $0$ | $1$ | $2$ |

In this library the operations on $\mathbb{Z}/n$ are written $+$ and $\cdot$, as in the integers; some books write $+_n$ to stress that they are different operations.

<!-- unit: kind=example id=grp.foundations.eg-polynomials-and-rational-functions check=attacked -->
**Example (polynomials and rational functions).** The real polynomials $\mathbb{R}[x]$ form an abelian group under addition: the sum of two polynomials is added coefficient by coefficient, so the laws of addition of real numbers give associativity and commutativity; the zero polynomial is neutral; and $-p$, with every coefficient negated, is the inverse of $p$. Under multiplication $\mathbb{R}[x]$ is not a group: the zero polynomial has no inverse, and neither has $x$, because for a non-zero polynomial $q$ the product $xq$ has degree at least $1$ and so is not the constant $1$.

A *real rational function* is a quotient $p/q$ of real polynomials with $q \ne 0$, where $p/q = p'/q'$ means $pq' = p'q$, multiplied by $(p/q)(r/s) = (pr)/(qs)$. That this multiplication is well defined and associative is taken as known, exactly as for fractions of integers. The non-zero rational functions form an abelian group under multiplication: if $p/q$ and $r/s$ are non-zero then $p, r \ne 0$, so $pr \ne 0$ (the leading coefficient of $pr$ is the product of the leading coefficients of $p$ and $r$), and the product is non-zero; the identity is $1/1$; and the inverse of $p/q$ with $p \ne 0$ is $q/p$, since $(p/q)(q/p) = pq/(qp) = 1/1$. In the terms of [[grp.foundations.units-of-a-monoid]], this is the unit group of the monoid of all rational functions under multiplication, whose only non-invertible element is $0$.

<!-- unit: kind=example id=grp.foundations.eg-bijections-of-a-set check=attacked,script -->
**Example (the bijections of a set).** Let $X$ be a set. The maps from $X$ to $X$ form a monoid under composition, with the identity map $\mathrm{id}_X$ as neutral element (`grp.foundations.eg-maps-of-a-set-under-composition`). A map $f$ is invertible in this monoid exactly when it is a bijection: a bijection has an inverse map $g$ with $f \circ g = \mathrm{id}_X = g \circ f$; conversely, if $g \circ f = \mathrm{id}_X$ then $f$ is injective (from $f(x) = f(y)$ apply $g$), and if $f \circ g = \mathrm{id}_X$ then $f$ is surjective ($x = f(g(x))$). By [[grp.foundations.units-of-a-monoid]] the bijections of $X$ form a group under composition, the *symmetric group* $\mathrm{Sym}(X)$. For $X = \lbrace 1, \dots, n \rbrace$ it is written $S_n$ and has $n!$ elements.

For $X = \lbrace 1, 2, 3 \rbrace$ there are $3^3 = 27$ maps, and exactly $6$ of them are invertible. The group $S_3$ is not abelian: composing right to left, $(1\,2) \circ (2\,3)$ sends $1 \mapsto 1 \mapsto 2$, $2 \mapsto 3 \mapsto 3$, $3 \mapsto 2 \mapsto 1$, so it is $(1\,2\,3)$, while $(2\,3) \circ (1\,2) = (1\,3\,2)$. These groups are studied in full in the cluster on permutation groups, starting from [[grp.permutations.cycle-decomposition]].

<!-- unit: kind=example id=grp.foundations.eg-invertible-matrices check=attacked,script -->
**Example (invertible matrices).** Let $M_n(\mathbb{R})$ be the set of $n \times n$ real matrices under matrix multiplication. It is a monoid: the product is associative (it corresponds to composition of linear maps) and the identity matrix $I$ is neutral. From linear algebra, taken as known, a matrix has a two-sided inverse exactly when its determinant is non-zero. By [[grp.foundations.units-of-a-monoid]] the invertible matrices form a group, the *general linear group* $GL_n(\mathbb{R})$. For $n = 1$ it is $\mathbb{R}^\times$. For $n \ge 2$ it is not abelian; for $n = 2$,

$$A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \quad B = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}, \quad AB = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}, \quad BA = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix} ,$$

and both $A$ and $B$ have determinant $1$. (For larger $n$, put $A$ and $B$ in the top left corner and fill the rest of the diagonal with ones.) The matrix with rows $(1, 2)$ and $(2, 4)$ has determinant $0$ and is not in the group, although it is in the monoid.

<!-- unit: kind=example id=grp.foundations.eg-circle-operation check=attacked,script -->
**Example (the circle operation).** Let $X$ be the set of real numbers other than $-1$, with

$$x \ast y = x + y + xy .$$

It is an abelian group with identity $0$, and the inverse of $x$ is $-x/(1 + x)$. Here are two verifications.

*First verification: step by step.* The key identity is

$$(x \ast y) + 1 = (x + 1)(y + 1). \qquad (\ast\ast)$$

(2) If $x, y \ne -1$ then both factors on the right are non-zero, so $x \ast y + 1 \ne 0$, that is $x \ast y \ne -1$: the operation is a binary operation on $X$. It is commutative, $x \ast y = y \ast x$, since the formula is symmetric in $x$ and $y$. (3) Expanding,

$$(x \ast y) \ast z = (x + y + xy) + z + (x + y + xy)z = x + y + z + xy + xz + yz + xyz ,$$

which is unchanged by any rearrangement of $x, y, z$; the same expansion of $x \ast (y \ast z)$, which is $(y \ast z) \ast x$ by commutativity, gives the same expression. So $\ast$ is associative. (4) $0 \ast x = 0 + x + 0 = x$, and $x \ast 0 = x$ likewise. (5) Solve $x \ast y = 0$: $y(1 + x) = -x$, so $y = -x/(1+x)$, which is defined because $x \ne -1$. It lies in $X$: $-x/(1+x) = -1$ would mean $-x = -1 - x$, which is false. And $y \ast x = x \ast y = 0$ by commutativity.

*Second verification: by transport.* Let $f : \mathbb{R}^\times \to X$ be $f(t) = t - 1$. It is a bijection, with inverse $x \mapsto x + 1$ (which is non-zero exactly because $x \ne -1$). For non-zero $s, t$,

$$f(s) \ast f(t) = (s - 1) + (t - 1) + (s - 1)(t - 1) = st - 1 = f(st) .$$

So $\ast$ is the operation that [[grp.foundations.transport-of-structure]] carries across $f$ from multiplication on $\mathbb{R}^\times$ (statement 4 of that theorem: it is the only operation with this property). Hence $(X, \ast)$ is a group, abelian because $\mathbb{R}^\times$ is, with identity $f(1) = 0$; the inverse of $x = f(t)$ is $f(1/t) = \frac{1}{x+1} - 1 = \frac{-x}{x+1}$, as before.

The identity $(\ast\ast)$, which made the first verification work, is the transport in disguise: it says that adding $1$ turns $\ast$ into multiplication. The first verification shows each axiom by hand; the second explains why they hold and finds the identity and the inverses without solving an equation. Exercise 14 does the same for $x + y + cxy$ with any real $c \ne 0$.

<!-- unit: kind=example id=grp.foundations.eg-symmetric-difference check=attacked,script -->
**Example (symmetric difference).** Let $S$ be a set and $\mathcal{P}(S)$ the set of all its subsets. The *symmetric difference* of $A, B \subseteq S$ is the set of points that lie in exactly one of them:

$$A \triangle B = (A \setminus B) \cup (B \setminus A) .$$

(2) It is a subset of $S$, so $\triangle$ is a binary operation on $\mathcal{P}(S)$. (3) A point lies in $A \triangle B$ when it lies in an odd number (one) of $A, B$. So it lies in $(A \triangle B) \triangle C$ when it lies in exactly one of $A \triangle B$ and $C$, that is, when the number of the sets $A, B, C$ containing it is odd; the same description holds for $A \triangle (B \triangle C)$. So $\triangle$ is associative. (4) The empty set is neutral: $\varnothing \triangle A = A = A \triangle \varnothing$. (5) Every element is its own inverse: $A \triangle A = \varnothing$. And $A \triangle B = B \triangle A$. So $(\mathcal{P}(S), \triangle)$ is an abelian group. If $S$ has $k$ elements the group has order $2^k$; if $S$ is infinite, it is an infinite group in which every element is its own inverse.

The parity argument for (3) is a transport in disguise. Send a subset $A$ to its indicator function $S \to \mathbb{Z}/2$, which takes the value $[1]$ on $A$ and $[0]$ off it. This is a bijection from $\mathcal{P}(S)$ onto the functions from $S$ to $\mathbb{Z}/2$, and it sends $A \triangle B$ to the pointwise sum of the indicators. Pointwise addition makes those functions a group, because each value is added in the group $\mathbb{Z}/2$, so [[grp.foundations.transport-of-structure]] gives every axiom at once.

<!-- unit: kind=example id=grp.foundations.eg-abstract-and-concrete check=attacked,script -->
**Example (one proof, read in several groups).** A *concrete* group is one whose elements have a meaning of their own, as numbers, matrices or maps, with a known rule for combining them: $\mathbb{Q}$ under addition, $GL_2(\mathbb{R})$, $S_3$. An *abstract* group is a set of symbols about which only the axioms (G1) to (G3) are known. Anything proved about an abstract group uses only the axioms, and so holds at once in every concrete group.

*An abstract statement.* In any group $G$, for $a, b \in G$, the equation $ax = b$ has exactly one solution, $x = a^{-1}b$.

*Proof from the axioms alone.* It is a solution: $a(a^{-1}b) = (aa^{-1})b = eb = b$, by (G1), (G3), (G2). It is the only one: if $ax = b$, then $x = ex = (a^{-1}a)x = a^{-1}(ax) = a^{-1}b$, by (G2), (G3), (G1). In the same way $ya = b$ has exactly the one solution $y = ba^{-1}$.

*Read in four concrete groups.*

- In $\mathbb{Q}^\times$: $ax = b$ has the one solution $b/a$. Case 1 of the pair is $a = \frac{3}{4}$, $b = \frac{5}{2}$, $x = \frac{10}{3}$.
- In $\mathbb{Z}$ under addition, written additively: $a + x = b$ has the one solution $x = -a + b$.
- In $GL_2(\mathbb{R})$: the matrix equation $AX = B$ has the one solution $X = A^{-1}B$. For $A$ with rows $(2, 1), (1, 1)$ and $B$ with rows $(1, 0), (3, 1)$, the inverse $A^{-1}$ has rows $(1, -1), (-1, 2)$, and $X$ has rows $(-2, -1), (5, 2)$.
- In $S_3$: $f \circ x = g$ has the one solution $f^{-1} \circ g$, and $x \circ f = g$ the one solution $g \circ f^{-1}$; Case 2 of the pair shows these differ.

Nothing about fractions, matrices or maps was used to know that each of these equations has exactly one solution. Lesson 3 records the statement as `grp.foundations.cancellation`.

<!-- unit: kind=false-statement id=grp.foundations.false-every-monoid-is-a-group check=attacked -->
**False: "a set with an associative operation and an identity is a group."** That is, every monoid is a group.

*Why it is tempting.* Two of the three axioms are there, and in the first example anyone meets, the integers under addition, the third comes free.

*Witness.* The integers under multiplication: associative, with identity $1$, and $2$ has no inverse since $2b = 1$ has no integer solution. Another: the non-negative integers under addition, where $1$ has no inverse since $1 + b \ge 1 > 0$ for every $b \ge 0$.

*Where it fails.* Axiom (G3). What survives is [[grp.foundations.units-of-a-monoid]]: the elements that do have inverses form a group. Exercise 8 is a third witness, the subsets of a group under the product of subsets.

<!-- unit: kind=false-statement id=grp.foundations.false-a-finite-set-is-a-group check=attacked,script -->
**False: "every non-empty finite set is a group."**

*Why it is tempting.* [[grp.foundations.transport-of-structure]] shows that every non-empty finite set carries a group structure, and it is easy to shorten that to the statement above.

*Witness.* Take the set with the two elements $0$ and $1$. On its own it is not a group or anything else: a group is a set together with an operation, and no operation has been given. There are $2^4 = 16$ binary operations on a two-element set (a value for each of the $4$ ordered pairs), and exactly $2$ of them make it a group: one with identity $0$ and one with identity $1$. Multiplication of integers, for one, gives a monoid that is not a group, since $0$ has no inverse.

*Where it fails.* It treats a set as if it were a structure. The true statement is the one proved: some operation, and in general many, make the set a group.

<!-- unit: kind=false-statement id=grp.foundations.false-coprime-residues-below-n-for-every-n check=attacked,script -->
**False: "for every $n \ge 1$, the integers $a$ with $1 \le a < n$ and $\gcd(a, n) = 1$ form a group under multiplication mod $n$."**

*Why it is tempting.* It is the usual description of the unit group, with representatives in place of classes, and it is right for every $n \ge 2$ (Exercise 12).

*Witness.* $n = 1$. No integer $a$ satisfies $1 \le a < 1$, so the set is empty, and the empty set is not a group. Yet $\mathbb{Z}/1$ has one class, $[0] = [1]$, which is invertible, so the unit group of $\mathbb{Z}/1$ is the trivial group, of order $1 = \varphi(1)$.

*Where it fails.* The representative of the class $[1]$ in the range $0, \dots, n-1$ is $1$ when $n \ge 2$ but $0$ when $n = 1$, and $0$ is excluded by the condition $1 \le a$. The theorem [[grp.foundations.units-mod-n-form-a-group]] is stated with classes, and counts $\varphi(n)$ over $1 \le a \le n$, so that it holds for every $n \ge 1$.

<!-- unit: kind=false-statement id=grp.foundations.false-units-of-a-structure-without-associativity check=attacked,script -->
**False: "in a set with a binary operation and a two-sided neutral element, the invertible elements form a group."** This is [[grp.foundations.units-of-a-monoid]] with associativity dropped.

*Why it is tempting.* The statement mentions only the neutral element and inverses, and associativity is easy to take for granted.

*Witness.* The set with elements $e, a, b, z$ and the table below (row times column):

| | $e$ | $a$ | $b$ | $z$ |
|---|---|---|---|---|
| $e$ | $e$ | $a$ | $b$ | $z$ |
| $a$ | $a$ | $e$ | $z$ | $z$ |
| $b$ | $b$ | $z$ | $e$ | $z$ |
| $z$ | $z$ | $z$ | $z$ | $z$ |

The row and column of $e$ show that $e$ is a two-sided neutral element. The elements $e$, $a$, $b$ are invertible, each its own inverse. The element $z$ is not, since every product with $z$ is $z$. But $ab = z$, so the invertible elements are not closed under the operation. The operation is not associative: $(aa)b = eb = b$ while $a(ab) = az = z$.

*Where the argument fails.* In the proof of [[grp.foundations.units-of-a-monoid]], under *Products*, the computation $(ab)(b'a') = a(bb')a'$ regroups four factors. Without associativity that step has no warrant, and here it fails: $(ab)(ba) = zz = z$, while $a(bb)a = (ae)a = aa = e$. Here the invertible elements do not even carry the restricted binary operation.

## Exercises

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Which of the following are groups? For each one that is not, name a step of the procedure that fails, with a witness.

(a) The non-negative integers under addition.
(b) The integers under subtraction, $a \ast b = a - b$.
(c) The positive rationals under multiplication.
(d) The even integers under addition.
(e) The odd integers under addition.
(f) The real numbers under $a \ast b = a + b - 1$.
(g) The four complex numbers $1, -1, i, -i$ under multiplication.
(h) The non-zero reals under division, $a \ast b = a / b$.

<details>
<summary>Solution</summary>

**Answer.** (c), (d), (f) and (g) are groups; (a), (b), (e) and (h) are not.

(a) Not a group: step 5 fails. The identity is $0$, and $1 + b = 0$ has no solution with $b \ge 0$.

(b) Not a group: step 3 fails. $(1 - 2) - 3 = -4$ but $1 - (2 - 3) = 2$.

(c) A group. A product of positive rationals is a positive rational; multiplication is associative; $1$ is positive; $1/a$ is a positive rational when $a$ is.

(d) A group. A sum of even integers is even; addition is associative; $0$ is even; $-a$ is even when $a$ is.

(e) Not a group: step 2 fails. $1 + 1 = 2$ is not odd. (Step 4 fails too: the only candidate is $0$, which is not odd.)

(f) A group. The rule gives a real number for every pair. Associativity: $(a \ast b) \ast c = a + b + c - 2 = a \ast (b \ast c)$. Identity $1$: $1 \ast a = 1 + a - 1 = a$, and $a \ast 1 = a$ likewise. Inverse of $a$: $2 - a$, since $a \ast (2 - a) = 1 = (2 - a) \ast a$.

(g) A group. The products of two of the four numbers are again among them, since $i^2 = -1$, $(-i)^2 = -1$, $i(-i) = 1$ and multiplying by $-1$ only changes signs; multiplication of complex numbers is associative; $1$ is in the set; the inverses are $1^{-1} = 1$, $(-1)^{-1} = -1$, $i^{-1} = -i$, $(-i)^{-1} = i$.

(h) Not a group: step 3 fails. $(1/1)/2 = \frac{1}{2}$ but $1/(1/2) = 2$. Step 4 fails as well: $a/1 = a$ for every $a$, so $1$ is neutral on the right, but $1/a \ne a$ when $a = 2$, so $1$ is not neutral on the left, and no other element is neutral on the right.

**Techniques.** None from the registry. Each answer comes from running the five steps of the procedure and stopping at the first that fails.

**Where else.** Case (f) is an operation of the same kind as $a + b - 5$ in Exercise 6(a), and the same kind of check is made at length in [[grp.foundations.eg-circle-operation]]. Case (g) reappears as the cyclic group of order $4$ in [[grp.zoo.cn]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** List the invertible elements of $\mathbb{Z}/12$ under multiplication, write out the multiplication table of the group they form, and give the inverse of each element.

<details>
<summary>Solution</summary>

**Answer.** The invertible classes are $[1], [5], [7], [11]$, each is its own inverse, and the table (writing $a$ for $[a]$) is:

| $\cdot$ | $1$ | $5$ | $7$ | $11$ |
|---|---|---|---|---|
| $1$ | $1$ | $5$ | $7$ | $11$ |
| $5$ | $5$ | $1$ | $11$ | $7$ |
| $7$ | $7$ | $11$ | $1$ | $5$ |
| $11$ | $11$ | $7$ | $5$ | $1$ |

By [[grp.foundations.units-mod-n-form-a-group]], the invertible classes are those $[a]$, $1 \le a \le 12$, with $\gcd(a, 12) = 1$, that is $a$ divisible by neither $2$ nor $3$: $a = 1, 5, 7, 11$. The products: $5 \cdot 5 = 25 = 2 \cdot 12 + 1$, $7 \cdot 7 = 49 = 4 \cdot 12 + 1$, $11 \cdot 11 = 121 = 10 \cdot 12 + 1$, so each square is $[1]$ and each element is its own inverse; $5 \cdot 7 = 35 = 2 \cdot 12 + 11$, $5 \cdot 11 = 55 = 4 \cdot 12 + 7$, $7 \cdot 11 = 77 = 6 \cdot 12 + 5$. The table is symmetric because multiplication of classes is commutative.

This group has four elements, as $\mathbb{Z}/4$ under addition does, but the tables differ in a way no renaming can remove: here every element combined with itself gives the identity, while in $\mathbb{Z}/4$ the element $[1]$ gives $[1] + [1] = [2] \ne [0]$.

**Techniques.** None from the registry. The theorem on units mod $n$ gives the set, and the table is computed by division with remainder.

**Where else.** A group of order $4$ in which every element is its own inverse is the Klein four-group [[grp.zoo.v4]]; the same table appears in Exercise 16 and in [[grp.foundations.eg-symmetric-difference]] for a set with two elements. Which unit groups mod $n$ are cyclic is settled in [[grp.zoo.units-mod-n]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.03 form=true-false marking=rule level=1 check=attacked -->
**Exercise 3.** For a non-empty set $S$ and an element $u$ of $S$, define $a \ast b = u$ for all $a, b \in S$. True or false: for every non-empty set $S$ and every $u \in S$, $(S, \ast)$ is a group.

<details>
<summary>Solution</summary>

**Answer.** False. A witness is any set with two elements, whichever $u$ is chosen. More precisely, $(S, \ast)$ is a group exactly when $S$ has one element.

*Associativity holds always.* For all $a, b, c$, both $(a \ast b) \ast c$ and $a \ast (b \ast c)$ equal $u$, because every product equals $u$. The operation is commutative for the same reason.

*An identity exists only when $S$ has one element.* Suppose $\varepsilon$ is an identity. Then for every $a \in S$, $a = \varepsilon \ast a = u$. So every element equals $u$, and $S$ has the single element $u$.

*With one element it is a group.* If $S$ has the single element $u$, the operation $u \ast u = u$ is the only operation on $S$, and it makes $S$ the trivial group ([[grp.foundations.eg-trivial-group]]).

So when $S$ has at least two elements, $\ast$ is an associative, commutative operation on $S$ with no identity: $(S, \ast)$ is a semigroup (a set with an associative operation) that is not a monoid.

**Techniques.** None from the registry. The solution tests axiom (G2) directly and finds that it forces the set to have one element.

**Where else.** The edge case of one element recurs in [[grp.foundations.false-coprime-residues-below-n-for-every-n]] and in Exercise 8(b). An operation with an element that absorbs everything appears again in [[grp.foundations.false-units-of-a-structure-without-associativity]] and in Exercise 14.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.04 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 4.** True or false? Give a proof or a witness for each.

(a) A non-empty finite set with an associative binary operation is a group.
(b) Every non-empty finite set can be given a binary operation that makes it a group.
(c) If $X$ is a non-empty finite set and $x_0 \in X$, there is a group operation on $X$ whose identity is $x_0$.
(d) Every non-empty finite set can be given a group operation that is not abelian.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True. (d) False.

(a) The set with elements $0$ and $1$ under multiplication of integers: the operation is associative, with identity $1$, and $0$ has no inverse because $0 \cdot b = 0 \ne 1$.

(b) Let $X$ have $n \ge 1$ elements. The residues $\mathbb{Z}/n$ form a group under addition ([[grp.foundations.eg-residues-under-addition]]). Choose any bijection $f : \mathbb{Z}/n \to X$ and define $x \ast y = f\big(f^{-1}(x) + f^{-1}(y)\big)$. By [[grp.foundations.transport-of-structure]], $(X, \ast)$ is a group.

(c) As in (b), choosing $f$ with $f([0]) = x_0$: list $X$ as $x_0, x_1, \dots, x_{n-1}$ and send $[i] \mapsto x_i$. The transported identity is $f([0]) = x_0$.

(d) A set with one element carries only the trivial group, which is abelian. A set with two elements $e, a$, made into a group with identity $e$, has $ea = a = ae$, so its two elements commute, and each element commutes with itself; so every group with two elements is abelian. (The smallest non-abelian group has six elements, as later lessons show; $S_3$ is one.)

**Techniques.** [[tech.transport-structure-along-an-isomorphism]] in (b) and (c).

**Where else.** The same construction is Exercise 6 for infinite sets; counting all the group operations on a small set is Exercise 16. That every group of order at most $5$ is abelian is part of [[grp.classification.order-up-to-7]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.05 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 5.** Supply the missing step in this proof.

> *Claim.* If the class $[a]$ is invertible in $\mathbb{Z}/n$ under multiplication, then $\gcd(a, n) = 1$.
>
> *Proof.* Suppose $[a][b] = [1]$. Then $[ab] = [1]$, so $n$ divides $ab - 1$; write $ab - 1 = qn$ with $q$ an integer. $\underline{\qquad\qquad}$ So the only positive common divisor of $a$ and $n$ is $1$, that is, $\gcd(a, n) = 1$.

<details>
<summary>Solution</summary>

**Answer.** Let $d$ be a positive common divisor of $a$ and $n$. Then $d$ divides $ab$ and $qn$, so it divides their difference $ab - qn$, which is $1$; hence $d = 1$.

The step turns the equation $ab - qn = 1$ into a statement about divisors: any number dividing both $a$ and $n$ divides every combination $ab - qn$ of them with integer coefficients, and the combination at hand is $1$.

**Techniques.** None from the registry. The step is an argument from divisibility: a common divisor divides every integer combination.

**Where else.** It is the second half of [[grp.foundations.units-mod-n-form-a-group.proof-bezout]]. The converse of the same observation, that $\gcd(a, n)$ is itself such a combination, is Bézout's identity, used in the first half; the same pair of facts gives the orders of elements of cyclic groups in [[grp.foundations.order-of-power]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.06 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 6.** Give each of the following by an explicit formula, and verify that it is what is asked for.

(a) A group operation on the integers whose identity is $5$.
(b) A group operation on the non-negative integers $0, 1, 2, \dots$.
(c) A group operation on the open interval $(0, 1)$ whose identity is $\frac{1}{2}$.

<details>
<summary>Solution</summary>

In each part a bijection $f$ from a known group onto the set is chosen, and the operation is $x \ast y = f\big(f^{-1}(x) f^{-1}(y)\big)$, written in the known group's notation. By [[grp.foundations.transport-of-structure]] this is a group operation with identity $f(e)$.

(a) Take $f : \mathbb{Z} \to \mathbb{Z}$, $f(t) = t + 5$, a bijection with inverse $x \mapsto x - 5$, and carry addition across:

$$a \ast b = f\big((a - 5) + (b - 5)\big) = a + b - 5 .$$

The identity is $f(0) = 5$: $5 \ast b = b$. The inverse of $a$ is $f(-(a - 5)) = 10 - a$: $a \ast (10 - a) = 5$. Associativity, checked directly: both bracketings of $a \ast b \ast c$ give $a + b + c - 10$.

(b) Take $h : \mathbb{Z} \to \lbrace 0, 1, 2, \dots \rbrace$ with $h(k) = 2k$ for $k \ge 0$ and $h(k) = -2k - 1$ for $k < 0$. It sends $0, 1, 2, \dots$ to the even numbers $0, 2, 4, \dots$ and $-1, -2, -3, \dots$ to the odd numbers $1, 3, 5, \dots$, so it is a bijection, with inverse $h^{-1}(m) = m/2$ for $m$ even and $h^{-1}(m) = -(m+1)/2$ for $m$ odd. Carry addition across:

$$m \ast m' = h\big(h^{-1}(m) + h^{-1}(m')\big) .$$

The identity is $h(0) = 0$. For instance $1 = h(-1)$ and $2 = h(1)$, so $1 \ast 2 = h(0) = 0$: the inverse of $1$ is $2$. And $3 \ast 3 = h(-2 + (-2)) = h(-4) = 7$. No formula without cases is needed; the rule above is explicit.

(c) Take $F : (0, \infty) \to (0, 1)$, $F(t) = t/(1 + t)$, from the positive reals under multiplication. It is a bijection, with inverse $x \mapsto x/(1 - x)$: for $0 < x < 1$, $t = x/(1-x)$ is positive and $F(t) = x$, and $F(t)$ lies in $(0, 1)$ for every $t > 0$. Carry multiplication across:

$$x \ast y = F\!\left(\frac{x}{1 - x} \cdot \frac{y}{1 - y}\right) = \frac{xy}{(1 - x)(1 - y) + xy} = \frac{xy}{1 - x - y + 2xy} .$$

The denominator $(1-x)(1-y) + xy$ is positive on $(0,1)$, as both terms are. The identity is $F(1) = \frac{1}{2}$, and indeed $\frac{1}{2} \ast y = \frac{y/2}{1/2} = y$. The inverse of $x$ is $F\big((1-x)/x\big) = 1 - x$, and one checks $x \ast (1 - x) = \frac{x(1-x)}{2x(1-x)} = \frac{1}{2}$.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]].

**Where else.** The same move is made in [[grp.foundations.eg-circle-operation]], Exercise 13 and Exercise 14. Part (b) shows that the shape of the formula does not matter, only the bijection; the bijection used there between the integers and the natural numbers is the one behind every enumeration of $\mathbb{Z}$.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** A group has four elements $e, a, b, c$, its identity is $e$, and $aa = b$. Find its whole multiplication table. Then show that the table you found is the table of a group.

<details>
<summary>Solution</summary>

**Answer.** Writing each entry as row times column:

| | $e$ | $a$ | $b$ | $c$ |
|---|---|---|---|---|
| $e$ | $e$ | $a$ | $b$ | $c$ |
| $a$ | $a$ | $b$ | $c$ | $e$ |
| $b$ | $b$ | $c$ | $e$ | $a$ |
| $c$ | $c$ | $e$ | $a$ | $b$ |

*No element appears twice in a row or in a column.* In any group, if $xy = xz$ then multiplying on the left by $x^{-1}$ and regrouping gives $y = z$; so the entries of the row of $x$ are all different. Likewise $yx = zx$ gives $y = z$, so the entries of a column are all different. (Lesson 3 states this as `grp.foundations.cancellation` and `grp.foundations.cayley-table`.) With four entries and four elements, each row and each column lists every element exactly once.

*Filling in.* The row and the column of $e$ are given by (G2).

- Row $a$ has $a$ and $b$ (from $ae = a$ and $aa = b$), so $ab$ and $ac$ are $e$ and $c$ in some order. Column $c$ already has $c$ (from $ec = c$), so $ac \ne c$; hence $ac = e$ and $ab = c$.
- Column $c$ now has $c$ and $e$, so $bc$ and $cc$ are $a$ and $b$ in some order. Row $b$ has $b$ (from $be = b$), so $bc \ne b$; hence $bc = a$ and $cc = b$.
- Row $b$ now has $b$ and $a$, so $ba$ and $bb$ are $e$ and $c$. Column $b$ has $b$ and $c$ (from $eb$ and $ab$), so $bb \ne c$; hence $bb = e$ and $ba = c$.
- Row $c$ has $c$ and $b$ (from $ce$ and $cc$), so $ca$ and $cb$ are $e$ and $a$. Column $a$ has $a$, $b$, $c$ (from $ea$, $aa$, $ba$), so $ca = e$ and $cb = a$.

Every entry was forced, so no other table is possible.

*It is a group table.* Let $R$ be the matrix of the quarter turn of the plane, with rows $(0, -1)$ and $(1, 0)$. Its powers $I, R, R^2, R^3$ are four different matrices, $R^4 = I$, and $R^i R^j = R^{i+j}$ with the exponent read mod $4$. These four matrices form a group under matrix multiplication: the set is closed under products, matrix multiplication is associative, $I$ is in it, and $R^i R^{4-i} = I = R^{4-i} R^i$. Send $e, a, b, c$ to $I, R, R^2, R^3$. Then $aa = b$ goes to $R \cdot R = R^2$, and checking the other entries in the same way, every entry of the table above goes to the corresponding product of matrices; for instance $bc = a$ goes to $R^2 R^3 = R^5 = R$. So the table's operation is the one carried across from this group of matrices by the renaming, and it is a group by [[grp.foundations.transport-of-structure]] (statement 4). The same renaming with $e, a, b, c \mapsto [0], [1], [2], [3]$ matches the table with the addition table of $\mathbb{Z}/4$ in [[grp.foundations.eg-residues-under-addition]].

**Techniques.** [[tech.realise-inside-a-concrete-group]]: associativity, the hardest axiom to check from a table, is borrowed from matrix multiplication.

**Where else.** Checking a table for associativity by finding permutations or matrices with the same table is how [[grp.zoo.dn]] and [[grp.zoo.q8]] are shown to be groups, and every finite group has such a model by [[grp.permutations.cayley]]. A table in which every row and column is a permutation can still fail to be associative: `grp.foundations.false-latin-square-is-a-group-table` in lesson 3.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.08 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 8.** For a group $G$ and subsets $A, B \subseteq G$ write $AB = \lbrace ab : a \in A,\ b \in B \rbrace$. With this product, the set $\mathcal{P}(G)$ of all subsets of $G$ is a monoid whose neutral element is the one-element set $\lbrace e \rbrace$ (`grp.foundations.eg-subsets-of-a-monoid`).

(a) True or false: for some group $G$, $\mathcal{P}(G)$ is a group under this product.
(b) True or false: for every group $G$, the non-empty subsets of $G$ form a group under this product.
(c) For a group $G$, find the invertible elements of the monoid $\mathcal{P}(G)$.

<details>
<summary>Solution</summary>

**Answer.** (a) False, for every group $G$. (b) False: a group of order $2$ is a witness; the non-empty subsets of $G$ form a group only when $G$ is trivial. (c) The one-element subsets $\lbrace g \rbrace$, $g \in G$.

(a) The empty set has no inverse: $\varnothing B = \varnothing$ for every $B$, since there is no product $ab$ with $a \in \varnothing$, and $\varnothing \ne \lbrace e \rbrace$. A monoid has only one neutral element, so any inverse would have to be taken with respect to $\lbrace e \rbrace$.

(b) The non-empty subsets are closed under the product, and $\lbrace e \rbrace$ is among them. If $G$ has a second element, look at $G$ itself as a subset. For any non-empty $B$, pick $b \in B$; every $g \in G$ equals $(gb^{-1})b \in GB$, so $GB = G$. Since $G \ne \lbrace e \rbrace$, no $B$ is an inverse of $G$. If $G$ is trivial, its only non-empty subset is $\lbrace e \rbrace$, and the non-empty subsets form the trivial group. So the smallest witness is a group of order $2$.

(c) Each $\lbrace g \rbrace$ is invertible, with inverse $\lbrace g^{-1} \rbrace$, since $\lbrace g \rbrace \lbrace g^{-1} \rbrace = \lbrace e \rbrace = \lbrace g^{-1} \rbrace \lbrace g \rbrace$. Conversely, suppose $AB = \lbrace e \rbrace = BA$. Neither $A$ nor $B$ is empty, by (a). Fix $b \in B$. For $a, a' \in A$, both $ab$ and $a'b$ lie in $AB$, so $ab = e = a'b$, and multiplying on the right by $b^{-1}$ gives $a = a'$. So $A$ has one element. By [[grp.foundations.units-of-a-monoid]] these singletons form a group, and $\lbrace g \rbrace \lbrace h \rbrace = \lbrace gh \rbrace$, so it is a copy of $G$ inside $\mathcal{P}(G)$.

**Techniques.** None from the registry. Parts (a) and (b) each exhibit an element with no inverse; part (c) cancels in $G$.

**Where else.** Products of subsets return with cosets, $gH = \lbrace g \rbrace H$, in [[grp.cosets.coset]], and products of two subgroups in [[grp.cosets.product-formula]]. The theorem on units is applied in the same way in [[grp.foundations.eg-bijections-of-a-set]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** The following proof has exactly one wrong step. Find it, and show that the claim is false.

> *Claim.* For every $n \ge 2$ the non-zero classes $[1], [2], \dots, [n-1]$ of $\mathbb{Z}/n$ form a group under multiplication.
>
> (1) Multiplication of classes is associative and commutative, and $[1]$ is neutral for it, because these laws hold in the integers and pass to classes.
> (2) The class $[1]$ is non-zero, since $n \ge 2$.
> (3) If $[a]$ and $[b]$ are non-zero then so is $[a][b]$: if $n$ divided $ab$, it would divide $a$ or $b$.
> (4) So multiplication is a binary operation on the set $N$ of non-zero classes, and by (1) and (2) it is associative with neutral element $[1] \in N$.
> (5) Fix $[a] \in N$. The map $N \to N$, $[x] \mapsto [a][x]$, is defined by (3). It is injective: if $[ax] = [ay]$ then $[a][x - y] = [0]$, and since $[a] \ne [0]$, step (3) gives $[x - y] = [0]$, that is $[x] = [y]$.
> (6) An injective map from the finite set $N$ to itself is onto, so $[a][x] = [1]$ for some $[x] \in N$, and $[x][a] = [1]$ by commutativity.
> (7) So every element of $N$ has an inverse in $N$, and $N$ is a group.

<details>
<summary>Solution</summary>

**Answer.** Step (3) is wrong. The claim is false for $n = 4$: $[2][2] = [4] = [0]$, so multiplication is not even a binary operation on the non-zero classes.

Step (3) uses "if $n$ divides $ab$ then $n$ divides $a$ or $b$", which holds when $n$ is prime and fails for every composite $n = rs$ with $1 < r, s < n$: $n$ divides $rs$ and divides neither factor. Step (5) uses step (3), in the form "a non-zero class times a non-zero class is non-zero", but makes no new error. The other steps are correct. So when $n$ is prime the proof is a correct proof that the non-zero residues mod a prime form a group, which agrees with [[grp.foundations.units-mod-n-form-a-group]], since then every $a$ with $1 \le a \le n - 1$ is coprime to $n$.

**Techniques.** [[tech.look-at-the-smallest-case]]: the first $n$ to try after the primes $2$ and $3$ is $4$, and it breaks step (3).

**Where else.** Step (6) is the move of [[grp.foundations.units-mod-n-form-a-group.proof-injective-multiplication]]. The group of non-zero residues mod a prime is shown to be cyclic in lesson 11 (`grp.foundations.units-mod-p-cyclic`), as a case of [[grp.foundations.cyclic-by-counting]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.10 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 10.** Let $G$ be a group, $X$ a set, $f : G \to X$ a bijection, and $x \ast y = f\big(f^{-1}(x)\, f^{-1}(y)\big)$. The lines below, in the right order, prove that $\ast$ is associative. Two lines do not belong. Give the order and name the two lines.

- **A.** The two elements $(ab)c$ and $a(bc)$ of $G$ found in the last two lines are equal, because $G$ is associative.
- **B.** Let $x, y, z \in X$, and put $a = f^{-1}(x)$, $b = f^{-1}(y)$, $c = f^{-1}(z)$.
- **C.** By the definition of $\ast$, $x \ast y = f(ab)$, so $f^{-1}(x \ast y) = ab$.
- **D.** Using the line before, $(x \ast y) \ast z = f\big(f^{-1}(x \ast y)\, c\big) = f\big((ab)c\big)$.
- **E.** In the same way as in the two lines before, $f^{-1}(y \ast z) = bc$ and $x \ast (y \ast z) = f\big(a(bc)\big)$.
- **F.** Applying $f$ to the equation $(ab)c = a(bc)$ gives $(x \ast y) \ast z = x \ast (y \ast z)$.
- **G.** Since $\ast$ is commutative, $(x \ast y) \ast z = z \ast (x \ast y)$.
- **H.** Since $X$ is finite, it is enough to check the law on triples of distinct elements.

<details>
<summary>Solution</summary>

**Answer.** B, C, D, E, A, F. Lines G and H do not belong.

B introduces $x, y, z$ and $a, b, c$, which every other line uses. C computes $f^{-1}(x \ast y)$, which D uses ("the line before"). E repeats the computation of C and D for the other bracketing ("in the same way as in the two lines before"), so it follows them. A compares the elements produced by D and E, and F applies $f$ to A's equation, using D and E to name the two sides.

Line G assumes that $\ast$ is commutative, which holds only if $G$ is abelian, and is not needed. Line H assumes that $X$ is finite, which is not given; and the reduction it states is false in general, since associativity must also hold on triples with repeated elements.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]].

**Where else.** This is the associativity step of [[grp.foundations.transport-of-structure.proof-pull-each-axiom-back]]. The same chain carries every law written as an equation across a bijection, which is why isomorphic groups share every property defined from the operation alone; see [[grp.homs.homomorphism]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.11 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 11.** Find the order of the group $(\mathbb{Z}/2250)^\times$.

<details>
<summary>Solution</summary>

**Answer.** $600$.

By [[grp.foundations.units-mod-n-form-a-group]] the order is the number of integers $a$ with $1 \le a \le 2250$ and $\gcd(a, 2250) = 1$. Since $2250 = 2 \cdot 3^2 \cdot 5^3$, the integer $a$ is coprime to $2250$ exactly when none of the primes $2, 3, 5$ divides it. For each divisor $d$ of $2250$, exactly $2250/d$ of the numbers $1, \dots, 2250$ are multiples of $d$. A number is divisible by two or three of the primes exactly when it is divisible by their product. Count the numbers divisible by at least one of $2, 3, 5$ by inclusion and exclusion:

$$\begin{aligned}
&\phantom{-}\ (1125 + 750 + 450) && \text{multiples of } 2, 3, 5 \\
&- (375 + 225 + 150) && \text{multiples of } 6, 10, 15 \\
&+ 75 && \text{multiples of } 30 \\
&= 2325 - 750 + 75 = 1650 .
\end{aligned}$$

So $2250 - 1650 = 600$ numbers are coprime to $2250$.

The same count can be written as a product: $2250 \cdot \left(1 - \frac{1}{2}\right)\left(1 - \frac{1}{3}\right)\left(1 - \frac{1}{5}\right) = 2250 \cdot \frac{1}{2} \cdot \frac{2}{3} \cdot \frac{4}{5} = 600$; expanding the product gives exactly the terms of the inclusion and exclusion. Lesson 11 proves the general formula (`grp.foundations.totient-formula`), and with it $\varphi(2) \varphi(9) \varphi(125) = 1 \cdot 6 \cdot 100 = 600$.

**Techniques.** None from the registry. The count is an inclusion and exclusion over the three primes dividing $2250$.

**Where else.** The identity $\sum_{d \mid n} \varphi(d) = n$ is [[grp.foundations.totient-sum]]; the structure of these unit groups is in [[grp.zoo.units-mod-n]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $n \ge 2$, and let $U$ be the set of integers $a$ with $1 \le a \le n - 1$ and $\gcd(a, n) = 1$. For $a, b \in U$ let $a \odot b$ be the remainder of $ab$ on division by $n$. Prove that $(U, \odot)$ is an abelian group of order $\varphi(n)$, and point to the places where the proof uses $n \ge 2$.

<details>
<summary>Solution</summary>

*$\odot$ is a binary operation on $U$.* Let $a, b \in U$ and let $r$ be the remainder of $ab$ on division by $n$, so $0 \le r \le n - 1$ and $n$ divides $ab - r$. A common divisor of $r$ and $n$ divides $ab = r + (ab - r)$, and a common divisor of $ab$ and $n$ divides $r$ in the same way, so $\gcd(r, n) = \gcd(ab, n)$. And $\gcd(ab, n) = 1$: a prime dividing $ab$ and $n$ would divide $a$ or $b$, and so would be a common factor of $n$ with $a$ or with $b$. So $\gcd(r, n) = 1$. Moreover $r \ne 0$, because $\gcd(0, n) = n$, and $n \ne 1$ since $n \ge 2$. So $a \odot b = r$ lies in $U$.

Let $\rho : U \to (\mathbb{Z}/n)^\times$ send $a$ to its class $[a]$. It does land in $(\mathbb{Z}/n)^\times$, because $\gcd(a, n) = 1$ makes $[a]$ invertible by [[grp.foundations.units-mod-n-form-a-group]].

*$\rho$ is injective.* Two different integers in the range $1, \dots, n - 1$ differ by less than $n$, so $n$ does not divide their difference and their classes differ.

*$\rho$ is surjective.* Let $[c]$ be an invertible class, and let $r$ be the remainder of $c$ on division by $n$, so $0 \le r \le n - 1$ and $[r] = [c]$. Then $\gcd(c, n) = 1$ by statement 1 of [[grp.foundations.units-mod-n-form-a-group]], and $\gcd(r, n) = \gcd(c, n)$ because $r$ and $c$ differ by a multiple of $n$, as in the closure step. Moreover $r \ne 0$, because $\gcd(0, n) = n$, and $n \ne 1$ since $n \ge 2$. So $r \in U$ and $\rho(r) = [c]$.

*$\rho$ turns $\odot$ into multiplication of classes.* Now that $a \odot b$ is known to lie in $U$, $\rho(a \odot b)$ is defined, and since the remainder of $ab$ lies in the class of $ab$, $\rho(a \odot b) = [ab] = [a][b] = \rho(a)\rho(b)$.

Now apply [[grp.foundations.transport-of-structure]] to the bijection $f = \rho^{-1} : (\mathbb{Z}/n)^\times \to U$. For classes $[a], [b]$ with $a, b \in U$, $f([a][b]) = f(\rho(a \odot b)) = a \odot b = f([a]) \odot f([b])$. By statement 4 of the theorem, $\odot$ is the operation carried across from $(\mathbb{Z}/n)^\times$, so $(U, \odot)$ is a group, abelian because $(\mathbb{Z}/n)^\times$ is, of order $|U| = |(\mathbb{Z}/n)^\times| = \varphi(n)$. Its identity is $f([1]) = 1$, since $1 \in U$. $\blacksquare$

*Where $n \ge 2$ was used.* Three times, and each time in the same form, that $0$ is not coprime to $n$, or equivalently that $1$ lies in the range $1, \dots, n - 1$: in the closure step, to see that the remainder of $ab$ is not $0$; in surjectivity, to see that the remainder of $c$ is not $0$; and in naming the identity, which is $1$ because $1 \in U$. Only the use in surjectivity is essential. For $n = 1$ the set $U$ is empty, so closure holds with nothing to check, and $1 \notin U$ is a consequence of that emptiness; what fails is surjectivity, that is, the non-emptiness of $U$.

*Without $n \ge 2$.* For $n = 1$ the class $[1] = [0]$ is invertible, but its representative in the range $0, \dots, n - 1$ is $0$, which the definition of $U$ excludes. So surjectivity fails, $U$ is empty, and the statement is false: [[grp.foundations.false-coprime-residues-below-n-for-every-n]].

**Techniques.** [[tech.transport-structure-along-an-isomorphism]] to get the axioms from the classes; [[tech.drop-a-hypothesis]] for the last paragraph.

**Where else.** Replacing classes by chosen representatives and carrying the operation across is also how the residues $0, \dots, n-1$ with addition mod $n$ are made into a group that is not a subgroup of $\mathbb{Z}$, in lesson 5 (`grp.foundations.eg-residues-are-not-a-subgroup-of-z`). The same choice of representatives defines the quotient group [[grp.cosets.quotient-group]] in coordinates.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.13 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 13.** Prove that the open interval $(-1, 1)$ is an abelian group under

$$x \ast y = \frac{x + y}{1 + xy} ,$$

and find its identity and the inverse of each element.

<details>
<summary>Solution</summary>

*The operation is defined and stays in the interval.* For $x, y \in (-1, 1)$ we have $|xy| < 1$, so $1 + xy > 0$ and the quotient is defined. Moreover

$$1 - x \ast y = \frac{(1 - x)(1 - y)}{1 + xy} > 0, \qquad 1 + x \ast y = \frac{(1 + x)(1 + y)}{1 + xy} > 0 ,$$

since every factor on the right is positive; expanding the numerators checks the two identities. So $-1 < x \ast y < 1$.

*A bijection to the positive reals.* Let $g : (-1, 1) \to (0, \infty)$, $g(x) = \frac{1 + x}{1 - x}$; it takes positive values because $1 + x$ and $1 - x$ are positive. Its inverse is $t \mapsto \frac{t - 1}{t + 1}$, which sends $(0, \infty)$ into $(-1, 1)$ because $|t - 1| < t + 1$ for $t > 0$. The two maps undo each other: $g\big(\frac{t - 1}{t + 1}\big) = \frac{2t/(t+1)}{2/(t+1)} = t$ and $\frac{g(x) - 1}{g(x) + 1} = \frac{2x}{2} = x$. Dividing the two identities above,

$$g(x \ast y) = \frac{1 + x \ast y}{1 - x \ast y} = \frac{(1 + x)(1 + y)}{(1 - x)(1 - y)} = g(x)\, g(y) .$$

*Conclusion.* Put $f = g^{-1} : (0, \infty) \to (-1, 1)$, a bijection from the positive reals, which are a group under multiplication ([[grp.foundations.eg-number-systems]]). For positive $s, t$, applying $f$ to $g(f(s) \ast f(t)) = g(f(s))\, g(f(t)) = st$ gives $f(s) \ast f(t) = f(st)$. By statement 4 of [[grp.foundations.transport-of-structure]], $\ast$ is the operation carried across from multiplication, so $((-1, 1), \ast)$ is a group, abelian because multiplication of reals is commutative. Its identity is $f(1) = 0$, and the inverse of $x$ is $f\big(1/g(x)\big) = f\big(\frac{1 - x}{1 + x}\big) = -x$. Directly: $0 \ast x = x$ and $x \ast (-x) = 0$. $\blacksquare$

A direct check of associativity is possible too: both $(x \ast y) \ast z$ and $x \ast (y \ast z)$ simplify to $\frac{x + y + z + xyz}{1 + xy + yz + zx}$. The transport shows why it had to work.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]].

**Where else.** The same move is [[grp.foundations.eg-circle-operation]], Exercise 6(c) and Exercise 14. This operation is the addition of velocities, in units of the speed of light, in special relativity; with $x = \tanh u$ it becomes the addition formula for $\tanh$, another bijection to a known group, the reals under addition.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.14 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 14.** Fix a real number $c$ and define $x \ast y = x + y + cxy$ on the real numbers.

(a) Show that $\ast$ is associative and commutative and has a neutral element. For which $c$ is $(\mathbb{R}, \ast)$ a group?
(b) For the other values of $c$, find all $x$ that have an inverse, and describe the group they form.
(c) Is the group of (b) a group met earlier in this lesson, in disguise?
(d) Let $c \ne 0$. Which subsets of $\mathbb{R}$ containing $0$ are groups under $\ast$ with identity $0$? Find at least two besides the one in (b).

<details>
<summary>Solution</summary>

(a) The formula is symmetric in $x$ and $y$, so $\ast$ is commutative. Expanding, $(x \ast y) \ast z = x + y + z + c(xy + xz + yz) + c^2 xyz$, which is unchanged by any rearrangement of $x, y, z$; by commutativity $x \ast (y \ast z) = (y \ast z) \ast x$, and the same expansion gives the same expression. So $\ast$ is associative. The element $0$ is neutral: $0 \ast x = x = x \ast 0$. So $(\mathbb{R}, \ast)$ is a commutative monoid.

For $c = 0$ it is the reals under addition, a group. For $c \ne 0$ it is not a group: put $z = -1/c$; then $z \ast y = -\frac{1}{c} + y - y = z$ for every $y$, so $z \ast y$ is never $0$, and $z$ has no inverse. (The neutral element of a monoid is unique, so an inverse would have to be taken with respect to $0$.) So $(\mathbb{R}, \ast)$ is a group exactly when $c = 0$.

(b) Let $c \ne 0$. Solving $x \ast y = 0$ gives $y(1 + cx) = -x$. If $x \ne -1/c$ this has the solution $y = -x/(1 + cx)$, which is an inverse on both sides by commutativity; if $x = -1/c$ it has none, as in (a). So the invertible elements are all reals other than $-1/c$, and by [[grp.foundations.units-of-a-monoid]] they form an abelian group under $\ast$.

(c) Yes: it is the non-zero reals under multiplication, with the elements renamed. Let $c \ne 0$ and $f : \mathbb{R}^\times \to \mathbb{R} \setminus \lbrace -1/c \rbrace$, $f(t) = (t - 1)/c$. It is a bijection, with inverse $x \mapsto 1 + cx$, which is non-zero exactly when $x \ne -1/c$. And

$$f(s) \ast f(t) = \frac{(s - 1) + (t - 1)}{c} + c \cdot \frac{(s-1)(t-1)}{c^2} = \frac{(s - 1) + (t - 1) + (s - 1)(t - 1)}{c} = \frac{st - 1}{c} = f(st) .$$

So the group of (b) is the non-zero reals under multiplication carried across $f$ ([[grp.foundations.transport-of-structure]], statement 4). For $c = 1$ this is [[grp.foundations.eg-circle-operation]]. In words: for $c \ne 0$, the substitution $t = 1 + cx$ turns $\ast$ into multiplication.

(d) Let $c \ne 0$. Any subset $H$ that is a group under $\ast$ with identity $0$ lies inside the units of the monoid (each of its elements has an inverse with respect to $0$), so inside $\mathbb{R} \setminus \lbrace -1/c \rbrace$, the codomain of $f$. Through $f$, subsets of the non-zero reals that are groups under multiplication with identity $1$ give subsets that are groups under $\ast$ with identity $f(1) = 0$: if $K \subseteq \mathbb{R}^\times$ is such a group, then $f$ restricted to $K$ is a bijection onto $f(K)$, and by (c) the operation it carries across is $\ast$ restricted to $f(K)$, so [[grp.foundations.transport-of-structure]] applies. Conversely, if $H$ is such a group under $\ast$, then $f^{-1}$ restricted to $H$ is a bijection onto $K = f^{-1}(H)$, and the operation it carries across from $(H, \ast)$ is $(s, t) \mapsto f^{-1}(f(s) \ast f(t)) = f^{-1}(f(st)) = st$, ordinary multiplication; so $K$ is a group under multiplication, with identity $f^{-1}(0) = 1$, and $H = f(K)$. So the subsets asked for are exactly the images under $f$ of the subsets of $\mathbb{R}^\times$ that are groups under multiplication with identity $1$. Two examples: the image of the positive reals, $f((0, \infty)) = \lbrace x : 1 + cx > 0 \rbrace$; and the image of the set with elements $1$ and $-1$, which is the set with elements $0$ and $-2/c$, where indeed $(-2/c) \ast (-2/c) = -4/c + 4/c = 0$. A third: the image of the non-zero rationals, the set of rationals other than $-1/c$ when $c$ is rational.

For $c = 0$, where the question is not asked, $\ast$ is addition and $(\mathbb{R}, \ast)$ is itself the group; the subsets containing $0$ that are groups under addition with identity $0$ include $\lbrace 0 \rbrace$, the integers and the rationals.

*What else a reader might find.* The set with the single element $-1/c$ is also a group under $\ast$, a trivial one, with identity $-1/c$ rather than $0$: an absorbing element is neutral for itself. Every operation on $\mathbb{R}$ of the form $x \ast y = \alpha + \beta(x + y) + \gamma xy$ that is associative and has a neutral element comes from addition or multiplication by an affine change of variable. The operation is associative exactly when $\alpha\gamma = \beta^2 - \beta$. If $\gamma \ne 0$, the substitution $t = \gamma x + \beta$ then turns it into multiplication, which has the neutral element $1$. If $\gamma = 0$, associativity forces $\beta = 0$ or $\beta = 1$. For $\beta = 1$ the operation is $x + y + \alpha$, addition carried across $x \mapsto x - \alpha$, with neutral element $-\alpha$. For $\beta = 0$ it is the constant operation $\alpha$ of Exercise 3, which is associative but has no neutral element, since $\mathbb{R}$ has more than one element; so it is not among the operations described.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]] in (c) and (d).

**Where else.** The same substitution solves [[grp.foundations.eg-circle-operation]] and Exercise 13. Subsets that are groups under the restricted operation with the same identity are the subgroups of [[grp.foundations.subgroup]], and transport carries subgroups to subgroups. A group with a different identity inside a monoid is the theme of Exercise 15.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.15 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 15.** Some subsets of $\mathbb{Z}/n$ are groups under multiplication of classes even though they do not contain $[1]$. (Write $a$ for $[a]$.)

(a) Show that the set with elements $2, 4, 6, 8$ of $\mathbb{Z}/10$ is a group under multiplication, and find its identity.
(b) For $n = 10$, find every element $e$ with $e^2 = e$. For each, find the largest subset of $\mathbb{Z}/10$ that is a group under multiplication with identity $e$.
(c) Formulate a description for general $n$ and prove it.

<details>
<summary>Solution</summary>

(a) The products of two of $2, 4, 6, 8$ mod $10$ are even and not multiples of $5$ (a product of two numbers not divisible by the prime $5$ is not divisible by $5$), so they lie in the set. Multiplication of classes is associative. The element $6$ is neutral: $6 \cdot 2 = 12 \equiv 2$, $6 \cdot 4 = 24 \equiv 4$, $6 \cdot 6 = 36 \equiv 6$, $6 \cdot 8 = 48 \equiv 8$. Inverses: $2 \cdot 8 = 16 \equiv 6$ and $4 \cdot 4 = 16 \equiv 6$, so $2$ and $8$ are inverse to each other, $4$ is its own inverse, and so is $6$. So it is a group with identity $6$. Reducing mod $5$ sends $2, 4, 6, 8$ to $2, 4, 1, 3$ and turns this table into that of $(\mathbb{Z}/5)^\times$.

(b) *Necessary condition.* The identity $e$ of any group satisfies $ee = e$. Mod $10$: $0^2 = 0$, $1^2 = 1$, $5^2 = 25 \equiv 5$, $6^2 = 36 \equiv 6$, and no other class squares to itself (a check of the remaining six). The largest groups are:

| $e$ | largest group with identity $e$ | order |
|---|---|---|
| $0$ | the set with element $0$ | $1$ |
| $1$ | $1, 3, 7, 9$ | $4$ |
| $5$ | the set with element $5$ | $1$ |
| $6$ | $2, 4, 6, 8$ | $4$ |

That these are groups is shown in general in (c), as is the fact that every group with identity $e$ lies in the one listed.

(c) *Conjecture.* Let $e \in \mathbb{Z}/n$ with $e^2 = e$, and put $k = \gcd(n, e)$, $m = \gcd(n, e - 1)$. Then $n = km$ with $\gcd(k, m) = 1$, and the set

$$G_e = \lbrace s \in \mathbb{Z}/n : k \text{ divides } s, \ \gcd(s, m) = 1 \rbrace$$

is a group under multiplication with identity $e$, of order $\varphi(m)$; reduction mod $m$ matches it with $(\mathbb{Z}/m)^\times$; and every subset of $\mathbb{Z}/n$ that is a group under multiplication with identity $e$ lies inside $G_e$. (The conditions on $s$ depend only on its class, since $k$ and $m$ divide $n$.) For $n = 10$, $e = 6$: $k = 2$, $m = 5$, $G_6$ = the classes that are even and not multiples of $5$, which is (a). The table in (b) follows in the same way.

*Proof.* Two facts of arithmetic are used: if a prime power $p^j$ divides a product $xy$ with $p$ not dividing $x$, then $p^j$ divides $y$; and if coprime numbers $k$ and $m$ both divide $d$, then $km$ divides $d$.

*$n = km$, coprime.* Since $e$ and $e - 1$ are consecutive, they have no common prime factor, so neither do $k$ and $m$; both divide $n$, so $km$ divides $n$. Conversely $n$ divides $e^2 - e = e(e - 1)$. For each prime power $p^j$ exactly dividing $n$, exactly one of $e$ and $e - 1$ is divisible by $p$. All $j$ copies of $p$ must come from that factor, so $p^j$ divides it; hence $p^j$ divides $k$ or $m$. So $n$ divides $km$, and $n = km$. Also $e \equiv 0 \pmod{k}$ and $e \equiv 1 \pmod{m}$.

*Two classes are equal when they agree mod $k$ and mod $m$,* because then $k$ and $m$ both divide their difference, and so does $km = n$.

*$G_e$ is a group with identity $e$.* Closed: if $k$ divides $s$ and $s'$ then it divides $ss'$, and $ss'$ is coprime to $m$ when $s$ and $s'$ are. Associative: multiplication of classes is. Contains $e$: $k$ divides $e$, and $e \equiv 1 \pmod{m}$ is coprime to $m$. Neutral: for $s \in G_e$, $es \equiv 0 \equiv s \pmod{k}$ and $es \equiv s \pmod{m}$, so $es = s$. Inverses: for $s \in G_e$ choose, by [[grp.foundations.units-mod-n-form-a-group]] applied mod $m$, an integer $u$ with $su \equiv 1 \pmod{m}$, and put $t = eu$. Then $k$ divides $t$, and $t \equiv u \pmod{m}$ is coprime to $m$, so $t \in G_e$; and $st \equiv 0 \equiv e \pmod{k}$, $st \equiv su \equiv 1 \equiv e \pmod{m}$, so $st = e$.

*Every group $S$ with identity $e$ lies in $G_e$.* Let $s \in S$. Then $es = s$, so $s \equiv es \equiv 0 \pmod{k}$. And $st = e$ for some $t \in S$, so $st \equiv 1 \pmod{m}$, and $\gcd(s, m) = 1$ by the second half of [[grp.foundations.units-mod-n-form-a-group.proof-bezout]].

*Reduction mod $m$.* The map $s \mapsto s \bmod m$ sends $G_e$ into $(\mathbb{Z}/m)^\times$ and respects multiplication. It is injective, because two elements of $G_e$ agree mod $k$ (both are $0$), so if they agree mod $m$ they are equal. It is surjective: for $u$ coprime to $m$, the class $eu$ lies in $G_e$ and is $u$ mod $m$. So $|G_e| = \varphi(m)$, and $G_e$ is $(\mathbb{Z}/m)^\times$ carried across a bijection. $\blacksquare$

*What else a reader might find.* The idempotents of $\mathbb{Z}/n$ correspond to the ways of splitting the prime powers of $n$ into two coprime groups, so there are $2^r$ of them when $n$ has $r$ different prime factors. The sets $G_e$ are disjoint, but they do not cover $\mathbb{Z}/n$: for $n = 10$ they miss nothing, while for $n = 4$ the class $2$ lies in none of them. The same phenomenon, a group sitting inside a monoid with an identity of its own, occurs in matrices: the $2 \times 2$ matrices whose only non-zero entry is a non-zero top-left corner form a group with identity the matrix with rows $(1, 0)$ and $(0, 0)$.

**Techniques.** [[tech.tabulate-and-guess]]: the conjecture in (c) is read off the case $n = 10$ and tested on $n = 15$, where $e = 6$ gives $3, 6, 9, 12$ and $e = 10$ gives $5, 10$.

**Where else.** The splitting $n = km$ with $\gcd(k, m) = 1$ is the Chinese remainder theorem in disguise, [[grp.products.crt]]. Groups with the same identity as a monoid, sitting inside it, are subgroups of its unit group: [[grp.foundations.units-of-a-monoid]] and [[grp.foundations.subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.group-axioms.16 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 16.** How many binary operations on a set with $n$ elements make it a group? Answer for $n = 1, 2, 3$, then for $n = 4$. Look for a way to predict the answers.

<details>
<summary>Solution</summary>

**Answer.** $1$, $2$, $3$ and $16$.

Three facts hold in every group, by multiplying on the left or on the right by an inverse and regrouping: if $xy = xz$ or $yx = zx$ then $y = z$; hence $xy = x$ forces $y = e$, and $xy = y$ forces $x = e$; and $xy = e$ forces $y = x^{-1}$, so each element has only one inverse. (Lesson 3 proves these as `grp.foundations.cancellation` and `grp.foundations.identity-and-inverse-unique`.) Since the identity of a group is unique, count the operations for each choice of identity and add.

*$n = 1$.* The only operation makes the set the trivial group: $1$.

*$n = 2$.* Fix the identity $e$ ($2$ ways) and call the other element $x$. Every product involving $e$ is forced. If $xx = x$ then $x = e$, which is false, so $xx = e$. One table for each choice, and it is a group, the table of $\mathbb{Z}/2$ after renaming. Total $2$.

*$n = 3$.* Fix the identity $e$ ($3$ ways); call the others $x, y$. $xx \ne x$. If $xx = e$, then $xy$ is not $e$ (that would make $y = x^{-1} = x$), not $x$ (that would make $y = e$) and not $y$ (that would make $x = e$), which is impossible. So $xx = y$, and by the same argument with $x$ and $y$ exchanged, $yy = x$. Then $xy$ is neither $x$ nor $y$, so $xy = e$, and likewise $yx = e$. One table for each choice of $e$; it is the table of $\mathbb{Z}/3$ under $e, x, y \mapsto [0], [1], [2]$, so it is a group by [[grp.foundations.transport-of-structure]]. Total $3$.

*$n = 4$.* Fix the identity $e$ ($4$ ways); the other three elements are not $e$.

Case 1: $uu = e$ for every element $u$. For two different non-identity elements $u, v$, the product $uv$ is not $e$ (that would make $v = u^{-1} = u$), not $u$ and not $v$; so it is the third non-identity element. Every entry is forced: one table. It is a group: rename $e$ and the other three elements as $\varnothing$, $\lbrace 1 \rbrace$, $\lbrace 2 \rbrace$, $\lbrace 1, 2 \rbrace$ in the subsets of a two-element set under symmetric difference ([[grp.foundations.eg-symmetric-difference]]), where every element is its own inverse and the symmetric difference of two different non-empty subsets is the third.

Case 2: some element $u$ has $uu \ne e$. Then $uu \ne u$, so $v = uu$ is a third element; call the fourth $w$. Now $uv$ is not $u$ and not $v$. If $uv = e$, then $v = u^{-1}$; then $uw$ is not $e$ (as $w \ne u^{-1}$), not $u$, not $w$, so $uw = v = uu$, and cancelling $u$ gives $w = u$, which is false. So $uv = w$. Then $uw$ is not $u$, not $w$, and not $v$ (since $uw = uu$ would give $w = u$), so $uw = e$. Writing $u^0 = e$, $u^1 = u$, $u^2 = v$, $u^3 = w$, this says $u^4 = e$, and every element is a power of $u$. By the laws of powers in a monoid (`grp.foundations.powers-in-a-monoid`), $u^i u^j = u^{i + j}$ with the exponent read mod $4$, so the whole table is that of $\mathbb{Z}/4$ under $u^i \mapsto [i]$, and it is a group by transport. In this table exactly one non-identity element squares to $e$, namely $v$ (since $vv = u^4 = e$, $uu = v$ and $ww = u^6 = u^2 = v$), and the table is determined by which element $v$ is: $vv = e$; the other two each square to $v$ and multiply to $e$; and $v$ times either of them is the other. Each of the $3$ choices of $v$ occurs (rename $\mathbb{Z}/4$ with $[2] \mapsto v$), and different choices give different tables. So Case 2 gives $3$ tables.

Total for each identity: $1 + 3 = 4$, so $4 \cdot 4 = 16$ in all.

*Predicting the answers.* Given one group operation on the set, every bijection of the set to itself carries it to a group operation, by transport; there are $n!$ bijections, and two of them give the same operation exactly when they differ by a bijection that preserves the operation, an automorphism ([[grp.homs.automorphism-group]]). So each kind of group contributes $n!$ divided by its number of automorphisms. Check: $n = 3$: $3!/2 = 3$; $n = 4$: $\mathbb{Z}/4$ contributes $24/2 = 12$ (the three non-identity elements found above give $4 \cdot 3 = 12$ tables) and the four-element group of Case 1 contributes $24/6 = 4$; $12 + 4 = 16$. For $n = 5$ every group is cyclic with $4$ automorphisms, which predicts $5!/4 = 30$; a computer count agrees.

**Techniques.** [[tech.look-at-the-smallest-case]], working up from $n = 1$; [[tech.realise-inside-a-concrete-group]] for the two tables of order $4$, whose associativity is borrowed from symmetric difference and from addition mod $4$.

**Where else.** The two tables of order $4$ are [[grp.zoo.v4]] and [[grp.zoo.cn]] with $n = 4$; that there are no others is part of [[grp.classification.order-up-to-7]]. The count of structures as $n!$ over the number of automorphisms is an orbit count: the symmetric group of the set acts on the group operations, and [[grp.actions.orbit-stabiliser]] gives the size of each orbit.

</details>

## Techniques in this lesson

**[[tech.transport-structure-along-an-isomorphism]]: carry a structure, or a statement, across a bijection instead of checking it again.** Here the move is used in its first form: carry the operation of a known group across a bijection, and every axiom comes with it. Used in [[grp.foundations.transport-of-structure.proof-pull-each-axiom-back]], in the second verification of [[grp.foundations.eg-circle-operation]], in [[grp.foundations.eg-symmetric-difference]] (indicator functions), and in Exercises 4, 6, 10, 12, 13 and 14. Where else: [[grp.actions.stabilisers-conjugate]], where a statement about one stabiliser is carried by conjugation to another; [[grp.permutations.conjugacy-is-cycle-type]]; the cyclic group construction of lesson 8 (`grp.foundations.cyclic-group-construction`).

**[[tech.compare-sizes-to-force-equality]]: on finite sets of the same size, injective is enough.** Used in [[grp.foundations.units-mod-n-form-a-group.proof-injective-multiplication]], where multiplication by a coprime residue is shown injective and the count gives surjectivity. The flawed proof in Exercise 9 makes the same move, correctly, in its step (6); that exercise is not tagged with it, because its solution does not make the move. Where else: [[grp.foundations.subgroup]] (the finite subgroup test); [[grp.products.crt]]; [[grp.products.internal-direct-product]].

**[[tech.realise-inside-a-concrete-group]]: borrow associativity from matrices, maps or a known group.** Used in Exercise 7, where the table is matched with the powers of a quarter-turn matrix, and in Exercise 16, where the two tables of order $4$ are matched with symmetric difference and with addition mod $4$. Where else: [[grp.permutations.cayley]]; [[grp.zoo.dn]]; [[grp.zoo.f20]].

**[[tech.drop-a-hypothesis]]: remove a hypothesis and look for a witness.** Used in [[grp.foundations.false-units-of-a-structure-without-associativity]] (associativity dropped from the theorem on units), in the remark after the proof of transport (the bijection weakened to an injection or a surjection), and in Exercise 12 (the hypothesis $n \ge 2$). Where else: [[grp.cosets.lagrange]]; [[grp.zoo.counterexamples]].

**[[tech.look-at-the-smallest-case]]: work out the smallest case in full.** Used in [[grp.foundations.false-coprime-residues-below-n-for-every-n]] ($n = 1$), in Exercise 9 ($n = 4$, the first composite) and in Exercise 16 (sets of $1$, $2$, $3$ elements before $4$). Where else: [[grp.classification.order-up-to-7]]; [[grp.pgroups.order-p-squared]].

**[[tech.tabulate-and-guess]]: compute small cases, then conjecture.** Used in Exercise 15, where the groups inside $\mathbb{Z}/10$ and $\mathbb{Z}/15$ suggest the general description. Where else: [[grp.foundations.totient-sum]], guessed from a table of small $n$; [[grp.classification.order-up-to-15]]; [[grp.pgroups.counting-subgroups]].

Exercises 1, 2, 3, 5, 8 and 11 use none of these techniques. Each says so in its solution, with what it does instead.

## Connections

- **What the lesson uses.** From lesson 1 of this cluster: monoids, the uniqueness of a two-sided neutral element and of two-sided inverses, and generalised associativity; and, in single places, the laws of powers in a monoid, the monoid of maps of a set to itself, and the monoid of subsets of a monoid (all named in the introduction). From arithmetic: division with remainder, Bézout's identity, and unique factorisation into primes, with the fact on divisors of a product that follows from it. The examples take from linear algebra that a square matrix is invertible exactly when its determinant is not zero.
- **What uses it.** Everything later in group theory. Most directly: the first consequences of the axioms in lesson 3 (`grp.foundations.cancellation`, `grp.foundations.cayley-table`), the subgroup test [[grp.foundations.subgroup]], which is closure under the three operations of formulation (b), and the structure of the unit groups mod $n$ in [[grp.zoo.units-mod-n]] and [[grp.homs.aut-of-cyclic]].
- **What it specialises and generalises.** The theorem on units of a monoid has as special cases the symmetric groups ([[grp.foundations.eg-bijections-of-a-set]]), the general linear groups ([[grp.foundations.eg-invertible-matrices]]), the non-zero numbers and rational functions, and the unit groups mod $n$. Transport of structure is the first appearance of isomorphism ([[grp.homs.homomorphism]]); statement 2 says that the bijection is an isomorphism.
- **What it contrasts with.** Cayley's theorem ([[grp.permutations.cayley]]) goes the other way from transport: transport starts with a group and a bare set and moves the group onto the set; Cayley's theorem starts with a group and finds it inside the bijections of its own set.
- **What it is easily confused with.** A monoid with a group (the integers under multiplication); a set with a group (Exercise 4 and [[grp.foundations.false-a-finite-set-is-a-group]]); the classes mod $n$ with their representatives ([[grp.foundations.false-coprime-residues-below-n-for-every-n]]); the unit group of a monoid with any group sitting inside it, which may have another identity (Exercise 15).
- **What it illuminates.** [[grp.foundations.eg-symmetric-difference]] is a first example of a group in which every element is its own inverse; [[grp.foundations.exponent-two-abelian]] shows every such group is abelian.
- No connection outside group theory was looked for, beyond the remarks on rings in the comparison of the two proofs of [[grp.foundations.units-mod-n-form-a-group]] and on special relativity in Exercise 13.

## Check record

**Independent mathematics review, 10 December 2026.** Re-derived the arguments and checked finite examples in SageMath. In Exercise 15 the full prime power divides the factor divisible by its prime. The non-associative table fails closure of the invertible elements.

**State.** Written on 4 December 2026 by one agent. Attacked twice on 5 December 2026, each time by a second agent given only the lesson file. Round 1 read the whole lesson; it re-derived the three agreement arguments of the definition, the proof of the theorem on units of a monoid, Proofs A and B of the theorem on units mod $n$, the proof of transport of structure and its consequence, every example, the four false statements and the solutions of all sixteen exercises, and recomputed their concrete claims by hand and with sympy (all agreed). It raised ten objections, all resolved by a fix to the text. Round 2 examined only the seven units changed in that fix, [[grp.foundations.pair-two-equations]], [[grp.foundations.units-mod-n-form-a-group.proof-injective-multiplication]], [[grp.foundations.eg-circle-operation]] and Exercises 3, 8, 12 and 14, reading the rest only for context; it worked each proof and solution again and recomputed their concrete claims in Python and sympy (all agreed, and all nine round-1 fixes to these units were confirmed). It found no error and raised nine objections: one gap, two unclear passages and six nits, all resolved by a fix to the text. So there have been nineteen objections in all; none is open, and no unit is disputed. Every unit is marked `attacked`; units whose concrete claims the script asserts are also marked `script`. Nothing here has been read by a mathematician. There will be no third round. The units changed in the round-2 fix have not been re-attacked since: [[grp.foundations.pair-two-equations]] (the existence check and the second reason for two-sided axioms), [[grp.foundations.units-mod-n-form-a-group.proof-injective-multiplication]] (the cases $m = 0$ and $n = 1$ and unique factorisation in the fact on divisors of a product; the comparison of the two proofs now speaks of residues), [[grp.foundations.eg-circle-operation]] (commutativity stated before it is used), and Exercises 3 (one sentence), 8 (one sentence of the answer), 12 (the statement, the warrant in surjectivity, and which use of $n \ge 2$ is essential) and 14 (commutativity stated first in (a)). The introduction and the Connections section now name unique factorisation among the facts of arithmetic.

**Script.** `checks/group_axioms.py` asserts the concrete claims of the units marked `script`: the two equations of the pair (in $\mathbb{Q}$ and in $S_3$, both sides, with both sides of the partner and the check that $f^{-1} \circ g$ is a solution); the addition table mod $4$ and the well-definedness of the operations on residues for small $n$; the $27$ maps and $6$ bijections of a three-point set and the non-commuting pair in $S_3$; the matrices of the example on $GL_n(\mathbb{R})$ and of the example on abstract and concrete groups; the identities behind both verifications of the circle operation; the group of subsets of a three-point set under symmetric difference and the parity description; the table of the witness without associativity; the count of $16$ operations and $2$ group operations on a two-point set; the case $n = 1$ of the false statement on representatives. For the exercises it asserts the witnesses and answers of Exercises 1, 2, 4, 6, 7 (that the completion is unique among tables with each element once per row and column, and the matrix model), 8 (for the cyclic groups of orders $1$ to $4$, and the units of the subsets of $S_3$), 9, 11, 13 and 14 (the algebraic identities, with sympy, including that for $\gamma = 0$ associativity forces $\beta \in \lbrace 0, 1 \rbrace$, the neutral element $-\alpha$ for $\beta = 1$, and that $c = 0$ gives addition), 15 (the table for $n = 10$, the examples for $n = 15$, and every subset of $\mathbb{Z}/n$ for $n \le 12$) and 16 (the counts $1, 2, 3, 16, 30$ by exhaustive search). It also checks instances that do not earn the mark: the theorem on units mod $n$ for $n < 40$, the representatives of Exercise 12 for $2 \le n < 40$ and the empty $U$ for $n = 1$, the step of Exercise 5 for $n < 30$, and the constant operation of Exercise 3 on sets of up to four elements.

**Objections from the first attack.**

1. `x.grp.foundations.group-axioms.14`, error. *What else a reader might find* listed the constant operation $\alpha$ among the associative operations with a neutral element, but a constant operation on $\mathbb{R}$ has none (Exercise 3). Fixed: the remark now says that for $\gamma = 0$ associativity forces $\beta \in \lbrace 0, 1 \rbrace$, that $\beta = 1$ gives $x + y + \alpha$ with neutral element $-\alpha$, and that $\beta = 0$ gives the constant operation, which is associative with no neutral element and so is not among the operations described; the script asserts the case split.
2. `x.grp.foundations.group-axioms.14`, gap. Part (d) was posed for every real $c$ but answered only for $c \ne 0$ ("besides the one in (b)" has no referent when $c = 0$), and "which subsets" was answered in one direction only. Fixed: part (d) now begins "Let $c \ne 0$"; the solution proves the converse by transporting back along $f^{-1}$ restricted to the subset, so the subsets asked for are exactly the images under $f$ of the multiplicative subgroups of $\mathbb{R}^\times$; and a sentence on $c = 0$ gives $\lbrace 0 \rbrace$, the integers and the rationals.
3. `x.grp.foundations.group-axioms.12`, gap. The solution wrote $\rho(a \odot b)$ before showing that $a \odot b$ lies in $U$, the domain of $\rho$, and then inferred that it does from an unstated argument. Fixed: a new first paragraph proves closure directly ($\gcd(r, n) = \gcd(ab, n) = 1$ for the remainder $r$ of $ab$, and $r \ne 0$ since $n \ge 2$), and only then computes $\rho(a \odot b) = [a][b]$.
4. `x.grp.foundations.group-axioms.12`, nit. "This is the one place where $n \ge 2$ is used" was not accurate: the identity $1$ needs $1 \in U$, and the closure step uses $n \ge 2$ again. Fixed: the sentence is gone; a paragraph *Where $n \ge 2$ was used* lists the three places (closure, surjectivity, the identity), each the fact that $0$ is not coprime to $n$; the statement now asks for "the places".
5. `x.grp.foundations.group-axioms.03`, unclear. The true-false statement had no definite verdict, since for a given set $S$ it is true when $S$ has one element; the solution read in a quantifier the statement did not contain. Exercise 8(b) had the same shape. Fixed: Exercise 3 now asks about every non-empty set $S$ and every $u \in S$ (answer: false, witness any two-element set); Exercise 8 no longer fixes $G$ in its lead-in, and (a), (b), (c) now say "for some group", "for every group" and "for a group" (answers unchanged in substance: (a) false for every group, (b) false with a group of order $2$ as witness).
6. `grp.foundations.pair-two-equations`, unclear. The answer said both calculations used exactly four facts and then that Case 1 "used" commutativity, which the displayed calculation does not. Fixed: "Case 1 has a further property that the calculation did not use: fractions commute".
7. `grp.foundations.units-mod-n-form-a-group.proof-injective-multiplication`, nit. The justification of "if $n$ divides $am$ and $\gcd(a, n) = 1$ then $n$ divides $m$" stopped at each prime power dividing $m$. Fixed: it now concludes that for every prime the exponent in $m$ is at least that in $n$, and therefore $n$ divides $m$.
8. `grp.foundations.units-mod-n-form-a-group.proof-injective-multiplication`, nit. The comparison of the two proofs spoke of "non-zero" elements of a structure with no zero. Fixed: it now says that in a finite commutative monoid every element that can be cancelled is invertible, and in particular that in a finite commutative ring with no zero divisors every non-zero element is invertible.
9. `x.grp.foundations.group-axioms.14`, nit. Part (c), "compare your answer with the non-zero reals under multiplication", pointed at the group to transport from; and [[grp.foundations.eg-circle-operation]] said Exercise 14 transports for every real $c$, false for $c = 0$. Fixed: (c) now asks whether the group of (b) is a group met earlier in the lesson, in disguise, and the solution opens with the answer; the example now says "any real $c \ne 0$".
10. `x.grp.foundations.group-axioms.16`, nit. Exercise 16, Exercise 8 and the example on bijections cite the lesson-1 units `grp.foundations.powers-in-a-monoid`, `grp.foundations.eg-subsets-of-a-monoid` and `grp.foundations.eg-maps-of-a-set-under-composition`, which the introduction and Connections did not list. Fixed: the introduction now names all three with where each is used, and *What the lesson uses* in Connections mentions them.

**Objections from the second attack.**

1. `grp.foundations.pair-two-equations`, gap. The answer said the four displayed lines "solve $ax = b$" in any system with the four properties, but they show only that a solution must be $a^{-1}b$; that it is one needs $aa^{-1} = e$, the partner on the other side, which the calculation never used, so the second equation was not the only reason for two-sided axioms. Fixed: the lines now "find the only possible solution"; a new passage gives the check $a(a^{-1}b) = (aa^{-1})b = eb = b$, notes that in Case 1 the two sides of the partner coincide because fractions commute, and names both reasons for asking for both sides; the script asserts $f \circ f^{-1} = \mathrm{id}$ and $f \circ (f^{-1} \circ g) = g$.
2. `grp.foundations.units-mod-n-form-a-group.proof-injective-multiplication`, nit. The argument for the fact on divisors of a product spoke of the exponent of $p$ in $m$, undefined for $m = 0$, factored a possibly negative $m$ tacitly, and used uniqueness of prime factorisation without naming it; unique factorisation was also missing from the introduction, *Uses* and Connections. Fixed: the parenthesis now disposes of $m = 0$ and $n = 1$, notes $a \ne 0$, factors $|am| = |a| \cdot |m|$ and appeals to uniqueness; the fact is said to follow from unique factorisation, which is now named in *Uses*, in the introduction and under *What the lesson uses*.
3. `grp.foundations.units-mod-n-form-a-group.proof-injective-multiplication`, unclear. *Comparing the two proofs* said Proof A works "in the integers, in polynomials over a field", and that it generalises to "infinite rings with a Bézout identity", which could be read as producing inverses in those rings themselves. Fixed: it now says Proof A works for residues of integers mod $n$, residues of polynomials over a field modulo a polynomial, and residues modulo an element in any ring with Bézout's identity, notes that $2$ and $x$ have no inverses in the rings themselves, and ends "Proof A generalises to residues in rings with a Bézout identity, which may be infinite (for instance real polynomials modulo $x^2 + 1$)".
4. `grp.foundations.eg-circle-operation`, nit. Step (3) of the first verification used commutativity, which was stated only at the end of step (5). Fixed: step (2) now states that $\ast$ is commutative because the formula is symmetric, and step (5) cites it instead of restating it.
5. `x.grp.foundations.group-axioms.03`, nit. The last sentence called the pair $(S, \ast)$ an operation and used "semigroup" without defining it. Fixed: "$\ast$ is an associative, commutative operation on $S$ with no identity: $(S, \ast)$ is a semigroup (a set with an associative operation) that is not a monoid."
6. `x.grp.foundations.group-axioms.08`, nit. The answer to (b) said "the statement holds only for the trivial group", though the statement quantifies over every group. Fixed: "the non-empty subsets of $G$ form a group only when $G$ is trivial."
7. `x.grp.foundations.group-axioms.12`, nit. In surjectivity, "$\gcd(r, n) = \gcd(c, n) = 1$" had no warrant for either equality. Fixed: $\gcd(c, n) = 1$ is now cited to statement 1 of [[grp.foundations.units-mod-n-form-a-group]], and $\gcd(r, n) = \gcd(c, n)$ is justified because $r$ and $c$ differ by a multiple of $n$, as in the closure step.
8. `x.grp.foundations.group-axioms.12`, unclear. Asking for "the places where $n \ge 2$ is needed" and listing three suggested that closure fails for $n = 1$, though there $U$ is empty and closure holds with nothing to check; only surjectivity actually fails. Fixed: the statement now asks for "the places where the proof uses $n \ge 2$", and the solution adds that only the use in surjectivity is essential, since for $n = 1$ closure holds vacuously and $1 \notin U$ follows from $U$ being empty; the script asserts that $U$ is empty for $n = 1$.
9. `x.grp.foundations.group-axioms.14`, nit. In (a), commutativity was used in the associativity argument before it was stated. Fixed: (a) now opens with "The formula is symmetric in $x$ and $y$, so $\ast$ is commutative", then gives the expansion.
