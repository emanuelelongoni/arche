---
id: lesson.grp.foundations.binary-operations
title: Operations, associativity and monoids
cluster: grp.foundations
state: draft
assumes: []
techniques: [tech.evaluate-a-product-two-ways, tech.act-on-itself-by-translation, tech.drop-a-hypothesis, tech.ask-what-the-proof-used, tech.look-at-the-smallest-case, tech.tabulate-and-guess, tech.count-by-successive-choices, tech.compare-sizes-to-force-equality, tech.transport-structure-along-an-isomorphism]
connections:
  - from: grp.foundations.group
    rel: specialises
    to: grp.foundations.monoid
    reason: In its third formulation a group is a monoid in which every element is invertible, so every statement proved here for monoids (one neutral element, generalised associativity, the laws of powers, one inverse per element, inverse of a product) holds in every group.
  - from: grp.foundations.subgroup
    rel: specialises
    to: grp.foundations.closed-subset
    reason: A subgroup is a subset closed under the product, under inversion and under the nullary operation e; the group laws pass to it because each is an equation required for all elements, which is the claim proved for closed subsets here.
  - from: grp.foundations.order-of-element
    rel: uses
    to: grp.foundations.powers-in-a-monoid
    reason: The proof that g^k = e exactly when the order n of g divides k writes k = qn + r and uses g^k = (g^n)^q g^r; for k >= 0 this is laws 1 and 2 of the powers theorem here, and for negative k it needs the laws of exponents for all integers (grp.foundations.laws-of-exponents, lesson 3).
  - from: grp.foundations.generalised-associativity.proof-compose-left-translations
    rel: same-idea-as
    to: grp.permutations.cayley
    reason: Both let each element act on the whole set by left multiplication, so that products become composites of maps; Cayley's theorem does this for a group and gets permutations, the proof here does it for a monoid (with a neutral element adjoined if need be) and gets maps.
  - from: grp.foundations.neutral-element-unique
    rel: same-idea-as
    to: grp.foundations.inverse-in-a-monoid-unique
    reason: Both proofs write down one product containing the two candidates (l r for a left and a right neutral element, b a c for a left and a right inverse) and evaluate it once with each hypothesis.
  - from: grp.foundations.closed-subset
    rel: specialises
    to: grp.order.intersection-structure
    reason: The subsets of a structure closed under its operations are closed under the intersection of any family of them, since each closure condition asks only that certain elements lie in the subset; so they form an intersection structure, and every subset lies in a smallest closed one.
checks:
  scripts: [checks/binary_operations.py]
  attack: {date: 2026-12-05, objections: 13, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 9 units changed after round 1 and the front-matter connection from grp.foundations.order-of-element"}
---

# Operations, associativity and monoids

This lesson sets up the vocabulary of the whole cluster: operations on a set, the laws they may satisfy, and the first two kinds of structure, semigroups and monoids. Groups are defined in the next lesson as monoids in which every element can be undone ([[grp.foundations.group]]). Maps compose right to left: $(f \circ g)(x) = f(g(x))$.

## Two cases first

<!-- unit: kind=pair id=grp.foundations.pair-adding-and-composing check=attacked,script -->
**Adding integers; composing maps of a three-point set.**

*Case 1: adding integers.* Combine three integers in the two possible groupings:

$$(2 + 3) + 4 = 5 + 4 = 9, \qquad 2 + (3 + 4) = 2 + 7 = 9 .$$

The same holds for all integers $a, b, c$: $(a + b) + c = a + (b + c)$, a law of arithmetic taken as known. Adding $0$ changes nothing, $a + 0 = 0 + a = a$, and the order of the two terms does not matter, $a + b = b + a$.

*Case 2: composing maps of a three-point set.* Write a map $f$ from the set $\lbrace 1, 2, 3 \rbrace$ to itself as the list of its values $[f(1), f(2), f(3)]$. There are $3^3 = 27$ such maps. Take

$$f = [2, 3, 1], \qquad g = [1, 1, 3], \qquad h = [3, 2, 2] .$$

Then $g \circ h = [g(3), g(2), g(2)] = [3, 1, 1]$, and so $f \circ (g \circ h) = [f(3), f(1), f(1)] = [1, 2, 2]$. In the other grouping, $f \circ g = [f(1), f(1), f(3)] = [2, 2, 1]$, and so $(f \circ g) \circ h = [(f \circ g)(3), (f \circ g)(2), (f \circ g)(2)] = [1, 2, 2]$. The two groupings agree. The identity map $[1, 2, 3]$ changes nothing when composed on either side. But the order matters:

$$g \circ f = [g(2), g(3), g(1)] = [1, 3, 1] \ne [2, 2, 1] = f \circ g .$$

**Prompt.** In each case, does combining three things depend on how they are grouped? Is there an element that changes nothing? Does the order of two things matter? Can every element be undone by combining it with another one?

<details>
<summary>What the two cases share</summary>

*Grouping does not matter in either case.* For maps there is a reason that has nothing to do with the three maps chosen: $((f \circ g) \circ h)(x) = (f \circ g)(h(x)) = f(g(h(x)))$ and $(f \circ (g \circ h))(x) = f((g \circ h)(x)) = f(g(h(x)))$, so both groupings send every $x$ to $f(g(h(x)))$.

*Both have an element that changes nothing:* $0$ for addition, the identity map for composition.

*Order matters only for maps.* Addition is commutative; composition is not.

*Undoing.* Every integer $a$ is undone by $-a$. Among the $27$ maps only the six bijections can be undone: a map that sends two points to one point has lost the information needed to tell them apart, and no map composed after it can recover it.

These four observations are the definitions of this lesson: grouping that does not matter is associativity, an element that changes nothing is a neutral element, order that does not matter is commutativity, and an element that can be undone is an invertible element. A set with an associative operation is a semigroup; with a neutral element as well, a monoid. Both cases are monoids. Only the first is commutative, and only in the first is every element invertible.

</details>

## Statements

<!-- unit: kind=definition id=grp.foundations.operation check=attacked,script -->
**Definition (operations).** Let $A$ be a set.

- A *nullary operation* on $A$ is an element of $A$, singled out. It is a constant of the structure.
- A *unary operation* on $A$ is a map $A \to A$.
- A *binary operation* on $A$ is a map $A \times A \to A$. Its value at the ordered pair $(a, b)$ is written $a \ast b$, or with another symbol between $a$ and $b$, or as $ab$ with no symbol.

Two requirements are built into the words "a map $A \times A \to A$": the value $a \ast b$ is defined for *every* ordered pair $(a, b)$ of elements of $A$, and it is again an element of $A$.

*Tables.* If $A$ is finite, with elements $x_1, \dots, x_n$, a binary operation on $A$ can be given by its *table*: a square with rows and columns labelled $x_1, \dots, x_n$, in which the cell in row $i$ and column $j$ holds $x_i \ast x_j$. Every way of writing an element of $A$ in each of the $n^2$ cells defines a binary operation, and different fillings define different operations. So a set with $n$ elements carries exactly $n^{n^2}$ binary operations.

*Notation.* In *multiplicative notation* the value is written $ab$, $a \cdot b$ or $a \ast b$ and called the product of $a$ and $b$. In *additive notation* it is written $a + b$ and called the sum; by convention additive notation is used only for commutative operations (defined below). Particular operations keep their own symbols: $\circ$ for composition of maps, $\times$ for the cross product, $\cup$ and $\cap$ for union and intersection, and, for residues modulo $n$, symbols such as $+_n$ and $\cdot_n$ for addition and multiplication modulo $n$ (or plain $+$ and $\cdot$ once $n$ is fixed).

<!-- unit: kind=definition id=grp.foundations.algebraic-structure check=attacked -->
**Definition (algebraic structure).** An *algebraic structure* is a set $A$, called its *carrier*, together with a finite list of operations on $A$, each of them nullary, unary or binary. The *arity* of an operation is the number of arguments it takes: $0$ for a nullary, $1$ for a unary and $2$ for a binary operation. A structure is written as a tuple, the carrier first and then its operations in a fixed order, for example $(A, \ast, e)$ for a carrier with one binary and one nullary operation. The list of the arities of the operations, in the order of the tuple, is the structure's *signature*: $(A, \ast, e)$ has signature $(2, 0)$. A *kind* of structure fixes a signature and a list of *laws* that the operations must satisfy.

- *The same set carries many structures.* $(\mathbb{Z}, +)$, $(\mathbb{Z}, \cdot)$, $(\mathbb{Z}, -)$ and $(\mathbb{Z}, +, 0)$ are four different structures on one carrier, and so is $\mathbb{Z}$ with the binary operation $(a, b) \mapsto a^2 b$ and the nullary operation $-17$ ([[grp.foundations.eg-square-then-multiply]]). A set is not yet a structure: a structure is a set *with* chosen operations.
- *Two sorts of law.* Most laws in this cluster are equations required to hold for all elements, such as $(a \ast b) \ast c = a \ast (b \ast c)$. The existence of a neutral element is a law of another sort: it says that *some* element has a property. Once the neutral element is named as a nullary operation $e$, the same law becomes the equations $e \ast a = a = a \ast e$ for all $a$. Closed subsets inherit laws of the first sort and not, in general, of the second ([[grp.foundations.closed-subset]]).
- *The empty set.* A structure with a nullary operation has a non-empty carrier. Many authors require every carrier to be non-empty. In this library an empty carrier is allowed only for kinds with no nullary operation, such as semigroups, and statements say "non-empty" where they need it.

<!-- unit: kind=definition id=grp.foundations.associative-and-commutative check=attacked -->
**Definition (associative, commutative).** A binary operation $\ast$ on a set $A$ is *associative* if

$$(a \ast b) \ast c = a \ast (b \ast c) \quad \text{for all } a, b, c \in A ,$$

and *commutative* if $a \ast b = b \ast a$ for all $a, b \in A$. Two elements $a, b$ *commute* if $a \ast b = b \ast a$; so an operation is commutative when every two elements commute.

Neither property implies the other. Composition of maps of a set with at least two points is associative and not commutative ([[grp.foundations.eg-maps-of-a-set-under-composition]]); so is multiplication of square matrices of size at least $2$. The mean $(a, b) \mapsto (a + b)/2$ on $\mathbb{Q}$ is commutative and not associative ([[grp.foundations.false-commutative-implies-associative]]). The cross product on $\mathbb{R}^3$ is neither ([[grp.foundations.eg-cross-product]]).

<!-- unit: kind=definition id=grp.foundations.neutral-element check=attacked -->
**Definition (neutral elements).** Let $\ast$ be a binary operation on a set $A$. An element $l \in A$ is *left neutral* if $l \ast a = a$ for every $a \in A$, and $r \in A$ is *right neutral* if $a \ast r = a$ for every $a \in A$. An element that is both left and right neutral is a (two-sided) *neutral element*, or *identity*. In multiplicative notation a neutral element is written $e$ or $1$; in additive notation it is written $0$, and the condition reads $a + 0 = 0 + a = a$.

For a commutative operation the three notions coincide. For an operation that is not commutative both sides must be checked: under $a \ast b = b$ every element is left neutral and, once $A$ has two elements, none is right neutral ([[grp.foundations.false-left-neutral-element-is-unique]]).

<!-- unit: kind=theorem id=grp.foundations.neutral-element-unique check=attacked -->
**Proposition (a left and a right neutral element are equal).** Let $\ast$ be any binary operation on a set $A$; associativity is not assumed. If $l$ is left neutral and $r$ is right neutral, then $l = r$. Consequently:

1. $\ast$ has at most one two-sided neutral element;
2. if $\ast$ has a left neutral element and a right neutral element, they are equal, and this element is the only left neutral element, the only right neutral element and the only two-sided neutral element.

So the neutral element of a monoid is determined by the operation alone. A monoid may be named by its carrier and operation, $(M, \ast)$, and "the neutral element of $M$" has a meaning.

<!-- unit: kind=definition id=grp.foundations.semigroup check=attacked -->
**Definition (semigroup).** A *semigroup* is a set $S$ with an associative binary operation. It is *commutative* if the operation is.

<!-- unit: kind=definition id=grp.foundations.monoid check=attacked -->
**Definition (monoid).** A *monoid* is a semigroup $(M, \ast)$ that has a two-sided neutral element $e$. Equivalently, it is a structure $(M, \ast, e)$ with $\ast$ associative and $e$ neutral; by [[grp.foundations.neutral-element-unique]] the two descriptions carry the same information. A monoid is not empty, since it contains $e$. It is *commutative* if its operation is.

Examples: the integers under addition with $0$ and under multiplication with $1$ ([[grp.foundations.eg-integers-as-two-monoids]]); the maps of a set to itself under composition ([[grp.foundations.eg-maps-of-a-set-under-composition]]); the subsets of a monoid under the product of subsets ([[grp.foundations.eg-subsets-of-a-monoid]]). A group is a monoid in which every element is invertible ([[grp.foundations.group]]); there the inverse is a unary operation, so a group is a monoid with an inverse operation.

<!-- unit: kind=theorem id=grp.foundations.generalised-associativity check=attacked -->
**Theorem (generalised associativity).** Let $S$ be a semigroup, written multiplicatively, let $n \ge 1$ and let $a_1, \dots, a_n \in S$. Define the *bracketed products* of $a_1, \dots, a_n$, in this order, by recursion on $n$:

- for $n = 1$ the only bracketed product is $a_1$;
- for $n \ge 2$ the bracketed products are the elements $xy$ where, for some $k$ with $1 \le k \le n - 1$, $x$ is a bracketed product of $a_1, \dots, a_k$ and $y$ is a bracketed product of $a_{k+1}, \dots, a_n$.

Then all bracketed products of $a_1, \dots, a_n$ are equal. In particular each equals the *left-normed product* $L(a_1, \dots, a_n)$, defined by $L(a_1) = a_1$ and $L(a_1, \dots, a_n) = L(a_1, \dots, a_{n-1})\, a_n$ for $n \ge 2$, which is itself a bracketed product: by induction on $n$, since for $n \ge 2$ it is $xy$ with $k = n - 1$, $x = L(a_1, \dots, a_{n-1})$ and $y = a_n$.

So the product may be written $a_1 a_2 \cdots a_n$ with no brackets, and for $1 \le k < n$,

$$(a_1 \cdots a_k)(a_{k+1} \cdots a_n) = a_1 \cdots a_n .$$

For $n = 3$ the theorem is the associative law. For $n = 4$ there are five bracketings, $((a_1 a_2) a_3) a_4$, $(a_1 (a_2 a_3)) a_4$, $(a_1 a_2)(a_3 a_4)$, $a_1 ((a_2 a_3) a_4)$ and $a_1 (a_2 (a_3 a_4))$, and the theorem says they are one element. The order of the factors is kept; only the brackets are dropped. In additive notation the product is written $a_1 + \dots + a_n$.

<!-- unit: kind=theorem id=grp.foundations.powers-in-a-monoid check=attacked -->
**Theorem (powers in a monoid).** Let $M$ be a monoid with neutral element $e$. For $a \in M$ define $a^0 = e$ and $a^{n+1} = a^n a$ for $n \ge 0$; so $a^1 = a$, and for $n \ge 1$ the power $a^n$ is the product of $n$ factors equal to $a$. For all $a, b \in M$ and all integers $m, n \ge 0$:

1. $a^{m+n} = a^m a^n$; in particular $a^m a^n = a^n a^m$;
2. $(a^m)^n = a^{mn}$;
3. if $ab = ba$, then $(ab)^n = a^n b^n$.

In additive notation $a^n$ is written $na$ and called a *multiple*: $0a = 0$, $(n+1)a = na + a$, and the three laws read $(m + n)a = ma + na$, $n(ma) = (nm)a$ and, for commuting $a$ and $b$ (always, by the convention on additive notation), $n(a + b) = na + nb$. In a semigroup with no neutral element the same definitions and laws hold for exponents $m, n \ge 1$, starting from $a^1 = a$. Law 3 needs its hypothesis: see [[grp.foundations.false-powers-of-a-product-split]].

<!-- unit: kind=definition id=grp.foundations.invertible-element check=attacked -->
**Definition (inverses).** Let $M$ be a monoid with neutral element $e$, and let $a \in M$. An element $b$ is a *left inverse* of $a$ if $ba = e$, and $c$ is a *right inverse* of $a$ if $ac = e$. An *inverse* (or two-sided inverse) of $a$ is an element that is both: $ab = ba = e$. The element $a$ is *invertible*, or a *unit*, if it has an inverse. By [[grp.foundations.inverse-in-a-monoid-unique]] an invertible element has exactly one inverse, written $a^{-1}$; in additive notation it is written $-a$, and the condition reads $a + (-a) = (-a) + a = 0$.

Both equations are needed: an element can have a left inverse and no right inverse ([[grp.foundations.false-one-sided-inverse-is-two-sided]]).

<!-- unit: kind=theorem id=grp.foundations.inverse-in-a-monoid-unique check=attacked -->
**Proposition (inverses in a monoid).** Let $M$ be a monoid with neutral element $e$.

1. If $b$ is a left inverse and $c$ a right inverse of the same element $a$, then $b = c$. So an element has at most one inverse, and an element with both a left and a right inverse is invertible, with both of them equal to its inverse.
2. $e$ is invertible and $e^{-1} = e$. If $a$ is invertible, so is $a^{-1}$, and $(a^{-1})^{-1} = a$. If $a$ and $b$ are invertible, so is $ab$, and $(ab)^{-1} = b^{-1} a^{-1}$, with the order of the factors reversed.

<!-- unit: kind=definition id=grp.foundations.closed-subset check=attacked -->
**Definition and proposition (closed subsets).** Let $A$ be a set and $B$ a subset of $A$.

- $B$ is *closed under* a nullary operation $c$ of $A$ if $c \in B$;
- under a unary operation $f$ if $f(b) \in B$ for every $b \in B$, that is, $f(B) \subseteq B$;
- under a binary operation $\ast$ if $b \ast b' \in B$ for all $b, b' \in B$, that is, $\lbrace b \ast b' : b, b' \in B \rbrace \subseteq B$.

If $B$ is closed under every operation of a structure on $A$, then restricting each operation to $B$ gives operations on $B$, and $B$ with them is a structure of the same signature. **Claim:** every law of $A$ that is an equation required to hold for all elements also holds in $B$. In particular a subset of a semigroup closed under the operation is a semigroup, and a subset of a monoid closed under the operation and containing $e$ is a monoid with the same neutral element. A law that asserts the existence of an element is not inherited in general ([[grp.foundations.false-closed-subset-keeps-the-neutral-element]]).

## Proofs

<!-- unit: kind=proof id=grp.foundations.neutral-element-unique.proof-evaluate-the-product-of-the-two of=grp.foundations.neutral-element-unique check=attacked -->
**Proof that a left and a right neutral element are equal.**

*Idea.* The only thing known about $l$ and $r$ is how each behaves in a product; put them into one product, $l \ast r$, and read it off twice.

Since $l$ is left neutral, $l \ast a = a$ for every $a \in A$; with $a = r$ this gives $l \ast r = r$. Since $r$ is right neutral, $a \ast r = a$ for every $a$; with $a = l$ this gives $l \ast r = l$. The two values of the one element $l \ast r$ agree, so $l = r$.

For statement 1, let $e$ and $e'$ be two-sided neutral elements. Then $e$ is left neutral and $e'$ is right neutral, so $e = e'$. For statement 2, let $l$ be left neutral and $r$ right neutral; then $l = r$, so this element is two-sided neutral. Any other left neutral element $l'$ also equals $r$, and any other right neutral element $r'$ also equals $l$; so there is only one of each. $\blacksquare$

*Uses.* [[grp.foundations.neutral-element]] and nothing else; associativity is not used.
*Packaging.* Direct.

There is no second proof by a different idea here: the hypotheses are two equations, one about $l$ and one about $r$, and the product $l \ast r$ is the only place where they meet.

<!-- unit: kind=proof id=grp.foundations.generalised-associativity.proof-induction-on-the-last-product of=grp.foundations.generalised-associativity check=attacked -->
**Proof A of generalised associativity: every bracketing equals the left-normed product.**

*Idea.* Instead of comparing two arbitrary bracketings, compare each one with a fixed one, the left-normed product. Split a bracketing at its outermost product; each half is left-normed by induction, and a lemma joins two left-normed products into one by moving the last factor across, one associative step at a time.

*Lemma.* For $n \ge 2$ and $1 \le k < n$: $L(a_1, \dots, a_k)\, L(a_{k+1}, \dots, a_n) = L(a_1, \dots, a_n)$.

*Proof of the lemma,* by induction on $n - k$. If $n - k = 1$, then $L(a_{k+1}, \dots, a_n) = L(a_n) = a_n$, and the left side is $L(a_1, \dots, a_{n-1})\, a_n$, which is $L(a_1, \dots, a_n)$ by definition. Let $n - k \ge 2$ and suppose the lemma holds whenever the second part has fewer than $n - k$ factors. The sequence $a_{k+1}, \dots, a_n$ has at least two terms, so by definition $L(a_{k+1}, \dots, a_n) = L(a_{k+1}, \dots, a_{n-1})\, a_n$. Hence

$$\begin{aligned} L(a_1, \dots, a_k)\, L(a_{k+1}, \dots, a_n) &= L(a_1, \dots, a_k) \bigl( L(a_{k+1}, \dots, a_{n-1})\, a_n \bigr) \\ &= \bigl( L(a_1, \dots, a_k)\, L(a_{k+1}, \dots, a_{n-1}) \bigr)\, a_n \\ &= L(a_1, \dots, a_{n-1})\, a_n \\ &= L(a_1, \dots, a_n) . \end{aligned}$$

The second line is the associative law. The third is the induction hypothesis for the sequence $a_1, \dots, a_{n-1}$ split after $a_k$, whose second part has $n - 1 - k$ factors. The fourth is the definition of $L$. This proves the lemma.

*The theorem,* by strong induction on $n$: every bracketed product of $a_1, \dots, a_n$ equals $L(a_1, \dots, a_n)$. For $n = 1$ the only bracketed product is $a_1 = L(a_1)$. Let $n \ge 2$ and suppose the claim for every number of factors less than $n$. A bracketed product of $a_1, \dots, a_n$ is $xy$ with $x$ a bracketed product of $a_1, \dots, a_k$ and $y$ one of $a_{k+1}, \dots, a_n$, for some $1 \le k \le n - 1$. Both have fewer than $n$ factors, so by the induction hypothesis $x = L(a_1, \dots, a_k)$ and $y = L(a_{k+1}, \dots, a_n)$, and by the lemma $xy = L(a_1, \dots, a_n)$.

The displayed consequence $(a_1 \cdots a_k)(a_{k+1} \cdots a_n) = a_1 \cdots a_n$ is the lemma, read with the brackets dropped. $\blacksquare$

*Uses.* [[grp.foundations.semigroup]] (the associative law, once in each step of the lemma).
*Packaging.* Two inductions: on $n - k$ for the lemma, then strong induction on $n$. The statement proved, that each bracketing equals one fixed bracketing, is equivalent to "any two bracketings agree", since $L(a_1, \dots, a_n)$ is itself a bracketing. It is not stronger; what the choice of a fixed bracketing gives the induction is a definite value for each half, which the lemma then joins.

<!-- unit: kind=proof id=grp.foundations.generalised-associativity.proof-compose-left-translations of=grp.foundations.generalised-associativity check=attacked -->
**Proof B of generalised associativity: let the factors act one at a time.**

*Idea.* Multiply a bracketed product into a test element $x$ on the right. Associativity lets the factors act on $x$ one at a time, rightmost first, and a list of steps carried out in turn has no brackets. With $x$ a neutral element the product itself is recovered.

*Step 1: a neutral element may be assumed.* If $S$ has no neutral element, adjoin one: let $S^1 = S \cup \lbrace 1 \rbrace$ where $1$ is a new element, keep the products of elements of $S$, and put $1x = x1 = x$ for every $x \in S^1$. This operation is associative. For a triple $x, y, z$ from $S$ it is the associative law of $S$. If $x = 1$ then $(1y)z = yz = 1(yz)$; if $y = 1$ then $(x1)z = xz = x(1z)$; if $z = 1$ then $(xy)1 = xy = x(y1)$. Each case uses only the rule for products with $1$. The bracketed products of elements of $S$ are the same elements whether computed in $S$ or in $S^1$, since no product of two elements of $S$ involves $1$. So it is enough to prove the theorem in a monoid $M$, with neutral element $e$.

*Step 2: the action of a product on a test element.* For $a_1, \dots, a_n \in M$ and $x \in M$ define elements $x_{n+1}, x_n, \dots, x_1$ by

$$x_{n+1} = x, \qquad x_i = a_i\, x_{i+1} \quad (i = n, n-1, \dots, 1) :$$

start from $x$, multiply on the left by $a_n$, then by $a_{n-1}$, and so on, and finish with $a_1$. Write $T(a_1, \dots, a_n; x)$ for the last element, $x_1$. No brackets enter this definition: it is a list of steps carried out one after another.

*Claim:* for every bracketed product $p$ of $a_1, \dots, a_n$ and every $x \in M$, $px = T(a_1, \dots, a_n; x)$. The proof is by strong induction on $n$. For $n = 1$, $p = a_1$ and $px = a_1 x = x_1$. Let $n \ge 2$, and write $p = qr$ with $q$ a bracketed product of $a_1, \dots, a_k$ and $r$ one of $a_{k+1}, \dots, a_n$. By the associative law, $px = (qr)x = q(rx)$. By the induction hypothesis for $r$, which has $n - k < n$ factors, $rx$ is the result of multiplying $x$ on the left by $a_n$, then $a_{n-1}$, and so on down to $a_{k+1}$: these are the first $n - k$ steps of the list for $a_1, \dots, a_n$, so $rx = x_{k+1}$. By the induction hypothesis for $q$, which has $k < n$ factors, applied with the test element $x_{k+1}$, $q x_{k+1}$ is the result of multiplying $x_{k+1}$ on the left by $a_k$, then $a_{k-1}$, and so on down to $a_1$: these are the remaining steps of the list, so $q x_{k+1} = x_1$. Hence $px = x_1$.

*Step 3: recover the product.* Take $x = e$. For every bracketed product $p$, $p = pe = T(a_1, \dots, a_n; e)$, and the right side does not depend on $p$. So all bracketed products of $a_1, \dots, a_n$ are equal; in particular each equals $L(a_1, \dots, a_n)$, which is one of them. $\blacksquare$

*Uses.* [[grp.foundations.semigroup]] (the associative law of $S$: in Step 1, to show that $S^1$ is associative, and in Step 2, in the form $(qr)x = q(rx)$), [[grp.foundations.neutral-element]] (adjoined in Step 1 if $S$ has none).
*Packaging.* Strong induction on the number of factors; direct.

*The same proof in the language of maps.* For $p \in M$ let $\lambda_p : M \to M$ be left multiplication, $\lambda_p(x) = px$. Step 2 says that $\lambda_p$ is the composite $\lambda_{a_1} \circ \lambda_{a_2} \circ \dots \circ \lambda_{a_n}$, computed by applying $\lambda_{a_n}$ first; Step 3 recovers $p$ as $\lambda_p(e)$. This is the move of [[tech.act-on-itself-by-translation]], used here for a monoid, where left multiplications are maps but need not be permutations.

**Comparing the two proofs.** Proof A works in the semigroup as given. It fixes a normal form, the left-normed product, and its work is in the lemma, which moves one factor at a time across a bracket; read as a procedure, it rewrites any bracketing into the left-normed one by a finite number of uses of the associative law. Proof B needs a neutral element, and adjoins one when there is none. It needs no lemma about where a bracketing is split, because the list of steps $T$ is free of brackets by construction: in its induction step the two halves are joined by carrying out one list of steps after the other. Proof B uses the associative law in Step 1 and in the form $(qr)x = q(rx)$, for all $q$, $r$, $x$, which is the whole law read as "left multiplication by a product is the composite of the two left multiplications". It does not prove more than Proof A: an operation carried faithfully to composition of maps is already associative, since $(xy)z$ and $x(yz)$ are then sent to the same composite. What it points to is where the theorem comes from, in a variant that is not the proof given above. Suppose the elements act as maps on some set $X$, as matrices act on column vectors, with $(qr)x = q(rx)$ for all $x \in X$ because the product is defined as the composite, and suppose an element is determined by its action on $X$ (the action is faithful). Run Step 2 with test elements $x$ from $X$ instead of from $M$; then $(qr)x = q(rx)$ is the definition of the product, not the associative law, and every bracketed product has the same action on $X$, so all of them are equal by faithfulness, with no recovery as $pe$. There products need no brackets because composites of maps need none. In Proof B as written the test elements lie in $M$, and the same step is the associative law of $M$. Both proofs are inductions on the number of factors; they differ in what the induction compares a bracketing with, a fixed bracketing in A and a bracket-free list of steps in B.

<!-- unit: kind=proof id=grp.foundations.powers-in-a-monoid.proof-induction-on-the-exponent of=grp.foundations.powers-in-a-monoid check=attacked -->
**Proof A of the laws of powers: induction on the exponent.**

*Idea.* Fix $m$ and add one factor at a time, using the recursive definition $a^{n+1} = a^n a$ and one use of associativity per step.

*Law 1,* by induction on $n$ with $m$ fixed. For $n = 0$: $a^m a^0 = a^m e = a^m = a^{m+0}$. Suppose $a^{m+n} = a^m a^n$. Then

$$a^{m+n+1} = a^{m+n} a = (a^m a^n) a = a^m (a^n a) = a^m a^{n+1},$$

using the definition, the induction hypothesis, the associative law and the definition again. Since $m + n = n + m$, it follows that $a^m a^n = a^{m+n} = a^{n+m} = a^n a^m$.

*Law 2,* by induction on $n$ with $m$ fixed. For $n = 0$: $(a^m)^0 = e = a^0 = a^{m \cdot 0}$. Suppose $(a^m)^n = a^{mn}$. Then $(a^m)^{n+1} = (a^m)^n a^m = a^{mn} a^m = a^{mn + m} = a^{m(n+1)}$, by the definition, the induction hypothesis and law 1.

*Law 3.* Suppose $ab = ba$. First, $b a^n = a^n b$ for every $n \ge 0$, by induction on $n$. For $n = 0$: $b a^0 = be = b = eb = a^0 b$. Suppose $b a^n = a^n b$. Then

$$b a^{n+1} = b (a^n a) = (b a^n) a = (a^n b) a = a^n (b a) = a^n (a b) = (a^n a) b = a^{n+1} b,$$

by the definition, associativity, the induction hypothesis, associativity, the hypothesis $ba = ab$, associativity and the definition. Now prove $(ab)^n = a^n b^n$ by induction on $n$. For $n = 0$ both sides are $e$, since $ee = e$. Suppose $(ab)^n = a^n b^n$. Then, writing products of several factors without brackets by [[grp.foundations.generalised-associativity]],

$$(ab)^{n+1} = (ab)(ab)^n = a\, b\, a^n b^n = a (b a^n) b^n = a (a^n b) b^n = a^{n+1} b^{n+1} .$$

The first step is law 1 for the element $ab$, with exponents $1$ and $n$, since $(ab)^1 = ab$; the second is the induction hypothesis; the third only places brackets; the fourth uses $b a^n = a^n b$; and the last uses law 1 twice, $a a^n = a^{1+n}$ and $b b^n = b^{1+n}$. $\blacksquare$

*Uses.* [[grp.foundations.monoid]], [[grp.foundations.generalised-associativity]] (only to drop brackets in the last display).
*Packaging.* Induction on the exponent, with a lemma ($b a^n = a^n b$) proved by its own induction for law 3.

<!-- unit: kind=proof id=grp.foundations.powers-in-a-monoid.proof-count-the-factors of=grp.foundations.powers-in-a-monoid check=attacked -->
**Proof B of the laws of powers: count the factors.**

*Idea.* By generalised associativity a product depends only on the list of its factors. Both sides of laws 1 and 2 are products of the same number of copies of $a$; both sides of law 3 are products of the same factors in different orders, and commuting $a$ with $b$ turns one order into the other.

For $n \ge 1$, $a^n$ is the left-normed product of $n$ copies of $a$: $a^1 = ea = a$, and if $a^n = L(a, \dots, a)$ with $n$ factors then $a^{n+1} = a^n a$ is $L$ of $n + 1$ factors, by the definition of $L$.

*Law 1.* If $m = 0$ or $n = 0$ the law reads $a^n = e a^n$ or $a^m = a^m e$. If $m, n \ge 1$, then $a^m a^n$ is a bracketed product of $m$ copies of $a$ times a bracketed product of $n$ copies, so it is a bracketed product of $m + n$ copies; by [[grp.foundations.generalised-associativity]] it equals $L(a, \dots, a) = a^{m+n}$.

*Law 2.* If $n = 0$ both sides are $e$. If $m = 0$, then $(a^0)^n = e^n$, and $e^n = e$ by induction on $n$ ($e^{n+1} = e^n e = ee = e$), which is $a^0$. Let $m, n \ge 1$. Then $(a^m)^n$ is the left-normed product of $n$ factors, each a bracketed product of $m$ copies of $a$. By induction on $n$ it is a bracketed product of $mn$ copies of $a$: for $n = 1$ this is given, and $(a^m)^{n+1} = (a^m)^n a^m$ is a bracketed product of the first $mn$ copies times a bracketed product of the last $m$. So $(a^m)^n = a^{mn}$ by generalised associativity.

*Law 3.* If $n = 0$ both sides are $e$. Let $n \ge 1$. As in law 2, $(ab)^n$ is a bracketed product of the sequence of $2n$ terms $a, b, a, b, \dots, a, b$. By generalised associativity, the product of a sequence does not change if two adjacent terms $b, a$ (with $b$ immediately before $a$) are replaced by $a, b$: the product is $u (ba) v$, where $u$ is the product of the terms before the pair and $v$ the product of the terms after it (either may be absent), and $ba = ab$. Call a pair of positions *out of order* if a $b$ stands at the earlier one and an $a$ at the later one. Each such replacement, at positions $i$ and $i + 1$, lowers the number of out-of-order pairs by exactly one. A pair of positions neither of which is $i$ or $i + 1$ keeps its two letters, so its status does not change. For a position $j$ other than $i$ and $i + 1$, the two pairs it forms with $i$ and with $i + 1$ hold one $a$ and one $b$ at those two positions, both before and after the replacement; so if $j < i$ they contain one out-of-order pair when a $b$ stands at $j$ and none when an $a$ does, and if $j > i + 1$ they contain one when an $a$ stands at $j$ and none when a $b$ does, before and after alike. The pair $(i, i + 1)$ itself goes from $b, a$, out of order, to $a, b$, in order. If some pair is out of order, then some $b$ is immediately followed by an $a$: otherwise, after the first $b$ only $b$'s follow, and no pair is out of order. So, after finitely many replacements, there are none left, and the sequence is $a, \dots, a, b, \dots, b$, with $n$ of each. Its product is $(a \cdots a)(b \cdots b)$, by the displayed consequence of generalised associativity, and each bracket is $n$ copies of one element, so the product is $a^n b^n$ by the first paragraph of this proof. $\blacksquare$

*Uses.* [[grp.foundations.generalised-associativity]], [[grp.foundations.monoid]].
*Packaging.* Laws 1 and 2: direct, from the theorem on bracketings. Law 3: sorting, that is, induction on the number of out-of-order pairs.

**Comparing the two proofs.** Proof A uses the associative law step by step, and generalised associativity only to drop brackets in one display; it builds the exponent one factor at a time. Proof B uses the theorem on bracketings and shows why the laws hold: both sides of each law are products of the same factors, and in law 3 the factors are only rearranged. Proof B's argument for law 3 needs only that the particular elements $a$ and $b$ commute, not that the operation is commutative. The same sorting by adjacent swaps would also show that in a commutative semigroup a product of several factors does not depend on their order; Exercise 15 proves that fact by a different route, moving one factor at a time to its place, and the remark after its solution extends it to factors that commute in pairs. Proof A's method, induction on the exponent, extends to negative exponents in a group (`grp.foundations.laws-of-exponents`, lesson 3), with a separate induction or a split by the signs of the exponents; there a power is no longer a product of copies of $a$, and Proof B does not apply as it stands.

<!-- unit: kind=proof id=grp.foundations.inverse-in-a-monoid-unique.proof-bracket-three-factors-two-ways of=grp.foundations.inverse-in-a-monoid-unique check=attacked -->
**Proof of the proposition on inverses.**

*Idea.* A left inverse $b$ and a right inverse $c$ of $a$ both occur in the product $bac$; evaluate it once by multiplying $b$ and $a$ first and once by multiplying $a$ and $c$ first.

*Statement 1.* Let $ba = e$ and $ac = e$. Then

$$b = be = b(ac) = (ba)c = ec = c,$$

using that $e$ is neutral, the hypothesis $ac = e$, the associative law, the hypothesis $ba = e$, and that $e$ is neutral. If $b$ and $b'$ are both inverses of $a$, then $b$ is a left inverse and $b'$ a right inverse, so $b = b'$.

*Statement 2.* $ee = e$, so $e$ is an inverse of itself. If $a$ is invertible, the equations $a a^{-1} = e = a^{-1} a$ say also that $a$ is an inverse of $a^{-1}$; so $a^{-1}$ is invertible and, by statement 1, $(a^{-1})^{-1} = a$. If $a$ and $b$ are invertible, then, writing products without brackets by [[grp.foundations.generalised-associativity]],

$$(ab)(b^{-1} a^{-1}) = a (b b^{-1}) a^{-1} = a e a^{-1} = a a^{-1} = e, \qquad (b^{-1} a^{-1})(ab) = b^{-1} (a^{-1} a) b = b^{-1} e b = b^{-1} b = e .$$

So $b^{-1} a^{-1}$ is an inverse of $ab$, and by statement 1 it is the inverse. $\blacksquare$

*Uses.* [[grp.foundations.monoid]], [[grp.foundations.invertible-element]], [[grp.foundations.generalised-associativity]].
*Packaging.* Direct.

No proof of statement 1 by a different idea is offered. Seen through left multiplications, as in Proof B of generalised associativity, it becomes the statement that a map with a left inverse and a right inverse has them equal, and the proof of that is the same computation with maps. Without the associative law statement 1 fails ([[grp.foundations.false-inverses-agree-without-associativity]]).

<!-- unit: kind=proof id=grp.foundations.closed-subset.proof-restrict-the-equation of=grp.foundations.closed-subset check=attacked -->
**Proof that a closed subset inherits the laws that are equations.**

*Idea.* An equation that holds for all elements of $A$ holds in particular for elements of $B$, and on elements of $B$ the operations of $B$ give the same values as those of $A$.

Let a law of $A$ say that two expressions $s$ and $t$, built from variables and the operations, have the same value for every choice of elements of $A$ for the variables. Choose elements of $B$ for the variables. Evaluate $s$ in $B$, one operation at a time from the innermost outwards: each value is the value of an operation of $A$ at elements of $B$, so it is the value the same step has in $A$, and it lies in $B$ by closedness, so the next step is again an operation applied to elements of $B$. So the value of $s$ in $B$ is its value in $A$, and likewise for $t$. The two values in $A$ are equal by the law. So the law holds in $B$.

For the two particular cases: associativity is an equation for all elements, so a closed subset of a semigroup is a semigroup. If $B$ is a closed subset of a monoid and $e \in B$, then $e \ast b = b = b \ast e$ for every $b \in B$ because it holds for every element of $M$; so $B$ is a monoid with neutral element $e$. $\blacksquare$

*Uses.* [[grp.foundations.operation]], [[grp.foundations.algebraic-structure]].
*Packaging.* Direct; strictly, an induction on how the expressions are built, which the proof carries out step by step.

## Examples and false neighbours

<!-- unit: kind=example id=grp.foundations.eg-integers-as-two-monoids check=attacked -->
**Example (the integers, twice).** Addition on $\mathbb{Z}$ is associative and commutative, and $0$ is neutral: $(\mathbb{Z}, +)$ is a commutative monoid. Multiplication on $\mathbb{Z}$ is associative and commutative, and $1$ is neutral: $(\mathbb{Z}, \cdot)$ is a commutative monoid too. The carrier is the same; the operations, the neutral elements and the invertible elements differ. Under addition every integer $a$ is invertible, with inverse $-a$. Under multiplication only $1$ and $-1$ are: if $ab = 1$ with $a, b$ integers, then $\lvert a \rvert \lvert b \rvert = 1$ with both factors positive integers, so $\lvert a \rvert = 1$. So $(\mathbb{Z}, +)$ is a group and $(\mathbb{Z}, \cdot)$ is not ([[grp.foundations.group]]).

Two relatives. The set $\mathbb{N} = \lbrace 0, 1, 2, \dots \rbrace$ under addition is a monoid in which $0$ is the only invertible element, since $a + b = 0$ with $a, b \ge 0$ forces $a = 0$. The positive integers under addition are a semigroup with no neutral element: $1 + e = 1$ would force $e = 0$, which is not a positive integer.

<!-- unit: kind=example id=grp.foundations.eg-maps-of-a-set-under-composition check=attacked,script -->
**Example (the maps of a set to itself; square matrices).** Let $X$ be a set and $\mathrm{Map}(X)$ the set of all maps $X \to X$. Composition is a binary operation on $\mathrm{Map}(X)$. It is associative, because $(f \circ g) \circ h$ and $f \circ (g \circ h)$ both send every $x$ to $f(g(h(x)))$, and the identity map $\mathrm{id}_X$ is neutral. So $(\mathrm{Map}(X), \circ)$ is a monoid.

It is not commutative once $X$ has two distinct points $u$ and $v$. Let $c_u$ and $c_v$ be the constant maps with values $u$ and $v$. Whatever $c_v$ sends a point to, $c_u$ then sends it to $u$; so $c_u \circ c_v = c_u$, and in the same way $c_v \circ c_u = c_v \ne c_u$. If $X$ has at most one point, $\mathrm{Map}(X)$ has exactly one element and is commutative. Its invertible elements are the bijections (Exercise 11).

The $n \times n$ real matrices under matrix multiplication also form a monoid, with the identity matrix $I$ as neutral element; multiplication is associative because the product of two matrices is the matrix of the composite of the linear maps they define on column vectors. For $n \ge 2$ it is not commutative. With $n = 2$,

$$\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix} = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix} \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix} .$$

For larger $n$, put these two blocks in the top left corner and zeros elsewhere.

<!-- unit: kind=example id=grp.foundations.eg-cross-product check=attacked,script -->
**Example (the cross product).** The cross product $(u, v) \mapsto u \times v$ is a binary operation on $\mathbb{R}^3$. Let $i, j, k$ be the standard basis vectors, so that $i \times j = k$, $j \times k = i$, $k \times i = j$, and $u \times u = 0$ for every $u$.

- *Not commutative:* $i \times j = k$ and $j \times i = -k$.
- *Not associative:* $(i \times i) \times j = 0 \times j = 0$, while $i \times (i \times j) = i \times k = -j$.
- *No neutral element on either side.* For all $u, v$ the vector $u \times v$ is perpendicular to $v$, that is, $(u \times v) \cdot v = 0$. If $u$ were left neutral, then $u \times i = i$, and so $i \cdot i = (u \times i) \cdot i = 0$; but $i \cdot i = 1$. Since $v \times u = -(u \times v)$, a right neutral element $u$ would give $i \times u = i$, so $u \times i = -i$, and the same computation gives $-1 = 0$.

So the cross product is a binary operation with none of the properties of this lesson. Yet $\mathbb{R}^3$ with it and vector addition is a standard object (a Lie algebra), whose law $u \times (v \times w) + v \times (w \times u) + w \times (u \times v) = 0$ takes the place of associativity.

<!-- unit: kind=example id=grp.foundations.eg-square-then-multiply check=attacked,script -->
**Example (square, then multiply; and a constant that is not neutral).** On $\mathbb{Z}$ let $a \ast b = a^2 b$. This is a binary operation on $\mathbb{Z}$.

- *Not associative:* $(a \ast b) \ast c = (a^2 b)^2 c = a^4 b^2 c$ and $a \ast (b \ast c) = a^2 (b^2 c) = a^2 b^2 c$. At $a = 2$, $b = c = 1$ these are $16$ and $4$.
- *Not commutative:* $2 \ast 1 = 4$ and $1 \ast 2 = 2$.
- *Two left neutral elements.* $l \ast b = b$ for all $b$ means $l^2 b = b$ for all $b$; taking $b = 1$ gives $l^2 = 1$, and conversely $l^2 = 1$ suffices. So $1$ and $-1$ are both left neutral.
- *No right neutral element.* If $r$ were right neutral, then $1 \ast r = r$ would equal $1$ and $(-1) \ast r = r$ would equal $-1$. This agrees with [[grp.foundations.neutral-element-unique]]: a right neutral element would have to equal both left neutral elements.

Now take the structure $(\mathbb{Z}, \ast, -17)$: the carrier $\mathbb{Z}$, the binary operation $\ast$, and the nullary operation that singles out $-17$. It is an algebraic structure with one binary and one nullary operation ([[grp.foundations.algebraic-structure]]), of the same signature as a monoid $(M, \ast, e)$. It is not a monoid: $\ast$ is not associative, and the chosen constant is not neutral, since $(-17) \ast 1 = 289 \ne 1$. Naming an element as a constant does not make it neutral; the laws decide what kind of structure it is.

<!-- unit: kind=example id=grp.foundations.eg-subtraction check=attacked,script -->
**Example (subtraction).** Subtraction $(a, b) \mapsto a - b$ is a binary operation on $\mathbb{Z}$ (it is not one on $\mathbb{N}$, since $1 - 2 \notin \mathbb{N}$). It is not associative: $(1 - 1) - 1 = -1$ and $1 - (1 - 1) = 1$. It is not commutative: $1 - 2 \ne 2 - 1$. The element $0$ is right neutral, since $a - 0 = a$, and it is not left neutral, since $0 - 1 = -1$. There is no left neutral element at all: $l - a = a$ for every $a$ would give $l = 0$ (at $a = 0$) and then $-1 = 1$ (at $a = 1$).

<!-- unit: kind=example id=grp.foundations.eg-subsets-of-a-monoid check=attacked -->
**Example (the subsets of a monoid).** Let $M$ be a monoid with neutral element $e$, and let $\mathcal{P}(M)$ be the set of all its subsets. For subsets $A$ and $B$ put

$$AB = \lbrace ab : a \in A,\ b \in B \rbrace .$$

This is a binary operation on $\mathcal{P}(M)$.

- *Associative.* The elements of $(AB)C$ are the elements $xc$ with $x \in AB$ and $c \in C$, that is, the elements $(ab)c$ with $a \in A$, $b \in B$, $c \in C$. The elements of $A(BC)$ are the elements $a(bc)$ with the same ranges. Since $(ab)c = a(bc)$, the two sets are equal.
- *Neutral element* $\lbrace e \rbrace$: $\lbrace e \rbrace A = \lbrace ea : a \in A \rbrace = A$, and likewise $A \lbrace e \rbrace = A$.
- *The empty set is absorbing:* $\emptyset A = A \emptyset = \emptyset$, because there are no pairs to multiply.

So $\mathcal{P}(M)$ is a monoid. Its invertible elements are exactly the one-element sets $\lbrace u \rbrace$ with $u$ invertible in $M$ (Exercise 14). In particular $\emptyset$ is never invertible, since $\emptyset B = \emptyset \ne \lbrace e \rbrace$ for every $B$; so $\mathcal{P}(M)$ is not a group, even when $M$ is one.

<!-- unit: kind=example id=grp.foundations.eg-table-without-neutral-element check=attacked,script -->
**Example (a table with no neutral element).** On the set with three elements named $1$, $a$, $b$, define $\ast$ by its table, the entry in row $x$ and column $y$ being $x \ast y$:

| $\ast$ | $1$ | $a$ | $b$ |
|---|---|---|---|
| $1$ | $1$ | $b$ | $a$ |
| $a$ | $b$ | $a$ | $1$ |
| $b$ | $a$ | $1$ | $b$ |

Every cell holds an element of the set, so this is a binary operation. No row repeats the column labels $1, a, b$ in order, so no element is left neutral; no column repeats the row labels, so no element is right neutral. The element called $1$ is not neutral: $1 \ast a = b$. A name is not a property.

The table has other properties that might suggest a group: it is symmetric about the diagonal, so $\ast$ is commutative; each row and each column contains every element exactly once; and $x \ast x = x$ for every $x$. It is not associative: $(1 \ast 1) \ast a = 1 \ast a = b$, while $1 \ast (1 \ast a) = 1 \ast b = a$. So not every table is the table of a group. The tables of groups are studied in lesson 3 (`grp.foundations.cayley-table`).

<!-- unit: kind=example id=grp.foundations.eg-closure-inside-the-reals check=attacked,script -->
**Example (closed subsets of the real numbers).** Consider $\mathbb{R}$ with addition, negation $x \mapsto -x$, multiplication and the constants $0$ and $1$.

| Subset of $\mathbb{R}$ | closed under $+$ | under negation | under $\cdot$ | contains $0$ | contains $1$ |
|---|---|---|---|---|---|
| the rationals $\mathbb{Q}$ | yes | yes | yes | yes | yes |
| the negative rationals | yes | no | no | no | no |
| the even integers | yes | yes | yes | yes | no |

*The rationals.* Sums, negatives and products of fractions are fractions.

*The negative rationals.* A sum of two negative numbers is negative. The negative of a negative number is positive. A product of two negative numbers is positive: $(-\tfrac12)(-\tfrac13) = \tfrac16$. So this set is closed under addition only.

*The even integers.* $2x + 2y = 2(x + y)$, $-(2x) = 2(-x)$ and $(2x)(2y) = 2(2xy)$, and $0 = 2 \cdot 0$; but $1$ is odd. So the even integers with $+$, negation and $0$ form a closed subset of $(\mathbb{R}, +, -, 0)$, and they inherit every law of it that is an equation ([[grp.foundations.closed-subset]]). Under multiplication they are a closed subset of the monoid $(\mathbb{R}, \cdot)$ without its neutral element, and they have no neutral element of their own: $e \cdot 2 = 2$ forces $e = 1$.

<!-- unit: kind=example id=grp.foundations.eg-scalar-multiplication check=attacked -->
**Example (scalar multiplication is not a binary operation on the vectors).** Let $V$ be a real vector space, such as $\mathbb{R}^2$. Scalar multiplication $(\lambda, v) \mapsto \lambda v$ is a map $\mathbb{R} \times V \to V$. It is not a binary operation on $V$, whose domain would be $V \times V$: its first argument is a number, not a vector. Nor is it a binary operation on $\mathbb{R}$, since its values are vectors. It is a map by which one structure (the monoid $(\mathbb{R}, \cdot)$) acts on another set; actions of groups are the subject of [[grp.actions.action]]. The one exception is $V = \mathbb{R}$ itself, the real line as a one-dimensional space, where scalar multiplication is the multiplication of real numbers. In the same way the dot product $\mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is not a binary operation on $\mathbb{R}^n$ for $n \ge 2$, because its values are numbers.

<!-- unit: kind=false-statement id=grp.foundations.false-commutative-implies-associative check=attacked,script -->
**False: "a commutative binary operation is associative."**

*Why it is tempting.* The first commutative operations anyone meets, addition and multiplication of numbers, are associative, and both laws are about rearranging a product.

*Witness.* The mean $m(a, b) = (a + b)/2$ on $\mathbb{Q}$ is commutative, because $a + b = b + a$. But $m(m(0, 0), 4) = m(0, 4) = 2$, while $m(0, m(0, 4)) = m(0, 2) = 1$. A second witness, on $\mathbb{Z}$: $a \ast b = \lvert a - b \rvert$ is commutative, and $(1 \ast 2) \ast 3 = 1 \ast 3 = 2$, while $1 \ast (2 \ast 3) = 1 \ast 1 = 0$.

*Where the argument fails.* Commutativity swaps the two factors of one product; it never moves a bracket. From $(a \ast b) \ast c$ it reaches $c \ast (a \ast b)$, $(b \ast a) \ast c$ and $c \ast (b \ast a)$, and in all four $c$ is multiplied by the product of $a$ and $b$, while in $a \ast (b \ast c)$ the element $a$ is multiplied by the product of $b$ and $c$. The converse fails as well: composition of maps is associative and not commutative ([[grp.foundations.eg-maps-of-a-set-under-composition]]).

<!-- unit: kind=false-statement id=grp.foundations.false-left-neutral-element-is-unique check=attacked,script -->
**False: "a binary operation has at most one left neutral element."**

*Why it is tempting.* It sounds like [[grp.foundations.neutral-element-unique]], and for commutative operations it is true.

*Witness.* On any set $A$ with at least two elements let $a \ast b = b$. This operation is associative: $(a \ast b) \ast c = c$ and $a \ast (b \ast c) = b \ast c = c$. Every element $l$ is left neutral, since $l \ast b = b$. No element is right neutral: for $a \ne r$, $a \ast r = r \ne a$. Square-then-multiply on $\mathbb{Z}$ ([[grp.foundations.eg-square-then-multiply]]) is a non-associative witness with exactly two left neutral elements.

*Where the argument fails.* The proof of the proposition evaluates $l \ast r$ using that $l$ is neutral on the left and $r$ on the right. For two left neutral elements $l$ and $l'$ the product $l \ast l'$ equals $l'$, because $l$ is left neutral, but nothing evaluates it as $l$: that would need $l'$ to be neutral on the right. What survives is a consequence of the proposition: an operation with two different left neutral elements has no right neutral element at all.

<!-- unit: kind=false-statement id=grp.foundations.false-closed-subset-keeps-the-neutral-element check=attacked -->
**False: "a subset of a monoid that is closed under the operation contains the neutral element", or even "is a monoid".**

*Why it is tempting.* A closed subset inherits associativity, and it is easy to think that it inherits everything.

*Witness.* The positive integers form a subset of the monoid $(\mathbb{Z}, +)$ closed under addition. They do not contain $0$, and they have no neutral element of their own: $1 + e = 1$ forces $e = 0$.

*Where the argument fails.* [[grp.foundations.closed-subset]] passes on laws that are equations required for all elements. "There is an element $e$ with $e + b = b = b + e$ for all $b$" is a law of another sort: the element it provides for $\mathbb{Z}$ need not lie in the subset. If the neutral element is named as a nullary operation and the subset is required to be closed under it as well, the law becomes a family of equations and is inherited. This is why the definition of a subgroup asks for $e$, or for a non-empty subset closed under inverses as well as products, from which $e = h h^{-1}$ follows ([[grp.foundations.subgroup]]). A closed subset can even be a monoid with a neutral element different from that of the whole (Exercise 12).

<!-- unit: kind=false-statement id=grp.foundations.false-one-sided-inverse-is-two-sided check=attacked,script -->
**False: "in a monoid, an element with a left inverse is invertible."**

*Why it is tempting.* In the monoids of numbers met first, and in every finite monoid (Exercise 13), a one-sided inverse is two-sided.

*Witness.* Let $\mathbb{N} = \lbrace 0, 1, 2, \dots \rbrace$ and work in the monoid $\mathrm{Map}(\mathbb{N})$ under composition. Let $s(n) = n + 1$, and let $t(n) = n - 1$ for $n \ge 1$ and $t(0) = 0$. Then $t(s(n)) = t(n + 1) = n$ for every $n$, so $t \circ s = \mathrm{id}$ and $t$ is a left inverse of $s$. But $s(t(0)) = s(0) = 1 \ne 0$, so $s \circ t \ne \mathrm{id}$. In fact $s$ has no right inverse: $s \circ u = \mathrm{id}$ would give $s(u(0)) = 0$, while $0$ is not of the form $n + 1$ with $n \in \mathbb{N}$. So $s$ is not invertible. Left inverses of $s$ are not unique either: setting $t(0) = 5$ and keeping $t(n) = n - 1$ for $n \ge 1$ gives another one, since the value at $0$ is never used in $t \circ s$.

*Where the argument fails.* Statement 1 of [[grp.foundations.inverse-in-a-monoid-unique]] needs a right inverse to compare the left inverse with, and here there is none. Both equations in the definition of an inverse ([[grp.foundations.invertible-element]]) are needed.

<!-- unit: kind=false-statement id=grp.foundations.false-powers-of-a-product-split check=attacked,script -->
**False: "in every monoid $(ab)^n = a^n b^n$."**

*Why it is tempting.* It holds for numbers, and law 3 of [[grp.foundations.powers-in-a-monoid]] looks as if it needed no hypothesis.

*Witness.* In $\mathrm{Map}(\lbrace 1, 2 \rbrace)$, with maps written as lists of values, let $a = [2, 1]$ (the swap) and $b = [1, 1]$ (the constant map with value $1$). Then $ab = a \circ b = [a(1), a(1)] = [2, 2]$, and $(ab)^2 = [2, 2] \circ [2, 2] = [2, 2]$. But $a^2 = [1, 2]$ is the identity and $b^2 = b$, so $a^2 b^2 = [1, 1]$. The case $n = 2$ already fails, and two points is the smallest set on which it can fail, since $\mathrm{Map}(X)$ is commutative when $X$ has at most one point.

*Where the argument fails.* Here $ba = b \circ a = [b(2), b(1)] = [1, 1] \ne [2, 2] = ab$. Proof A of the law uses $ba = ab$ in the step $b a^n = a^n b$, and Proof B uses it to swap adjacent factors $b, a$. In a group the converse also holds for $n = 2$, by cancellation (lesson 3, `grp.foundations.false-square-of-product`); whether it holds in every monoid is Exercise 10.

<!-- unit: kind=false-statement id=grp.foundations.false-inverses-agree-without-associativity check=attacked,script -->
**False: "if a binary operation has a neutral element, each element has at most one two-sided inverse"** (the hypothesis of associativity dropped).

*Why it is tempting.* The proof of [[grp.foundations.inverse-in-a-monoid-unique]] looks as though it only used the neutral element.

*Witness.* On the set with elements $e, u, v$ let $e$ be neutral, and let every product of two elements from $u, v$ be $e$:

| $\ast$ | $e$ | $u$ | $v$ |
|---|---|---|---|
| $e$ | $e$ | $u$ | $v$ |
| $u$ | $u$ | $e$ | $e$ |
| $v$ | $v$ | $e$ | $e$ |

Then $u \ast u = e$ and $u \ast v = v \ast u = e$: both $u$ and $v$ are two-sided inverses of $u$.

*Where the argument fails.* The proof computes $v = v \ast e = v \ast (u \ast u)$ and then moves the bracket. Here $v \ast (u \ast u) = v \ast e = v$, while $(v \ast u) \ast u = e \ast u = u$. The step that moves the bracket is the associative law, and it fails at the triple $v, u, u$.

## Exercises

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each rule, say whether it is a binary operation, a unary operation or a nullary operation on the set given, or none of these. When it is none, say what fails.

(a) $(a, b) \mapsto a / b$ on $\mathbb{Q}$.
(b) $(a, b) \mapsto a / b$ on $\mathbb{Q} \setminus \lbrace 0 \rbrace$.
(c) $(a, b) \mapsto a - b$ on $\mathbb{N} = \lbrace 0, 1, 2, \dots \rbrace$.
(d) $(a, b) \mapsto a^b$ on the positive integers.
(e) $(a, b) \mapsto (a + b)/2$ on $\mathbb{Z}$; the same rule on $\mathbb{Q}$.
(f) The dot product $(u, v) \mapsto u \cdot v$ on $\mathbb{R}^3$.
(g) $(A, B) \mapsto A \cup B$ on the set of all subsets of a set $X$.
(h) $a \mapsto 1/a$ on $\mathbb{R}$; the same rule on $\mathbb{R} \setminus \lbrace 0 \rbrace$.
(i) The number $0$, on the positive integers.
(j) $(a, b) \mapsto \gcd(a, b)$ on the positive integers.

<details>
<summary>Solution</summary>

**Answer.** Binary operations: (b), (d), (e) on $\mathbb{Q}$, (g), (j). Unary: (h) on $\mathbb{R} \setminus \lbrace 0 \rbrace$. None of these: (a), (c), (e) on $\mathbb{Z}$, (f), (h) on $\mathbb{R}$, (i).

(a) $a / 0$ is not defined, so the rule does not give a value at every pair. (b) For non-zero rationals $a, b$, the quotient $a/b$ is a non-zero rational. (c) $1 - 2 = -1 \notin \mathbb{N}$: the value leaves the set. (d) A positive integer raised to a positive integer power is a positive integer. (e) On $\mathbb{Z}$, $(0 + 1)/2 = \tfrac12 \notin \mathbb{Z}$; on $\mathbb{Q}$ the mean of two rationals is rational. (f) The value is a real number, not a vector of $\mathbb{R}^3$; for example $(1, 0, 0) \cdot (1, 0, 0) = 1$. (g) A union of two subsets of $X$ is a subset of $X$. (h) $1/0$ is not defined; on $\mathbb{R} \setminus \lbrace 0 \rbrace$ the reciprocal of a non-zero real is a non-zero real, and the rule takes one argument. (i) $0$ is not a positive integer, so it cannot be singled out as an element of that set. (j) The greatest common divisor of two positive integers is a positive integer.

In every failure one of the two requirements of [[grp.foundations.operation]] is broken: a value at every pair, and a value inside the set.

**Techniques.** None from the registry. Each rule is tested against the definition of an operation.

**Where else.** The same two requirements are the content of the closure conditions in [[grp.foundations.closed-subset]] and in the subgroup test ([[grp.foundations.subgroup]]). The dot product and scalar multiplication fail for the same reason ([[grp.foundations.eg-scalar-multiplication]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** For each subset of $\mathbb{R}$ below, decide whether it is closed under addition, under negation $x \mapsto -x$ and under multiplication, and whether it contains $0$ and $1$. Give a witness for each failure.

(a) $\lbrace 2^k : k \in \mathbb{Z} \rbrace$.
(b) The integers $n$ such that $n - 1$ is divisible by $3$.
(c) The irrational numbers.
(d) The open interval $(0, 1)$.
(e) $\lbrace -1, 0, 1 \rbrace$.
(f) $\lbrace x + y\sqrt{2} : x, y \in \mathbb{Z} \rbrace$.

<details>
<summary>Solution</summary>

**Answer.**

| Subset | $+$ | negation | $\cdot$ | $0$ | $1$ |
|---|---|---|---|---|---|
| (a) powers of $2$ | no | no | yes | no | yes |
| (b) one more than a multiple of $3$ | no | no | yes | no | yes |
| (c) irrationals | no | yes | no | no | no |
| (d) the interval $(0, 1)$ | no | no | yes | no | no |
| (e) $\lbrace -1, 0, 1 \rbrace$ | no | yes | yes | yes | yes |
| (f) integers plus integer multiples of $\sqrt 2$ | yes | yes | yes | yes | yes |

(a) $1 + 2 = 3$ is not a power of $2$, since $2^1 < 3 < 2^2$ and $k \mapsto 2^k$ is increasing. Every $2^k$ is positive, so $-1$ and $0$ are missing. $2^k 2^l = 2^{k+l}$ and $1 = 2^0$.

(b) The set is $\lbrace \dots, -5, -2, 1, 4, 7, \dots \rbrace$. $1 + 1 = 2$ is not in it, and neither is $-1$, since $-1 - 1 = -2$ is not divisible by $3$; $0$ is not in it either. For products, $(3x + 1)(3y + 1) = 3(3xy + x + y) + 1$.

(c) $\sqrt 2 + (-\sqrt 2) = 0$ and $\sqrt 2 \cdot \sqrt 2 = 2$ are rational (that $\sqrt 2$ is irrational is taken as known). If $x$ is irrational, so is $-x$: otherwise $x = -(-x)$ would be rational. $0$ and $1$ are rational.

(d) $\tfrac12 + \tfrac12 = 1 \notin (0, 1)$, and $-\tfrac12 \notin (0, 1)$. If $0 < x, y < 1$ then $0 < xy < y < 1$.

(e) $1 + 1 = 2$ is missing. Negatives and products of $-1, 0, 1$ are again among $-1, 0, 1$.

(f) Sums and negatives are of the same form, $0 = 0 + 0\sqrt 2$ and $1 = 1 + 0 \sqrt 2$, and

$$(x + y\sqrt 2)(u + v \sqrt 2) = (xu + 2yv) + (xv + yu)\sqrt 2 .$$

So (f) is closed under every operation listed: it is a closed subset of $(\mathbb{R}, +, -, \cdot, 0, 1)$ and inherits every law of $\mathbb{R}$ that is an equation, such as the distributive law.

**Techniques.** None from the registry. Each condition is checked from the definition, with a witness for each failure.

**Where else.** The subset test for subgroups ([[grp.foundations.subgroup]]) asks for exactly these checks with one operation and its inverse. Part (b) is the set of residues congruent to $1$ modulo $3$, and closure under multiplication of a class of residues reappears in the units modulo $n$ ([[grp.zoo.units-mod-n]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** Four binary operations on the set with elements $p, q, r$ are given by their tables; the entry in row $x$ and column $y$ is $x \ast y$. For each, decide whether it is associative and whether it is commutative, and list its left neutral and its right neutral elements.

| $T_1$ | $p$ | $q$ | $r$ |
|---|---|---|---|
| $p$ | $p$ | $p$ | $p$ |
| $q$ | $p$ | $q$ | $q$ |
| $r$ | $p$ | $q$ | $r$ |

| $T_2$ | $p$ | $q$ | $r$ |
|---|---|---|---|
| $p$ | $r$ | $p$ | $q$ |
| $q$ | $p$ | $q$ | $r$ |
| $r$ | $q$ | $r$ | $p$ |

| $T_3$ | $p$ | $q$ | $r$ |
|---|---|---|---|
| $p$ | $p$ | $q$ | $r$ |
| $q$ | $q$ | $r$ | $q$ |
| $r$ | $r$ | $r$ | $q$ |

| $T_4$ | $p$ | $q$ | $r$ |
|---|---|---|---|
| $p$ | $p$ | $p$ | $p$ |
| $q$ | $q$ | $q$ | $q$ |
| $r$ | $r$ | $r$ | $r$ |

<details>
<summary>Solution</summary>

**Answer.**

| Table | associative | commutative | left neutral | right neutral |
|---|---|---|---|---|
| $T_1$ | yes | yes | $r$ | $r$ |
| $T_2$ | yes | yes | $q$ | $q$ |
| $T_3$ | no | no | $p$ | $p$ |
| $T_4$ | yes | no | none | $p, q, r$ |

*Neutral elements and commutativity* are read off the tables. An element is left neutral when its row repeats the column labels in order, and right neutral when its column repeats the row labels; a table is commutative when it is symmetric about its diagonal.

*$T_1$.* Order the elements $p < q < r$. Every entry is the smaller of its two labels, so $x \ast y = \min(x, y)$. Both $(x \ast y) \ast z$ and $x \ast (y \ast z)$ are the least of $x, y, z$, so $T_1$ is associative.

*$T_2$.* Rename $q, r, p$ as $0, 1, 2$. Each entry of $T_2$ is then the sum of its two labels modulo $3$: for instance $r \ast r = p$ reads $1 + 1 = 2$, and $p \ast p = r$ reads $2 + 2 \equiv 1$. Addition modulo $3$ is associative, and the renaming is a bijection that carries $\ast$ to it, so every instance of the associative law for $T_2$ is, after renaming, an instance for addition modulo $3$. So $T_2$ is associative, without checking its $27$ triples one by one.

*$T_3$.* $(q \ast q) \ast r = r \ast r = q$, while $q \ast (q \ast r) = q \ast q = r$. Not commutative: $q \ast r = q$ and $r \ast q = r$. So $T_3$ has a neutral element and is not associative.

*$T_4$.* $x \ast y = x$. Both $(x \ast y) \ast z$ and $x \ast (y \ast z)$ equal $x$. $p \ast q = p \ne q = q \ast p$.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]] for $T_2$. The other tables are settled by recognising the rule behind them or by a witness.

**Where else.** $T_2$ is a group, a copy of [[grp.zoo.cn]] for $n = 3$; recognising a table as a known group after renaming is how small groups are classified ([[grp.classification.order-up-to-7]]). $T_1$ is a monoid with an absorbing element, like the subsets of a monoid under the product of sets ([[grp.foundations.eg-subsets-of-a-monoid]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Let $A$ be a set with $n \ge 1$ elements. How many binary operations on $A$ are there? How many of them are commutative? How many have a two-sided neutral element? Give the three numbers for $n = 2$ and for $n = 3$.

<details>
<summary>Solution</summary>

**Answer.** $n^{n^2}$ operations; $n^{n(n+1)/2}$ commutative ones; $n \cdot n^{(n-1)^2}$ with a neutral element. For $n = 2$: $16$, $8$, $4$. For $n = 3$: $19683$, $729$, $243$.

*All operations.* An operation is its table, and the table has $n^2$ cells, each to be filled with one of $n$ elements, independently. So there are $n^{n^2}$.

*Commutative operations.* An operation is commutative exactly when its table is symmetric: the cell in row $i$, column $j$ equals the cell in row $j$, column $i$. Choose freely the cells on and above the diagonal; there are $n + (n - 1) + \dots + 1 = n(n+1)/2$ of them, and they determine the others. So there are $n^{n(n+1)/2}$.

*Operations with a neutral element.* Fix $e \in A$. The operations in which $e$ is neutral are those whose row $e$ and column $e$ repeat the labels: these $2n - 1$ cells are forced (the cell $e \ast e = e$ lies in both), and they agree with each other. The other $(n-1)^2$ cells may be filled freely, and any filling makes $e$ neutral. So $e$ is neutral in exactly $n^{(n-1)^2}$ operations. By [[grp.foundations.neutral-element-unique]] no operation has two neutral elements, so the sets of operations counted for the $n$ choices of $e$ do not overlap, and the total is $n \cdot n^{(n-1)^2}$.

For $n = 2$: $2^4 = 16$, $2^3 = 8$, $2 \cdot 2^1 = 4$. For $n = 3$: $3^9 = 19683$, $3^6 = 729$, $3 \cdot 3^4 = 243$.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** Counting by filling in a table cell by cell, with some cells forced, is how the order of $GL_n$ over a finite field is found column by column ([[grp.linear.order-of-gl]]). The uniqueness of the neutral element is what turns the third count into a sum without overlaps; Exercise 16 asks how many of these operations are associative.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.05 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 5.** Find a semigroup with three elements in which exactly two elements are left neutral. Then decide whether any binary operation with two different left neutral elements can have a right neutral element.

<details>
<summary>Solution</summary>

**Answer.** On $\lbrace p, q, r \rbrace$ let $x \ast y = y$ when $x$ is $p$ or $q$, and $r \ast y = r$:

| $\ast$ | $p$ | $q$ | $r$ |
|---|---|---|---|
| $p$ | $p$ | $q$ | $r$ |
| $q$ | $p$ | $q$ | $r$ |
| $r$ | $r$ | $r$ | $r$ |

No such operation can have a right neutral element.

*Associative.* If $x$ is $p$ or $q$, then $(x \ast y) \ast z = y \ast z$ and $x \ast (y \ast z) = y \ast z$. If $x = r$, both sides are $r$, since $r \ast w = r$ for every $w$.

*Exactly two left neutral elements.* The rows of $p$ and $q$ repeat the column labels; the row of $r$ does not.

*No right neutral element,* here or in any operation with two different left neutral elements $l \ne l'$: by [[grp.foundations.neutral-element-unique]] a right neutral element $r$ would satisfy $l = r$ and $l' = r$, so $l = l'$.

**Techniques.** None from the registry. The example is built by giving two rows the left-neutral pattern and making the third row constant so that associativity is quick to check; the second part applies the proposition.

**Where else.** The operation $a \ast b = b$ ([[grp.foundations.false-left-neutral-element-is-unique]]) has every element left neutral. A semigroup with a left neutral element and right inverses need not be a group (lesson 3, `grp.foundations.false-left-identity-with-right-inverses`), and the witness there is of the same kind.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.06 form=prove marking=judged level=1 check=attacked -->
**Exercise 6.** Let $M$ be a monoid with neutral element $e$, and let $u \in M$ satisfy $uu = u$ (such an element is called *idempotent*).

(a) Show that if $u$ has a left inverse, then $u = e$.
(b) Show that if $u$ has a right inverse, then $u = e$.
(c) Give a monoid with an idempotent element other than its neutral element.

<details>
<summary>Solution</summary>

(a) Let $bu = e$. Then

$$u = eu = (bu)u = b(uu) = bu = e,$$

using that $e$ is neutral, $bu = e$, the associative law, $uu = u$, and $bu = e$ again.

(b) Let $uc = e$. Then $u = ue = u(uc) = (uu)c = uc = e$, by the same steps on the other side.

(c) In $(\mathbb{Z}, \cdot)$, $0 \cdot 0 = 0$ and $0 \ne 1$. In $\mathrm{Map}(X)$ with $X$ of at least two points, every constant map $c$ satisfies $c \circ c = c$ and is not the identity; so does the map $[1, 1, 3]$ of $\lbrace 1, 2, 3 \rbrace$, which is not constant. By (a) and (b), none of these has an inverse on either side. $\blacksquare$

**Techniques.** [[tech.evaluate-a-product-two-ways]]: the product $buu$ is evaluated as $(bu)u = u$ and as $b(uu) = bu = e$.

**Where else.** The homomorphism property gives $f(e) f(e) = f(e)$, and in a group this forces $f(e) = e$ ([[grp.homs.homomorphism]]). The identity element of a subgroup is the identity of the group for the same reason (Exercise 12; lesson 5). A proof of the one-sided axioms for groups goes through "an idempotent with a left inverse is $e$" (lesson 3, `grp.foundations.one-sided-axioms`).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.07 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 7.** Supply the missing expression, and the reason for the equality just before it, in this proof that powers of an invertible element are invertible. Also give the reason for $e^n = e$.

> Let $M$ be a monoid with neutral element $e$, let $a \in M$ be invertible with inverse $a'$, and let $n \ge 0$. Since $a a' = e = a' a$, the elements $a$ and $a'$ commute. Hence $a^n (a')^n = \ \underline{\qquad}\ = e^n = e$, and in the same way $(a')^n a^n = (a' a)^n = e^n = e$. So $(a')^n$ is the inverse of $a^n$.

<details>
<summary>Solution</summary>

**Answer.** The missing expression is $(a a')^n$.

The equality $a^n (a')^n = (a a')^n$ is law 3 of [[grp.foundations.powers-in-a-monoid]], read from right to left; it applies because $a$ and $a'$ commute, which the proof has just shown. The equality after the gap holds because $a a' = e$. Finally $e^n = e$ by induction on $n$: $e^0 = e$, and $e^{n+1} = e^n e = e e = e$. The word "the" in the last sentence is justified by [[grp.foundations.inverse-in-a-monoid-unique]].

**Techniques.** None from the registry. The step is law 3 of the powers theorem, applied to a commuting pair that the proof has just exhibited.

**Where else.** In a group this lets $a^{-n}$ be defined as $(a^{-1})^n = (a^n)^{-1}$, which is the start of the laws of exponents for all integers (lesson 3, `grp.foundations.laws-of-exponents`). An element and its inverse always commute; so do two powers of one element (law 1), which is used throughout the study of cyclic groups ([[grp.foundations.cyclic-group]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** Let $M$ be a monoid with neutral element $e$, and let $a, b \in M$ with $ab = ba$. The lines below, put in the right order, prove that $b a^n = a^n b$ for every $n \ge 0$. Two lines do not belong to the proof. Give the order and name the two lines.

- **A.** Now let $n \ge 0$ and suppose that $b a^n = a^n b$; we show that $b a^{n+1} = a^{n+1} b$.
- **B.** For $n = 0$: $b a^0 = b e = b = e b = a^0 b$.
- **C.** By the definition of powers, $b a^{n+1} = b (a^n a)$, and by the associative law this is $(b a^n) a$.
- **D.** By the induction hypothesis $(b a^n) a = (a^n b) a$, and by the associative law this is $a^n (b a)$.
- **E.** By the hypothesis $ab = ba$, $a^n (b a) = a^n (a b)$; by the associative law this is $(a^n a) b$, which is $a^{n+1} b$ by the definition of powers.
- **F.** Since $b$ commutes with $a$, it commutes with every element of $M$.
- **G.** This completes the induction step. Together with the case $n = 0$, treated first, it proves $b a^n = a^n b$ for every $n \ge 0$, by induction on $n$.
- **H.** Since $a^n$ is invertible, multiply both sides on the left by its inverse.

<details>
<summary>Solution</summary>

**Answer.** B, A, C, D, E, G. Lines F and H do not belong.

B is the base case, and G says it was treated first, so B opens the proof and G closes it. A states the induction hypothesis and the goal. C starts from $b a^{n+1}$, the left side of the goal, and ends at $(b a^n) a$; D starts there and ends at $a^n (b a)$; E starts there and ends at $a^{n+1} b$. So the order of C, D, E is forced, and they must follow A, which introduces the hypothesis D uses.

F is false: in $\mathrm{Map}(\lbrace 1, 2 \rbrace)$ the identity commutes with the swap $[2, 1]$, and the swap does not commute with the constant map $[1, 1]$, since $[2,1] \circ [1,1] = [2, 2]$ and $[1,1] \circ [2,1] = [1, 1]$. H assumes that $a^n$ is invertible, which is not given in a monoid.

**Techniques.** None from the registry. The proof is an induction on $n$, and the order is found by matching where each line starts with where the previous line ends.

**Where else.** The same induction is the first step of law 3 in Proof A of [[grp.foundations.powers-in-a-monoid]]. Its consequence, that the elements commuting with $b$ are closed under products, is the first step in showing that a centraliser is a subgroup ([[grp.cosets.centraliser]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** The following argument claims to prove generalised associativity in a semigroup $S$. Exactly one step is wrong. Which, and why? Here $L(a_1, \dots, a_n)$ is the left-normed product: $L(a_1) = a_1$ and $L(a_1, \dots, a_n) = L(a_1, \dots, a_{n-1})\, a_n$.

> *Claim.* For every $n \ge 1$, every bracketed product of $a_1, \dots, a_n$ equals $L(a_1, \dots, a_n)$.
> (1) For $n \le 2$ there is only one bracketed product, and it is $L(a_1, \dots, a_n)$.
> (2) Let $n \ge 3$, and suppose the claim holds for fewer than $n$ factors.
> (3) A bracketed product $p$ of $a_1, \dots, a_n$ is the product of its two outermost parts, so $p = q\, a_n$ with $q$ a bracketed product of $a_1, \dots, a_{n-1}$.
> (4) By the induction hypothesis, $q = L(a_1, \dots, a_{n-1})$.
> (5) So $p = L(a_1, \dots, a_{n-1})\, a_n = L(a_1, \dots, a_n)$, by the definition of $L$.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

The outermost product of a bracketing may split the factors anywhere, not only before the last one. For $n = 3$ the bracketing $a_1 (a_2 a_3)$ has outer parts $a_1$ and $a_2 a_3$; its right part is not the single factor $a_3$, and step (3) does not apply to it. Every other step is a definition, the induction hypothesis, or a correct count.

There is a quick way to see that something must be wrong: the argument never uses the associative law. If it were correct it would prove the claim for every binary operation, and the claim fails for subtraction on $\mathbb{Z}$: $1 - (1 - 1) = 1$, while $L(1, 1, 1) = (1 - 1) - 1 = -1$. The step that should have used associativity is the one that pretends all bracketings have the shape $q\, a_n$. Proof A of [[grp.foundations.generalised-associativity]] handles a split after any $a_k$ with a lemma, and that lemma is where the associative law enters.

**Techniques.** [[tech.ask-what-the-proof-used]]: noticing that the hypothesis of associativity is never used points to the step where it should have been.

**Where else.** The same test, "which hypothesis did the proof use, and does the conclusion fail without it?", is applied to the orbit–stabiliser theorem with inverses dropped ([[grp.actions.false-monoid-orbit-stabiliser]]) and in [[grp.foundations.false-inverses-agree-without-associativity]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.10 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 10.** True or false? In every monoid, if two elements $a$ and $b$ satisfy $(ab)^2 = a^2 b^2$, then $ab = ba$.

<details>
<summary>Solution</summary>

**Answer.** False.

*Witness.* In $\mathrm{Map}(\lbrace 1, 2 \rbrace)$, with maps written as lists of values, let $a = [1, 1]$ (the constant map with value $1$) and $b = [2, 1]$ (the swap). Then $ab = a \circ b = [a(2), a(1)] = [1, 1] = a$, so $(ab)^2 = a \circ a = a$. Also $a^2 = a$ and $b^2 = [1, 2]$, the identity, so $a^2 b^2 = a$. Thus $(ab)^2 = a^2 b^2$. But $ba = b \circ a = [b(1), b(1)] = [2, 2] \ne a = ab$.

*Why the familiar argument fails.* In a group, $abab = aabb$ gives $ba = ab$ by cancelling $a$ on the left and $b$ on the right, that is, by multiplying by $a^{-1}$ and $b^{-1}$ (lesson 3, `grp.foundations.false-square-of-product`). Here $a$ has no inverse on either side, by Exercise 6, since $a \circ a = a$ and $a$ is not the identity. Cancelling it is not allowed.

**Techniques.** [[tech.drop-a-hypothesis]] (the statement holds in groups; the question is whether inverses are needed), [[tech.look-at-the-smallest-case]] (the witness is found among the four maps of a two-point set).

**Where else.** Dropping inverses also breaks the orbit–stabiliser count ([[grp.actions.false-monoid-orbit-stabiliser]]) and the uniqueness of one-sided inverses ([[grp.foundations.false-one-sided-inverse-is-two-sided]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $X$ be a set and let $f \in \mathrm{Map}(X)$, the monoid of maps $X \to X$ under composition.

(a) Show that $f$ has a left inverse in $\mathrm{Map}(X)$ if and only if $f$ is injective.
(b) Show that $f$ has a right inverse if and only if $f$ is surjective.
(c) Deduce that the invertible elements of $\mathrm{Map}(X)$ are exactly the bijections $X \to X$.

<details>
<summary>Solution</summary>

(a) Suppose $g \circ f = \mathrm{id}_X$. If $f(x) = f(x')$, then $x = g(f(x)) = g(f(x')) = x'$; so $f$ is injective. Conversely, let $f$ be injective. If $X$ is empty, $\mathrm{Map}(X)$ has one element, the empty map, which is $\mathrm{id}_X$, and it is a left inverse of itself. Otherwise fix $x_0 \in X$. For $y \in X$, if $y = f(x)$ for some $x$, that $x$ is unique by injectivity; put $g(y) = x$. If $y$ is not a value of $f$, put $g(y) = x_0$. Then $g(f(x)) = x$ for every $x$, so $g \circ f = \mathrm{id}_X$.

(b) Suppose $f \circ h = \mathrm{id}_X$. Every $y \in X$ is $f(h(y))$, so $f$ is surjective. Conversely, let $f$ be surjective. For each $y \in X$ the set of $x$ with $f(x) = y$ is not empty; choose one element of it and call it $h(y)$. Then $f(h(y)) = y$ for every $y$, so $f \circ h = \mathrm{id}_X$. When $X$ is finite the choices can be made one at a time; when $X$ is infinite, making all of them at once is an application of the axiom of choice.

(c) If $f$ is invertible it has a left and a right inverse, so it is injective and surjective by (a) and (b). If $f$ is a bijection, it is injective and surjective, so it has a left inverse $g$ and a right inverse $h$ by (a) and (b), and $g = h$ by [[grp.foundations.inverse-in-a-monoid-unique]]; so $f$ is invertible. Its inverse is the inverse map, which sends $y$ to the unique $x$ with $f(x) = y$. $\blacksquare$

**Techniques.** None from the registry. Each direction is read off the definitions of injective, surjective and inverse, and part (c) applies the proposition on inverses.

**Where else.** The invertible elements of $\mathrm{Map}(X)$ form the symmetric group of $X$ ([[grp.permutations]]). For a finite $X$, injective and surjective are equivalent; that is the special case of Exercise 13 for $\mathrm{Map}(X)$. The shift on $\mathbb{N}$ ([[grp.foundations.false-one-sided-inverse-is-two-sided]]) is injective and not surjective.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.12 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 12.** (a) Find a monoid $M$ with neutral element $e$ and a subset $N$ of $M$, closed under the operation of $M$, such that $N$ with the restricted operation is a monoid whose neutral element is not $e$.
(b) Show that, for any such $M$ and $N$, the neutral element $f$ of $N$ satisfies $ff = f$, and that if $f$ has a left or a right inverse in $M$ then $f = e$.

<details>
<summary>Solution</summary>

**Answer to (a).** Let $M$ be the monoid of real $2 \times 2$ matrices under multiplication, with neutral element $I$, and let $N$ be the set of matrices whose only possibly non-zero entry is the top left one. Write $D(x)$ for the matrix in $N$ with top left entry $x$. Then $D(x) D(y) = D(xy)$, so $N$ is closed under multiplication, and $D(1) D(x) = D(x) = D(x) D(1)$, so $D(1)$ is neutral in $N$. But $D(1) \ne I$. A smaller witness: $M = (\mathbb{Z}, \cdot)$ and $N = \lbrace 0 \rbrace$, whose neutral element is $0$.

(b) $f$ lies in $N$ and is neutral there, so $f f = f$ (take the element $f$ itself in the equation $f b = b$). If $f$ has a left or a right inverse in $M$, then Exercise 6 applied in $M$ gives $f = e$. $\blacksquare$

In both witnesses of (a), $f$ is not invertible in $M$: $D(1)$ has determinant $0$, and $0$ has no inverse in $(\mathbb{Z}, \cdot)$.

**Techniques.** [[tech.evaluate-a-product-two-ways]] in (b), through Exercise 6.

**Where else.** In a group every element is invertible, so by (b) a subgroup always has the same identity as the group, even if the definition of a subgroup did not ask for it (lesson 5, `grp.foundations.subgroup-shares-identity-and-inverses`). The false statement [[grp.foundations.false-closed-subset-keeps-the-neutral-element]] is the case where the closed subset has no neutral element at all.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $M$ be a finite monoid with neutral element $e$, and let $a, b \in M$ with $ab = e$.

(a) Show that $ba = e$.
(b) Show that the hypothesis that $M$ is finite cannot be dropped.

<details>
<summary>Solution</summary>

(a) Let $\lambda_b : M \to M$ be left multiplication by $b$, $\lambda_b(x) = bx$. It is injective: if $bx = bx'$, then

$$x = ex = (ab)x = a(bx) = a(bx') = (ab)x' = ex' = x' .$$

An injective map from a finite set to itself is surjective, because its image has as many elements as the set. So $e = \lambda_b(c) = bc$ for some $c \in M$. Now $b$ has the left inverse $a$ and the right inverse $c$, so $a = c$: explicitly, $a = ae = a(bc) = (ab)c = ec = c$. Hence $ba = bc = e$. $\blacksquare$

(b) In $\mathrm{Map}(\mathbb{N})$ let $s(n) = n + 1$ and $t(n) = \max(n - 1, 0)$. Then $t \circ s = \mathrm{id}$ and $s \circ t \ne \mathrm{id}$, since $s(t(0)) = 1$ ([[grp.foundations.false-one-sided-inverse-is-two-sided]]). In the proof above, $\lambda_s$ is injective and the step "injective, hence surjective" is the one that fails.

**Techniques.** [[tech.compare-sizes-to-force-equality]] (injective on a finite set, hence surjective), [[tech.evaluate-a-product-two-ways]] (the product $abc$).

**Where else.** The same squeeze proves that a finite monoid with cancellation is a group (lesson 3, `grp.foundations.finite-cancellative-monoid`) and gives the finite subgroup test ([[grp.foundations.subgroup]]). For square matrices $AB = I$ implies $BA = I$ although the monoid of matrices is infinite: there the count is replaced by dimension, and $x \mapsto Bx$ is an injective linear map of a finite-dimensional space.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $M$ be a monoid with neutral element $e$, and let $\mathcal{P}(M)$ be the monoid of subsets of $M$ under $AB = \lbrace ab : a \in A,\ b \in B \rbrace$, with neutral element $\lbrace e \rbrace$.

(a) Show that a subset $A$ is invertible in $\mathcal{P}(M)$ if and only if $A = \lbrace u \rbrace$ for an element $u$ invertible in $M$.
(b) Deduce that $\mathcal{P}(M)$ is never a group.
(c) If $G$ is a group with $n$ elements, how many of the $2^n$ elements of $\mathcal{P}(G)$ are invertible?

<details>
<summary>Solution</summary>

(a) If $u$ is invertible in $M$, then $\lbrace u \rbrace \lbrace u^{-1} \rbrace = \lbrace u u^{-1} \rbrace = \lbrace e \rbrace$ and likewise in the other order; so $\lbrace u \rbrace$ is invertible.

Conversely, let $AB = \lbrace e \rbrace = BA$. Neither $A$ nor $B$ is empty, since a product with an empty factor is empty. For every $a \in A$ and $b \in B$, the element $ab$ lies in $AB = \lbrace e \rbrace$ and $ba$ lies in $BA = \lbrace e \rbrace$, so $ab = ba = e$: every element of $B$ is an inverse of every element of $A$. Fix $a \in A$. By [[grp.foundations.inverse-in-a-monoid-unique]], $a$ has only one inverse, so $B$ has only one element, say $B = \lbrace b \rbrace$. Every element of $A$ is an inverse of $b$, so in the same way $A$ has only one element, $A = \lbrace u \rbrace$, and $u$ is invertible with inverse $b$.

(b) $\emptyset$ is an element of $\mathcal{P}(M)$ and is not a one-element set, so by (a) it is not invertible; indeed $\emptyset B = \emptyset \ne \lbrace e \rbrace$ for every $B$. A group is a monoid in which every element is invertible ([[grp.foundations.group]]), so $\mathcal{P}(M)$ is not a group, whatever $M$ is.

(c) In a group every element is invertible, so by (a) the invertible elements of $\mathcal{P}(G)$ are the $n$ one-element subsets. $\blacksquare$

**Techniques.** None from the registry. The solution turns two equations between sets into equations between elements and applies the uniqueness of inverses.

**Where else.** Products of subsets of a group are used throughout the study of cosets: a coset $gH$ is the product $\lbrace g \rbrace H$ ([[grp.cosets.coset]]), and the size of a product $HK$ of two subgroups is [[grp.cosets.product-formula]]. That the subsets of a group are not a group is one of the witnesses in lesson 2 (`grp.foundations.false-every-monoid-is-a-group`).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $S$ be a semigroup whose operation is commutative, let $n \ge 1$, let $a_1, \dots, a_n \in S$, and let $\sigma$ be a permutation of $\lbrace 1, \dots, n \rbrace$. Prove that

$$a_{\sigma(1)} a_{\sigma(2)} \cdots a_{\sigma(n)} = a_1 a_2 \cdots a_n .$$

(Both sides are written without brackets, by [[grp.foundations.generalised-associativity]].)

<details>
<summary>Solution</summary>

The proof is by induction on $n$. For $n = 1$ both sides are $a_1$. Let $n \ge 2$ and suppose the statement holds for $n - 1$ elements and every permutation of them. Write $b_i = a_{\sigma(i)}$, so the left side is $b_1 \cdots b_n$, and let $j$ be the position at which $a_n$ stands: $\sigma(j) = n$, so $b_j = a_n$. The other terms $b_1, \dots, b_{j-1}, b_{j+1}, \dots, b_n$ are $a_1, \dots, a_{n-1}$ in some order.

*Move $a_n$ to the end.* If $j = n$ there is nothing to do. If $j < n$, let $y = b_{j+1} \cdots b_n$, the product of the terms after position $j$. By generalised associativity, $b_1 \cdots b_n = b_1 \cdots b_{j-1} (a_n y)$, where the first part is absent if $j = 1$. By commutativity $a_n y = y a_n$, and by generalised associativity again

$$b_1 \cdots b_n = b_1 \cdots b_{j-1}\, b_{j+1} \cdots b_n\, a_n .$$

*Apply the induction hypothesis.* The product $b_1 \cdots b_{j-1} b_{j+1} \cdots b_n$ has $n - 1$ factors, which are $a_1, \dots, a_{n-1}$ in some order. By the induction hypothesis it equals $a_1 \cdots a_{n-1}$. So $b_1 \cdots b_n = (a_1 \cdots a_{n-1})\, a_n = a_1 \cdots a_n$. $\blacksquare$

The commutative law was used once, for the two elements $a_n$ and $y$. So the same proof shows: in any semigroup, if the factors commute in pairs, $a_i a_k = a_k a_i$ for all $i, k$, then their product does not depend on the order. In that case $a_n$ commutes with each factor of $y$, and so with $y$: if $c$ commutes with $x$ and with $z$, then $c(xz) = (cx)z = (xc)z = x(cz) = x(zc) = (xz)c$, and induction on the number of factors of $y$ does the rest.

**Techniques.** None from the registry. The proof is an induction on the number of factors in which one chosen factor, $a_n$, is moved to its place.

**Where else.** Proof B of law 3 in [[grp.foundations.powers-in-a-monoid]] rearranges the factors of $(ab)^n$ by swaps, using only that $a$ and $b$ commute. In a finite abelian group this exercise makes the product of all the elements well defined, which is how $a^{\lvert G \rvert} = e$ is proved for abelian groups later in this cluster without Lagrange's theorem; compare the units modulo $n$ ([[grp.zoo.units-mod-n]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.16 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 16.** (a) There are sixteen binary operations on the set $\lbrace 0, 1 \rbrace$; describe each by its four values $0 \ast 0$, $0 \ast 1$, $1 \ast 0$, $1 \ast 1$. Which are associative? Which are commutative? Which have a neutral element?
(b) Compare the operations with a neutral element with the associative ones. State a conjecture and prove it.
(c) Does the conjecture hold on a set with three elements?

<details>
<summary>Solution</summary>

(a) In the table the four values are written as a string, so $0001$ means $0 \ast 0 = 0 \ast 1 = 1 \ast 0 = 0$ and $1 \ast 1 = 1$. For a non-associative operation a triple $(x, y, z)$ with $(x \ast y) \ast z \ne x \ast (y \ast z)$ is given.

| values | the rule | associative | commutative | neutral element |
|---|---|---|---|---|
| 0000 | always $0$ | yes | yes | none |
| 0001 | the smaller ("and") | yes | yes | $1$ |
| 0010 | $x$ and not $y$ | no, $(1, 0, 1)$ | no | none |
| 0011 | the first argument | yes | no | none |
| 0100 | not $x$, and $y$ | no, $(1, 0, 1)$ | no | none |
| 0101 | the second argument | yes | no | none |
| 0110 | sum modulo $2$ | yes | yes | $0$ |
| 0111 | the larger ("or") | yes | yes | $0$ |
| 1000 | neither ("nor") | no, $(0, 0, 1)$ | yes | none |
| 1001 | $1$ if equal, else $0$ | yes | yes | $1$ |
| 1010 | not $y$ | no, $(0, 0, 0)$ | no | none |
| 1011 | $x$ or not $y$ | no, $(0, 1, 0)$ | no | none |
| 1100 | not $x$ | no, $(0, 0, 0)$ | no | none |
| 1101 | not $x$, or $y$ | no, $(0, 1, 0)$ | no | none |
| 1110 | not both ("nand") | no, $(1, 1, 0)$ | yes | none |
| 1111 | always $1$ | yes | yes | none |

The associative ones: a constant operation gives the constant on both sides; for "and" and "or" both sides are the smaller, or the larger, of $x, y, z$; for the two projections both sides are $x$, or $z$; addition modulo $2$ is associative; and $1001$ is $x \ast y = x + y + 1$ modulo $2$, for which both sides are $x + y + z + 2 \equiv x + y + z$. Commutative means $0 \ast 1 = 1 \ast 0$, the two middle values equal. Totals: $8$ associative, $8$ commutative, $6$ both, $4$ with a neutral element, as Exercise 4 predicts ($2 \cdot 2^1 = 4$).

(b) *Conjecture.* Every binary operation on a two-element set that has a neutral element is associative.

*Proof.* Let the elements be $e$, the neutral element, and $a$. First, for any operation with a neutral element $e$, on a set of any size, every triple containing $e$ satisfies the associative law: if $x = e$ then $(e \ast y) \ast z = y \ast z = e \ast (y \ast z)$; if $y = e$ then $(x \ast e) \ast z = x \ast z = x \ast (e \ast z)$; if $z = e$ then $(x \ast y) \ast e = x \ast y = x \ast (y \ast e)$. On two elements the only remaining triple is $(a, a, a)$. Put $c = a \ast a$; then $(a \ast a) \ast a = c \ast a$ and $a \ast (a \ast a) = a \ast c$. The element $c$ is $e$ or $a$, and in both cases $c \ast a = a \ast c$, because $e$ commutes with everything and $a$ commutes with itself. $\blacksquare$

(c) No. On $\lbrace e, a, b \rbrace$ let $e$ be neutral and set $a \ast a = b$, $a \ast b = b \ast a = a$ and $b \ast b = a$. Then $(a \ast a) \ast b = b \ast b = a$, while $a \ast (a \ast b) = a \ast a = b$. The proof of (b) breaks because three elements leave triples of non-neutral elements with different members, such as $(a, a, b)$.

*What else a reader might find.* A computer count shows that $33$ of the $243$ operations with a neutral element on three elements are associative, and $113$ of all $19683$ operations on three elements are. The first part of the proof of (b) shows that to test associativity of an operation with a neutral element it is enough to test the triples of non-neutral elements: $(n - 1)^3$ triples instead of $n^3$.

**Techniques.** [[tech.look-at-the-smallest-case]], [[tech.tabulate-and-guess]].

**Where else.** Listing every table on a small set and sorting by properties is how the groups of small order are found ([[grp.classification.order-up-to-7]]); tabulating small cases to guess an identity is how [[grp.foundations.totient-sum]] is first met. Lesson 3 does the same with group tables of orders up to $4$ (`grp.foundations.eg-tables-of-order-at-most-four`).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.binary-operations.17 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 17.** For real numbers $p, q, r, s$ define a binary operation on $\mathbb{R}$ by

$$a \ast b = r + pa + qb + sab .$$

(a) For which $(p, q, r, s)$ is $\ast$ associative?
(b) Which of the associative ones have a two-sided neutral element, and what is it?
(c) For the associative ones with $s \ne 0$, which elements are invertible?
(d) Is there a choice of $(p, q, r, s)$ for which $\ast$ has a two-sided neutral element and is not associative?

<details>
<summary>Solution</summary>

(a) Expanding both sides,

$$\begin{aligned} (a \ast b) \ast c &= r + pr + p^2 a + pq\, b + qc + psab + rs\, c + ps\, ac + qs\, bc + s^2 abc, \\ a \ast (b \ast c) &= r + qr + pa + pq\, b + q^2 c + rs\, a + ps\, ab + qs\, ac + qs\, bc + s^2 abc . \end{aligned}$$

Their difference is

$$r(p - q) + (p^2 - p - rs)\, a + (q - q^2 + rs)\, c + s(p - q)\, ac .$$

A polynomial in $a, b, c$ with real coefficients that is zero at every real point has all its coefficients zero (a fact of algebra, taken as known). So $\ast$ is associative exactly when

$$r(p - q) = 0, \qquad p^2 - p = rs, \qquad q^2 - q = rs, \qquad s(p - q) = 0 .$$

*Case $s \ne 0$.* The last equation gives $p = q$; then the first holds, the middle two say the same thing, and $r = (q^2 - q)/s$. So the associative operations with $s \ne 0$ are

$$a \ast b = \frac{q^2 - q}{s} + q(a + b) + s ab, \qquad q \text{ any real}, \ s \ne 0 .$$

*Case $s = 0$.* Then $p^2 = p$ and $q^2 = q$, so $p, q \in \lbrace 0, 1 \rbrace$, and $r(p - q) = 0$. If $p = q = 0$: $a \ast b = r$, constant, for any $r$. If $p = q = 1$: $a \ast b = a + b + r$, for any $r$. If $p \ne q$ then $r = 0$: $a \ast b = a$ or $a \ast b = b$.

(b) *Constant $r$:* no neutral element, since $e \ast b = r \ne b$ for $b \ne r$. *Projections:* $a \ast b = a$ has every element right neutral and none left neutral, and $a \ast b = b$ the reverse; no two-sided neutral element. *$a + b + r$:* the neutral element is $-r$, since $-r + b + r = b$. *$s \ne 0$:* the neutral element is $(1 - q)/s$; see (c).

(c) *Where the idea comes from.* With $r = (q^2 - q)/s$, multiply $a \ast b$ by $s$ and add $q$: the result $s^2 ab + sq\,a + sq\,b + q^2$ factors as $(sa + q)(sb + q)$. So the affine map $x \mapsto sx + q$ turns $\ast$ into multiplication of reals. Let $\varphi(x) = sx + q$, a bijection of $\mathbb{R}$ since $s \ne 0$. Then

$$\varphi(a)\varphi(b) = s^2 ab + sq\, a + sq\, b + q^2 = s\Bigl( sab + qa + qb + \frac{q^2 - q}{s} \Bigr) + q = s (a \ast b) + q = \varphi(a \ast b) .$$

So $\varphi$ carries $\ast$ to multiplication of reals, and every statement about $(\mathbb{R}, \cdot)$ made from the operation alone carries back. The neutral element of $\ast$ is the element sent to $1$, namely $(1 - q)/s$. An element $a$ is invertible for $\ast$ exactly when $\varphi(a)$ is invertible for multiplication, that is, $\varphi(a) \ne 0$, that is, $a \ne -q/s$; the inverse is $\varphi^{-1}(1/\varphi(a))$. The element $-q/s$ is absorbing: $\varphi((-q/s) \ast b) = 0 \cdot \varphi(b) = 0$. So $\mathbb{R} \setminus \lbrace -q/s \rbrace$ is closed under $\ast$ and every element of it is invertible. For $a + b + r$ every element is invertible, with inverse $-a - 2r$.

(d) No. Suppose $e$ is a two-sided neutral element. Then $e \ast b = (r + pe) + (q + se) b$ equals $b$ for all $b$, so $r + pe = 0$ and $q + se = 1$; and $b \ast e = (r + qe) + (p + se) b = b$ for all $b$, so $r + qe = 0$ and $p + se = 1$. Hence $p = q = 1 - se$. If $s \ne 0$, then $e = (1 - q)/s$ and $r = -qe = (q^2 - q)/s$, which is the associative family of (a). If $s = 0$, then $p = q = 1$ and $r = -e$, the associative operation $a + b + r$. So within this family a two-sided neutral element forces associativity. Exercise 16(c) shows that this fails for operations in general.

*What else a reader might find.* With $p = q = s = 1$ and $r = 0$ the operation is $a + b + ab$, carried by $\varphi(x) = x + 1$ to multiplication; it is studied in lesson 2 (`grp.foundations.eg-circle-operation`). Every associative member of the family with a neutral element is either addition or multiplication of reals, carried across an affine bijection: $x \mapsto x + r$ carries $a + b + r$ to addition.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]] in (c): the operation is recognised, by the factorisation, as multiplication carried across $\varphi$, and the neutral and invertible elements are carried back instead of being found again.

**Where else.** Building a group by carrying an operation across a bijection is lesson 2's `grp.foundations.transport-of-structure`; conjugate stabilisers are found the same way in [[grp.actions.stabilisers-conjugate]]. The matrices $\bigl(\begin{smallmatrix} s & q \\ 0 & 1 \end{smallmatrix}\bigr)$ that represent $\varphi$ belong to the affine group of the line, [[grp.zoo.f20]] being a finite relative.

</details>

## Techniques in this lesson

**[[tech.evaluate-a-product-two-ways]]: write down one product that contains both candidates and evaluate it twice.** Used in the proof that a left and a right neutral element agree (the product $l \ast r$), in the proof that a left and a right inverse agree (the product $bac$), in Exercise 6 (the product $buu$ for an idempotent $u$ with a left inverse $b$), and through it in Exercise 12(b), and in Exercise 13 (the product $abc$). Where else: a group in which every square is $e$ is abelian ([[grp.foundations.exponent-two-abelian]]); a homomorphism sends $e$ to $e$ ([[grp.homs.homomorphism]]); the uniqueness of the identity and of inverses in a group (lesson 3, `grp.foundations.identity-and-inverse-unique`).

**[[tech.act-on-itself-by-translation]]: let the elements act on the set of all elements by left multiplication.** Used in Proof B of [[grp.foundations.generalised-associativity]], in a monoid: a product becomes the composite of the left multiplications by its factors, and the element is recovered as the value at $e$. The registry records the move for groups, where left multiplications are permutations; in a monoid they are only maps, and a request to widen the wording is recorded in the cluster's proposals. Exercise 13 also looks at one left multiplication, $x \mapsto bx$, but makes the move of the next technique with it, not this one, and is not tagged. Where else: Cayley's theorem ([[grp.permutations.cayley]]); Lagrange's theorem through the action of a subgroup on the group ([[grp.cosets.lagrange]]).

**[[tech.drop-a-hypothesis]]: remove one hypothesis and see whether the conclusion survives.** Used in the false statements: two left neutral elements instead of a left and a right one ([[grp.foundations.false-left-neutral-element-is-unique]]), the neutral element of a closed subset ([[grp.foundations.false-closed-subset-keeps-the-neutral-element]]), one-sided inverses ([[grp.foundations.false-one-sided-inverse-is-two-sided]]), commuting factors ([[grp.foundations.false-powers-of-a-product-split]]) and associativity ([[grp.foundations.false-inverses-agree-without-associativity]]); and in Exercise 10 (a statement about groups tested in monoids). Where else: [[grp.cosets.product-is-subgroup]]; [[grp.abelian.converse-of-lagrange]]; the orbit–stabiliser count for monoids ([[grp.actions.false-monoid-orbit-stabiliser]]).

**[[tech.ask-what-the-proof-used]]: mark where each hypothesis is used.** Used in Exercise 9, where a proof of generalised associativity that never uses the associative law must be wrong, and in the comparison of the two proofs of [[grp.foundations.generalised-associativity]], which marks where each uses the associative law: Proof A in each step of its lemma, Proof B in the check that a neutral element can be adjoined and in the step $(qr)x = q(rx)$, which makes a product act as the composite of its factors. Where else: [[grp.actions.orbit-stabiliser]] (its Proof B needs no Lagrange); [[grp.sylow.frattini-argument]].

**[[tech.look-at-the-smallest-case]]: work out the smallest case in full first.** Used in Exercise 10, where the witness is found among the four maps of a two-point set, in [[grp.foundations.false-powers-of-a-product-split]], and in Exercise 16, which starts from the sixteen operations on two points. Where else: [[grp.pgroups.order-p-squared]]; [[grp.classification.order-up-to-7]].

**[[tech.tabulate-and-guess]]: compute a run of cases, tabulate, conjecture.** Used in Exercise 16: the table of the sixteen operations on two points suggests that a neutral element forces associativity there, and the next case, three points, refutes the general version. Where else: [[grp.foundations.totient-sum]]; [[grp.classification.order-up-to-15]].

**[[tech.count-by-successive-choices]]: fill in the object one piece at a time and multiply the options.** Used in Exercise 4, where a table is filled in cell by cell, with the cells of the row and column of a neutral element forced. Where else: [[grp.linear.order-of-gl]]; [[grp.permutations.conjugacy-is-cycle-type]].

**[[tech.compare-sizes-to-force-equality]]: on a finite set, injective gives surjective.** Used in Exercise 13, where left multiplication by $b$ is injective and so reaches $e$. Where else: the finite subgroup test ([[grp.foundations.subgroup]]); [[grp.sylow.order-pq]].

**[[tech.transport-structure-along-an-isomorphism]]: carry a statement across a bijection that respects the operation.** Used in Exercise 3, where the table $T_2$ is addition modulo $3$ after renaming, and in Exercise 17, where the operations with $s \ne 0$ are multiplication of reals carried across $x \mapsto sx + q$. Where else: [[grp.actions.stabilisers-conjugate]]; [[grp.permutations.conjugacy-is-cycle-type]].

Exercises 1, 2, 5, 7, 8, 11, 14 and 15 use none of these techniques. Each says so in its solution, with what it does in their place.

## Connections

- **What this lesson uses.** Nothing from the library: it is the first lesson of the first cluster. It takes as known the arithmetic of $\mathbb{Z}$, $\mathbb{Q}$ and $\mathbb{R}$, composition of maps, multiplication of matrices, the cross product, the irrationality of $\sqrt 2$, and, in Exercise 17, that a real polynomial vanishing everywhere has zero coefficients.
- **What uses it.** Every later lesson. A group is a monoid in which every element is invertible ([[grp.foundations.group]]), so every result here holds in groups: one identity, one inverse per element, the inverse of a product with the order reversed, products without brackets, and the laws of powers, which lesson 3 extends to negative exponents (`grp.foundations.laws-of-exponents`). The order of an element ([[grp.foundations.order-of-element]]) is defined and handled with laws 1 and 2 of [[grp.foundations.powers-in-a-monoid]] for exponents $k \ge 0$, and with their extension to all integers in lesson 3 (`grp.foundations.laws-of-exponents`) for negative ones. A subgroup ([[grp.foundations.subgroup]]) is a subset closed under the product, inversion and the identity, and it inherits the group laws by [[grp.foundations.closed-subset]].
- **What it is the same idea as.** Proof B of generalised associativity and Cayley's theorem ([[grp.permutations.cayley]]) both turn elements into maps by left multiplication; Cayley's theorem stops at the representation, the proof here uses it to borrow from composition the fact that it needs no brackets. The proofs of the two uniqueness statements, for neutral elements and for inverses, are one idea: a product containing both candidates, evaluated with each hypothesis.
- **What it specialises.** The subsets of a structure closed under its operations are closed under intersection of any family of them, because each closure condition asks for certain elements to lie in the subset; so they form an intersection structure ([[grp.order.intersection-structure]]), and every subset lies in a smallest closed one. This is how the subgroup generated by a set is built later in the cluster ([[grp.foundations.generated-subgroup]]).
- **What it is easily confused with.** Commutative and associative are independent. A left neutral element need not be unique; only a left and a right one must agree. A closed subset need not contain the neutral element. A one-sided inverse need not be two-sided. Each is a false statement above with a witness. Statements that hold in groups by cancelling may fail in monoids (Exercise 10). No connection was looked for outside algebra beyond the cross product, which belongs to a Lie algebra.

## Check record

**Independent mathematics review, 10 December 2026.** Re-derived the arguments and checked the finite operation tables and counts independently in SageMath. No mathematical correction was needed.

**State.** Written by one agent on 4 December 2026 and attacked twice on 5 December 2026, each time by a second agent given only the lesson file. *Round 1* read the whole lesson, re-derived all seven proofs and the solutions of all seventeen exercises by hand, and recomputed the concrete claims in Python and sympy (all agreed); it raised nine objections, about stated warrants, overstated comparisons and one exercise statement that named its technique. *Round 2* examined only the nine units changed in answer to round 1, namely [[grp.foundations.algebraic-structure]], [[grp.foundations.generalised-associativity]], [[grp.foundations.closed-subset]], both proofs of generalised associativity, both proofs of [[grp.foundations.powers-in-a-monoid]], [[grp.foundations.eg-square-then-multiply]] and Exercise 17, together with the front-matter connection from [[grp.foundations.order-of-element]] to [[grp.foundations.powers-in-a-monoid]]; it re-derived those proofs and solutions by hand and recomputed their concrete claims with sympy (all agreed), found no false statement, failing witness or wrong computation, and raised four objections: one warrant that was false as worded, two overstated sentences in comparison paragraphs and one ambiguous definition. All thirteen objections were resolved by a fix to the text; none is open, and no unit is disputed. Every unit is marked `attacked`; units whose concrete claims the script asserts are also marked `script`. Nothing here has been read by a mathematician. There will be no third attack. The units changed in answer to round 2 have not been re-attacked: [[grp.foundations.algebraic-structure]] (the definition of the signature), Proof B of [[grp.foundations.generalised-associativity]] (its comparison paragraph) and Proof B of [[grp.foundations.powers-in-a-monoid]] (the warrant of the sorting step and its comparison paragraph). The Connections and Techniques sections were changed in answer to round 1 and were not examined in round 2.

**Script.** `checks/binary_operations.py` asserts every concrete claim of the units marked `script`: the pair (the three maps and their composites, associativity of all $27^3$ triples of maps of three points, the six maps that can be undone); the number of tables in [[grp.foundations.operation]] for $n \le 3$; the computations in the examples of maps and matrices, the cross product (including the identity quoted for Lie algebras, symbolically), square-then-multiply (the expansions symbolically, the neutral elements over a range of integers, and the value at $-17$), subtraction, the table without a neutral element and the closed subsets of $\mathbb{R}$; the witnesses of the false statements on the mean and $\lvert a - b \rvert$, on $a \ast b = b$, on the shift of $\mathbb{N}$ (on an initial segment), on the power of a product and on the three-element operation with two inverses; and the answers to Exercises 1, 2, 3, 4, 5, 9, 10, 12, 16 (all sixteen operations on two points, the counts $243$, $33$ and $113$ on three points, and the witness) and 17 (the coefficient equations, each associative family including non-zero $r$, the factorisation behind $\varphi$, the map $\varphi$, the neutral and absorbing elements, the inverse $\varphi^{-1}(1/\varphi(a))$ on both sides, and part (d)).

It also asserts instances only, which do not earn the mark `script`: [[grp.foundations.neutral-element-unique]] for every operation on one, two and three points; [[grp.foundations.generalised-associativity]] for random sequences of maps of three points, together with the numbers of bracketings $1, 1, 2, 5, 14, 42$; the three laws of [[grp.foundations.powers-in-a-monoid]] in the monoid of maps of three points; [[grp.foundations.eg-subsets-of-a-monoid]] for the four maps of two points; Exercise 7 for the bijections of three points; Exercise 11 for sets of at most three points; Exercise 13 for the maps of three points and for $2 \times 2$ matrices modulo $2$; Exercise 14 for three small monoids; Exercise 15 for multiplication modulo $101$; and the sorting step of Proof B of [[grp.foundations.powers-in-a-monoid]] (that replacing an adjacent $b, a$ by $a, b$ lowers the number of out-of-order pairs by exactly one, and that some $b$ is followed at once by an $a$ while any pair is out of order) for every sequence of $a$'s and $b$'s of length $2$ to $8$.

**Points the writer asked the attacker to examine first,** kept as written before the attack. The attacker judged point 1 a genuinely different idea (the regular representation against a normal form); point 2 led to objection 6, and the tag was removed; on point 3 it made no comment; point 4 it checked and found consistent; point 5 it confirmed (the order is forced by line G).

1. Proof B of generalised associativity is offered as a second idea. Both proofs are inductions on the number of factors; the claimed difference is that Proof B compares a bracketing with a list of steps that has no brackets, so that it needs no lemma about the split point. An attacker may judge this to be one idea in two packagings.
2. The tag [[tech.strengthen-the-statement-to-induct]] on Proof A, where the strengthening is to compare every bracketing with a fixed one.
3. The tag [[tech.act-on-itself-by-translation]] on Proof B, where the move is used in a monoid and the registry's wording is for groups.
4. The convention on empty carriers in [[grp.foundations.algebraic-structure]], which allows an empty semigroup; lesson 3 says "non-empty semigroup" where it needs it.
5. Exercise 8 is rule-marked: the order B, A, C, D, E, G is meant to be forced by line G ("treated first") and by the chained expressions in C, D and E.

**Objections from the first attack.**

1. `grp.foundations.generalised-associativity`, gap. The "in particular" clause, that each bracketed product equals $L(a_1, \dots, a_n)$, needs $L$ to be a bracketed product, which no unit showed; Proof B ended only with "all bracketed products are equal", yet Proof B of the laws of powers uses the clause. Fixed: the statement now says that $L(a_1, \dots, a_n)$ is a bracketed product, by induction on $n$ with $k = n - 1$, and Proof B ends "in particular each equals $L(a_1, \dots, a_n)$, which is one of them".
2. `grp.foundations.generalised-associativity.proof-compose-left-translations`, unclear. The comparison said that Proof B uses associativity "only as $(qr)x = q(rx)$" and so "proves more"; but with $q, r, x$ ranging over the whole monoid that is the whole associative law, Step 1 also uses the law of $S$, and an operation carried faithfully to composition is already associative, so nothing more is proved. Fixed: the *Uses* line now names both places where the law is used, without "only"; the comparison says that Proof B proves no more than Proof A and that what it shows is why an operation given as composition of maps, such as matrices acting on column vectors, needs no brackets; the Techniques entry for [[tech.ask-what-the-proof-used]] now says where each proof uses the law.
3. `grp.foundations.powers-in-a-monoid.proof-induction-on-the-exponent`, nit. Law 3 proved $b a^n = a^n b$ but its last display used $b^n a = a b^n$, obtained only "with the letters exchanged", and the warrant "law 1 twice ($a^n a = a^{n+1}$ and $b^n b = b^{n+1}$)" named the definition of powers as law 1. Fixed: the induction step now starts from $(ab)^{n+1} = (ab)(ab)^n$, by law 1, and uses $b a^n = a^n b$, the form proved; its last step is $a a^n = a^{1+n}$ and $b b^n = b^{1+n}$, which is law 1; each step's warrant is given, and the sentence on exchanging the letters is gone.
4. `grp.foundations.powers-in-a-monoid.proof-count-the-factors`, unclear. The comparison called Proof A "self-contained" although Proof A cites generalised associativity, and said that Proof A "carries over without change" to negative exponents, which need a separate induction or a split by sign. Fixed: it now says that Proof A uses generalised associativity only to drop brackets in one display, and that Proof A's method, induction on the exponent, extends to negative exponents with a separate induction or a split by the signs of the exponents, and that Proof B does not apply there as it stands.
5. `x.grp.foundations.binary-operations.17`, unclear. Part (c) told the reader to find a bijection $\varphi$ with $\varphi(a \ast b) = \varphi(a)\varphi(b)$ and use it, which names the move of [[tech.transport-structure-along-an-isomorphism]] in the statement. Fixed: part (c) now asks only which elements are invertible; the solution begins by showing where $\varphi$ comes from (multiplying $a \ast b$ by $s$ and adding $q$ gives $(sa + q)(sb + q)$), and the script now asserts this factorisation and the inverse $\varphi^{-1}(1/\varphi(a))$ on both sides.
6. `grp.foundations.generalised-associativity.proof-induction-on-the-last-product`, nit. The packaging called "every bracketing equals $L$" stronger than "any two bracketings agree", though the two are equivalent since $L$ is a bracketing; and the Techniques section's "any two bracketings agree gives the induction nothing to work with" was overstated, since the two-bracketing statement can be proved by a direct induction. Fixed: the packaging now says that the two are equivalent and that the fixed bracketing gives the induction a definite value for each half. The attacker proposed crediting [[tech.strengthen-the-statement-to-induct]] to the lemma instead, but the lemma is proved for every split point $k$ only because the theorem needs every $k$, so it is not stronger than what is used either; the tag was removed from the front matter and the Techniques section.
7. `grp.foundations.algebraic-structure`, nit. "Closed subsets inherit laws of the first sort and not of the second" overstated the closed-subset unit, which says "not inherited in general"; a closed subset of a monoid containing $e$ keeps the neutral element. Fixed: "and not, in general, of the second".
8. `grp.foundations.closed-subset`, nit. "A structure of the same sort" used a phrase never defined: "sort" named the arity of an operation, and [[grp.foundations.eg-square-then-multiply]] spoke of "the same sort as a monoid". Fixed: [[grp.foundations.algebraic-structure]] now defines the *signature* of a structure (how many operations of each sort it has, in order); the closed-subset unit and the example use that phrase.
9. Front matter, connection from `grp.foundations.order-of-element` to `grp.foundations.powers-in-a-monoid`, nit. The reason cited "laws (i) and (ii) of the powers theorem" for $g^k = (g^n)^q g^r$, but in a group $k$ and $q$ may be negative and the powers theorem covers only exponents $\ge 0$; the theorem also numbers its laws 1, 2, 3. Fixed: the reason now says laws 1 and 2 for $k \ge 0$ and the laws of exponents for all integers (`grp.foundations.laws-of-exponents`, lesson 3) for negative $k$; the matching sentence of the Connections section says the same.

**Objections from the second attack.**

1. `grp.foundations.powers-in-a-monoid.proof-count-the-factors`, gap. The step "each replacement lowers the number of out-of-order pairs by exactly one" was justified by "only the pair that is swapped changes its order", which is false for pairs of positions: in $b, b, a$, swapping positions $2$ and $3$ changes the status of the pairs $(1, 2)$ and $(1, 3)$ as well. The conclusion is true. Fixed: the warrant now splits the pairs into three cases (pairs avoiding both swapped positions keep their letters; for any other position $j$ the two pairs it forms with the swapped positions hold one $a$ and one $b$ there before and after, so contain the same number of out-of-order pairs; the swapped pair goes from out of order to in order), and the script asserts the drop by one for every $a$/$b$ sequence of length $2$ to $8$, as an instance check.
2. `grp.foundations.generalised-associativity.proof-compose-left-translations`, unclear. The comparison said that Proof B shows that an operation given as composition of maps, as with matrices, needs no brackets "without first checking the associative law", but in Proof B as written the test element lies in $M$, so its step $(qr)x = q(rx)$ is the associative law, and $p$ is recovered as $pe$; the sentence holds only of a variant, so the fix to objection 2 of round 1 was incomplete. Fixed: the paragraph now describes that variant explicitly (test elements from a set $X$ on which the elements act, $(qr)x = q(rx)$ true by the definition of the product, $p$ determined by faithfulness rather than as $pe$), and says that in Proof B as written the same step is the associative law of $M$.
3. `grp.foundations.algebraic-structure`, nit. "The list of how many operations of each of these three sorts the structure has, in order" could mean the counts of each arity or the arities in the order of the tuple, which give different answers for $(A, \ast, e)$ and $(A, e, \ast)$; and "sort" was used both for the arity of an operation and for a type of law. Fixed: the unit now defines the *arity* of an operation and the signature as the list of arities in the order of the tuple, with the example that $(A, \ast, e)$ has signature $(2, 0)$. With "three sorts" gone, "sort" is used only of laws ("two sorts of law"); the attacker's proposed "two kinds of law" was not taken, because *kind* of structure is a defined term in the same unit, and the wording "a law of another sort" in [[grp.foundations.false-closed-subset-keeps-the-neutral-element]] stands for the same reason.
4. `grp.foundations.powers-in-a-monoid.proof-count-the-factors`, nit. The comparison called Proof B's argument for law 3 "the start of the proof" that a product in a commutative semigroup does not depend on the order of its factors (Exercise 15), but Exercise 15's solution moves one factor past a whole product and uses no adjacent swaps. Fixed: the comparison now says that the same sorting by adjacent swaps would also prove that fact, that Exercise 15 proves it by a different route, moving one factor at a time to its place, and that the remark after its solution extends it to factors that commute in pairs.
